import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 475147) (lf 8560172060188781084734) (lf 90117)) (node (lf 10847144912193109417990) (lf 917568) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898132676) (lf 1035937872975020104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312604388730732592) (lf 828747002958528520) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81000833945388945089052676) (lf 954875280517398604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 963864884029112364) (lf 16040452267) (lf 16040452267)) (node (lf 712777) (lf 125351842578522) (lf 712777) (lf 712777)) (node (lf 210014640652382) (lf 7453178237092054122508) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244511) (lf 900819985864589366) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025113761) (lf 1130500273425743892) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260715) (lf 8560145015501272629268) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 8412679153700431380508) (lf 4228128799) (lf 4228128799)) (node (lf 14362935490) (lf 116554273030202) (lf 14362935490) (lf 14362935490)) (node (lf 66528037642313) (lf 1130514568553513002) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359079) (lf 8560145022098342395936) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 1138794) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 125358016593996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 1008918473831350348) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 7231916385199915925512) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 117653784674311) (lf 385041) (lf 385041)) (node (lf 11879694480) (lf 8265042159511796252716) (lf 11879694480) (lf 11879694480)) (node (lf 50033349713947) (lf 1117019159479058534) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8560054939110678544396) (lf 3482023) (lf 3482023))) (node (node (lf 117658348609682) (lf 8412535038512355262492) (lf 117658348609682) (lf 117658348609682)) (node (lf 1441187619047702560) (lf 918834385582129206) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504007363) (lf 1130525562327777302) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 855785094336987158) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 1116978477548781596) (lf 14966579351) (lf 14966579351)) (node (lf 14027399365) (lf 1008916274136809536) (lf 14027399365) (lf 14027399365)) (node (lf 61030076604459) (lf 122058139672670) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539313) (lf 8781695104366632828964) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221568645) (lf 100059450884103) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 126458199326806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 1035944469373599828) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8560172030501967134728) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 1026943869671735392) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 963864884297777196) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241755165) (lf 1130491476527284232) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 8560199054298754662412) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 954848888547180572) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 963870383332311094) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 1130493677161185312) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162443) (lf 828755800259641370) (lf 3162443) (lf 3162443))) (node (node (lf 123156108132508) (lf 12214288438) (lf 123156108132508) (lf 123156108132508)) (node (lf 58829979607107) (lf 117654858416192) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 1130531063778312272) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 8191210146121038413866) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13422895236) (lf 7114014731) (lf 13422895236) (lf 13422895236)) (node (lf 3288719403) (lf 15301738596) (lf 3288719403) (lf 3288719403)) (node (lf 120960574963860) (lf 117655261102166) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200363192) (lf 7231790286609372577804) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 11879587985) (lf 10469457948) (lf 11879587985) (lf 11879587985)) (node (lf 33539064422427) (lf 9150620983040286703660) (lf 33539064422427) (lf 33539064422427)) (node (lf 15034212566) (lf 1130491476795719692) (lf 15034212566) (lf 15034212566)) (node (lf 3522845) (lf 7010483405318030360596) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 7822338307344378200092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111478853765) (lf 109955995140154) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 1130507971080994852) (lf 16040911075) (lf 16040911075)) (node (lf 3391835) (lf 8191120068630932701216) (lf 3391835) (lf 3391835))) (node (node (lf 15235113123) (lf 737338) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 918844281186779208) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 5682263782215928414216) (lf 7449960527) (lf 7449960527)) (node (lf 954848888546885643) (lf 882809992917844030) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 155659) (lf 13422911560) (lf 8781695118660283990078) (lf 155659)) (node (lf 127005875364007) (lf 117661166649416) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 8559982879317617229832) (lf 958515) (lf 958515))) (node (node (lf 112710479126669) (lf 1008918476045942860) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 900814488306450476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794709) (lf 7517061210) (lf 794709) (lf 794709)) (node (lf 17249018081) (lf 828750301761896460) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670533) (lf 8412490002516081475612) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 100061598449718) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714698912) (lf 1130525562193559572) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 6272586621870053474326) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 1026906483659063324) (lf 6375596059) (lf 6375596059)) (node (lf 15436792002) (lf 117653784674362) (lf 15436792002) (lf 15436792002)) (node (lf 128108608659657) (lf 1130534359763107882) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391851) (lf 8781587015776552484896) (lf 3391851) (lf 3391851)))) (node (node (node (lf 873787397950750852) (lf 16643981323) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 94569476931722) (lf 136353133035596) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901350691461298487312) (lf 1026932872743518284) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958549) (lf 882806691161735176) (lf 958549) (lf 958549))) (node (node (lf 647199) (lf 117657073172566) (lf 647199) (lf 647199)) (node (lf 1507492) (lf 918828888023990316) (lf 1507492) (lf 1507492)) (node (lf 12765561280206010400794) (lf 137998776573974) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227913) (lf 8781442889593360089100) (lf 3227913) (lf 3227913))) (node (node (lf 1543675913) (lf 900805692213379100) (lf 1543675913) (lf 1543675913)) (node (lf 5033730115) (lf 918834386655871030) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1130493676758532122) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8191210135125922136086) (lf 3522875) (lf 3522875))) (node (node (lf 4362346527) (lf 11543248940) (lf 4362346527) (lf 4362346527)) (node (lf 14027399305) (lf 112156226453568) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535279146) (lf 1130514569895690302) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 100061598367755) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 15301640282) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 8486511196778003169364) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 8191291192222633558024) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 123152819290123) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1130500272620437512) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 1026906483658850332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1035927976699183158) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070777794724) (lf 101165808132128) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375437) (lf 8191120065332397817882) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 125351037190208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 1130534363252768862) (lf 15906480301) (lf 15906480301)) (node (lf 3359103) (lf 855785096081817648) (lf 3359103) (lf 3359103)))) (node (node (node (lf 106507) (lf 136348770959418) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1008923971389489238) (lf 1761367) (lf 1761367)) (node (lf 1711431637323710524) (lf 8559955859918876213260) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 100059853570102) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967029918) (lf 1130500272888872972) (lf 14967029918) (lf 14967029918)) (node (lf 3178789) (lf 6493992585651732906004) (lf 3178789) (lf 3178789))) (node (node (lf 88521223397517) (lf 918820093004709916) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 6040322106) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 1130496976098770982) (lf 16577781927) (lf 16577781927)) (node (lf 3539291) (lf 8560081971703559094304) (lf 3539291) (lf 3539291))) (node (node (lf 10773348923200854310916) (lf 868410) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082885) (lf 7896161336625625464904) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 7010429355525432049672) (lf 16040902830) (lf 16040902830)) (node (lf 85771235835932) (lf 1071961177267748926) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 548899) (lf 737291) (lf 8560226106682844512324) (lf 548899)) (node (lf 126456052433063) (lf 126457259802696) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449747535) (lf 963882476483821644) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 8560009900915381501960) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 112159515082828) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 1008900880973955116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794697) (lf 1117015860944175200) (lf 794697) (lf 794697)) (node (lf 3219847) (lf 7010501415318493364236) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 819740897981153308) (lf 1237015) (lf 1237015)) (node (lf 12819284126) (lf 100062672191542) (lf 12819284126) (lf 12819284126)) (node (lf 1153045214430625952) (lf 1130493676490096662) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260721) (lf 8560009908611962896406) (lf 3260721) (lf 3260721))) (node (node (lf 10805829787) (lf 8412724189696705167388) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 7114276922) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 1130507971886301232) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539307) (lf 828753601907441700) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630585349) (lf 94561892663307) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 125358553464916) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724066449) (lf 112157703094348) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147479) (lf 1044936277747367944) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 125351037190155) (lf 1302673) (lf 1302673)) (node (lf 12349374612) (lf 918828889500385324) (lf 12349374612) (lf 12349374612)) (node (lf 6241869909) (lf 138000521404464) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149))) (node (node (lf 188425) (lf 85767947239452) (lf 188425) (lf 188425)) (node (lf 13624713411) (lf 8486457137089800208438) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 138001058578458) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 7674728322658879438870) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293661) (lf 117659287601196) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595131529) (lf 963886874261880896) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194667) (lf 1130534361105285182) (lf 7584194667) (lf 7584194667)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 4295442443) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 16643981402) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1035944469642133588) (lf 14430134419) (lf 14430134419)) (node (lf 141303956300009) (lf 5682263784414951669772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5436219409) (lf 125351842578443) (lf 5436219409) (lf 5436219409)) (node (lf 1107986675685179542) (lf 94565516918828) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690034775) (lf 1130514566271811592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 8559964871516177481748) (lf 3244315) (lf 3244315))) (node (node (lf 85772310036618) (lf 1116978477548437532) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111478853827) (lf 8486511180285328752694) (lf 117111478853827) (lf 117111478853827)) (node (lf 65428391780391) (lf 1130514567882424352) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211601) (lf 1044936278955327514) (lf 3211601) (lf 3211601))) (node (node (lf 3422871587) (lf 126456051843126) (lf 3422871587) (lf 3422871587)) (node (lf 13624688778) (lf 123152416636992) (lf 13624688778) (lf 13624688778)) (node (lf 7584211051) (lf 5903588682303826657288) (lf 7584211051) (lf 7584211051)) (node (lf 3473791) (lf 7674701315354766327856) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155211) (lf 117653516058635) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 819749694074175532) (lf 7449468967) (lf 7449468967)) (node (lf 16577716439) (lf 1026938370301657174) (lf 16577716439) (lf 16577716439)) (node (lf 2105581) (lf 6493929530858903093260) (lf 2105581) (lf 2105581))) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (node (lf 4362575931) (lf 963870381587251254) (lf 4362575931) (lf 4362575931)) (node (lf 6510338129) (lf 1130525561656688652) (lf 6510338129) (lf 6510338129)) (node (lf 3211559) (lf 6494019607249497178132) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 8265096193911231774748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 7516717114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 909828290536620064) (lf 3408225) (lf 3408225))) (node (node (lf 11611185285) (lf 13690830912) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871749) (lf 8412679177889687191624) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 6493929528659879837704) (lf 62129856946281) (lf 62129856946281)) (node (lf 85769423388683) (lf 1071964475802632260) (lf 85769423388683) (lf 85769423388683))))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 8781650089261079969866) (lf 1335429)) (node (lf 58827831861283) (lf 116561923440716) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 1035940071327088716) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 1035944471856726100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 1116987273641459756) (lf 97318457409680) (lf 97318457409680)) (node (lf 52233044189211) (lf 1117018059967381604) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 828755799320117260) (lf 3293443) (lf 3293443))) (node (node (lf 118208171532435) (lf 7822239228152575868956) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738356260913) (lf 8265042165009354391606) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181492323) (lf 138001058545686) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 6494019608349008805910) (lf 3408183) (lf 3408183))) (node (node (lf 10671579287) (lf 9150593952646429409308) (lf 10671579287) (lf 10671579287)) (node (lf 7047094345) (lf 126451354222650) (lf 7047094345) (lf 7047094345)) (node (lf 136355080077512) (lf 1130525564072607792) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375473) (lf 8560081973902582349860) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630814725) (lf 94565113888779) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 136353669906516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 8265105231896812109908) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974903) (lf 8781505937789120135176) (lf 974903) (lf 974903))) (node (node (lf 1433759) (lf 9329000538) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321741) (lf 1130480481410842632) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 7453367388276404027404) (lf 3326221) (lf 3326221))) (node (node (lf 270345) (lf 85769423634460) (lf 270345) (lf 270345)) (node (lf 1728707) (lf 963870381855916086) (lf 1728707) (lf 1728707)) (node (lf 130307766132933) (lf 1130517866014703642) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 7010483408616565243930) (lf 3506497) (lf 3506497))) (node (node (lf 123705863954589) (lf 126455380754476) (lf 123705863954589) (lf 123705863954589)) (node (lf 50033081294923) (lf 1117009263874179136) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194661) (lf 1130525565817438282) (lf 7584194661) (lf 7584194661)) (node (lf 3219847) (lf 7010555475006696325162) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 117653516009483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 15033303136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726246480931749908) (lf 1008923970718351446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754200477928) (lf 6272559594774731063308) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14026940557) (lf 9329049706) (lf 14026940557) (lf 14026940557)) (node (lf 34638710399027) (lf 9150593961442522431532) (lf 34638710399027) (lf 34638710399027)) (node (lf 6376087631) (lf 1130534357481406472) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 7231817312605183361044) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 900805693421453340) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 1026920777712959542) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040927463) (lf 1130534359092019232) (lf 16040927463) (lf 16040927463)) (node (lf 3391829) (lf 8560226083593100328986) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 524346) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162635) (lf 126450951569472) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211023) (lf 7231754255613330292744) (lf 7584211023) (lf 7584211023)) (node (lf 10470121500) (lf 8560172052492199690288) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1155085) (lf 125351036977163) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 94562295431212) (lf 12819243183) (lf 12819243183)) (node (lf 8120885333) (lf 123152416637018) (lf 8120885333) (lf 8120885333)) (node (lf 7986864223) (lf 6272586616372495335436) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161240211) (lf 774704901707366428) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 1035927976698921014) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600452128) (lf 1130491477332590612) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326247) (lf 8560081965106489327636) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489035404) (lf 954848890426392604) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14430052547) (lf 1026932871938015290) (lf 14430052547) (lf 14430052547)) (node (lf 66527500755017) (lf 1130534359494672422) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 1071957877122252832) (lf 3391845) (lf 3391845))) (node (node (lf 1026915284114751620) (lf 15033172032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 9150593976835685220424) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 8559964864919107715080) (lf 62129856716849) (lf 62129856716849)) (node (lf 11543085067) (lf 1044957171689521246) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 155653) (lf 1138746) (lf 8781532989073698357310) (lf 155653)) (node (lf 88859811120685952352403462) (lf 16643981376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 9150620998433449492552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 7231817306008113594376) (lf 974965) (lf 974965))) (node (node (lf 81000834017446539126980612) (lf 112156226453515) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 94564040261676) (lf 12819226791) (lf 12819226791)) (node (lf 991319) (lf 1117018059967332442) (lf 991319) (lf 991319)) (node (lf 210014640652350) (lf 8191048000041778364428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525670547) (lf 7895981168451274506268) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592315) (lf 918834384642506806) (lf 4362592315) (lf 4362592315)) (node (lf 123709890896033) (lf 138001058529300) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 7453367392674450538516) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 963856089278496796) (lf 6375612447) (lf 6375612447)) (node (lf 15436677314) (lf 1008922871206674490) (lf 15436677314) (lf 15436677314)) (node (lf 13282160193960349040712) (lf 1130517867088445482) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309929) (lf 8781505950983259668512) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 917511) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 126457528238156) (lf 96218878664867) (lf 96218878664867)) (node (lf 62128917192777) (lf 9150593979034708475980) (lf 62128917192777) (lf 62128917192777)) (node (lf 137455464104146) (lf 7674638242969750470664) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 253963) (lf 117653784674315) (lf 253963) (lf 253963)) (node (lf 11879678096) (lf 900814490588217388) (lf 11879678096) (lf 11879678096)) (node (lf 12765570287955625001034) (lf 136347495825514) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))) (node (node (lf 117659959222418) (lf 819740901202378780) (lf 117659959222418) (lf 117659959222418)) (node (lf 1441187619047604256) (lf 8265060179407863906358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1130531059885998102) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 936849887629803542) (lf 3440955) (lf 3440955))) (node (node (lf 14966841503) (lf 1116978477548830748) (lf 14966841503) (lf 14966841503)) (node (lf 15638012101) (lf 1026930672914726976) (lf 15638012101) (lf 15638012101)) (node (lf 58830516477995) (lf 138004280049768) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359091) (lf 828755801064947750) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 100059450884107) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 14362214486) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 116555346821204) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 8781532959386884407304) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 1035951068926492768) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 8265105209906579554348) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1130493675550572552) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 8781559983183671934988) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 963856087936139292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 9150548930943806783542) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062977070778040484) (lf 1130494776672829472) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195211) (lf 7010528444612839030810) (lf 3195211) (lf 3195211))) (node (node (lf 1008894837821505680) (lf 12214337590) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99739700883462732043010058) (lf 117655261069376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 1130534362313244752) (lf 7315497005) (lf 7315497005)) (node (lf 3473789) (lf 8560145027595900534826) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13422952585) (lf 9329000506) (lf 13422952585) (lf 13422952585)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 1117010363385856086) (lf 117112082825364) (lf 117112082825364)) (node (lf 893021) (lf 7453151215494289850380) (lf 893021) (lf 893021))) (node (node (lf 14027071633) (lf 10469507100) (lf 14027071633) (lf 14027071633)) (node (lf 34638576115755) (lf 94565517049900) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269340830) (lf 1130493675819008012) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178785) (lf 7231844334202947633172) (lf 3178785) (lf 3178785))) (node (node (lf 85837127663781805736280076) (lf 7896125283639350624284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571875973) (lf 112155286831162) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007335) (lf 1130514568150859812) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 7010555469509138186272) (lf 3440987) (lf 3440987))) (node (node (lf 1017906985415508131) (lf 15033172026) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 100344827939109294114947084) (lf 8265060189303468556360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 5903624711100845686792) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 963856087935844363) (lf 936853188446388286) (lf 963856087935844363) (lf 963856087935844363))))) (node (node (node (node (lf 286731) (lf 13690830855) (lf 7674755369545411149892) (lf 286731)) (node (lf 100067236438178) (lf 13422510152) (lf 100067236438178) (lf 100067236438178)) (node (lf 8707854109071898083468) (lf 954875277229064268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 6493974564656153624584) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 1026932874555457612) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 954857684640202796) (lf 1450033) (lf 1450033)) (node (lf 696393) (lf 136347495776346) (lf 696393) (lf 696393)) (node (lf 17249009888) (lf 7010483400919983849484) (lf 17249009888) (lf 17249009888))) (node (node (lf 14295474325) (lf 774704904928591900) (lf 14295474325) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 1008906378532094006) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214564941984) (lf 1130534358286712852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178801) (lf 6493974572352735019030) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 85769021243420) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1008923970718318650) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 101166881873968) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441003) (lf 8560289137286418513952) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1089541) (lf 16644137080) (lf 1089541) (lf 1089541)) (node (lf 95668988559498) (lf 117661971955796) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298454544) (lf 9150611993433217990732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 909828288926007304) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 123151745499143) (lf 647215) (lf 647215)) (node (lf 1507476) (lf 8265060173910305767468) (lf 1507476) (lf 1507476)) (node (lf 12765570287405265141786) (lf 137999447662624) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293449) (lf 855785093665898508) (lf 3293449) (lf 3293449))) (node (node (lf 188437) (lf 918820090991296540) (lf 188437) (lf 188437)) (node (lf 5570650179) (lf 7896161326730020814902) (lf 5570650179) (lf 5570650179)) (node (lf 59930162274341) (lf 1130494776270176282) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 8560145016600784257046) (lf 3244351) (lf 3244351))) (node (node (lf 2214830097) (lf 109962706092076) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 1008918473160097856) (lf 15638012041) (lf 15638012041)) (node (lf 13355929156955920744490) (lf 1130517868430622782) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375481) (lf 909828290939273254) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 1008906378532012043) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 15435874394) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 8560226073697495678984) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 123154631360608) (lf 5435957257) (lf 5435957257)) (node (lf 855785096552431766) (lf 1008900880974168108) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832803997) (lf 138001058430984) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 6493929535256949604372) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 1035913683047809052) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681079912863791333380) (lf 100062672404534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 138001058627616) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 828759098794573850) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 12214550582) (lf 2617548835) (lf 2617548835)) (node (lf 112163810721930) (lf 7516930112) (lf 112163810721930) (lf 112163810721930)) (node (lf 130307430383788) (lf 1130534363923857512) (lf 130307430383788) (lf 130307430383788)) (node (lf 3383707) (lf 1044936280431722544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 112155286831115) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 917610) (lf 4228243499) (lf 4228243499)) (node (lf 6376054807) (lf 1008923971792142422) (lf 6376054807) (lf 6376054807)) (node (lf 2105595) (lf 8781316788803793485836) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 10469720092) (lf 1812111379) (lf 1812111379)) (node (lf 11584834534455804051498) (lf 900819985864540214) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 7010501419716539875348) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 123151745286202) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394278) (lf 1130500274633703462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277151) (lf 8781442900588476366880) (lf 3277151) (lf 3277151))) (node (node (lf 11611185315) (lf 917562) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301387) (lf 954873079682203720) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958062) (lf 8559955857719852957704) (lf 1958062) (lf 1958062)) (node (lf 1008892084880637963) (lf 909834889216999492) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138778) (lf 8781587035567761784900) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 13422641224) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8265105227498765598796) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 6272631650169745866760) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 1117004867103031372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 1026915279751872556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 991329) (lf 1035953266137808996) (lf 991329) (lf 991329)) (node (lf 3227907) (lf 8560027917512914272268) (lf 3227907) (lf 3227907))) (node (node (lf 3691241495) (lf 819740898383806492) (lf 3691241495) (lf 3691241495)) (node (lf 12819218590) (lf 1116992771199598646) (lf 12819218590) (lf 12819218590)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 8486511165991677591580) (lf 10805829783) (lf 10805829783)) (node (lf 7047028805) (lf 7516930106) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542600) (lf 1130511270421233712) (lf 128108541542600) (lf 128108541542600)) (node (lf 3285391) (lf 7010528450110397169700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 94562295316491) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 126458065109076) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1117004865827848268) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 125353654517850) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 138001460928574) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 1044936278015803404) (lf 3244301) (lf 3244301))) (node (node (lf 2214764553) (lf 1008892084880883740) (lf 2214764553) (lf 2214764553)) (node (lf 14161584323) (lf 954863183674900534) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 1130507970409906202) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 7674755344256643710998) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 11543461932) (lf 4362346513) (lf 4362346513)) (node (lf 128107132035209) (lf 1008922871206674496) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742821) (lf 1130514570298343492) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 1071957877524906022) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 112155286781963) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 125359358771296) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1035944470044786772) (lf 1744981) (lf 1744981)) (node (lf 141303956299961) (lf 5903624713299868942348) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 9731940489) (lf 126453166194790) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 1116987273641672748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338139) (lf 1130517864806744072) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 6272586620770541846548) (lf 3277083) (lf 3277083))) (node (node (lf 86871821664394) (lf 7527172387765978988572) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907571876035) (lf 1008906379203444790) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1130517866417356832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 7453340374375221149722) (lf 3244369) (lf 3244369))) (node (node (lf 3422904355) (lf 12214681654) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 123152819290176) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 6051162634893771505672) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506559) (lf 8191210149419573297200) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1269899) (lf 6040322059) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 819749694476828716) (lf 7449600047) (lf 7449600047)) (node (lf 14967038103) (lf 117655261233238) (lf 14967038103) (lf 14967038103)) (node (lf 2105565) (lf 7231799293808627335180) (lf 2105565) (lf 2105565))) (node (node (lf 14161191059) (lf 10469851164) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 100061598400566) (lf 4094124077) (lf 4094124077)) (node (lf 6510338081) (lf 1130534357749841932) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 7453250299084138692628) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084564) (lf 8412670146501176623132) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670170696942895236) (lf 136347495432250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 1130517866820010022) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 936849888300892192) (lf 3490145) (lf 3490145))) (node (node (lf 15369347237) (lf 14227767360) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 963880278936961096) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 828744803935240200) (lf 62129856946225) (lf 62129856946225)) (node (lf 85771236016156) (lf 936859785516154954) (lf 85771236016156) (lf 85771236016156))))) (node (node (node (node (lf 1597573) (lf 15436177510) (lf 8781695125257353756746) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 117661435084876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523156041) (lf 112157300310092) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023635) (lf 6494019600652427411464) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 116555346771979) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879694508) (lf 7527172396562072010796) (lf 11879694508) (lf 11879694508)) (node (lf 51133398212635) (lf 1117018059967430756) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 7010528436916257636364) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 7896026204447548293148) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356162593) (lf 8412616117599299239990) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130507970141470742) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7010555464011580047382) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 1026906484061798428) (lf 12819095707) (lf 12819095707)) (node (lf 5436416009) (lf 7517061178) (lf 5436416009) (lf 5436416009)) (node (lf 61030211084363) (lf 1130534360165761072) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408241) (lf 855785095276511268) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9463472261) (lf 94567328989228) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 14362034262) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912656949392) (lf 8412679184486756958292) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986798679) (lf 7453367386077380771848) (lf 7986798679) (lf 7986798679))) (node (node (lf 95668115996810) (lf 7516930059) (lf 95668115996810) (lf 95668115996810)) (node (lf 11437512784544503578646) (lf 954857686116761644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321693) (lf 1130484879457419272) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 7674728317161321299980) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1116978477548388380) (lf 1269787) (lf 1269787)) (node (lf 1859779) (lf 8265105215404137693238) (lf 1859779) (lf 1859779)) (node (lf 130307766132901) (lf 1130525562596212762) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 7231844337501482516506) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 11543593004) (lf 123705863938193) (lf 123705863938193)) (node (lf 50032947060803) (lf 117653784674368) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194637) (lf 1130531063375659082) (lf 7584194637) (lf 7584194637)) (node (lf 3375485) (lf 8560081977201117233194) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9664798852) (lf 6040272907) (lf 9664798852) (lf 9664798852)) (node (lf 1062944631225090188) (lf 136354475212896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 1026938369496268886) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315186360) (lf 6493920523659648335884) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805715081) (lf 136348770959466) (lf 10805715081) (lf 10805715081)) (node (lf 34638710399019) (lf 1026915280154820652) (lf 34638710399019) (lf 34638710399019)) (node (lf 6376087583) (lf 1130484879725854732) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 7453178241490100633620) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521691) (lf 8265042150715703230492) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111747322053) (lf 1035927976967716918) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777063) (lf 1130494776941264932) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 8191093047033168429088) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 13422362682) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 126451354222656) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 7453115184498247565320) (lf 7584210991) (lf 7584210991)) (node (lf 819740897712504843) (lf 8191291214212866113584) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 24740152582149) (lf 7114063883) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040468655) (lf 900814488306401324) (lf 16040468655) (lf 16040468655)) (node (lf 712789) (lf 123152819290202) (lf 712789) (lf 712789)) (node (lf 7986864191) (lf 828747003226963980) (lf 7986864191) (lf 7986864191))) (node (node (lf 945840594210685075) (lf 774704902110019612) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4094009373) (lf 100062672142390) (lf 4094009373) (lf 4094009373)) (node (lf 123710025212113) (lf 1130493676355878932) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 855785094202769428) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 15503794371) (lf 1035940071326974010) (lf 15503794371) (lf 15503794371)) (node (lf 66528037642341) (lf 1130500274902138922) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424613) (lf 7453340377673756033056) (lf 3424613) (lf 3424613))) (node (node (lf 1368103) (lf 15301640256) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 8486529204579442917448) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 8781325793804024987656) (lf 62129454063665) (lf 62129454063665)) (node (lf 11543863340) (lf 1071978769453793374) (lf 11543863340) (lf 11543863340)))))) (node (node (node (node (node (lf 286725) (lf 524299) (lf 8191291221909447508030) (lf 286725)) (node (lf 100617059360931) (lf 112163608428616) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707800064226900869260) (lf 109958679838792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 7453178234893030866952) (lf 958563) (lf 958563))) (node (node (lf 81000834017453136398098442) (lf 112159514902604) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 94565114003500) (lf 16040452263) (lf 16040452263)) (node (lf 6510256201) (lf 126450951569498) (lf 6510256201) (lf 6510256201)) (node (lf 210014640521278) (lf 8781343810401557757964) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14295408787) (lf 774704903854850076) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 954863182198341686) (lf 4362592311) (lf 4362592311)) (node (lf 141302345375905) (lf 1130507970007253012) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375405) (lf 7674728321559367811092) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 963856089681149980) (lf 2080595991) (lf 2080595991)) (node (lf 126458200129730) (lf 116555346772026) (lf 126458200129730) (lf 126458200129730)) (node (lf 13282196226605860044872) (lf 1130525563669954602) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342697) (lf 8191237162221244547104) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 917515) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 13691076684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 8486529206778466173004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 8560081958509419560968) (lf 991349) (lf 991349))) (node (node (lf 385035) (lf 1008923970718318603) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 900814490990870572) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955625000986) (lf 137997837049864) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 7453277316283856453644) (lf 3383707) (lf 3383707))) (node (node (lf 117659959279767) (lf 9150404801462079504412) (lf 117659959279767) (lf 117659959279767)) (node (lf 1441187618913386528) (lf 8412634131997808754742) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1035953273856082082) (lf 1130534358420930582) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 1044936278686892054) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140627843104918) (lf 100067101294636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495625) (lf 109958276907072) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535475786) (lf 138004682702958) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391859) (lf 828759099599880230) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 100064886734902) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 136353804124246) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 116555749474388) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7674755336560062316552) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 123152416636939) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 8412679162496524402732) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 1130494775062216712) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 8781587004781436207116) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 85767947288604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1008906378532306998) (lf 55530505183301) (lf 55530505183301)) (node (lf 1044961022799544484) (lf 1130496975696117792) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244363) (lf 7453250302382673575962) (lf 3244363) (lf 3244363))) (node (node (lf 123156108132496) (lf 109963377180726) (lf 123156108132496) (lf 123156108132496)) (node (lf 99740291179273090748661770) (lf 1117010363385823296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 1130531064717836382) (lf 15906676941) (lf 15906676941)) (node (lf 3506557) (lf 8781505956480817807402) (lf 3506557) (lf 3506557)))) (node (node (node (lf 109960827576452) (lf 7516667911) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 15435907174) (lf 4228259887) (lf 4228259887)) (node (lf 990909030104334484) (lf 8412724221582542372950) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 892989) (lf 7674512144379207122956) (lf 892989) (lf 892989))) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (node (lf 34638576115739) (lf 1116987273641803820) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212510) (lf 1130494775330652172) (lf 15034212510) (lf 15034212510)) (node (lf 3244321) (lf 8560009907512451268628) (lf 3244321) (lf 3244321))) (node (node (lf 85837127663780156267462668) (lf 918820091930968092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 116553870213178) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1130525563267301412) (lf 16577847527) (lf 16577847527)) (node (lf 3473755) (lf 7674638256163890004000) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 15301640250) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 918844282260521032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958118) (lf 6493920521460625080328) (lf 1958118) (lf 1958118)) (node (lf 963856091493089308) (lf 999903583229689918) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 286739) (lf 13691347020) (lf 8560199085085080240196) (lf 286739)) (node (lf 126455515504802) (lf 123158724870216) (lf 126455515504802) (lf 126455515504802)) (node (lf 5436465227) (lf 8265096220299510841420) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 828750301493461000) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 1035940073810214988) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446957) (lf 963864884029161516) (lf 62126769446957) (lf 62126769446957)) (node (lf 991317) (lf 1035951067114553440) (lf 991317) (lf 991317)) (node (lf 3187075) (lf 7231844329804901122060) (lf 3187075) (lf 3187075))) (node (node (lf 14295408773) (lf 774704905331245084) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 1026920777310011446) (lf 105015575691422) (lf 105015575691422)) (node (lf 9445746397716005126304) (lf 1130488178931875862) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211569) (lf 828750302432985110) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 85769423896604) (lf 6375596055) (lf 6375596055)) (node (lf 5436416069) (lf 123151745499194) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 138001058758704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457387) (lf 8781650066171335786528) (lf 3457387) (lf 3457387)))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 14227816532) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 1035940071998275660) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 991351) (lf 936849886690279432) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044590002182) (lf 123151745499147) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374612) (lf 8412634126500250615852) (lf 12349374612) (lf 12349374612)) (node (lf 1810525) (lf 137999716098084) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217))) (node (node (lf 2214780937) (lf 954848888547131420) (lf 2214780937) (lf 2214780937)) (node (lf 6644392003) (lf 954863182601158710) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076773038304280644) (lf 1130496975293464602) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 8781505945485701529622) (lf 3277119) (lf 3277119))) (node (node (lf 4362346525) (lf 112161729380396) (lf 4362346525) (lf 4362346525)) (node (lf 128107132035269) (lf 1026932871938015296) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164155175485482) (lf 1130525565012131902) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408249) (lf 936849888703545382) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 100063074762763) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 868442) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1026937270790029396) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 8560289124092278980616) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 125351439925259) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287311014) (lf 1026915279752085548) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832738461) (lf 1130507969201946632) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 828744804740546580) (lf 3162395) (lf 3162395))) (node (node (lf 711654513434574986) (lf 85769021030428) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681115943860034904068) (lf 100063075057718) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 1130507970812559392) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 7010555466210603302938) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (node (lf 13691871370) (lf 1026943867054456896) (lf 13691871370) (lf 13691871370)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 1071957878195994672) (lf 3408255) (lf 3408255)))) (node (node (node (lf 352267) (lf 116553870213131) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 16643981418) (lf 7449468971) (lf 7449468971)) (node (lf 14967038163) (lf 9150593984532266614870) (lf 14967038163) (lf 14967038163)) (node (lf 2056429) (lf 6051207673089068548108) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051482) (lf 918834384642457654) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338141) (lf 1130514566540247052) (lf 6510338141) (lf 6510338141)) (node (lf 3227941) (lf 828753600833699860) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 7896161312436369653788) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167502018) (lf 125351036977210) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 138001058676774) (lf 1908841) (lf 1908841)) (node (lf 3293535) (lf 855785095008075808) (lf 3293535) (lf 3293535))) (node (node (lf 125905692565667) (lf 16643981370) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323595) (lf 9150539933640156676168) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902830) (lf 8781316786604770230280) (lf 16040902830) (lf 16040902830)) (node (lf 1026906483658555403) (lf 936856486981271620) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1138821) (lf 15033171975) (lf 8560289157077627813956) (lf 1138821)) (node (lf 58827831877675) (lf 13422690376) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8412679180088710447180) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 6493992579054663139336) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7526974222789667537028) (lf 116557561413716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491191824) (lf 94565114052652) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 991305) (lf 9150621013826612281444) (lf 991305) (lf 991305)) (node (lf 3252619) (lf 828753600296828940) (lf 3252619) (lf 3252619))) (node (node (lf 5838921751) (lf 7379517370382741323804) (lf 5838921751) (lf 5838921751)) (node (lf 105015575691422) (lf 7527172402059630149686) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130496975025029142) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 6493992586751244533782) (lf 3326257) (lf 3326257))) (node (node (lf 12819112095) (lf 1008892085552283676) (lf 12819112095) (lf 12819112095)) (node (lf 4899512329) (lf 1117015860944044090) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425608) (lf 1130514568956166192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309935) (lf 8560054952304818077732) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483134469) (lf 94564040146955) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 14227947604) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 1117004865827897420) (lf 123709085524113) (lf 123709085524113)) (node (lf 974951) (lf 7674701293364533772296) (lf 974951) (lf 974951))) (node (node (lf 1302667) (lf 126453166162010) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 954857685043019820) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869853) (lf 138003608412254) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 7453340366678639755276) (lf 3260685) (lf 3260685))) (node (node (lf 270357) (lf 1026906483658801180) (lf 270357) (lf 270357)) (node (lf 15235326147) (lf 954863184077553718) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 1130511268944838682) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 6272613645666841002010) (lf 3440961) (lf 3440961))) (node (node (lf 6510092321) (lf 123156845821996) (lf 6510092321) (lf 6510092321)) (node (lf 1044949476249731208) (lf 1035944469373550656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742797) (lf 1130534361507938372) (lf 7315742797) (lf 7315742797)) (node (lf 3539321) (lf 8560145025396877279270) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 112159514787898) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 126458870415456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6241820741) (lf 116555749605460) (lf 6241820741) (lf 6241820741)) (node (lf 136905775456441) (lf 6051198665889813790732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715085) (lf 126453166243942) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1008900881645305900) (lf 16711622839) (lf 16711622839)) (node (lf 6510338135) (lf 1130525561388253192) (lf 6510338135) (lf 6510338135)) (node (lf 3293467) (lf 828747003763834900) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 1008906379606097974) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257891) (lf 999887086058979360) (lf 15638257891) (lf 15638257891)) (node (lf 3293521) (lf 7674728324857902694426) (lf 3293521) (lf 3293521))) (node (node (lf 6644129827) (lf 12214730806) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 1117015860944044096) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 6272523563778688778248) (lf 62129856929839) (lf 62129856929839)) (node (lf 3539327) (lf 8560145030894435418160) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1400971) (lf 9328869440) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 7896026213243641315372) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 1026943867054456922) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1941725) (lf 7453160222693544607756) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 10469900316) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 1008906378532044854) (lf 4094124061) (lf 4094124061)) (node (lf 53332689952801) (lf 1130485979774369812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 7010555462912068419604) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084556) (lf 8486457122796149047324) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172895966150788) (lf 1008916274136809530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 1130525563401519142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 999900283084193824) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 14362001472) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 9150548940839411433544) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 7010438362724686807048) (lf 62129856913489) (lf 62129856913489)) (node (lf 1116978478823964700) (lf 1044946176573243466) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1204363) (lf 868359) (lf 8560289163674697580624) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 13690945612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 1117004865827717196) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 7231889363602151653384) (lf 2056419) (lf 2056419))) (node (node (lf 139275) (lf 116555749425163) (lf 139275) (lf 139275)) (node (lf 97318457409680) (lf 7822320301741961707564) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905995) (lf 126451354255462) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 118209782210711) (lf 819740900128636956) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738221944865) (lf 900819988146356278) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789635) (lf 1130514567211335702) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 7231916392896497319958) (lf 3522871) (lf 3522871))) (node (node (lf 14966579355) (lf 1035913683316555804) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 918844280247222336) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564976683) (lf 104465953628222) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457393) (lf 8560145024297365651492) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 94567329038380) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 123159664394326) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329734800) (lf 963886875604074580) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798647) (lf 7674728314962298044424) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 9329049690) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 954857686519414828) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 1130485978969063432) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7674755338759085572108) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 900805692213428252) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 8412679167994082541622) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1130531060154433562) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 6272640667264605274138) (lf 3547567) (lf 3547567))) (node (node (lf 88521290514576) (lf 11543642156) (lf 88521290514576) (lf 88521290514576)) (node (lf 58829979623499) (lf 1008923970718318656) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 1130534361910591562) (lf 7584194605) (lf 7584194605)) (node (lf 3391869) (lf 1044936280029069354) (lf 3391869) (lf 3391869)))) (node (node (node (lf 109960827576452) (lf 9328869434) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693858444) (lf 126459138850916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330671253) (lf 1035945568885227606) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477880) (lf 828743704692031500) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11879456905) (lf 94568469331996) (lf 11879456905) (lf 11879456905)) (node (lf 34638710399003) (lf 1026915280557473836) (lf 34638710399003) (lf 34638710399003)) (node (lf 105784551419033653416149022) (lf 1130485979237498892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 6272613642368306118676) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 900805694495195164) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 1035927977370370102) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 1130496975964553252) (lf 16577798375) (lf 16577798375)) (node (lf 3490133) (lf 828753601639006240) (lf 3490133) (lf 3490133))) (node (node (lf 11476983971) (lf 14227767354) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 7517061184) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 7674476113383164837896) (lf 7449960551) (lf 7449960551)) (node (lf 85766202163207) (lf 8560289146082511536176) (lf 85766202163207) (lf 85766202163207)))) (node (node (node (lf 42334217805837) (lf 7516717067) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 918828887084318764) (lf 11745452199) (lf 11745452199)) (node (lf 794711) (lf 1117015860944044122) (lf 794711) (lf 794711)) (node (lf 7986733119) (lf 7010456379322219577356) (lf 7986733119) (lf 7986733119))) (node (node (lf 1220629) (lf 7379472334386467536924) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 100063074795574) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 1130494775867523092) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195179) (lf 7453340371076686266388) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 963856088204754972) (lf 2214846491) (lf 2214846491)) (node (lf 15503909065) (lf 112157300195386) (lf 15503909065) (lf 15503909065)) (node (lf 62129454227529) (lf 138001058709546) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457381) (lf 7674701306558673305632) (lf 3457381) (lf 3457381))) (node (node (lf 10846928735012479320070) (lf 15435874368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 1026930673720262728) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 5903651732698609958920) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 12214255627) (lf 1071984267011932264) (lf 12214255627) (lf 12214255627)))))) (node (node (node (node (node (lf 548869) (lf 1138752) (lf 8560226103384309628990) (lf 548869)) (node (lf 127005875298467) (lf 116561655005256) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132620) (lf 1117002666804641864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 7674539163777948139528) (lf 958547) (lf 958547))) (node (node (lf 95118293082253) (lf 1008918473160097803) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 1116987273641410604) (lf 16040583343) (lf 16040583343)) (node (lf 8120967253) (lf 126451354222682) (lf 8120967253) (lf 8120967253)) (node (lf 210014103650366) (lf 6272613637970259607564) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10537312389) (lf 8264916049926136627228) (lf 10537312389) (lf 10537312389)) (node (lf 4362592287) (lf 963870381587300406) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 1130514567077117972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 7674755343157132083220) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 1008892084881145884) (lf 4228112411) (lf 4228112411)) (node (lf 15436792008) (lf 1117009263874179130) (lf 15436792008) (lf 15436792008)) (node (lf 136904835916005) (lf 1130531061228175402) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359083) (lf 8560226086891635212320) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 1138800) (lf 1597603) (lf 1597603)) (node (lf 95669055742090) (lf 13691125836) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553901283135817486237712) (lf 1026932872340865100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958565) (lf 855785093397463048) (lf 958565) (lf 958565))) (node (node (lf 647179) (lf 117654858416139) (lf 647179) (lf 647179)) (node (lf 12416491669) (lf 9150485875051465343020) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287955624935450) (lf 137998105485324) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 8560081960708442816524) (lf 3178761) (lf 3178761))) (node (node (lf 2214780949) (lf 85766202408988) (lf 2214780949) (lf 2214780949)) (node (lf 1597507) (lf 8486421108292781178934) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130491477735243802) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7674701301061115166742) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 11543199788) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 1117002666804314176) (lf 15638077641) (lf 15638077641)) (node (lf 13355938164705535475754) (lf 1130511271360757822) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424627) (lf 855785095410728998) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 100059853537291) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 15033172058) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1117009263874228308) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 8560199052099731406856) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 123154631311456) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 963864885774172204) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 1130496974085505032) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 8781695091172493295628) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 1008892084880932892) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042054213) (lf 1026920777310224438) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 1130500274231050272) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342667) (lf 7674611231267590848538) (lf 3342667) (lf 3342667))) (node (node (lf 123156108116112) (lf 116560447045686) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291233317385855918090) (lf 123151745499200) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 1071978764957499486) (lf 15906676909) (lf 15906676909)) (node (lf 3539325) (lf 7674728333653995716650) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1138699) (lf 7516667915) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 15435956326) (lf 7449485359) (lf 7449485359)) (node (lf 120960574849172) (lf 8486511197877514797142) (lf 120960574849172) (lf 120960574849172)) (node (lf 761917) (lf 8191020978444014092300) (lf 761917) (lf 761917))) (node (node (lf 1204243) (lf 112160655638556) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1116987273641852972) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 1130496974353940492) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277089) (lf 6272631656766815633428) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 8412634117704157593628) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 117653516058682) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1130534359360454692) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 8191147090228696973344) (lf 3490139) (lf 3490139))) (node (node (lf 1315075282931302404) (lf 15435874362) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 100344827939109294114897932) (lf 9150503904843137646664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040902830) (lf 828743704423596040) (lf 16040902830) (lf 16040902830)) (node (lf 85767946993675) (lf 1044939579503476798) (lf 85767946993675) (lf 85767946993675))))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 8191291225207982391364) (lf 548883)) (node (lf 126456052375714) (lf 125357748158536) (lf 126456052375714) (lf 126456052375714)) (node (lf 6376005711) (lf 8486457149184428113996) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7010483398720960593928) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 112157300195339) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446929) (lf 94564040310828) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120967241) (lf 123152819372128) (lf 8120967241) (lf 8120967241)) (node (lf 3195139) (lf 7453205258689818394636) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 9150359765465805717532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819284142) (lf 1035927976698970166) (lf 12819284142) (lf 12819284142)) (node (lf 1153045214564843680) (lf 1130491477466808342) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244337) (lf 7010483406417541988374) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 1116978477548650524) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 125351037190202) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 855780694075883568) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506539) (lf 8781695102167609573408) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483101701) (lf 94561892663303) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 123159530176596) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 9150621000632472748108) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 999900281473581064) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 123154631229530) (lf 1187979) (lf 1187979)) (node (lf 1343636) (lf 918828889097732140) (lf 1343636) (lf 1343636)) (node (lf 6510321755) (lf 138000118751274) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 270359) (lf 963856087936090140) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 8265096208204882935862) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304280612) (lf 1130500273828397082) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 7453367393773962166294) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 116559775957036) (lf 6509830173) (lf 6509830173)) (node (lf 114912455598217) (lf 112157300195392) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1130531062570352702) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 999900283486847014) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7231862348606289805445) (lf 4295442439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 917594) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 9150611997831264501844) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264583272) (lf 5534689831825006821388) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436088337) (lf 125353654567012) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287310998) (lf 94565114265644) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7010438369321756573716) (lf 3195163) (lf 3195163))) (node (node (lf 86871888846986) (lf 85769423683612) (lf 86871888846986) (lf 86871888846986)) (node (lf 112713432342723) (lf 8412724203990356328502) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365607) (lf 1130511269347491872) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 909828290133966874) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 125356540198966) (lf 2886000675) (lf 2886000675)) (node (lf 112163810721930) (lf 1035951066443415616) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929895) (lf 5682227753418909384712) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441023) (lf 7453340386469849055280) (lf 3441023) (lf 3441023)))) (node (node (node (lf 614411) (lf 116557561364544) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 16643981424) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 1026938369899003990) (lf 14430134423) (lf 14430134423)) (node (lf 2056413) (lf 6272568601973985820684) (lf 2056413) (lf 2056413))) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455803985946) (lf 954863182198292534) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332690051105) (lf 1130517865075179532) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162407) (lf 7010510426915794632724) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 954848888949997596) (lf 121506840682645) (lf 121506840682645)) (node (lf 7822338331541218279556) (lf 7114063930) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 1130507971215212582) (lf 62129454243941) (lf 62129454243941)) (node (lf 3318163) (lf 882806692772347936) (lf 3318163) (lf 3318163))) (node (node (lf 15369281699) (lf 13422362688) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 8265105225299742343240) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902830) (lf 5903633718300100444168) (lf 16040902830) (lf 16040902830)) (node (lf 85769020735499) (lf 1044942878038360132) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 8560226109981379395658) (lf 1204357)) (node (lf 58827831894059) (lf 136352864600136) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 963882477557563468) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 1026937272601968724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333678096) (lf 94565516705836) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52233044189259) (lf 125351842627684) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260675) (lf 7453232280287582666764) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 7527091322972686172188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 7822320307239519846454) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1130500273559961622) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 828753600967917590) (lf 3359031) (lf 3359031))) (node (node (lf 14966595743) (lf 1008892085954936860) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 126450951569466) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 1130517867491098672) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342703) (lf 7010555471708161441828) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630618117) (lf 1008900880973791243) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 14227996756) (lf 33538124898341) (lf 33538124898341)) (node (lf 123159329734856) (lf 963886874530332756) (lf 123159329734856) (lf 123159329734856)) (node (lf 974935) (lf 8560145008904202862600) (lf 974935) (lf 974935))) (node (node (lf 1433739) (lf 7114276875) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 138004682154094) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 8560145011103226118156) (lf 3293453) (lf 3293453))) (node (node (lf 172041) (lf 85769020981276) (lf 172041) (lf 172041)) (node (lf 1663171) (lf 9150539923744552026166) (lf 1663171) (lf 1663171)) (node (lf 125909316706469) (lf 1130514567479771162) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 828750302701420570) (lf 3473729) (lf 3473729))) (node (node (lf 87046201075363972919820304) (lf 125355869110316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 116555346772032) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1130517869235929162) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 7674728331454972461094) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 116557561364538) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 15033253984) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704818709) (lf 1117009263874359380) (lf 5704818709) (lf 5704818709)) (node (lf 141303956185273) (lf 6124985642184786214924) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 7517061131) (lf 11879456909) (lf 11879456909)) (node (lf 16644513974) (lf 1008900882047959084) (lf 16644513974) (lf 16644513974)) (node (lf 6376087639) (lf 1130531058946473992) (lf 6376087639) (lf 6376087639)) (node (lf 3326235) (lf 7010456383720266088468) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 7896107269240841109532) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 9150593966940080570422) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643239) (lf 1130525562998865952) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342673) (lf 8560172040397571784730) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140427) (lf 125351439925312) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211047) (lf 6493884492663606050824) (lf 7584211047) (lf 7584211047)) (node (lf 10469212171) (lf 7674728336952530599984) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1663115) (lf 123151745286155) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 8264961094718503436332) (lf 11879702695) (lf 11879702695)) (node (lf 6510272597) (lf 1035951066443415642) (lf 6510272597) (lf 6510272597)) (node (lf 140754267504860) (lf 7674521151578461880332) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 1026920777309962294) (lf 4362575917) (lf 4362575917)) (node (lf 6510223393) (lf 1130488178797658132) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 7231916391796985692180) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 954848890023739420) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167501956) (lf 112156226453562) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243913) (lf 1130531060959739942) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375461) (lf 1044936279357980704) (lf 3375461) (lf 3375461))) (node (node (lf 15369281669) (lf 737344) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323589) (lf 8412724213885960978504) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 7231799291609604079624) (lf 62129856913457) (lf 62129856913457)) (node (lf 11543085063) (lf 1044949475108126800) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 1335435) (lf 868363) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 123158993305676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62127843418185) (lf 8412724216084984234060) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 7010555456314998652936) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 116557561593940) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 7896107278036934131756) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 1117019159479009382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 8191120057635816423436) (lf 3416479) (lf 3416479))) (node (node (lf 100066162565266) (lf 8264961085922410414108) (lf 100066162565266) (lf 100066162565266)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369789603) (lf 1130517865746268182) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 8560081966206000955414) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 1035913683719208988) (lf 12819095703) (lf 12819095703)) (node (lf 7047028745) (lf 954873077803057216) (lf 7047028745) (lf 7047028745)) (node (lf 61030076801099) (lf 138001461477438) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 7674728330355460833316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 125358687682646) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159329702032) (lf 9150548947436481200212) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986667575) (lf 8191237149027105013768) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 136348770959450) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 1130488177992351752) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 8191264172823892541452) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 918820090991345692) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 963870382929657910) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1130534358689366042) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 828753601236353050) (lf 3227973) (lf 3227973))) (node (node (lf 1008894837821505680) (lf 136350985551916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979639883) (lf 1026938369496236096) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 1130525566220091472) (lf 7315693645) (lf 7315693645)) (node (lf 3416479) (lf 7453340383171314171946) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109960827576452) (lf 7114014727) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 15301689444) (lf 1433647) (lf 1433647)) (node (lf 120960574963908) (lf 117654858448982) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905708339384) (lf 7010429357724455305228) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (node (lf 33539064487979) (lf 9150611975841031946284) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025162911) (lf 1130488178260787212) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 828750302298767380) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 9150485866255372320796) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 100063075188790) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 1130500274499485732) (lf 15638257831) (lf 15638257831)) (node (lf 3359067) (lf 7453250305681208459296) (lf 3359067) (lf 3359067))) (node (node (lf 15235080355) (lf 14362001466) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162629) (lf 7822338331533634011208) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076833871) (lf 5534689829625983565832) (lf 61030076833871) (lf 61030076833871)) (node (lf 85766202163211) (lf 8781695110963702595632) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 80999653353768227677749252) (lf 109960491647048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 954857684640153644) (lf 12819226795) (lf 12819226795)) (node (lf 8120885321) (lf 1035953265466703962) (lf 8120885321) (lf 8120885321)) (node (lf 7449862207) (lf 7231817308207136849932) (lf 7449862207) (lf 7449862207))) (node (node (lf 5704491029) (lf 7527046286976412385308) (lf 5704491029) (lf 5704491029)) (node (lf 35738356244535) (lf 1116992771199549494) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490641) (lf 1130496974890811412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 7674701299961603538964) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 8265105201110486532124) (lf 2214846487) (lf 2214846487)) (node (lf 15503909059) (lf 963886874261880890) (lf 15503909059) (lf 15503909059)) (node (lf 66527500738633) (lf 1130507971483648042) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 8191210140623480274976) (lf 3506533) (lf 3506533))) (node (node (lf 10847144907794593103878) (lf 868416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 9150611991234194735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 6272586614173472079880) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 475143) (lf 7674728344649111994430) (lf 475143) (lf 475143)))))))
set_option maxRecDepth 524288 in
private def p33057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c06680ad0d7e1a5437990d31af2446e873911985660c3a876d0ed0ddd434e14181d721a6082a188c30f2226446466c83111ab21a7c0de816d1a16369409482bf1a4943f60b4910486230c4488c8cd8862343f40968310a233444c02291178d3e016a88ac7b70ddd444e88980b5222d444e10b911122123564336911304b6445c0cf8d25025a049c88a5117842e441c88851159a163364024909aa22733cc10b91112212356406090e904f201a411682450456359c0118027006a43fc69f815900fe1abc34686cd0626068c0cf83d11b9234946de80ed093e0512888c66d04b2097403a827f221d1a7e058869ea21f0764115510d815a1b3c885c7b90d7944260ca910784f20c4a10bc2171b49437605690dd0dc54416039814ea1b7436c0ac807119e5440e0ca8312a20304b469250ff8336435a87ec133025a342c69290fb81de047a37ac6c90f261bd2876c7b70d4d085e87682170ff236243378313016202d40cd81950532366c11782331ace33cc153804502e6024a876c30f057e349410b87f91b1202cc13c8d9b045e08cc6b38cf3054e0114685805b02523362872c3d307851fe603a90ec8fef0fbc1e646878d361bda16fc2f10cd1085e4d982170346066c6e48d3f0433127c65b42179376269c3fd90ed1b12085c10c82df136e16cc28b87f70ff226cc87282fd061e0c4c15980b3050609e46bc8d9b03fa1bcc34a86bf0d0e02b406180c919e643e666c90f78076016a343d0c3077e1a1c2d290f58f9a43ce3df8788a1e30afc08f50ef8dee02b434d86c2a1db09fc11350eb857e0c3a872c17b21ca0c4a874c17b02fa05fc69f8d2521c701cc87150e7839e07f2872c17b016e0c3c8728d3f02a603d40788d250256342a872c18506230c4469250e381ea054a870c29121bf02b438590dd8f6e1aea86dc15502ae05646858cf321ab010c04950c3882632de84b8dbc95cf2b4c6b34ae1816202cc18b4ad383ae082a16fc2df061d2a9e14187a583ae08323cec5ff0d431a843ce469f81660c4a16fc66d0cd6187430b82fd21aa0b7c34f85430a8219646e5804d154e0e641cf8dc3075e336234fd0d50f4a1a7c57247a58cd6185c861469fa1aa1a7c57346a580820eba34fd0d515a615b417e82df0c3e185c2d8869f0bfa1e6435287870f921a1c34184cf09ae182c56485a508ea127c0cf811b21ae34fa34fcaa70cda10641c6839b083e108c6da8cd915662b6484b804120fe0f3e069805e85bf32dc86c83cf0b1a162455f8ae515a62a1c5738ae1096211142d886350a321a0c3e487cd0d4a1a7c3dd87890f4a19a42d382df0c290f3e336866b0c3a185c2a0865906ba0d4c5728ad3107e2acc1e783bd1b79435618890d4a1b319bc30f835f08bd435e0398152a1ab434c336861f0c3a185c17e8d2521aa150c2a08dcb0ad6013486b84750346425c19790571b7a0e0c6e1835d062602cc05b8279012e366c67985fb07b62ac286bc9b108d637240d184e8a1ab32dc2b6902f8c5a40ba869c2bd1b490c4615f8da4861f0c4405c830ea1a30d6c38ec4c908bd1a8e351871ca19f077c31150cd8b161962398c7310641058609f8160a1971eac864c6a50f92431e31686848ee319a427c87710f79431632290c385aa1972860c1db005142fe39886a50f9242ea85ec1d9008a07e285bc449216d42ee31c8684a173112426590b78216118285ac7310e2f1f2c38b47718f7e1dc2859c11505751d6e3d8875a8ebf1d7c3e586d8a16301240fc47a78ece1dd439347638f961d7a252c4a50c2a1d8c3d887a6a15f188c147c023004a14920d9c28f03660c92856c27d044942ae3448658a1531a042fe87c90f961e62853c541214b19d422f50a3802e00941b750a180ea076484fc27f04494276239846d01f5426e06e805aa1330cdc1e5509780ee0cdc1e84c2f8aaa188a616d097185a15bc2bd8c2e985b30d42b88c2ca12f30ac6148575184942563448660a1270a4c37787b70e1542461c186470701423e06d805ca11b0e0c2aec5550aba188a845c5b90c4e14cc844c6690ef61ec43e041db83b6188a843c07707a1421632c86410c860e22841c0db2103064c0de507f898a101a83ec6190c4211d2271c19709c541ee320865ea0f3134c27c507781b6016a83ad05320b541ce077810e838f131420541c1838e02c40e050718766017a837c5c90ced41b6280843ea0d70a8405c81c2a0d3037402f50678762017a832c0e10541418e3db874ea0c309ec2f643cb80ee0f2a82fc66b0cde144227fc5050a0619da27dc4ff09f619da82ec0b109c9416e668849f19a9416623a864720ad413603b83312099415e1d09055865e0e0a829c19720a31404272504f87520e0a1d7c0df075e0172826c3e90795412e1d48380a09319a418f87bd0f7e1cca823c1f703de00a2822c4cd0ced410e25186690ebe41063e587baa07f1894327852f207b1eb43bcc7bf0ef1090625985c3048219a4384879f0f8540ee2e49039898a19da81bc4d909561054340503589660ef42545033820e0aaa818c4af094940be32786830f5640b63e587c8829b03e40a64939a05a0bc417c8938a05b253c17a8b70a0570be417d8a96921b253c17b890ca053112c2268028a04b4094813c5b714d540960f989bc8bab174c2ea80aca04716f41468600a0430a9417f82f105d5407e20f84231845) (ReplayFast.packedGroup 6 0x37062e8909722cd3576145868c933f02b488586fc8df71edc37d468da23e466402a82670d22033488e91b920be01bc05686bb0d1a1d3c4cf4ce39aba338c673499fa22e069c8cc8d03223e19bc00b803b007a43fc0bc91b72376187430b83ab075215ac8cd8d391b8215344cf51b7819a447c2fc91bb071613dc215505fa23a1a4488f91991a0646dc82f91bb8d3e018a82fc419212e069c30e8617075615ac6dd905f0a9a13dc52a51b9882210548dbd0971b6e46d606f83a900c5464e20a8411212e33b46db83a9079f00ec1e7511d8d22447c8cc90eb2326447420a91a8a23b447c8cc90eb0d22464c066911d198e01b434a511d80ea09fc1158023039243fc88e806b197d464e066919300ea09fc113822b2222008c01390ff236a446c035812d1a1946d62088415082e0f446db8db901b246ae0d180baa32746ac8c991b3882a425c8d8c12d1a3946b684b8d80a35701b48905193819a1a54890c12d1a291a5602a826722411a468cc911f23561a448cb869520eb425c6a8469580aa099c0378415015a1afc34a86f320ea351488dc07504fe08ac0e4911ca0eb0154133911a8d2346ac8758267032a440c05980b704fe0c3c0de82b302aa464c3489111012243f41e691b1235a03248968cc7197e41d489951b199a203248d651938822105420b90971b6e414c6dc4691a12e0c3c159910304fe0154133869119a23604064806d015a44e487351378f521bca348c155061e0acc881827f032a43ac02a8267236243f434885a1235a03248968cbf20ea2932348cd15226e464c34851b180de05540ca805504ce46bc05686bf0d2a1bcc8d98d15226e1a440b391b0a367015413390e6a363345467f8129198d46be06480c3197146b68978055015a1afc34a86f321ce345489b86911b01357611e82331ab946ae8d5819501b606f402d915d002e435a8d5d1170cde005c01d803f007a43fc8888ce102ea350467c8d2702ba08f446e46a98f521aa28d4d09719a146668759198a34716846b851a181a6016a8cccd031a26014c88f91a704ce46646b4807504fe089c1159103045a444400c80231a8643fc066817f1a5601ac09690df198a17e42fb80d300be35cc1d98d76a333340c6899199223e099c8d08d43019a4464036817f234e44ec0968127198a33f401e805b0162468a8d3c415234b425c6b851a180da340c8cc911f04ce065488180b3061e0acc8d091a3234a44ec20884171ae6414c6ba51a5830a34ac8828167025633f289dc053015a44ec08b51a388d213a46ba90971ae2168426b8a4ca34303240618cc521ee33928ccc0e701da46628cfc0d1015946763e5871ea33717e42fb8dc0a33343fc6955197819a0324660519597b2175c5ed469180de44a469680ad0d7a1afc34886950d9e1b1c0a28117093e11a42748d84a3271fe405e80cd01a203240618d451b06331c6738195007601740388097085e07128c8c5d70525463e0bf81851a4d1c3637e870d0525348e30e86170ad6348c64ec5f70a9a32728c6c46b18bd338e1178ce2a11f00f48474b5f96be175c5ad518b8f721ac286fd0df0525462615990e6a30f03340688d4320a635ca820c6150cd241043d151858d0a1f2633490410f91460e8168776a303453c6df517fa29e33c283ad075198145f606c917b808a024a8b6c06f22da01540cf914f1b0a062405686bf0d2a0c3c37982b3040145b605e80d10192030c6c18cc722da339a8bcc3a922bd45de116806f00aa1af435f86910d2a1b3c3a186f3040207fc159800d00222b8418b8145078602dc0aa83d300fa0264673517580da01540e7915722e708748b8c6f122df1ee437e516d807645ae1d4805ca27344e4379516980aa455a8b3cd7119a2455c0649092a2cb05f40ac80ad0102458e35d87b70d5d4586038803b01252e5e2e88b96933f321c5cc813f133d457e02e915d8cde00ec01e81768d3b02b434e86c4a2b71afc0565159839208aa8abc1cf03fd1fde03887f6a2ab008c115515384fe08aa8a8d0fd1a8d453e23984e8a29b10548a4d0971b2944de07380ed21fe34b2681c311050645241878313059202c468c8d4b226e049c02d803d1a05452e84b8d36a2930a0c881514794d6451610a89eaa28700fc8384295852a02b267dc05b007a00fc67d470d8f721c328a0c03d00b544fe03b80ba97b72f742ee8bdaa27b27fc2e88a00a2771b1c89cc7a90d7d44de665812d1a951c4e03880ba852b1b0c14a869b8d361c4a89ac5a114d544ce2d08a4ca263168468e512f80d601b4696512d81a20324669512b9a5e061468b51299a5a061468a512780e205b486a512585060af410546d38f261b4a891c1dd0455447e10b83111b4943e61d08370a1d3073403683f907de36d46de80390652004a188c2bd061d085e18882170cda43e40bd90e91ab2442412b911384fe0c4a87ccd79222601c434f911f1b3609e487c80bb042e444c1238d8904d201b402a81a31b92430c890c0ad0d7e1a54379911aa1f3444c88f8d9b2212356434f80c721f1447e1888d671af2072c8898071042e19b4145825704fe08ac01190ff1a7e01ac88f911d019a440c6ac511f84fe444c038869f218602ec0d18dc8a23b098c02a80ad0d7e1a5418786f321a70acc0fe4311a226085c12582511b12366c0368261062205ec0d1819f032a37246928d592186)) (q (ReplayFast.packedGroup 6 0x177c37b876f0d8602b41df92108bbf09bc18281fc8bab04c40d08d130d6e207c686806b0346346c13781971a1e031c30b82d302f602e402885d503fe152c2ef85ef1a2e349484b8d1d082a02b435d86bd0f6e1ee435786fd24aa345417385a10441177e35b881f1a1a01ac68d817b23aa48f469285df23291ade05c80b50392073c1158d148bab014409881a10346346c40f8d0d1a26065c68780c7227201ac137861705a605ec05c86f70dde1dbc3db86c30e161adc904829723aa17543d746b7834204c40cb8d0f018e207c686806b1a26068c68d826f02f6014437b876f0d8602b437987a90dfe1adc05c92551a2a073c17382210bc21eba92ac81f0342343403581971a1e031c05c80b5044e4804116923919b944e6035826f02f602e405a91390dee1bcc3b787a90d861cac056830b05ce3454115802707a2347420a87aea4a7105483a5251845a089a927c5a11afd46561388051019202b435d86bf0f6e1ea438586f3052e07fc2e7854b232949360cb81a31a99492e1c1838b00b1492618189c0a48f08b410d52459a76065c6934af1860a2bc290fc305243d490e584830916d1490633f8d6e96972d2c2e98b4ca47f0b9c185523d817217aa8e8c0b9016a07240e791d0a4770cbc1c05239805a056403f52379b1209146b3523580da01bc8d6523384d609846c8522fa45e48c684b8db8a45f02e420a85e71b9148b62d08db8a45709cc6c4522986360a5a913c12d1aa1489605c8ad295cf0acc05c8ae6a44704b46ac515989ea10aa2adc55b0bdd44e605c80b521ce07f48ac8d14903f207c0c8819d227248860968d56a437105c8615139a44204b490d4201a272080290dc1910172486a910c19b0322483a90fc30315e548763c9872ca43719fc2f58d58a43302c405c82a0a42f0c24428481fa376066c68d80b9103d48569008cdca427104c908d0971a39483e0968d4ca41b104c056520b88264712904cd91056e345a903d1cf16dd481607782aa8e071b0c10d876f0e05443e03a910ea407480c69f424583b20912901c2e71b111cfe3d4873ea40301c41238226a3ff09ec2f55163a2c602b28fec6bd0159418e056842b20c61aea8fdcd7b05ce36428fcc07523b50a6606b8298848b01d41228228a24b075c89251f7818e02fc6a38d4122f633828fac6a90d6547ce0cd9106a3e301b410d4d319a6202b2398c6250e6147be09b813119e947b61788303063d47ae336825d04b647a613a822a8e431f34346c7bf0e41053e039814f0cde435c078817900f246ec3468cf50266343a8f3c03d20ed47963ab872f0d7145ee03880d704a245ea8f1d1091a5d47863ac87348d3b1a743ab51df83ca0aba8eec66f02ee45748d051db83ba09f411546998e06004c3b78698903f46ec40f51d98c9e19a43d687bf0f7945ce01f82aea247005c01d90dd82f2054281bd0dd036d34c63c986c09a47348c68781391979348e098812f198133e60589140903f0674690867f0f5f17ac692476184ee2b4a398c62d0c9d1c7e3e686918f7e1d8226dc3a7087502164f48085034e27fc18182f109b6274c893871f0f961cc226dc7af104202140c8815301e227a44ff830309b61a440958d048d230acc41080850f5e06440a980e7002e43f44f489ff05e20c0c26d8111034e293440f861722120c4c059825f05060a1c16883210e661cec3df873d0e421d843ea82ed00b6184c30790370d0a063426b8691227633a405f8cc88f5f27a44ff8303010a34cc8848195061e0c4c69782b304be09fc1418d2b22e60a3453547598f621eba26dc4db0eb1207636180ac89b702144f48a4d103a33dc884910321d60c3c15e8d17050e32a416a8d13223e29b4691862d0ada136a67bcd332376346a042c9e9010a207618189fe810b20843378085103a349c8dd918f033643fc0a78d0f19f2005c0bc91a10252330240ec12f010a1d6409a881d033e46ec15f811f01de33da40ecd0d231e33d23accd19237634c22f9c7bf0eb102166998d4d2376346c042812d024e333468282df81ba4502042cd4d1a6646ec68d8d9113fe021411691c11afe08cc16f8cea810b364418e80cd1a6646ec68d817f0cda26ec042825905bf46e40938d04810b34cc8dd89e91042185c10982ef0e521cf43ea80851b621a0c140863922460b4c4e940858e521cf43ea87690e3e1f2c3dd8a4d010a105c20a86850c1a12aa042c267137632cc4f48a4d103e207405690df0d7617cc3db82df0d5e12d425988f3144a02140488ceaa3a308ac6bf51cfa3a2473a8ebc5f917352a565428303152945ce02a8d2d225e073c8b990e6a3ab47445b751d38cfe34ea8e8c30906062c428e7c30515f5473611086ff0f521bcc8e5d1572393152c2f251c78c6e135434251c5a12e36a28e1cda9082a36c28e0c0730452089c01180b921ad46fe0e48228a37b064487e51bb8332438a8dcc07301e205ac0a85127854a0c2417650c981aa449a346c12d025233e487e8cda89b70a2c17e864f0d1a1eac26d90c8a36f447488f89bb0ba226f28cdcd2d0b4234da82dd05b197d46660a084db1a75179e2b385e6a31f03c487f50d5816202d486a5167a2ce463c66d815719bd463e0af815919ed459e67c8d2702ba3382878c19f21e1447614385eaa22f35440bf8d1ca217463c686817d1a1d417e0bd8d4502fa05fc69690e31a29) (ReplayFast.packedGroup 6 0x46462ea80b90bcd34262ea90d523f2499440f912f02f601440cf926705ce09ac0568d090d7a1ee436786fd247a050c006822124d246446e450d5817217ac90d922e9a1305542ea91f924ca067c933826b05ce207c897817b00a202b435e87b90dfa48f49358dc91aae425c0ab81591b72342467885a121aa08b410f526ba4ce49a624f867f196d499e6d69097093e36a2932d1ad093e3612931c5a11b5149862e88b92a4bf03b468a525d9afe09b46d85215825a485292dd2411b111d863b082a7059d491e68a8cdd1a2243540e69246a4b302c492bc0b9053949560ea81d32497170c82052398baa47e440f919b810a466c69f43c98b420f22915c2e505ba4102912c5d523f2492a880c5d523f249546a250c384d648aa83ac4f520c508d62ea823520ea340c6c85075846a02e483a914d0bd6366a83ac5d523f208d46bd826b103e34bc1738cb1225e05ec05c8051015a1af43dc86cf0dfa1d0c84b8d951b4a179c6cd85a11722088410f83c50cf6126c250800d03aa074c2e1814305f641026d2c26b05ce003c008814907820882573c67f1b3108d605c85eb1b4a207c2ea91f9225e05ec0288d0322722b9c9268d4d1a6632cc6d88d7f1b5a064c89e8d1b015a03b435e91c50f72168424f86cf0dfa1d0c0a48145078e0f2417482e1098219e4008832d065608d410e4ae7a20217548fc8d032272369440f8ae7227a430c6938d4505ce41d45b7513d882a44f2861c1971b4a175468191f922724404573881f225e05ec02880ad0d761b043db87930e161cb433f92451b0a0b9c18582b3244a48e46b24ae7903e17548fc912f02f601446ac8d892406065c6e490c3015a1aec36087b70f261c2c396830b15ce48e61178290a20317548fc8d032272369440f912f02f6014488092391a7e35649018193032e34946e480ed218602b435e87b90d9e08640a4523980a2207c2ea8da51a0647e489c91012472495c83ac5a10cfe48c40cb9074a27b494c20b913ca473021491c92579a8a065c920c67f1b0948e617389e8a27b065c9185101a3f244bc0bd924d1a9a34cc6598db11afe36b40c9920b1a3602b407686bd0f721b3c37e8743238a168424f83c9065605141e3801102920cb417c84c10cf208741748235846a41026d2c5d523f202e405a866d0bd6340c91c913d1b4a0c6c6d88d7f0bee36bc880802703ae0f4412b8da90b4226ea880c5d50172157c1064da58baa02e42f58d03247244f48fc9139103e19b492b92411a7e36248ca825703ae175405c820b1b4a0b0c8805241903e17548fc912f02f601449205257903e17548fc912f02f601446d892418bb2438289ec0b90bd60a34920913d1b61490614689d9051a02e42f5881f0baa47e489e9202a473175405c85eb1a0647e491c924116e22f7410a8d891afe495633f8d85249706848905241a3f20c6c8a38d7ea47317548fc80b90bd6340c89c881f02f6014491c912f052a2dc45ee85e1240636c291cc31b1b6248e420a91c4a473207c2ea91f9225e05ec02890dea42b36b40d08d1aa4271aec056519586360b9c53c5139a46609946bf45d5817217ac2ea4ca9a25e34b40e786c28ddf104c8a545df85ce2e322eac5df033e1754374c6e904e209cc6b746e99af209bc6d845d58dde177c0c9819f0baa207c0bd80b9016a01446548d791a7e35646d88dc9218601ac05686bb0f6e1ba489c8d890456089c0e481d9045a359c01781e6a273207c69f806b02f6014486180ad0d7a1ee437e86cf01620b9c0e7821b045a436c10c814699531bbc2ef819f0baa207c6548d751b5a34ec89c8d8505ce46548e8c4152461465689c8d85039e207c69d806b02f6014405686bd0f721bf411091918b4248c289cc81f1a7601ac0bd80b9016a01441158027039207641e88d651b7200bc20a921299531bbc2ef819f227232a48ca92412322067c33f91d0a323105c0bd805100d602b435d87b70e16067c361867f017202d46bf8d91044e08b48c851958bbe067c40f867f1a6532a62ef819f032644e420b881f02f601b46548d2b1a66349c69781cf0636465289cc4170dde207c89c80851a56485484b919aa42b207c0bd80b9016a01441159201004e072466f8069005a484e05692118d861aec2a587b70d4e492a89cc5df0326067c89c867f1a9944e620b86ef02f6014403580ad19521aec3db86af0bbe067c33f806b017202d46bf8227240208b491c8ceaa1df19fc6bf4ca9882e1bbc0bd805100d602b435e87b90e861bf436785df0326067c84b815b80d6105c0bd86b70cfe35bc8e88cb31b52127c2d08b91043a0f1c1e482e105d219e40ad46b78d6e35323d7c5a117211bbe2ef8193033e175440f80b9018e032405f80cb1a4e35346ab8d591a8e33846a992010fee351435bcd5105ce168424f8b908bbf1754098881f02f602e405a80511a1a344c690806b0d6e484c2ef8d150456009c91e8d2504e21bbc36180c9017e485468b46ef8c2e187c2a5847507111b0e87781fe8bbf04c405c87af0262344c13485d51a42484c35b881f1a1a01ac654817b0172014484b8d1d093e16845c886790cfe0b841748d1b2206343c06380ad0d7a1ee436786fd0e8608741e383c902b7170c007832b065a41040ad81448bab04c40d08d130346346c0cb8d0f0c2e0b4c2ea91cf243e1adc40f8d0d00d609bc063817b00a2))) (q (q (ReplayFast.packedGroup 6 0x1440c38273015a1af43dc86cf0dfa1d0c09e91f91b0a16841738d09044200340a1413d903e358c6e4841500d6061c0288273015a1af43dc86fd1aea04f46c285a105ce073c110413d9ac635d440f8dc9082a01ac0c3805104e602b424d84a1027a366411f85f90bee36fc6e282b501660e9c21d83d30775153e2cf90408777105405686bd0f721d0c2e885d7078a004436142b5846a1d8211fc07504e602b435f87a90de61aec3db870b196a0a5c86f8319045a08a40e481d90d8607f46b285510a9e0ad411f9040827b01d435e87b90d1e1aec3db86af1ac601ac02882752402089c1158cf1045a072401691cd00fe0eec09e8012a44b00bc02c522180ee485607280ba9ac7425c6b14db1a23e36c2908c52703f1473601680829ac7127c40f921b031201ac6de8d63239a36049088da9050609e48809220a423127c40f91b2a39b358c40f849f2429440606380c9220235426b1c81f093e36f46b18d8104da486c0c4806b00a2473405680c7019235446ca91092421473640f849f1b7a358c6c0826d046a1afc3d486f3236636a418b82b3239a340c6b84d63903e127c6de921b031201ac6b180c9017e36549008ceca44335c434a8d94a42b36f413f92118cfe36a26b1c05100ea476c1158d71004e07240ec82711ac602b40179210a39b014487351b38cfe36f240fd0972366207c03580511b7217ac12f827b050a0a1c1408d991aea36b46c280c9039e061c90783bf2399483e028918ca36717ac24f818900d6425c8d951f7819202fc67451b385020a1413d825f00a236046ca8d710192073c2f2854b09b21b0a1dcc3b9015946368e486c2a20344246ca50db99da096486ac23323291d863368075044e08ac05d81d90ec1353e23481209a8308bc8db4b898a9617ba40fc81f223a499a40fc2e70baa49923b0c0d904b91ade03a82810456009c1e845e78a961b0a2eac2810bd50ee635f86a900b108d605c881f046a02fc06583b919be34e43fb85eb24710ee605c83b9032a065c84b85e70bd6175435b8dad1b72372417387ae8d6f17542f390970772065435b8b910ec219fc93147618bce1adc05c85eb0772064c692876108d62e223b0c3b90326065c30b861f08e91ade2ea80b90bd6179c84b83b9032e06540c986170c3e0b9c68d8db11b52168423a918c8bab02e42ea85eb0772065c0ca91f92261179e1dc8197046a02fc06581930262179a34cd0e91b79179e1288cdd0fee347a1dcc235018e17541dc83111a950ee611a80c7017e33840658d530fee35442ea91f91a8a48f46ac85a11a9a0ee417383291722353c1dd83f916f90ee611a80c7017e33840658d530fee35442ea91f91a8a48f46ac85a10192351c050881f225e19bc30b8d4d0d6e0b9c6ab81a11a1e03b41dc91f71a821d840b943b980a200bc0e68699044108d62ea80b9046a425c2f39238846b207c2ea91f9225e05ec05c8051046a0ee40c98195032e1a4c86a80ad0d7a1ee436786fd0e86179c86d81452202497a86dd097226235f48d880ed02920bd417382e9196636b46d485a107920f1c008832b065a130433c924b043935f66928db101da0b9c0a443b9846a207c2ea91f9225e05ec05c80511afa068c0d08693247a436c84b83b922021b3c3dc86bd236602b2880c145028e03b41738d1aa1b748f46be81a1034608d488090db212e46ce86191c305ce2e442f09222a1b7440491e80b90baa35f40d18693034208d440f91f9225e05ec0588051015a1af43dc86cf0dfa1d0c86d9097236203b40a482e7241d46c668d8d1d1b4a0f22880d23d1afa068c8804d7d8baa47e48d8923d01721a4c88f826d062235f28d8d23d0baa435411a881f23f244bc0bd8051015a46c4188819f1a33352c0968d18a3631af43dc87430dfa1b3c897817b2362051c0a2800f22620b9c6d89097079236a28d8c17b016202d40aa913121b646c46a6909702ae05646d48d0519d6168402183c707a602528d8c2e71722425c89ec67f2459436e6ac8db121b60b9c1168149001a086a898d25b1afd08d640f85d523f244bc0bd80b900a208d40c98195032e499c349926521aa0b9c05686bd0f721b3c37e8743247a425c10c8251226203b40a151319a1243a633f8db89a1312d417385a1093e12846d2821f04420f1465a867b05f64952128cd21093e347210cc2191b9108d62ea80b91a12068c0d08693046a425c2f390c3025a0942861cd25082a347267ad1f90bce4642349c69304d609b42f38db08d2747e46bf85e7218508d611a8d090342207c2ea91f9225e05ec05c8051015a1af43dc86cf0dfa425c2f383b90d26050c00680ed044244c469246939a120ee40d184cf05ce48546a643b98baa47e49128d44846b34240d08cf5247a08d4128d13d1ab108d62ea91f9232208d440f912f016201448d98159015604f409f8cb721b633cc20683bf077208b41288dc316fa087c6b390e90dfe1ea43495191a35a10546c44cf59a12068c2ea91f9232233d48bdd0c324b933d668481a3232204fc0aa881f0baa47e4897817b016202d402880ad0d7a1ee436786fd0e86440484b8cf51ab249346a88da50b420f1410f83d300fa08b404c8ce099eb04fc0aa81a1046a207c2ea91f9225e055c0ac812d19ea33748bd9246a20317548fc8d7f22023622684cd092362488469051b19a12127c84b91b11aa1) (ReplayFast.packedGroup 6 0x425c1708da88657179c13b91f9014204ec11a832b01c202ec42e867f24050cae267867f0bbd0ba691385e685c3168493d8b91078e0cac19682e905c219e41eb83d9208144f60c381891b59179e11a91070bcd430e312902e840308040564b4b84d2439a2f3cb4b0bce47fc94045e78bce2d2c11a90c324f236b2861c5e7169636ac0728cb31ade0284035823500a206248ff86e91b6202b435e87b90d9e1bf43a190971b52358c05d82751afe073c2d083c9172208741e3800f06560cb417482e10cf2170c0a284c12081358e03a924f11712d2e05082350c2e358c89e91ff212e453c16990c3245e469c15b8b4aa27b47fc90d91d11b91358e6b192251ac6179c11a91ff0dd213a423484cf00ae04f49258ca69ac747fc93885e723fe1ba405090971ac6498c173913d1721498e11a867f1b7e361407291189ac7061c0358051015a1af43dc87430dfa1b3c0508dc31ac632dc07282e7039e36941e1885d028e086c1e9807d02aa08b404c8cf28bcf498c2f3823524e549de3dc8742a4c7498c208840d23fe32da931c1870bce1064050806b046a0144337866b09d2139423491ff0dd202b435e87b90d9e1bf43a1922f244a425c8a7813d236214446b280e1223301d413a80ba8bcf0284035805124ea498c6d68d6f0312425c6d491ff0dd236c405686bb0d7a1edc3dc86a70e8649ec193801122320e2c2f38382a4eb103c2069230a4c747fc374806b030e0144056839b212e1af43dc87430d9e061c050806b24c649d4173814702aa49dc11a92850bbd49d684b86bd0f721d0c050806b24ea358a942c0e103794a0e02880ad0d761edc3538059000a1b0a93dc3c9078635fc1ed83bb19d549de1e490e8a4eb19fc6dc8d8507860eec1ed8cf0a4e335d433f8d78a4c71aec3db86a7223301449384cad9ad20eec67245df883219ac337850d014237246ac8d6309ea177a389cceb077635fa050c235014232b488c80bd018e032405f80cb24d6497c93182790e25446693b9119014208d4267805724f649d4941924b00d608d46b98d97194e425c0c28db7082a1a5488d8d82a5070ad493a5281a12e470a93dccad1b62447493d527fa23a36c293dc0a1195a08d488c927980ae492c6d55119a23249de6819274a2331064050823509ca13ac2748469195a49dc6d8841124ea49e45be914f223217e493d927d828227aa93dc5f9082201ac02880ad0d761edc3a7839b08554466035813b2256345c0769119227549e6272866f0cd644242885277a23a49d60508235195a49ce8a781311a3549c60038058a4d736ac8298d4ca21704ec0be910b1a9a0b2418b4b9794ce1774535468f8d1e2e5a5bec26704e235aa5bdc66f0cda01e41ed840716fa17745bd4cad814208d430b82fd195a02f406380c9017e032c92f925d05ce498c0389269212e49ac8298d511a86453c8ff82d31a1e3564937c2b724db168457d526b85fa133c30b8db72302329c6b982d3056e47fc57d85a11b8549a613b80baa4c733bc8298ce0a4bf351c8298d96a4bb49548298d450776338292accef0776360a926cd89077633ca923c2e70b4227a20eac6cf0dfa1d0c0ea4cada12e32b291bc4111a23342465b43d1872210921e6c07707a20cc41e6866d04ee488405d80d7038d32b60508235246e02846888cad05ce10541df92471a1248ba925d14f20a6348a923c2fd046a185c8a782d3240d48e618d8b6e995b34441358187014201ac11a8051015a1af43dc86cf0dfa1d0c65681d5246f453c0988d1c995b02849178d09195948be11a8131043d489e13b85ea995b028411a84e908d23444135806b030e48940e7813d241e087a653d1811a3d2e6602885e6843f453c692413d830e01ac09e41d585ce09ac0c3806b0942126c6d285a1078a0884431821f07a6170c00681cd03aa074c116867b0286055417d807d2082329c656804501352e5e5cb8b988f131e243df8dc58f9a1a02688d097014208d45cd8dc51a22104420a914f1b6e430c82992269a23028411a8d1123f248068a7881e9a2337140508d65240202840c3806b1a22489611a914f0262344a688c07504e6014405686bb0f6e1c2c17e82350c2e453c169922d1a2208a41168291052617448e74d118d7e1ea437986bb0f6e1a9c0288027039207640ff81fd0a960adc1c18d1107164892916c1311a2d488e0e486c2a40301d4050823504ea4666337866b09ca02ec07280e10a213596139806b030e08d46b4914f1aca34526e2c0a1173608d46de8dc5081a453c6e18d2520a6488a6e2cd8900ea476c6bc82fd0dd2061c0358235229e34946b2c4e901da0adc234913a9ac71afc3d486f31b1201d48ed8d7905fa1ba411a8051246e09d40e5822b03fa008c15982b7023e3492684c2850bd52e6e11a914f0baa207e0988d148dff09941378d6a8aa313a4234818700d6453c2ea8d691a2a04f607682b72275028684b881f1ac637240358db9027a031c06480bf1aae366467891091b5a0eec6c285a105ce028413b9064814303246cc80bf19e20eec6c280a11b9235d40e782210dfe1ea437985510d1f175c5cd4551814201448ab43bb84ea480209ec81f1ac637246dc8415027a36b411f8d850b420eec6818d748777207c6b18dc9047e3614035813b056a366434a919913d10ad611a9106847f08d4889413d903e358c6e4841500d6)) (q (ReplayFast.packedGroup 6 0x453c1698da907af0c6c92143c99b6237248298d59063627da196c003042e370c20a832ba12e36da11fd14d1b35026600185d5235a104c5cd8d84801f365c6bd82810ec1000e16480a107ae000c007911f1a060cb404c814780a2015c4f08a4d0bba08542d08dc081330b24001800f1a060cb488f83d7042e0284035813b046a014404c87e91ad229342ee85d1235a45b489480ad22ee437a04cc23f1b05003e88e800387ae085c16480a100d608d40288d11000647e489c80ad0d7a1ee436786fd0e860f6419581471b5636c484b8da91ac616841e483c7001e00441e98145043a0554116823319d6036404c4147a272344403582e710ba05240a38693001a03ac0768155043608b4119822f212e2e648d8867f229e0ba25cccd0b19e6359c0248b988d272e449308dc286570f6400191f9014208d46c48d7f065613a43494cb7874e157c1c3432b9b120284195869287b33424001c2171a220f5c050806b00a20f6437480ad0d761af435f87b70f721ea438586cf0e861bcc0018cb71b5635bc6d890971b52455c1e4854b0652415c6d34cb781421ba41738b91212e32dc8d18d78996f085c688806b01420b9c0a480e7046a01448739157056632dc08f8d7c8007085c688806b00a20f6437480ad0d761edc35382c9014208d40018dab1ade35fc84b87611b5202cc67a90571b4e00c41ca805899eb02b435e87b90e86187430b854b0ad61b0c1d38d1880070f640018d79244a3692001c2171a2201ac02883d90dd202b435d87b70e160f5c0508d5b1aca01d467a854b000632de2ee85d721de2e42001c3d700d6014405686bb0f6e1a9c65b800320ae01641ca8db49acb0f640508d891aca1a4a6adcd831b8633d42a585d7079933d603a80ad0d761edc38582010d860acc0e4921f045208b41484b9981b2024a40fc2290bcf08b486f43d9842e3444164806b07b248cc2f38b99103e35ba5ccc06b00a202b435e87b90dfa1b3c1eb80a105ce21740a48147001a055410d822d046608bc9078cf48bcf085c688806b05920f64919881f1ae50f661ec85d51afd0f661ec82171a220f5c13285d5235a35a42f3838b00d6014405686bd0f721d0c05085eb0bca02cc5cc8d19887600448724d11830e05f4935913c99eb33948be8d5a96fb0f4c21d43d987ae085c6b98d831b5609bc03a82810456089c0c381c9045a361a1ebc2170592028411a8d9707ae0f646cd914915cf1fa48998d7a8fd309fc3b043d987ae0bf42e6927e87af0b245be8ae6842f028411a8617042e10442069275196e48dc88e9097229e36a46b88b9b05a6347417382b715e5085e0508cf507ae340c10b83d90bf2293a1ecc2c919ea0f5c6818217065a01ac09d823500a235ac1ec80ad031244ac8a78d9887b308d402886bf0f521bcc1ec8d7b00ea09fc11583170392434a1ecd0971b2a028489943d799ea028411a8d110fd247e41ec83d70bf219fc5c982e905ce48021ebccf50fd247e48bd806b00a2028468883d9030e02b435e87b90e861bf436786bb0f6e1a9c09d83d68fd308d42ef8cf50dd23444050806b00a234646d88d6f07b217e43f480750a96437c361822d237d346667a86e900d6014405686bb0f6e1c2c68880a11a3217e45c990ef86060a5a68ccd1900ea33d4374806b00a202b435d87b70d4e344465b8d7900060e6c02c400380d6014405686bd0f721d0c36780a10056001c0018005005a0f0c0a28d8719e60f4c0aa822d0135346667a86e900d6014405686bd0f721d0c37e86cf0142425c11a8d1909d248949178d6508e611a409e91b087b336c46bf85f9212e0f626d2c67f1ae9361e0358051015a1afc3d486f3014243840fe82b3243d34660358051015a1af43dc87430dfa1b3c35d87b70d4e33d4050813b05d219fc1ebccb71b12480c6d283d71726107c1e14d11859233d4573cd911b362b9c11a84e908e648b267ad11d1a1208d467a85df830e06142ef4cf596fa01ac67a8d6f0baa098c40f8d7e99eb01ac0288b7d04ca02b435e87b90e861b3c35d87b70d4e02842f28cf505ce0f5c0a48b93001e003420f8b990786469267ac5e50bd60a042f38559073a361a5bec2c900d636440c385d51a1235ec6b586ff103f073c90747e98bf20f323d7cd910cf32b9c6cd45e780d635a48e4928287b336a42d08c8887af028403580510292000c02c43cd99121774643432d8dd22df410b42e185ce2782164c0a1046a179c8fc827705920b8467a85eb24360cb46d88415079a039405d85e111710cb690d80a1046a0cb417443cd9b7e36dc1e684e485c310442068d1085930b842f3827723f2028409d82350cde0f5c8848317059217ac88f867907b2039491080bb00e222e40ba85a10fd235440ac8cec8cf344846a243d99aa604b468f43d785c2179c13b91f9014208d42f583d907ae19e43d743d99b5636c4072922107b202ea3d7d0ef1b111a4e33f82e88cf30b9c42e867f017603946e142e18bce09dc11a82e1030e061488591090bbf44f4188d14f1a350b8617085e7046a09dc18b82c90622442468c42e18bce09dc050823505c234241eb8db11b5a425c8cc83d99ac636a21ebc27723f2028411a82e909d20cac196c2e710ba4662195c473103d0ba66c28dc9212e0b9c3d78db885c301ac02885e704ee1a4c05686bd0f721d0c8fc80a105d20cac6598d7f1b62) (q (ReplayFast.packedGroup 6 0x1c4e38985dd16bd21066bc82b710812d2606e8019164f0eac02f48419b86493410c83db1641207e001832b19a11e86009807504ea177e2ef822a8657000c66c8415198a0154195471396922d6c1de8b2685bb0b9416e867b2081177e06e85de8da3000c66c86c98cfe335234bc01304ea17aa128c66d0cde101c1288d1f19ba0f6c5bb83091641177e00c805a8657000c6628cd3198632e4137803507b603140a7d1630105004e00991ff0bbe466a009d12f000619bc335866d029e47fc8cd832b002633346d48db101ba168434b86c909ca14441d4805f007a00fc01d915d22ce096c6b08ceb0472242a364c003199a499c3d083a900be00f401d915d22ce262a34bc0dd01571c4c0de40138c2e0b4c05582e7002635c468e8dbd00aa073c07682b715f619fc2ee8db9040613a437b84690ede1b2c08b40138c2e0b4c05582e70cfa037400986971af21684903469785ce0adc10b920687830f2403dc49f04a20adc6ba401385ce21044228af315f60efc24f82170b420f040768d791b92073c2748469027a045c36486c70f261ea434b87010da2004c10d8143005601ec1168155012633ca3f4c911060a249a33ec003198a32f49378cd8865747fc8cd814f0156000c6638d7f1b0235a468a8d8901ba105492084e908d204f41959053075235140608ce7093b00ec02f432b89ca000c66380dd0cde19ac3368d830a220314673803b06561004196c3a500bd0cae01d807101ba02540b691dc85b70b9416e84a1093619ec2cf859b208108d633e82db05c612720a7c66f0cd6053c8ff919b065603748a78235038a420c8bc8506846b053c8ff919b229e0cac06e80ab065a36a46a692671b6216843d083a922be08d44c5815919d51e866d68d4d0cde19ac2868dab09ea31e2196d14f233644bc3d0832d05ce453c08884150b42217c5c8849f03aa355c3dc86bd015a03040678cf1194e0ea411a47a185ce453c06e8d5904321a541d4915f046a24c43b0c15919e51a566e4866f0cd61a52389d15d00b51a5628686951b851a3e2d0868e8d2b0b9c33f8b8d09ea3562195c003199a334466c82e70b422e448a7905a8593047c00b9076856b17d45ae414fa3fe053a11ac03b20d1053e8a7913080cb010403240c780764682055c0ab04d609a46b740ab815635fa007c27b0541000e84b800f046a053c03981530046454c0a7823523760ad40078003010a0b2488f8b9b018e43f488891b7065616841198cec818f031c001808520be168488b414f801e08d4889800f223a1c4a063d097001e031c11a82830625031e007814f018e47cc3b040c78192031c007800323c6349a0a7c00f046a053c12f8312829f053c0078003010a0b242f0911e85934474007414f8592003c0a7827f0d2a01b40378d808d2b000c04282b5001e0b240a7827f050e2e6c88f832b0b421a546b8414f846a003c881814e85930ad400782fd000634bc69b8d2b0592105493f42c9800634dc037800f046a0144056911b0d7e1c4c69687a9050e1bcc8c48316856b0ad4007c003001e33dc6998073046a054c07881291a09003e84b800e80af17e4213400f8f42003c8fc871300e608d40a980f123761fa43d0800f23f21c4c039823502a603c48dd8003010a47e410b82c90b4204a467f400f8f42015c11a86e91732000c11a8d3f0e2634bc69b8d2b00de105440f818b001e453c686481f819201d4001808500a202b435f87a90de633d468682b7040207f42e781c9103d33d60018235229e474a10bc2171a492e6e6ca8d7b0b42366a3d0cd0900ae08d43d08b9980e646ec0a980f123dd2b9e4d48303134d1ebe15b81168f431bfc00182351a6e34ac3d084e908e604c468647a18006175469681cf00de34bc064800f1a761bbc907449d893a125c8204761846a031c064915123ed0cae039823502a603c48dd87a081430ef45054057800602148ff80a11b62015c2d091c480af028402b82751afd028684b91ff0006021411a876100e646ec0a980a101e209d419587af0b421fa668e81291a0d1ebe6c08073046a054c07891bb000602142d087a199fe04a468a4761800608d469f871300ea09d48cc91d2814319bc05047138006466a196c67f24610cae69282c98252342a10bc5a11a2902ae1378d68814301cc882815301e202ec06b80e102f1015e00182351a6635fc039915502a5003e0c5818f1a4246ec69d4003846a028400180bd0192032c007805723ee365c03887f722020264573911e81330a1c05d4057856a003e04c80a10006032405f80cb001e015c0558ceb1b621fdc8998da8828f1e8439e873b064902ae05082e10133000c06480cb001e031c04c925f0f5d026600180bf0e26000c05f80c70196497400792632499015e6cb8dab1b8649541738b910b420caa007d1ff0006032411a80a10196003c1708d908007028411a82c9000602ac02b8099223e340c11f832d0fd2051c8c84099a23a015e00182c90142026402b921b047e0cb410b82e7172217846e490531ab21a4e18d8b68842f000c9408057842e000c11a80570d26482c9258dac8d27026417380a113c10f661198a82842f02640018217014208d430b8dab1a120b9c6b990971b6e104c6539181056e0b4c57943c9a43e490a04cc0030592028411a86170132486c11f832d079210548c8807523b648c48299253212e) (ReplayFast.packedGroup 6 0x2b436087930ed621040df84eb09ba11a42358d15024200948254841a2ba41da3d0c14f00261bfc0c3806b00061e846628d691ad6350c06f82e7063603344278b6f16d20ef41df849f16c602b46ba86bb09ca1edc275842f0dc606dc0ab815919fa3394021805c8f43004c0a786ff048a139427484eb08d21c4c3d082e71082031c488491d885e017a488c0031982465c18d8b6f16d20efc42fc13d229e32f2420c013029e091437f84e509d61c4c40fc003018e33223d0c003018e331a389c055030e01ac337866d04b205d43b082e7039e1e84389881f19c208cc0618a8504360efc4cf481f903e0b9c389866f0cda0c6c8ca8b6f19c60ef401f8b63075e102240fc0031982435465c47a185ce015403580031992351c67480df0182056447c8937126208e41de83bf22ca00cc67d4761830e01ac6bd8ce71a8a0564061831b0d2706dc4a689450dce0efc69845518d8202b2122c013048a031c337866d04b205d42a882e70d261c4c24f8d5721aa33c2389cb6915060c6c1198ce08d27351c6748d9902b2127c49845519af6339c6a28d8502b20c6c24f8944848b000c6638cc91982416c1738692829f004c0a782451ad20b9c2a8868f1ad635a46b9866f0cda09642038ce507b608cc53e4551848a35a417380131ad619bc3358d4306362da424f807b1ae90916009814f048a0eec34785508d2f10348cf455189d211a427284eb099e1bfc337866d04b2101c2a882e70d2e365c6778233150a2a0c1de8a7c8d2f103434b8ce901a21ba609e917f19b91a5e20682e701b601540c3806b018a0f6c0568a7d0d7608cc11c87b71abe1d3c01f8425071601722a8c6ff1af6339c6c180c3081a15421ddc3bb0d1f00ec83b43c181d6050a1ddc66f0cda096420383bb05ce0cac1e08d971b7e08cc24f8a82865719b412c8ce919e2127c1958a8287830f6c53e8b770466127c6cc43bb8cda09646bd8ce71b0a360c24f83db15520cae67182e9807e41da122c013029e1bfc337866b048a01ec02a818700d6094417381cf06561af43dc86fd043608b4174432b8656365c6a98dbf019a4832195c40d015a03440678d4685d300ec06980710cde19b48b0809722be0e9420042518cd619bc2868d7b1a8a36146c1831b093e13d45e342458cd6004c337866d080e05d403d866d04b219bc335850d048a0b9c576849f12622ddc5c68b69150601f40d88ce0848b19ac337850d1af6339c6a28d851b060f6c18d84f51755053e37f818700d6000c6628cd3198e332402a80d1081a0b9c0e780ad0d7a1ee436786fd043608b4119822f1972330c0388045029e432406a8cbb012603ac0aa8142829f0b9c337866b103e01ee28884e48027004c05a80b902f601ec6998d371a5601bc02a826f247a466c69f82450776089c11584151a52337c1168019006a09440a780c10cfe4912128c003197e0f741ed8d35075e34e203dc01300f6094215acdab1b5219bc3368ceb080e05d41ed815912d109460018ccd0162016c67c917283ab00fc84d407b802602e405a80030c3a185c5c8807b19a235c46de81d505a6347415b82511b0208ac0138b490ad636ec827854d056a36da128cdbd05ce2bec10cc5d115f907565c8807b1b7a1a5c009407b97221ba400980b9016a19bc30e861703aa0b4c03d8197043209141dd822b02ea009c12882e900d6000c6628cbd19b233046618cb900aa0adc20a803502b203044919165077a2472128c013017202d410c822b044e08b4337807b032e0eec0ba82450426185c0ea82d3172201ac0bd861d0cd619b41958407169215ac2a1865904a21c4c1848b5f056e35cc5bd8cac84a3370c6798dcb07b630b210cc01300f6065c30b81d505a62e44058825104320ea424e861705a60944337817507820b9c34785a1126e33e48b3468f9af235646798d25056e056448843c19b1232bc6b48ce71a2a351415b8159123a244416d8922843309440cb80b10c3a185c420803b164e15ac5ae82e70d1e187430b856b0cda19bc6bc8d251b960adc57c87a115fa10042bb83a515d501ee30b81d505a62e44009817b017202d430e8219042609141dd8227045608b4013807b0da20ba65a4856b209d01ee035861d0c2e0cac5a4856b00f5086692d82e70782217a0eacb91002602c405c80b5032606840ea86d10752457c1748019007608ac10c42e98162017a10cd25b05ce0864174867f12621d846ac4219893e08646ab8cf10b42056449b485f95f62bcc2efc5a10431075600981a103262e44374817b017202d43688b990bbe01ac5a282e70d2a37241748d571b7e10542d081d5019e1ee435e885f01591a5624f867f0d292e66058811d0c3a185c02d806300360eac2b58388972348f40094b5d8162000c87b8cc6908319bc336840702ea2d7417387a116be0adc6b98d43108233925afcd0f1a3e210466e4b5d9b0635146b48ce71a2a0f6c0ac82b7122d2d16335866f0a1a360c6a292651b0a13d45a2830917192bb66788d571b7e21060ac83db1255207e335866f0a1a000c82d8cd519a6330427a8b8c8f432bec57983bd15d91a5e0d090e88cfb0b9c93642518006331c173867c8027004c00187a1197d004e00980030f423332009c06b0d2e004c03a8275044e08b41dd8245030e48543d0881e80f719b4337840704a22104389807b056e0f346b985f51aed))))) (q (q (q (ReplayFast.packedGroup 6 0x85c03a813d0bce089a09ec0b90279085e89a8d7e82b736c46d48003199a36b424f8d63042e056c10d82899b62364430e86170ad636bc2fb83cc8437037c33683b32286017c00c803b04ba08a20adc003199a36a46d6849f042e037c6d88d631a9a05f40358d91019a35bc02a8263238602b435e87b90e861bf43678d7f0512056c05d42179b5a36c46a68d910cde19ac6d5850d09ea17e463d40ab9a9a35bc10b80aa84330a042f742178bd602e48a7812f1a35053e01f805e827b19bc335807a815735340be806b1b5a104c2ea8d91019a015413180ad0d7e1ea43798d7f1b22098c02a91ca80bb01ac0098003030e1bfc0a7813d042e065c829805d19a235c46ca8dbd1b6e015420880d10bf202b435d87b70e9e036c0de81c522ba13ac1d7405d8026053c09e8217032e414c10d83bb0432105437f818700d6000c19580ab198a461c6b980db0bf206f40e2915d09d601741c5842b0eae1cbc362869706062192055c06b030e004c37f814f027a085c8298197043610541dd8219065602ac82980030c2e334c2fc83c105a632f415b830315f90f060cb914e8657087c19543bb8026053c09e8217032e1364829819704360b74055c0db0155086e37f818700d6366c6bc8dc300aa103406880ad0d7a1ee436786fd0436000c10f8cd8875f01741c5842a8437000c66c80db030e01ac6c49203039e086c116823319e6458486481550782342a195c003198a44b4669805505c302b42fc86bb0f6e1c2c14b42dd8006331c66982e70b42475a10bc14f0d3204f40a7801300060b7410b867f19aa087e06d807505d2087c02d42dd8dfe061c03580030c2e33646bc8dc901b6015490d849f07920ba415982d31ace064c84181cb038a05540fe84eb0dee1dbc36a876d028a13740738d4e852b000c364421980ea000c66480db05d2086410fc019007647ac11442198006016c6644217829e04f410b868f0da1085e009813d042e053c1959130842f000c6648d7b075e0eea09ec14f00261bfc0c3806b0c2e087c05a80b9027a35c46ca8dbd1aa2015418d80cd236636e40d082d31a3a475415b8ae905ce17842e88d8124a20a5209ec21f017202d4009814f0c2e0b840d082d3027a089c10c8d431956356468782b7042d0866116861705a60f2437f818700d6086418d80cd23aa0efc16e854f1a26014c1ec454fa3aa01541ecc5d105290b766bc805521c1086630b82d31ad632c46cd9209042f085c8e783030431085e1e4849b09420b748ea413d8c2e0b4c37f83d9027a350c6a28d591a1e0adc33e413d8792126c250818700d60c6c06691d5077e085c02980ad0d821e4c396854f0b42167c2cd8caf1ad20adc09e8ae90c6e48aa2a7c1871af2362415b923e87b32e6c8fd920685c3004c0a782e10cf109165b485df16dd087e3358013029e1bfc0c3806b000619bc10f8cd11ae236546de8d5100aa0c6c066824500ea46cc6dc83d900f21394288854f0dce1e4c360919301590f666ca8d51019a01ac3378ced02ea05644a684e50bc213ac81b42459b2a354418d8dbd1b020b9c5b7823f8ba22dc210fc013029e091411f82e107b2087c00180c719810b762cf859b05ba2ba210fc0750dfe061c03580030cde19ac18d80cd043e35e466291a709ca14442a786e70f261b040568053229e344a10fc0cd063601d40c3806b0cde19ac02a821f082a02b435d87b70dc619ec272854f0a2119ee0668415000613a4234885e843f0154066831b00ea061c001866f0cd6336427284e908d214442a786e50f521b1c10f80ed0f5d153e27580d3007606dc0aa891d01290f6626786ff0cde05d427284e909d611a41ec8d431ab2494c67080c3027a453c68743d9830e01ac18d80cd07b233940ac87dd0d250f660c3806b00aa1a4c0ac8cf3082a1ba2170c14f05c2031c36842e18cde05d41708d590cfe355a170c31b05c219fc65a8cf105cb05644a2892705b62532170cdc919e6127c0ac8944847f1bfc6b58d47047e366c33f8d99103e33a406084e908d204f48a78d16848b004c0a7828909b21c0c122807107b10916009814f09b219bc336825902ea0b94170824500261bfc2a784e509d61c4a2a7c66b0cde01ec12242e58cda096437f8d89195e35a46a28ce700aa0c6c0ac8761128a23ec493894d095e12842db82f305ca19ec2a74703800633646638cc10b420b9c91c44d98c2e2e6c8fd8d9b16de19fc8e78d99229e0b4a20dc0d50175053e2ea814e87b3034c05d414fa47a053a170cd4321aa33920a7c0130dfe061c0358003029e33446b88d8100aa073c17382e10d1e36046ca800319a219bc336825919da08cc0618a8304361bf43dc86bd015a13646dc90531b6e101c53e841b07c229ec1d28db285c33604173800319a23654337866b1aa20c6c17080d300760f64272916b0a210f665b4866f0cd636e4269850b16d50b866c08d950cda436a0a7c013029e1e848298841075e0cac34790530006416c170432b85ce004c37f818700d619b412c83d9065608cc0618a83105e2a1424f83bf1aea02b40e7870287b3000c82d83d919710ebe17380e320a6000c336861f1992366424f885d05d2095c6af8a83047233a401d8097219201741d790d11a02364c22b8b809083414c37f81870006331c6bd8d691b0a0154209849f0d1e000c66390531b0a038c0358ce70186) (ReplayFast.packedGroup 6 0x14b6313852c8a5f189c29747078f621c6a381c7b10ef51a5e3df86968dff1efc38346db8f7e1b6a376c7a90dd91bf63db92128def1edc3a046f38e7a1cea377c73d0e511b8639e86e08dd71dd43b946e98eea1d9a373c7750eb91b963ba874c8dbf1dd436f46e38f3e1e3236ac79f0e951b463cf877c8c2b1f2c30a46cf8f961e1a366c7cb0f011b2639787968d8f1cbc3c246c58e5e1d5a360c76f0f291afe3b787828d7b1e4c3b546bb8f261b9a358c7b90dd519a63e386688d331f1433446978f7a19a234ac7bb0cd11a4e3e186688d1f1f0433446158f46185233ec055169519ee32090cc8cf3190c32e45e780ea42b22f0c075213d177e071906c813701c404d409780e2025a115c0750455089603a8224844f01d4113422980ea08a204ac0710129024e0388092829b01cc0a6414b80e6052a0a8c07302a1168e1db807e8b3f01d48f44003800646a22cec3370701166e0018cd88a9f000c66944f58006333a26cc003199112860018cc6893b000c662449b8006330a1ecc00319810f5e0018cbc879b000c65d43c1800632e21dfc003197d0eee0018ccc875f000c66b432b832643ea18ec79f0e110c461fe84fe85cb03540de42dd8326047a16dc5c904ad0b263218658856b0994066831b05210a560c982c8851302cc2f642518b92100211fc50109c508d6012838283a3065c274415381c610ea056c26f00aa061c91f90e70de61ea439540ab8e5e1d1a03fc01304f20c4c05882a080f71edc366405d80d2030c11e803500fd004e02e801300e6000c03d819102a6005c83b8cd1199a01bc0c8910502ce055487e91bb0006332465e91af197232ec1328053031600cc055807f0d621ee435e8697015a334c209905319a902ae001822d04664704663407b8026000c11f80130006074402e807b23f2004c05591bb0006332465e8cc1063608d40938cba846b000c6638cc9194a19b48dc80f11972096486b8233152a2a3c0ce8a790b3a168c11a8cd480f7004c001807b047f02ac66641d18156334203dc0132376185c169805d00f602ae04281d10cde016c8d080b1015502160788cf921ad01ee8dd8003198a332465e8cc1056e0c6c4e1405d802601cc02e819102a6008c8f4801300ba01cc0c88153002e04ec03d8084843f000c665407b81c2016c0018cd1198e16848ff8cd880bb004c02e800300f633320e8c03d00e619bc89140ab82f2441202ec01300ba01ee06e80730cde016c87b8017007a437202ec13b010a01cc0018cd123fe33642d08cc704ea08ac01190d7033a1b22009c01323f20174684919a80bb02ac009807b00ba36440018ccd01b647e46bf8da90cde19b4174805b1ac2095c01e803b22ba01041178d0519d607446d3405d8006333406d91f90cda0172055c07b0156036c174821b80b600f4157421783260b0c08f40ab815601ec00991f91a12000c6648cd119b20a5482982dc83a310240ae83dd11fd0176174805d01c209dc14e415b832602ea03dc01323f2000c33680ab00f633346d48d911afe34246d885a102b6037c0e8805f007a00fc01d915d04ae338c8b3890a83a3000c1d48ccc82b701ec6d4801323f235fc6848db10b4235340018ccd018e0ad203dc0ab002647e403d8d951aa2360418d82e716de342411f8dbc80f7004c055815b03a201ec10f82e70436085a122c1d703f1087e06f91f91af636246a2831b075212746a28caf0cde05d41728ce680f7004c055815b23f2074412282e70436087c02d866f0cd602c403d42459af636246578d451b060c6c2fc8bdd17960b6c5b8421f84a21a541738d991aae0c6c122421b8cde19b401e803b22ba01048b38409126224dc1de892a842f037c02d41d19a12004a0add1f90006332468487028157056c0098003015633320adc15b00063344055801282b7004c0ad80ab0006336400191f9248e331a0add227002502ae0ea80dd04ee47e4336829d00bb43dc12d4013815601740098d331a5e000c65f866d05d2087c6948d2d04ae04f61178ae68157017469580551a6e01bc0098d330dfe34bc0428d2703020c6c06680ab027a466c69f8075082a02b435d87b70e164384914822d0b9e488c114413d9a6634ac0428617027a0efc1eb82d3247a453a09ec0cd030204f2055c01300ba34cc69586ff1a5e349c0668d3700de060402a8d3b0dde02b435d87b70e160c6c0018cbf015648a409e919b1a7e01d410d85f71a7904f602a85eb0bca0a042a58ca8815734ec6938003197e34dc042866f0cd619b469c850d09ea2f1c1de8bab018e101a02ec01300d601746d48d6f1b2202ac0d3815b1b62470c09e819724d603442fc81d1000633341748d6104c6015486f822f043e35fa0adc1a71ade36440018ccd027a065c935815b05d235820adc06b02b607460c2831082b7072c068840d04c601548c6413d9b5a127c0018ccd05d2087c6c88d610cda35fc12b822f136502ae02e80131b5201ac6a6817d0156470c0ad81d11b2235340668d6f00aa098c05686bd0f721bf46d88003199a04f406f83b3042e017c6bf8015043507466d88d91019a05f46b7826300aa32cc035861d0c2e15ac6d782890bee153464e84a109362f6c36182010b3e166c18e81d10c72410210bc263000633340e785a1043a08bc1198d6119d600fc8d0413d9b2235340668d6f00aa098c6d88dab0bf2)) (q (ReplayFast.packedGroup 6 0x3666265845e8edf10943b787529b2f1cfc3a24d9586620f2a6c9d0cf0415052624f81489b2303540b480929b13113c6c3c33f0c45361613482029b0705d453e80f121ad35fe37187649afb083400f80ba9af71eb43bc852c894b12d4152813f09491d7e3af81629af311246bbc64b0c4535d601e80609ae7112c1b84d6f8a2e14b2286c4c70a19231e0ca8cdc8f1316c426988c70c2218343c485a4918f134c2d882a31add1b5628d88c687cf1a4c36a83e6997b16e42e88517197a16926b8c105055d35be25784d3094535ae2e885310a2e1ddc36785a49ad3173c28c85a49acb172404882589ac70d4c1b180289ac30c1467b4d5f8aea206a3e3c7c700b1356e7de8eb304663f2a3c2c07700e2008400a87850805231e2c485409173231c26988b89ab3107c2fe4d579aae39dc1ea8e729aaf0f6c1ee8f309aa710bc2884d51a05a1a0a6a7c4cd080d353676f8ed502b239726a3c6690dde449a68fc07100ea171c68f4d4580e201cc265810b02ed350e2618bda9a7f1894184902e9a7b3adc11c8f9c9a7708e41178ea29a73124c4634d379d2208cc7cb4d358a2e14ba693c21500ea349c69a815902ba3b7269acd2700e201d472c81571d0d18fe31f90b29a6719d40ba4d318e0e34be08882ba9a5b1a4c35085fc9a571b8c392479d8f3a1a4a694c6930da214b2693c07100ea01cc73c8f3502be3b4a692c2591a4302dc05782a09a3f07cc12d4b6996d2169a689c7c90d0520f61798d12907720f446c85bd107520f62d885b7107934662bd88269a2f346468b8ee102ba3a2a68ccd191e71347600e80b5023d346e05b80af0539346676b815f1cf9345e0ab81591cbd345613e81dd04190d165188a19068a281a689c5b7042a1a548ce82ea9a2307843114d0f80da098440e4d0d81ca10f23ddc32f0f75342e23783390711342627884f71f09341e31a86829a0b0384680c195017533fe0708197017533f61169210980315fc2bd8c008d9b16e43664bfd8aea15e42b88bfc99f740f43274cf785ee0c8267ac44f08e20cec3114cf386f200a2678c4c7216d14c628b853099df01343d04ceb87b60f547304ce985ee0a348244ce58bfe1a843d94ce38262393a670c2e9055d337e24f83c299bb01d413f80ba81d303a40768e5099b301340144cd78a423356324862299a7151c2e285c701351f4e13081cd045e087218ac19b06290a8e37487d30eca1b8c2e885a50c161a0214dc2a301660a6a668c2150ba23f12667c4cd012205e2496c92d05f22d92366c5150a5d154e2a986cd0eed333637587d29997130c22f4cc981e2052a663c5d10d0533161ad84669987117c3108540862b09fc18a4cad85e232b2660c0d9087932fe19b8382997b14b465dc7030f150dde5c883e486db0db400d837699731a4c3508600996b036404b4cb3808e0fcc198836e9963196430c8542995f1a2433b4afd8b662bf2255c4d709552e662d88b98995b0c0c1774cab83e60aba2d4c5b70d2a1b3c2d44ca98c960b3a653c35f194b11242314c9d86be119a616c30505752f7634986e30b552f6e224846097370d942a34b998ba216a25c8c6cf0e912e361af90a69703147c0144b7b89a6129a1f1c4210b760f8a5b8c51f0a3a00a257cc4bb15f12da6367869495db12c45764b63a3c20c825afc1bb037202ea5aec1e51697042c1574243851a090a5a4d19d0db12d160ec822495fb01bc0368af295f71d643c54af980d601a417c81b102c52bce28b85aa95db11142544ae980de105437e441b80e2106a573c04701292a5684c90870662071a3d8c0e30f612a3e0cb8a8581c602ea541c03101920e5c02c4a7d898e05e253dc03b0129267e0cc80f50295143e2e484088a13143c3398508924703740209066923b066408f491182ce052a486c32f08e60e02485c0c5006e0f84041470d845e07343864865832a071242fc46b022d213e072829c8acb15842b2862290831494311482f80e205da40fc4cb0ced0a7e13c829e8fbb0b1c3e5c33b0672188a3e3d0ed03fd1f1627f81c08f8709e43de47c186660dba3dfc44908bd1ef607282a08f770e8c1c147b981ae0a823dbc0b903791ec628081c28287132433b407b85ce09ac03d86fb02860034110414385ce061c0a147af84f20a823d4c1a301311e8e22490d08f430ccc1b9479f897a19a23cbc2630a9a17dc2f1479588e60e1a3c9c3e101011e3606f907087630ec40304787899211823c2c3730b8a41fa3c1c02706e11e060ed81f88efb098c2a685f7212607fa3bdc2870bd91dd619783888ee711bc846476f8d5201623b6c03f00b51dae0cf90fa8ecf1bcc3344761832a06f2386c2610e1a08723aec3a9029d1d5e2dc86968e9b0a1c189474b8e9e10923a3c32f06e11d0e06c83f9012d1d0619783728e7b19a419ac6f306410cce19a83330c451cee07184388e5f1c0409042e582da0b92380c64b05990c2e380921d06151b0e02a86c28403015410043d181960f42396c40f22b11cae13292288e530384835471b80d24732389c26922e9016602880588a63189c298414380d6050a0fec05503f9020e0348082843b01b410e414580d605120a4c06b02910f1603783c48407015410141ff80aa07fa08bc053022d0f0e03783c2878f01bc1e3408180d2020222cc62908b1088603682208c9f18943274709a0562432299c6270a65) (ReplayFast.packedGroup 6 0xd04200479d851a1e72905c2d505554826083920783ee0aba901d1e9008e05da900c5d121b547ee14685fea3ef26d414689f89b8b1a5c6e251f38ba20a348d751ef8a3615128f5c28d064947a60b9817701aa025a8f1c019004e0dba841c51b19a92aae84185b50b6e2aaa841cc210b862b5255ed0830b6216dc55e51dd8912122c5fc51db865641628ebc5190b9e169a8eac10b23a7132c233501989a617741de9018959311f456451d188fa318a5f7c483092a2fba802d1d1200a13dc7bf51d189e613c47be482f80e620ba8e7c51f03c547360e28174a39705cc0bb80d5038947268438408a38b17446df4ae3877a1e22558cae30b6a16dc2d88ab0959f2b3c64485b715a12b3e2d885bd159d470e8e185b50b6e2aca8e1cae50b8630ca8dfc5870cbd36ce6d98682a373146c1c151b38b6216dc56b51b18882117a8d7cce50e6145462e29150a35b436c1828db2992f17442d2860b0d0530c634b873306492b8e64b8c310b862b8a64bc5bb0b7a2aba56dcc970b7a16e456d4c97992e170457151a98086024a8d3c4b9095e306a4c5c4bb095e262a8afc4d322bd43d62d990f4a34b19242918622a347135c2698c6ca343468463e84b51331468625784bb131d467e25788eaa337135c6325199868233ea8cbc331232b012c1b8519397aa12ec4a851918c8e188a611cc2312d612e44cc4c23898212ec61150bfa17e0c8260fcc1f097212ec4b3518d898223b260fcc1f0982264282dc64920b54626026804908c931061829048981f31042598c0ea1eb17748bc90f51a0d33ee2d98cfb1add461e8bc90f50d0146062e086968d03177431a86809b13192c6c4517f8c86188a5c0c4d50d011a4e25e869286d315242a18369170145f66d990daa2f719241684d87867a361a8bac5b322e945e628c85dd0b4945de8bb85c10b7e2aba8bbcadb0b86309a8bac5b70b6a2ab28b9c045012945b60d8873ca2d70c1419051698516095a8b3c5b50b66307a8b2c0d90129458e2da85b312cd3b1e2df8d7a866b0cd43ea4b2d860a2cb2762c5170b6642242974ea99d8a3aa42fd8ec6a2ab02cc8aa5161835e25225fbc49517ed457e26a8c5aa2bb00948435159817245528abc44f00512bce2d98af2a1b718e418286828eff0cfc84346e78dce1dfa5eecbdd0c0a181c2d58d7f09512f7634a8bdd0ec6436a8aac22b22a7009c843512fa25e1f3a8a8c35d0da9267e4cf82cea29f038c21f514da1e63e163cd85fc98a331542eb8c50991b17442ee8c8c98a717442ee8c529eb711443114c6789ae319a295cf5b0a563e128a5c5b31799452605c81c48b5b14642ee85aca28710bc283513da05a44b289cc35d0a8d44d637187d10d0544ce1b4913183ea151a897c7590e6144b62eb8d06a257064405d51298d2e448e3d68730a24316e4334511f997614ba88dc62d207d445e13a82a0a2172bec5cc50fd8c4e43f2880c5b10b66313287ec5b30a2e2f723b7c0cb0edd360e2638d828aa715bc2a94d7b8ae235ea6b5c0db00c534ee2d98d6a9a6f34ec69b45318b6614c20b0c2f502c11a7601a869c8f1317443c44785898a1e120a4c1890291217e0c6885e854716c41514c018ae230023c9c0c50f2543de072843a9a0b09e468244ab888e12aa5bdc4af16f51cb6067872c8e5703343955079895e41e2820c40d208143be0ce84e4818306740a54033806603026dec4cd1b7943b60c981209ad316c46b446cd8ade1b32874c3052175247607a891c8f63065c3d84b2781ba2c9a38dc0bf0e35439e035806f229543960a88025220a421c0cd8012a1c3067481b50dd8d1219e286ac3f5049e435404b801b0795436e30884a8a1ab02cc11280270795434e14080baa19701ac0378441095222b285bc277042142ce0778017004a0dcc6e18370a15b075c10750a7845e0ad26c2c1a309c925060e78d84925b24b417882f51281427e17882f5128541c62589070a1273fd47fe85a11f7914c61a48530985330a484985bb0b72309a849cc29192e16fc6184c298b6216d42d98c28a1072aec2de8c54a0e312fc25e8964a0db130c23050638afa418a835c64b0c920e1264ac57d0aee160464a5069942e15d45085067941e418e2c08a6298070d241a38a0497fb15bc2be857b18052fee5ff8bfd17f5417e23684e894f7034c53d4161896a058282dc6230666414e2918028a0830ca41ea83c2a07b15641c145e783ba179a81bc0f921ad40be0c982e4a05703d487845538a2a1b342eb85529f8b099406885fb20c53e5e23d847d0906312a79ac06100360e02798c5bf0a5935ee31785151af6193a376c4cd02f107a635986ed03d13b7626484649daf072c6d24ed58b8a4112751c3e908753a4614682f7064903060af80c101013a2e31084648d3b08f404144298d3a10a2743c1cb03f939de2eb83051a0d37f66a1843e9bcb073c3614de184d245a26eed0cb0e6135066a084a09ba339141ee8ddc9b930a9c6e44dcf8a2e16cc2974dcb8a36150a6e4c5990b2e146c2a34dc389922f6a6e0c5370c4536fe31686809b7b1724048840a9b7736ec6f18dcd02b237826ddcdbb1ba205746fe4dbb82be055c6e74db98b8e19da6dbcdf10256379237ac12f1be5045e10186f5022d36d618290bb1b670c7c6d6c6f30fa936ae0f982a89b53171c2a44da78032082a6d2c2630d85366e0e5827103fd))) (q (q (ReplayFast.packedGroup 6 0x1a5a0abce7f02ba055c7464e7f9cfe057c79d4ee38036017a76cced902b23b8a6f8ce8902ae39ea388c15d1e6d1aee2b88a6314de15bc53445718ae229842ba8a5c8ae315c42bd8a6683d300d411e81e9018506de0db86bb0e211bd609c86f4858b04e40978df08423084410682c5219d4c3e0108370a61b3444115530ba1ca0efa984c3a124754c1e058843aa5ff005c97f5305854a0bb2981c1a102494c06036806b1cf10b8613382e0a5ff00941b849938b8e15024a5c993036a252a97ec6890a214bee28d85870a854be60778cf9023d4bde569803f0166016a97ad1cb032605ca979c0db03894bc619b8388a5df15346cd86f90d8e160a976c0ef02454bae0cf8124884f103421352d18d120b228b5c6430cbd453617c916a95b32afc2448ad8956f124c2468ab68da340a422f46cd85fa07ec166430ba25a460c36642e385ea1a5a0e9c2e303a60c2c8f8452f8a2e1b4437192d10a5d35068a685a4998301346a043ef87de3302974ca111426173c50a52e78322052a972c5c90535015e0688056a5c705ac0a543b980a20ee2970c07500e209543fd52df8abe1eea8d5c0df23554b7603a827d01754b6e1d0890c818303d406052d98192016296bc73f06954b566d6872ea5a712e434b5089a1123cc2094c129024e384215cc2a505fe0ae2968d13303ca084c12b52cf86be1b5292ac5672449450e26291428aa718d42a9512f812244ba632c4c518c948b62d99254a26716cc9164d6f8b9244ca5cdc5b31add1a762e28b9a8187030c34e51a3874e43da876c5c72345101607790ec8807101433a8402a59b00fc86051818c4e4602965c4b30d1d4b2602590a3021d4b1e01e805ea58b012c1b752c383ca14ca5b1cb630c9d33fe13d8cfea5834b0465185bb18654b062d885b518694afe26990baa39b01cc03891cca57b0c0c6d952bb80e201dc20452b982360b4295bc0d3012d4ad628e83590a814ace25884bd11094ac60d18312a55f444c0ca819b02e9468e28f81ed0a854526059914898fb064486b4c4ba346312c63e520f8c96483a7c9c17902ea04047c951b7842a32b2564cac915b10f0626c91b707813ee61ac844b08c93d6e3238f5a9f2701cc0144e9b832a1a7c0e24d379a6e3ee474d823d1f25473605780b523994a8686b81749a8301dc9504a71860a0c0c538449b89b2004c6a0849aa55b03840e252ab80820182954c0b108710a7e34f829ea54f0bdc6d951b78ff246dc11984a08f2700dc3c952a583b208a2951c76316f5463e0ba817900e64a6c078918f0096004c950c33100514a7e13f822a9a831fe46a0529d8b42087294dc027004643fc94cd08700254a5e19e83caa52b0b44166819f024148866bb928524414a4e05884e8a5231a7c04b528f85060832397c2f106060c82165c72f05952c4e947904695ff2bfc589528f82020aaa575c30315d54926937924913852fbe2498beea51b0b44945c0f70c454a262a1851d0a3e0abc943c10100511d0e0238742a4df0c1418489d8a44b0a1410651dda4de472a589cb7306122c4a625c4d518c52ee68ee922518952c4618182f10d0a1c841774b0f962217745874bb197622ee2942c64b1eb54a0626590290052040c230527f83e6097293dc0911a9d2bc61818af0a4f313542698a3a8f83012c3e0527596ca0c245824aff860a0c0c57f5273898e32ba938c0f30c4549be0cb8172a25f13342875069a0d228526dfc303225932e620f8cb89b072d7c05d80871b0532e62dd8cb8978b44bc6df4bb9978a2ee25d8c48d176149ae246926aa4db18b467d5263891a498a5d8c483176149ae2418c3697db2fb4245847b17e92f1623d8bc4a4cf1a248625265891a125454e5263890630f21f6c3ed0ced498681690daa4bf191c2b54bed987e12045f6525d898e0d6c21790d108ce112c92e8671210e100292ec4c70a2205b48438402a4b7084c1db85aa870b0cbc1c252558a2e1692929c573194149462bf857b1429493e08592308887110c51d524d8c9215aa6bdc3411af53e163bc8f84a49705a428852478c720c142e8828d1b6549166d68682a487199c182833521b543363208689219931963448d528f930c143e4912c886710cc05d4bf7890631943d18bf6a06b132c2304d7f9afe40d2610c4b318414906323862320a71484829523fa34a00a291cc4d7158546c61a091b0a46f0d5423251c5804e07e2762c57b225e4712118c5d1046112de25b8a2c9a6b01343c042318af608c237bc6f70d5d08de0f286e68463170431382310d2e1a54762879b0d9e17fc117922c846308c43cd877921e634d411b922ca46703442fc826721bd48c616b82aa8dcf0b5c15445318dce14c26a8cd510f3145f616a87668d7b0c1418f4551860a17448be44dd8aa21af426e51eb85aa447e2c5907a8ddb023437647038e061b323b3c10b055508ee17b87671ac108c628b85ff046208ec88f922c95bb1a5c39991ea95b72b6c2d885b70b662b72917c4d309aa318289ad135245b145c2d3460185aa0aa20a3c1470c013316266810b198945de6bf85a4a2eb45d48bb522b8f960e22914c6271d89489e2728474a44b12445f652238d421cda910c44f208d487e07b8122a43b0a344f9521b851a27da909c64324230b5432f520f889e188a247c48f241d46be2e891ae891f121c2478a06a41f1234517520d876e) (ReplayFast.packedGroup 6 0x33626ebc5ed1cd5374e0178d329abf075c15741df83be077472c81e501b6037c06e8e5b04aa08bc6af83ab074a39a42a2888d136d357e0ee8e59045e399472984f7004e336c1c088d50a1226d26a6c3b300c534ce06580589a4f03442fd842a9a3308bc1494ce985863972668c38b0b392a3e15e8e5c80cb0e94032477f80da3792363c0cd030621fa0fdc1fb1cb2378437c86c90bc71b1c2f141fb8346337406d8e5302fe438c727409f813e15346f086f90d9207ec363c5a10b0b425c73141fb85fa05943cb8411082e10547328e671cc607ec0e78e5904fe2a3c8d58e53027237320fdc3370bee15342e6856d04c607ec3be81ff0b0a3734825904f0efe497a2c2c6f90d8e161486387d50de644dc3878297027233da43fc5f70a9a21fc036800b1cb21df413f822d044d21fe13180550d86437c0e481cf045a178472c475d8a9a000443f43e98a9a337472c81cf1bc21df488a822f0d4e395484c83e91cc22a0c3ae8dcc8f8f40ac72e40018002002c3e34ccd87a6426264ec4f108552ee61d58062972b0e045c3c47315ef19fc73342b582ca17d42fb8e651cb609e490a41b7856a0c6c0c081b695eb0e8c81e4087810e05e2247c48f17712bae15482ab15b301240874ab7970e12245ca46b18d623532539c30313b924a64948b0d06122db2494c30506062bda47eca7114e60c2453c48d588da11c486748cb9c1a04c478648bd96160c245b548b5826204dc09c8ec8915f22bc11c822f1ce122be73682331e29227e55b8ad89133047444bc64b08e922566758f049123224478383dd1cc922461f083d51cc5222e026837491130f5421385a1110b1d4493b83c4884f0f54213487f84e24a0a39dc5030e75205e181830515e9203640681b5035e238a406c9f9035a23b2401c30515d51fee17c82f112511fce8f689da8fb30bdc17c88fc8b5300640138372861b11248c84241999a41e20b2c165102e16a41868071003a0054039856d0fb2090445e85810aea21fc45a8dcb23de34cc1af810e8fb3205c68f88030b521f620b2c8030b52059440b8d1f0fb301c403981710fb21fec693882082cb16a418680710042005400f8165101a1fcc7c9810b098e227c24388ca901b059440b85a9061a01c400e801500e615b42ba880d021e34cc1208dcb091a2262120c8171a3e0902406c10b0fb1059607e8817061a189400e801502aa12d417a813f021e347c41d86990dbe0594440888500fa2032442cd1f0ff522062e2888090c701dc038807500e601f474e8e79077a04fc431488189920d9495d486f86be1efa42ec4c31939215e42e8855077a218a417c82f111212bc442482f896612e445745a9816a02bc0e281bd098e20bc085830d0b52215c2bd848d113d215e24688968b5302d405781bd038a131c417810b1102215c18685a9091a21ba440c0b7016a01dc03880210b8a41fc189929909fd16a605a80af038a06f4263882f021616a468f81a7061a20ec17886250cd21bcc39745a98b520c3242bd2b3112a12cc44045a9891a215a120c1e5061a18944098821104e200c3fd82151abe1604179880922a220341de8241096617dc2d44817902e3464186c30d1055128e1de85b522ee128a186c8d5016a00842b6889107060e24164867309ca0c343d1844908be0d7c445430d802a00742b688d5004222441c482c915c6043c05a80af038645ac16a830c91232354448856d00424214571c6732399224601088910702190446a80b5003a15b45718449244e334408f4ae38ada2b8c668c2d520f52b8e05a8015003a043c05788d503860c32448c37d11aa2242186c0b7016a0c340388073100e1f644228d169123190405b80b5015e01c403a856d0cb24cfc18984e70ce2224246cc23904663ba246ac0210ada20ac9688381219a0e22469c5c92089233e2de8ce891873db40968f20908b0c0c42248c18c8a02dc057807100ea0b541508e1b0cb522461508259015e02dc150880710061fec4488826917302dc05a83129167384c4598dd3045e375a459c23304723852448c30300ea0a3466888b91fa5223672a85291cc1222e2f2888d1166222c2b78890916701dc45988cb11b2406445e48b38ade23044678ae31165223646a88c311a622d4571888c908b0c144224e1b8ce20962709cdd51c2608f470d533f816e17aa1b4c5c506d1469e2e285409d1713241b28e8b0d3932f62da84c10d2d31e6205840706820edc65e4c21a34e308463c51318b8e0dac898533d84b6035c04a498b9316265425a8c78a48b0c0c922872ea6770bec25d8696a673098c0ff53378a2a34a25b1c63316c531262498c4885c3034417053358c920b4a8c1ccc72306373a8b4c2f105fe408418f821322d14cce17890488a5f0a2c297533180960aba997c33d210d4cb693880288f0700643c1409b8086026a995c2f7063d4ca62e381f31b954c9e2e38542a64b036c0df532389920d9422f5321a50a00a298fc66d04ae126a95bc4c70295365e26586d086970ca41e28d97069500ee01d92b6a63b011465a4331a5320cc400953179a86130c6f8c04b08bd1c462e885a68d634c5c3888df083cf1bc435881e6a63717142a4531989961192854c56f0bae18d48544a8580ea0a04542531782be37c298ac61b05994c4e05f8058a6230a041154f3b8992119a746c50701c6142a73fc629097e)) (q (ReplayFast.packedGroup 6 0x10fa3d4c2791cbe338c3aec0e701d22e1c09045e3a1ae39422c1c0e90d561a6c353805102ca02ec93482850506396c7358e5f01922ba4183809e87d300840b28e690ab20e9c1c1420f85062a3c105420386fa178a0a4ce5f19ba3962002d2d9000a07f2073c0e701eb393c5ca8ce31b99039e1f480e7004a03d4728806b04061ea41078e6b04f60a1c14082851cb6397c72c8e5701920b9c02a85832032399c8438e630292104c88646c1838a394a2c1c20f1cd603dc66d8564841f080c1078e5b04ea09dc72c8e570b061bc4360854b1bc11b06101820f1cb603d413c8e5f004a0e2484e8af68b0703d47288203041e396c13c8e5f04ea396417382771cae073c1f4802522de3c52107c0f7004a008c66d85831cae15a41c4811b041d160e06487a9040603d4728806b07d200942c18e67082e1d746e6881d0a9615343608382903b1a1c72980550192207434d80b31dae1dfc72a8e5904fe397c39585f70d82053a3aec7a901ea394403583e901ee009466d86cb071642341cf8e688d974a0c1dc875d0a9600c473486bf8f7639822c1c0c907d2009400b802310fe104420a8fc51cca398c2a5847307024b6c6f28ee3071639846e68e690bee2a0c36586ab0d361afc1498cfd0b0521fe02a80c90f52080c07a8e5100d603dc1f48025002e207434d887f1cbe3ba46e686871ca61cac2fb85f91cd21e347324ee98f5203d4728806b07d2009423983890702152c1c5928290ff0324059887f1cd22ee477447a9840602cc07a8e5101ee009400e80a9031205f40c38e671ca6397c3d486871cd63ba66e680e919b602642398e690aba0e22101c20322ba398a101c0e91dd2397c101811b062d080e2f58e6b082a007407480bb017a3ba472f8f071cae03d472883e9004a0e242a5820300d6062410082b3062d3ba677480f719b615942f68ee8a03311cc1c44ee9803a03a477480bd01753f1607a8417082a399c731909d25e13ba673580f51ca2061c7838e5700aa0fa40128023045639640e782e71dd23c5611085a1210e398a774c06b07d245bc77491fc9e0f33a478345698ac615a43114f078046082a1f4cf0704be008c1058f071e2a39ac13983e89e2b3c1c12f80230ace0832783c25f1cae09c42f58e6a9e0b338c8758e5c9b4b0e2c278840f0f2e1b146d247c7831a06240c78e4f1ca21f1c72f4ccd81d20482593c05109e2103c3cb86fd0e9e0f446668b26910b104420c8e6311222c9c2d08329110939b60c18e6c9dc70e9c1c04e15882209cc8ad4dd79cbe062c72781871ca203d407490d69b4b33342124b278f2e10647318891081a1092446c0e904f6384c00a8165164e39a237cc27b017506ae136929c8333037c031417b81d2097c1338e131cb503a637c8dcd01d20e2c44640e99b4a3994074840f1cce068472781971c2903a60748e5302f6397c0cf812f1c9d05ee0748e53025e393c0d081991ccd03a66d28e650f2e375c0d58e5702f603a40c881951b9a394472f806b04de4a0a3cbc0cb019e1e5a6ebc54b0356395c05c86f91b9a3b8c1d58e690a9a375a771c0b10d933b8c1c1419983321b247354da58df237341d486f91b9a223605880628ebb09c43ae44f3873a13ca064c0cd01921e5e72986871b99027e133809e852f415c73041ab835633a414b41ab9b4e06aa1f4ca8f1cbd06ae0d58e6b07d237320d5d2550162006402d81ab1b9a1b0e0968e4e8357075c0ee8e590162394c0c881951ca2397c173800f035513ce20783b88357396472a8e5b04aa08bc4d34199816202e437c8dcd0d0e394c02d812f0032393c72e81991cae0b0c10541998df237343438e53025e393c0cc8e5100d605c4058805b007e3954020817b04de072c3cb8e69111a13cc36181ab11de47bc47844f38df2373405886871ca604bc72781991ca21e5c734805500d6018c1c584f302f6152c1d48e651f8a418472d479782722ee46e646f999c604e40c98e5287d30fa40968e4f0d93067c72f81a115ed0fa672981951cbe065c57b42978172357c105409f8bee0a5a04cc1650176337412f828304f2396472b8e5b00da073c04c81ff0192369437c809f0d920e743cb8e650b420fa47314da79c9e2e563438e1482b703840ad46c1875639a2343c6871cd203a406d86c11cce065c0b280bb050a39ac9348e5b0bee4b7472c82e91caa095411789bc8d832e543604d0f87523b8c8274b9581d2357c92a46c19cd603a4360885f8cfe397a074ce570d0e39a406d80e91cd6217c72d81d500c6016c72a838b0082223497785f5118f0ea4732485f8d0e39a42fb80db00c60ba41c583a50d97395444692ee81d3395c3438e6901b61b2c72d80e91cb2018c17483a91caa0954732822f0bf626f2365c27b01b60a82360ce5d05060af46d390768d0f0eac6b540e981b601d446382811cbe02ec0ad826f032e06447278e67056e03a442f86cb0d0e3a1c360409982ca153404c8e6a8d830ba472a45e3850a39ac05c867f040713a473341179cd617e420880d10a96097c234837d172a393c029818b001a395c13e8e591a1e1b042f1400d8316014c15b800922b644ec89b800d04050026004800b022d2e561bf8b949dd310542c24ec9839a09a40ff4e79823e393a738c4731ccd39b620790749c37036c70ac12f1ca5384e06e80ba9c1b060413286fc9bcb0cdc8254cd98666) (q (ReplayFast.packedGroup 6 0x416c82b407b8566039c07481131cf100be017807b1cca02b413e8e59050a39ac0548dcd039a4b7c2af8e61197e083c73141cd805e02b41428e6b001e01ec73285f901523734734839d142900be05682851cd6003c03d8e650bf2104413e8e5900da0a0c72f825f016e03240548dcd071600bc72a81d7039a39a40ef8e6704062e520efc0a91b9a0144073818f09e61bf4015874f03bd07360548dcd0abe07fc5ca8e6680f702b400782e1050a39ac0e6825f04fa39641418e5f01523734073807b05261c2c3958e5d1ca6085c671429380da03240548dcd00a203a437e8e0d031e394c8288e6680f7097c1428e6b04fa39641418e5f052602a46e684171cce0e9c1d08e691cc22a0c35386ab0d361cac72985010f62055403d90ef1ca10a4e0548dcd01920e2c2d08e63209a398401880590d561a6c0e69145052507362fb83a71cd100be0368051005e08bc0e680590d4e1aac37d869b0fa647c415a82910602174c37e42e1815a09f472c82851cd6003c06480a91b9a0b8473485f70636395438682b50b421c3c73186a9209a2a0c730431b801e02b41428e6b05c239a42fb80a91b9a039c0eb831b198239841cb8a148637075c00780a91b9a02b412f80b701ce398c2c18a831cc20134197802885c302b413e8e59050a39ac0078cdb0abe32dc1c18cbf0676398c2d082e1241e42b2170ce590516395412a822f137502b607480ad1cd2059405d42b584c23462056c55f19f9003e0548dcd1cb602b4734800f1cae09dc2af86c284f7397c0d5c2b71cf1003e72d80e9223206ac7328e5b001e02b473480e91cb2378489b827b0176396403b881b056a398a13dce5900da1e5c0548dcd00a209ec13c8e6b1cbe375c70a42b58ab239ac2d088208357396c07480ad1cd20ad472b91191cb2073c1d3843f103a156c73591a3001e0a6c972822d05c21bc48b781ab0b090b8614d8cdb1d92395465781f30b310ad613b855f1af909c61d68ea282f71684389400f8a9602b4734817b197e003c73291a320ae0a6c40e850e801f445c007426d87363272007c0ad1cd2003c735854b02f632fc73180a91b9a396435f820f8b42106420a8031072222441a585270b2505ee1c5817b1cae02b4734800f1cd609c407483a7074639947309119041e3964733806d03fd083e07491191cb202a46e6854b041e2bdc978420f9cca03a444284eb09ee1b020ffc3a31cc20e2c0548dcd0f8e2c9a0bdc54b01d209dc6be40ad815a39ac0b280a91b9a03a43d480ba829f433c10640ad82ca03a437c40a9876239a40548e6b111a396c05680df1cca17ec0a787550d36353470d8e4e829f053c1d88e69015239ac4468e5b015a037c73285fb01921a1c729817b07060e241c58e1b0e5a07ee7388e4e829f0ec473480a91cd6223472d80ad01be39942fd80c902ca039c2a585671cae098c0a7870f0e2a44dc36281ff0392072c72a803f03bf00a40bdc32f066e3984731838f084d053e0548e6b111a396c1d88e69015a037c73285fb1b3502b60548e6b111a396c1d88e6902ca1a1c72980e90176097c1428281050e395c72c8e5f039e02b42a581ff226e1c3c853872b1caa17ec463814e815b1a1c72980a91cd60a1c72f818105023964036888d1cb60ec473482851cae015412f80c9015a39942fd872b0e1e1c2c89b86fd0cfa103420782b71cc6399c7278337203102a61d88e6902ca039c054854b0a9a395c68a8e59015a39943cb84110bea05ec72a803f03ae1e9401480b3064e0cbc19b86c91cc2398c1c5888882f70ec473480a90a9a395c2a5817b0166077c106417b876239a4054854b015a39942fa84110f2e153472b8d151cb209b40b286871ca603a4364838b09ee10ac3aa869b24d2346472d40ad81be343a054c3b11cd2059407480a91cae02b472d80dd24d102b60548e571abe1a1c729820f1cbe060418d91b51cca10441d88e690bee3994412882305c102a60548e6710be105c1d88e6902ca1a1c72980e90d8e396c13c8e1281530ec4734816502f61a1c72980e9015a02a40c0817d1cbe394415a81fa815b0ec4734816502f602b472d80c90bee1d746cdcd4d1b4d1d7602a83b11cd20594073870f0e1644dc57481ff1b36398c0e48e55066e00fc01440ad876239a40b2817b01d2037488c8e131cb209e472f80ad056e1d7472740ad815a3784378916f039e0c0c8f8822d053502b607380e9015a178a6a6c6871ca6039c3958e5f21e239721d8c3b11b4d0ece1d98198999b039c66643b199b60eac79a806108de006c846404180820ec264ec0590d5a1b1464e46c38d8633f60748d7c972b03a45ca82770d8635f25cace5b172a2bdc1c44b9587361e5c0138327065e0cdc7308e63081a34549128e591cd617e444446c3a16e03847298e5d05861b0a002c26301ce03a43549137000a338c159811e95eb0cbc0648d27085639a42fc8af51cd52e1e3568cbf25e236947338af788e6338a43fc3950d7d156e2ad85591cd1156e1448e691cba21fc72d8d4d1b9a156c3bdc1391ca5156e0648af7170e3964353877b1cae0a142ad4b878d0e373407180e701d2336c5c3805919c600ac018802f05ba04847308e55058e0eb429e8dfd0f412e1e1ca8a8f1cc11dee07391151bc219f42a582b305ba393c15b877b1cbd2bde0748a84951f0cbc57a487f84f61ef240ec43b098a) (ReplayFast.packedGroup 6 0x30fe2de91fa9873038c03d434b8aee0d2a5c0c63717011c462d88710980716e485440578822015a600c39d1ba52ff6086920697f7092c85e4bed899248da1e0d11107812fa60169312972b1a248a143c582da0f125c3c06926012df622493169693425c88e8012964f16cc89a4af7882248ca57ac5b1192d2ba624991d095071cb45f64927898a354a1f1c4b907c523e628e91b89197012486048c7898a144433884009187066c66e428185022d12457c4c302131a2428341038212040c829488d898a1714217835d0801222619790f8910b06bc0da894c90ff0bfc31f485f89aa1e82412c1d92621208e26587be8e8b175c3a248218eea0ed23d0c1b10f41207610381e28c7f0a9431f481b99ca193a3e9c1ad0e5d1f1e31291288f6f0bec2de868e8f630be434747a98e2a332a3d0d0e91b5a45323cbce8d0876141a3bfc77f19421774651477f8ba2175c64f41e79186389a01ac1cb047a00d40f3477b8596047a3bbc643252e188a3aec52304551d562dc85d11f0a2e6a3a2cd510bf91cb624a872b890612345f4469b8d3622bc73741df8966077a38ac50723b6142a386c51b23211c2e16782d10506053a37dc30f1f91058609f82f5035a0bfc0b08b4926091be689e87768deb0ef46bf85a4856b145415a46d788922f6c22f86d380961d1a365c303238d1b2625e91848d8f0a9c16846c386ba4c6a360c897023633ca35fc6bf11f60bc447c46bf85ee0bcc49346b585f60be454846ab85f60bd454346a79c7a0f6c71d45859aae3cba1a2c585068a288234dc079115e3c4c11e8f188d0f1f2c1c0467d8032008c08745e381661eda1a2c3450b0a0d0c50745d380961e822c2cc030689160e84384028aff1744899455b8826337a2a6c049008a05da0e1c0af016a070a279c0f322ad109e2d38d2b05d5105e2a0851d23910fce66b923e87d32dc40f98116878f010c8b243c581aa0f0e021809487734a6431143b195e22c1a1d6c3ad0ade15dc50743ad942215f452e434b8ae62982002c005192a0d2c2bf857919250d2e64a8c9b0a4e32549294327804e08a218dc023002e07e2180c03f00c10b86526851714910ad61a48f30854719cc205429783e20a4e08382ae850f0aa465481f1023600a2142cfe71f7a0b9c7a8427d851a4caa11ccf97047212342498c3884f71234624402b80563a9c749822f1d4108e67cb823918d9071e21781c684733e5c2448c3e8443088480e85f71fb508862fa85f91fb9085e62e84d518ed083e9178c7a84070644992420184023b3409b8df2840304c40958de683ff02e410641fd8a3a1f2c197866d0a8d07ee2e4843a83bf0ef415184a6839b1bd446541ab88924c8a0a4c101195505162d891d682830d6c79d41178b8e151a089c6190c362e3207ac341076e44ba074c215054a0c2417982ea81cf0abc1a092c281930bdc8c040ad83e2043415740ab8812036404940a98b9249ea04fc40f031e1bf203dc2871a0100c61f98d94805f03c49714007881e03141ed849f028a1b5c36980ab0d6a0f0c0038080805700ac7dd82391f3100ae11e82331f29003e3398178800b2fec6008bfd180d000607a80010152373400280e10ef500160548dcd000a0e6c0158e64800b33342398e670152373472d800f1cae000405e80050ea600ac732840f09e210942158af51a4e33ac2fc8e611cd2398c73580990ab22e1a015c0a91b9a0004071877a801f039c0748ce9023d00060548dcd19c633340008e5f01523c146e640018002062c0c781fa800301ec732802b001e00bc72b82630152373406480e701d202b472c80011cc200c41c8809907721a9c005911503fa0acc66e827a800302b472c807500f63994015800f005e395c13180a91b9a032402880e9065e027c8ad806f1cc6337405d8e5f050239ac089854b022e33440004113805e395c3dd88190a9a39a204fc0ad1cb201d403d8e65001e03a404f838319ba02ec1c08e5f0502045a056c07b1cca00ac007802f1cae098c0548dcd01920144036877f22b6152c35480991cc20cbc1c1809f81523734007802f1cae0e2c002409980620e44699407b8056003c0178e5704c602a46e680c900a203a403d855b02ca02ec1408e5900da02648ad877f0d52152c5418296813301ec074855b02ca02ec143811280f700bc72b80e90132044c66e8e59013e1d1489b807b0cf9027e056809f0a960e0c19390971cc639ac07480990226337472c85a100562df41e2409fa12e398c73580e9015a02640898cdd1cb216840178e57039e00ac007826301ce3784378916f24ee088421d83d3078e05042f14099a12e398c037802b001e00bc72b8263019203a404c877f013e052204cc00f005e395c13180c9212e398c03780a91b9a00ac73586cb013239a42a5887e813f00ac007802f1cae098c06480e701d2080415981aa8133425c731806f1cd600ac007802f1cae098c0548dcd01920144074854d0132397c0898ae904020c14385809e8227397c074818b031e06047278e671ca611cc28084e6815b425c731806f1cd600ac007802f1cae098c0548dcd019203a41c583a7000a1b2c734870f0132027c1838e5e805702a46e68ce301523734007802f1cae039c0748cdb023e0484159846f08e6399c2078417082639947358e630ab60fa489f839f0502396433e91150d4e4b64541802b1cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ca45f7900d0a3619342b6848f061a19b43378541217640c495a836507960a6c009929107811f0628d86490a8647bc33685c50f820aba875c6490d0d0dae28d836b20cd42f67ee8caaa063005c1b590bd0ada4ad40b285410c42187430c9030a1bf112444c5077a0ee004a869c4750346489a867d2f10805431e0d6894a8e9b066c3a650c1a2e6096285fc64b089241e285ec1650ada15242a1836b16e142ee18092ab0a9142de0779046984f411c28e9220984b147c7ee4b7982420b3a147c28f24e12ab68ba8c25155a309c2ee85190b4e08545bc4c3b8906123461d490985ee0be448450a9851e4a12853c351250141662df92d28d7f1afc82c82f505f629e284ed19b18e9422684c8012a0ff12cc4b744e78162139a83cc6230cde1182497c2f9125d41de03f83c0a0c70d8483183b4a0eb37c40145067a0523352831c03d08c5418617c8cbca0bf09fc3ae505b857e481409045218c4214842308fdd821a3f7282cc2f90d7d41462308d75043e33526f8cdf108c1413e33a8510a0972df41b88cd0a063232c232500d8c9a1aec806864d06fa3792815c49314b14036806857b2033120c521501581e20542806c64d0d7619346f28fdb86fa3f6a7f9c48d14612d265a4856a9fd7120c6384fdd820a00a27edc483147d3f166638a5e9f77124c5294f9981de0b427cbc91509822c527cac2f91cfd2f86227924092b340a4734495397c2254c4ac42ed85ea0c2495f84d3027e0bb43e647a98892130c3d44f89868233423d4c7a91a853e1617d91809ecb024426681749a8f04fc25a8d468aff08542bf4beb8d164112297c5d10a5d2c5e2468b16953b3d5c1878de50b320b5c7f346bd97d62e7c54e828d0d793d5e4018b0110060c245b04d298c4e34a2799c4bb1af93cc602690288ebf1d7c2544f2f8892490278cc95f0926256a5f0c4b509822f824a9c4b312a53c5678a84c109762f8a78ac95b0972254a764c465055e3ac6226844b03e207ac01447fb8ff63b245b04ead832604926e8c4cb08c2113463e4d739ae637441ed83d51d5937467f583e11d5d1a9e3538dd107aa0f846ed4d739d623fcc1ee8fec98fb31f40bb4771996a1442268c4d10ee12ffe0858b4b23a641b40268d7297e32ffc2418bf09e27095c3dc825a8acb15941c14f07923a4bd2782c29b1f953ba611e89aa9dcb19f41574ee385f206b419240a18142284a76bc08f04b53b362d985b918091f663ec893d05f62a22764c2f105ea24f2753c5c90122096a297c6a10b7214bc2ff4ea38c6635f2750d10f04b132ee1de8cba9d27036421d4e81a02a403424f8f569cf301141574e7183ca39be07e82ae9cd70a344d54d2b9d22488c61f4bf59a562fd263ecc7d02f139a61aa871c9ccf041c9434e6581c2445a731c2072499398607781209bb34a2c09046a78d4e376272fc5bf2595397670581311e151a6e45981310d35207e2e3881e9cb7024472cc5c904b9395e2e392729cab16fc28a90889ca7190432e4e518986141a171c4b505c5393e28a856f0a59386e17982f5121d38563bf90089c270d748d34cc38b1a0d7c32c86710ce6330a1efc3df0bf935662dd8d589c1b147c0eb854299772e6c65d922c9bfb47e412a4df3930e135c4bf4de780e644aa6f2cde524a2419c5304de594de418c50b4de186e60dbc2e28dca96872d0c1804ddf80d201bc7404c4fa5261422206c6270c52313a041c40d07b610948f280829baf01b4034806f1d3908e632682389ba70a3446e4d9b8986119a6abd02908c90fb6907932087d70fac1f64d03890e28da5a1cb431b3600fc02d80b30f4a0aac1be8da496874bdc01f805b01661e948f58b42867b0cf466b4b43807e016c05780b30f4a4bdc5a182e9224a192406f80b103ae340a650c6211941340e2b1837b06fa0ee4814823920be14222c2cd570b0a39d41f08f3296874bdc01f805b01661e9432480af03ae158c1bd82cf1a062d0c1554dcd8b92071a4b0c96112d611e44b14dad860a0be439e4da794de26fc1468a02885710442fc842a9b4b03bc67c81209b370b0c97b481b8a22065c283422f8c9e1eb4879881b045e169a10ec4b92319073e0e78269043935fe2c6916a9afb18948ec4d5f80ea434a6a9c0b1087d0f7e1ef83d50b492d0e01e932c96572cac23d848d16852cae5958483166d236646c80009a9b46ec0b84d33a1fe05c2695c46917de11f45fc4335866a44b25facbef17ea12446364d19833a2b7e8ae90d695672acc61585c315bd2ace2e085bf1565343e2e085bf1359340699186210d391a1631a84d30d0933f631385b905c51a4610982ee85db1a3434882ed0c2640c23d3c7a716f533ce00a930e99c70c0c6714ceb8a36045a44cc4df11312556246849512a933a66f481311d9d33960978dde99c70c848f0873099bf17442d88d2c99b7046c07d49138a16064c66647e9860a42fa26ec9130fd1104e035849f08261372489c3030612244a20ac415227533462248cca999b3a340de850a8f7715543dd4cc1889241646654cb7897645b2651c2ff0e79328607d9052993f0a8412a4c9d8362453264bc1b50e5d32560d8872e981b3b940948f108beb17d47b285f71f1117d62fd85f51ed52f7e64a8c0d09222f7a64ac48b09122f8a5dacbb50bba2eda649d14b17a131762a383a30a8522164428bd1035a2652624c3092175) (ReplayFast.packedGroup 6 0x2ecc246849312e20be40d6857116c70c145b1495b892612542418bb50c6615c43128bcd05fe193c3d68b8103e634048e38be320c2256a5c0c6330c9e1ed43798b812302256a5c0c63317022e2c3d191671d4612b460f91990f7d2e063268665046e2e025e6c493092a120c3198571177a2e848e38c4d1799471e0f9835f07d131363d18bab0b6a34fa5dac64d165e2a963198bb50ae2123432787ab205a193492791b9154a31328dcc5710c6616cc69fc517207e07948c642378a2e08dc81f4bb58c9a493c24689f296cb15c45b28d3f06fa2ed238bc5b50f8d0bfe319864f0f561c5c17882a505fe0aec0978b62a3572ef44378ba09f133e2467d51a394be16e4535519d835e2a428cdc1ad1ac1464628d830c864706b44a741a983520c8a8c7c3011aea0aba732ce5b1cca3a9a8c6c64d0dcd4586241892ea26708542ee9132933b46044ce428f851e043a3d8c5b10f61437e89a8ea29d17347c2e38e8a9f0b07941a08b9e9d174824944483b951a250c5df8f85096a2eea34ec83b15621a746128e8a929f253c0da899687d335c405683e8a17b347c2e392b521da42f24c8c991035a45845e6509f8672117a215c64d15390296068842a8013029400443699a820da2395cd450e55301686f8c04954735145514e638a46398a806c19b2209393e2dc8e4e822716340894ddf8cde463a6a0c51d2019324e0358dde881b18942064bed88962fb237ac66d09470974136c59f04b5032e065826c882f16c46a0426f8b6a1bd2051c5c5082d00260518008801b09bc00641b7819a06da003c189000d09ae25984a283a709ac0e943e99a3e0fa2589cb1305512e7e753925b225d2dbe44285b3132206b48b08c92932325240da8990925f427c4978b6e9517123424a8b9e94ff29fc54582f316c929fe17b82f114fd25364a6848323191ad635a8946a31b2a3417d894296d7251c17a8b6a96df427c5b3494d85ee0be42418902926f24dc5b782f51299461630d8686926f0be4178893692d325a45949181835a4532895c62d0c9a44ac5959263154a2ec28bbc04b06e945ce398852f0f6545be311833308b64b128b6d06d199545962248d4316fa04149204d57854e355a61bc5d1164d25b64b684b5186d456e7518b4ea28b0a348f6506d86c20d447ee902920d944562b887c69fe723a417d89ae9fb7493c7f945798af224d417c8b6c9703264417c8bcc8af30bc417a89488aeb17445c04571a28a15e42ba857b1fb615c22bad1150ae930262418c08a2af04148a5c44b208d15d62bc912506fa15d2395c10b16964c640fb872aa28f235c57e88d0a28b45148a391158af20d7c88a81ef03ee0594814856d171b0d7c2318b8d0a3a3f728a3c5750af20df489551458c9a1aec2bc837d2031450e2468a36a27f123459a513da43a26ba549c493152525868388961098212d4605513ba276239c25988eaa277130483fc4b514392586838907f12c144d647784c11441351e17a8d46967b120c59e50c189062d0285dcf210262389a852cfdd055d319e8af909c965f0b5c6d54a93891a2cba10bc21709a6319a484c9091526252256cce67055512e625c84bb09822c8a10ec21d143e12ec47349178552245c1554a2589062e2a48bc31b15b112e648b84b9123d23ce83890a48b03289426088f28af316042bc4fb991e213045114be5a182095a2c0c2390c9a15b424a858126522a72395c1ef205116063958581092a08e43268a9d02ca2a8e265810b1f722d2c230844d208d1cae2b68581092a08e43268a9d0e56254c24a87d9154627a43128695233a12544d58a1301d2276a551c49521752a6e5f28a9b0b6a2a8a5f2c5b70b862f92886c483141143ae2e481428e57146c3954c0589be1ea2549c2fb152516062468a07091a160451b4aa5860a331a4f4c9e9180a16dc55250bb847227124f4c5b10b7a2a8a176ca5713d223cc1768a4ca0cf414c2b5505183e61522827c359250140361ab91a69bb3096c12b80d70785345668a910c9b9749c40874bfd80522dc490747c185ee0bc44d3472b86ca469a250c671209d08e6806823909421cac3e0857906be332c22583889693479c288843522811f06806823909421cac28d81650ada1f043368bfd20ce081c6ec47c1a01a15b496792b507011cae261900d0ada192c43784490af24c8c665851b19aa36540099051057a2d22250c4a10aeb12342ba44a189424034336872b0ada146c0b287c1244243aa250c4a10e570df489244a1a01a15b46e581650a364ca485d84a1244244ac2c0872aa25728dc23c8a4289434a94250912b0b0226ac509821513b544ae8a389bca25317445cb4575946615d451b4683998e2e5c3414dd98a3619246ec5125891a445e2418a2aa1b3123424a8a06a14b286426088e89a070a9c231427b8b8e49fa11cc2390af240340b2856d04f60d7c08990d91a06445c9154d038a8a152431090a484f7340c2ba827a9a07340c52c5117994e43640828c26a22b05942b68545055e309628e8c24a21b083413b8256a1f3038414e484f84ee213a813d027137940c6059843c8af315e432690688af316042bc8a66847340348188239259e19b42b6851b06fa192487c8dd99bb215aa87cd031201a08e41af856d0a361514967866d02ca081c0fb9066847340c41be82389bb3192491e911d1bb24cd2818c56d201a)) (q (ReplayFast.packedGroup 6 0x25ce2a28971855e147c28e8e6692d313545064963980e2f9c2108bf892bb132c266836c825304a46fc495b8ae2285a4a9ca17092628324a6c2fb0f8d0b8e47a8625149e0b8c4f546d1821a1b42491cbf517de248a4a4c1311e2d251672985929287012c6e5493f80960dca49ec53d12690bb617689d2926b47141b9440b88164262498c0250036043a0dfd257037d168670e8e430b4238ea495c1ef03ee355a476c8ed12560e741c78e28925738c41c88fee924712442408c6c856335d418082b092430d9421b420fa45e083a48fcfdd0555246e51483bd14a1245625f84b1131d242620e8c34841f31ac26b820e92070aa4155804920e523b67fb8e2d072e3fb2442c4c325a20e8c3df485d988a12d44bc483b982212d44b147fb890630523f2c7e5098212cc49847e596ee12d4495462f8c5e2ea425a893e8fb323ac25888e88e2f1de48798b9b241a48b235ec8ed096a291a308c493091a2eca065c40f019517ce03a80711a4914b63bc85f30a5a184422c468180ea01c412d46338a2e33ec7c28dce8c5f130425989448c2b02cc11544b9879e248c12e44978a2e14b48d8861486d33504823836885ff366c836823783d60aba074c0e9046e120c24a848d09262cfc58e8b3316a61e8c2618cd106fa2ca4437834116b63b1c5ac423781d215c424682ff046e2edc4bb81ad05f22d8a11bc2ff046e124c24a80e90c6615c424b864f0f6a1bcc25c862f23022572317ccd10682130c31985710c9e1ed437987a306fa21bc4b4899d1d8e46044cd44b98c6615c432787b50de622148a68994892f03a45d28bd10f460df42618cd1175e2f644378341092d0bfe0748571091a1fec5db82ff1709125e7638bd6846f123424180e90c6615c43268bc1187a193c3da86f3249e46044c140e981d215c43268495091a1af411b8b2b160a2c5c340891905f21f1c1be8497166108de35e8493092a120c0748571046e1f643f281ab0972130c43789151f2e2c5417c8716897306ac48f8b1909722c8c17c85b50c5d1f96241891b05f22ce425a90c10b621f1a3eccb0716022c2c3d8c4c310dd08de35e8493092a120c07485710f621f6411b8cd106821f949368b1a8fcb33441a086250f4618b43278cfb0f5a24848308b24846f2d3c48f8b19046e16cc17c84ad0c5f35f4317837d16a11f66241891b0fb212d459c47d985f22cf43dbc5b30f8d1ec65838b0116162c3466887a306fa0d045818b0f19762c2235ec48d0ff61af2340c5b1227d125e39887ab205a1eb487985dd22f21a04861849716591af607489c6846f2d3c59d8b190b660df43df8d7b16a103a62b8823701d21af43d886330c9e1ed4379848d0f6e15c4319864f0f6a1bcc3d5902d060a358466381ad12f11ede246918112011af6246849501d208dc31985710f62193c3d587b5205a1bcc3db87d905ee1af42b887b1046e03a424686330c9e1eac816849305fe2e0c2638aa50f6e1f642db82f71afa19343f285c506ba4aec16b837916251f9686d85dd06fa303a3ecd26521b617741be8ab88f6f03a42b886330c9e1eac816912a8f63123407489f288572204680932306ca455c79d40e9846e18cc2b8864d09061254249842b01d20bfc3db84c30f6206ac4378a9b249e1f644a98d7c8f6308dc241849501d215c4319864f0f6a1bcc32687b1153e493c4ab81ad1d222fca3d8c23709061254249842b01d215c417f87b70c66193c3da86f30eb2189442e835f199603cc22587fb129a1ec42db8d7d0fca06b425a8e9118c11f963f2897d208e4b2c68089628f632b044818ac7096a1ec23fdc64d249d1ede2b88b8b03562aac5ba835f10de208c2568ea305f20bdc48346b5907625fa074c42b0926125424182370c6615c435a84c30f6e21bc544864f0f5a1a340748b608f6f18cc3268625151a2eec5e1864f0eb2493c4a184b50f6d1ad62b88a91235616dc25684cb0d6a35f2215c495046e18cc2b8864d0c4a193c3d68779249e24d43fd8cd106822e6c21589090f4645d489a86968ff7193492786330ae21fec32787b50de6120c11b91b9158a26040d68e9118e124d6326924f0c6615c43fd864f0f6a1bcc3d68493092a120c11b8935127a2a848cd8f18927b15c43d19175127a242460f915a927b18cc32787ad19f60d043df84ad01923a8c17c8906926b2b0c7dd897f019220ee25a8c588ff7124c24a8483046e18cc2b8864d0c4a193c3d6877921e61fec9278949107633441a08b9b12122e8c65e87a306fa2ab23fdcba1177a1e8c85c8bab0d6a32f44a34237846e193459742378ae224d4319864f0f6a1bcc3fd848d176a46042b8864d046e25ca49ac7fb091a19345458b6517611fee3268b2f092a10ac31985710ff6193c3da86f3230218cc2b8864f0f5a1de44ad8483176a24d449e8cd10f460d048b18b9b21bd24f62b8864d130208de2d98236926b18cc2b887fb0c9e1eb43bc82ff12b62ed449e8cd106822e6c49a493d8cca120c5da86330ae234fc4c047fb892a2ed431985710c4a193c3d6897103e634048e38b9d127a1fec65e4971892a10ac2b88633176a120c4ad89490c9e1eb43bc862516da32f44b88cd10f460d045cd8bac92e3120c3198bbf0b6625c25b6c5711292193c3d687790cca0bd44b88cd106822e6c5b649718ae2193411b8bbe9293250c7c4894892b7124c2468bb512b6) (ReplayFast.packedGroup 6 0x8e44968cd1068249b449b492d957a1234496426b89ae09aa5adc34908b12af631780e9157a08e43e3907f11cd2af655e84b3098223aa55ec0e90b7e263e11c87c68deb067c37a481d8a4620724b8c1f31d150fa60f983e892af112c73441138226330a13cd097002609e4958422f8b6e08ba3afc44921a5104e25a875e8313062420947e5819e39b237ad05b25d5148629185208d3b2a8c5ff426b888e09aa341c493170118be08b8c288c2b175c6ac45a782361c2a12ac04304a9150e10382d286df16c48d7429f892a120c4ab428fa262413a136c35f03fb16248f7414981ba097209ec49509062fca08bc13d1a3e012c4b881171d162d2c32680e92412052413685890c9207f41b7426d8c9a04f40258d1f12e2045c14f8e8a8293482468f8971022e052426680911cb6150c7538e651bbe05d413a82a107e602c481b42558c2a2ca2025c13d0096045c28f864d0a36186430e83e90b8e34541578b2f04aa169c16980ef021e010c136827a8097193409e82af0096171c147861d0c32146c5b2851f131e03bc0748d1504aa0b4c2d3c69f253e1ebc16d428f8c9a04f415793270b4e16246ba828f1a02116c0748d952106004c03f869f07860f02147c2af165e3b949648649051e1bd46598013253e01fc16d45a7827a4c9c326829f8746165a09ec13d169615c414f848d146a28dc4f991f3135d04f635f813d0ae21f643e3829f891a2af209ecd01027a0a7c28d91ef0b12151c33686710cea46445ad8bee853f1a7468085710d7e18b439887c70f561604816862f0d0504f68c6835f2556340409e86490a36365414f8bc2827b0d7c2b887310f5640b43d690f30d7e3404326829b0d3a165c2f287c71f72160428c85dd1a0e169c7d0813d1fbd18be31787e4978745bc157429f80260a7c24d4bbf948a11ec51c433d820207ac7338cd9067a44ba5dbca5b091228e2564c3331081274e4e991a28b3f01d40b28071159109562e3867d04aa167c6ec42558cfa09ec12a86158c2a0f0a147c5c50a36250c2a3425584ae09542e38043051d2ed603a8071015e02dc64f4bb3a6463404440914a975b10d46ba4ac980564b822a1c5c5175a150a561cac31591222e199888a839f45c40e74b8397062ec6522847d14b501f647b8a2900fa26fa5d7c2f9196d0ef66158c83077a32625d6d1390b2d21060ed8840975715348f44ba79a8a042c764836106a22e9611b80289747277424389e2911745dc44582ae931f471c2cb90bc92d72e8c4c784b312d52e8e26084b518392e862c49328944b124c5124b45844a2d147724443888a110a4bfc49312fd2e761a48e5497170aa40f5891e92ff120c4bf4ac38926120c5614b838926120c51e47d98fb212d425f8a2c886b479c21a805a9703120c6344b77885e0f2a5b9c10d1e5d025e63e809724052d865b0895105ea2dca562c28d15891e762de879c96eb361c20447038e061a3a5b6c0af00bd2cf62618b3d1ca1055e0ab8ed900012d9e1a08cca96cb347c5b84b63878a0f1c2884b6185f20bc449d44f3805213cc077847496b71e5c949843b16652d661ac8fdc96a723647734b518086043a4acc10d12b23f72317c3030c5d23fe2e088fe8da3193424a8bf08d9b0414086802906661b422a9c30b0d9a154a59ed2931665241e0da8906964b17f420c871690bb217425f84b1131924064808ab5897e12d455a4905a5e2100204bc047012d240648084b11209241e0d68906917b16fc3344817902e22f24cccb25167a06d44cc4b3f8c4e4cda59ecb2512a12c7e5d38b1f1b5a257a59dce7f0e652a7e17886970cd21ccc37791688f3b0bdc3ce4a9981220d3c6e64a87950e04e40978df4950f383c0988f0e825b04b47954129953e04a46f5408395322a1a01cd0011f3a401c75b8fc30072031469e808296731efc4914435886a1442599c81b037a1442598c4b1097e25f204bcc7d012e2cb605890d695330bcc17b8b72889f113c8bf4a87950e0bc454c4b2b98a6314258ecb1d1656326a578ceb7200e0f8480043b187620c245788b66965716e42df8c3496534cf412b458f8b1e001470a4915922a311c25a897a95df49d4181830515dd21a641f821510d1258e80f8962964b06bc0d68bd4964716e43e44b1d8b7616e46154b1ba05245b258cc4e90a112c5e7e18fd504663ada58ac12f1e412c4e344865c961f3d8c7c185f91ef92c363bf8ffa842f085c1074b0982723dda583c48d18111d1631a8744960b158c44a4217960a085c2b7915e960b085c2b7909c9607120c2498c1296034c3412a4ac7855207ac56c440b8cde19b40098331081522462cc88908d57386c355893a95832b041ca839b1fad2b06711838d1c4105fe88e8d5c82fb05f40bf83bf23760f5a55fc55f03c52ae686c8a1681d7425c201400781d6001a556c91b14d92aae3238c2e926b013449a4aa5865e4242550c49f1c8d2a7e6068133025a3b42545ca8b073e0e4c1cc8e3c912337941d745858b0a04ac4484a9b872a36ea548c35907052a361538ca4912b3d6c5f080289123224444a8f0295172a2c1ca838d1c952a2e720839b20211d1e5be874719a122ce015839f11652a26932848b157d274e2d985b114c126760128372883b267420e8423144d267652c841f143d266e9208382932b117c33a854692bb25741b68cf30f06042c5a58f3108c1))) (q (q (ReplayFast.packedGroup 6 0x1c3c01c81350001003e00783ab0601017600783ab1ae900e6066823d00ba06b4148400fa36a00e40a7800f034e0a8c803812f04723c9c6d28473200a142452d403989ce072c0a78085001e031c0d384190f2a40046d78eb715e22f3c6ba803d228204bc27b838d086a02bc79587dd0712342c16380ef005211cc96681c91a22142452b8f9d03d200e487a8a548f2b17ec11c8a6e89cf0e9495541cb83960b7c0ea82ae854704d477f41cb829e003c0d381cb026a3bd46ba91411b4a037c7e884f7075611cc7ea85090472296a10bc6710545072e0978f1a829f021400782d6810b031c09a812f1df63c846ba8cf921f636948a0864b0166037406f8fe30716367c1be83ab08e6342c7f3814f0109003e0078b15026a3bec6ba8da5075645aa042cfc91d563e9c7f285fb00d2072a007c217001e021221ac37d026a04bc7808da51e55003e18090cd0b16190406381a70cb22034153800e8397015413187e4810b072c2b682170c82031c0d386590ce61a24406800f010a05d20e5c2170a96031c0e5858b1a6235d40318d2d01ba0b0c1d9813500023bd401a8eea876704d477741cb842e152c0638eb71f3a072c7ea80351f6a253c09782c31e55072e16f8bce806b072c01a9338842f0b541d980c71a621e5497c82a7007a45040578b19086a3544321865509ce253c3ba8973042e04bc7944d519a622c641d586589633031c1d98795034e040467c867325411e560d38d2d123a05c21d9c80d0d12069c1d9865925a219146618d2d228233e406f8b18876720340d383b30a120eac6ba87951a5934fe09a8eea979f04d4780494b9296431c0d78bce9a7b04d409c8de89a63018c0308d750162005c08f8d2d825e04d4767494f827204d40978e371e024be47954323929e06bc1918bd29a5719c414d92192232096a692cd3108e9025e265903523a6113404b4d1580e201dc2034d079c5e127c7004cf3825e04c47084ce988da4232381c5b90e051b2631486c88d2718a43494ce586be1caa66dc30f0025254e238846d03b51e0e67992ff0f063362396c559070d0dae396836b141a254c32f847d0c8628224a9c36b141a11f450489531012352c55c8679089219cc22f84610b2637c495581cd01de3cba55cc489140d254e2c38a11142a175c2f28f78889f49c422790468e5b254c1b5cab91626285c886836b0e5a350c6ba81cd0ed649247b6436b942e1cb44048d4b04723ddc886844919a246941b585988e5b1cb455ccab90b2e41a47bb4ab9a1ba0e1a396cab90e5a285c589c64116252ae686e8ab89987048c09280170162016a45ac8b5198604ac09a8dee998722d46728de2886b131c21a4c2f996e0c3c30e861f05ae0e1c3208cc320f230ba661c30f00260edc6ba8002985f0abc18083bb185e3d5a65dc4cb0cae19dc5a5903523aa112c226804d06e20ffc63e425384a60a6a288c3fd0a2126c64d889f5051a290a12bc4a304ae035c3d74cb785ae0e1c320868699670a6c07281fa993f1a6c47e4c9b876e000a64ccce9190704dc0958df497eb05e45fa817698e34ab405c906498db04ac09b8df898a70d148014c51942a27bc19a8a10989b1a2481d499d802e26721d6c6270c5228c21a5c34b075a299a233c46308ce186c3398658985f122c5774c2b8ce2195c2a44c298b8a40e2586ca1513de34ac4d541918ce6003c0bb819125e5236e2f284e118962c32434c86911b5307e0b28077183b01d484988da982b016c5a1869f0599169e155804903de169c9104c138b221aec1d74259a226441c12c4c0f8b0e196a606c9b7051a29822fac5f51f0e3e3c2fc8f6884d729a4536851904d502ae0558436980f19140ff82ab020a2f8c1544bff980e2ffc6654c0980520fb48728bd08b4f188430e851d0b4d24b6269892c8b4f192c2d38028980f171c28f81ed0a8d2ffe310913120512fe60ed8bd497eb06449564bf38c964ae2135ca45145229441358a6c97e319145894b73a2a24bc444646158aee18525b4c51916d11d5681385bd0b6226ea25bc10516e50b463139058855b191415686790892197c33586730c461eec3df42ad8c8a0b420ffc2ad055607fc0f582a8882f105c51784b1148d105e25784b681eb1d5407a8416855b2f845ec82ad06362f8e94a8aa70f4a0b3c05c812097c30aa415581070202091494a4bd98cfa07fe0ff928f1f324a520ffc2cf059a07fc7304bd78b7217044de4b9d861628ca46cc00111b208f4778459d8ade16725adcd87079517762ee8dc48a6314c45ad49638c4e12f45ce46f98df2393a31dcd51187d16762eb8d2c89ab18ec2eb84d48813167491d840889ab13546e2490992c632444848c0697ab34445944bd188a2336a5bcc07500e20962168c01d016a22e45bc42878c960aa40f582ab1262240c1438aa705a12f361039294964b16e42e88b2497870054010837325752e068538d968ddb0dcc49f86ec96d747d45f44b6585ae2e2a55ec42f098a0d6c6658d9b0a224cbc8648402845f18b42e8822e8d7b1af425d919e932f2af425784b5132d2af663d84bb131924b626a897c8c5f18bc08b892d0af118be08b892d226a03a411c862f0f8d24ce09382ba925b2af48b08abd01d208e45b2893312592d9e1a0926c9267112417c82f1126e18b467d8b67092624ca5b2cb65157a124c5b5425584aa128a5b2c0e9157a) (ReplayFast.packedGroup 6 0x426202bc5030a0a140466883f70f2d014604c8f5d00a6385c4a481371dda03bc0c9891100b23e9404c8f5d00a6385c4a4819300223eb404f803300ae33747d182610a023ebc27581371dda1014234832b006e3a5405f80511ada3cfc0c48fab1b122dda04fc0991eba014c70b80331292064c0e2405981323d74884805781323d740298e17129204dc77680ef03261dea029c0111f5a0ea4052403781323d74063803680230044063801101323d7401bc0531dda40bc02b4011806e004402bc9491c2d00460088fa90066019201bc0991eba00dc2028eed00a602647ae81930242005c05e403781323d740c980111f5200cc01b811f21f6005c7768137065a385a029c1371c2d00de01b80991eba4424380403780223ea474a80331f4a019470b802d065e014c7d885fb006d014e029803300223ea40328e17026e3bb41cd83a300ae042c49f40579f4a3a5429e85391f220974774405380223ea401980651c2e02647ae9081129100de70b80991eba252409b80cb1dda3ebc0298404802300cc008838b0722018c70b40119d2a0f841a0841901323d74008803700b2442402b40599c2e01641168b6b1215016604c8f5d22123e9c0698e1700a20314034803300b205543c986af053a496412f86fd0316061c78b90e31e7d016604c8f5d22123e9c0698e1700a20f840628069006601643a7829d04be1bf404f818b030e3ebc78b80c11e7d01661e884eb037d015e7d3807300ea01dc79f8fa308060b9c42a40378022385c7d28e9500b20f8435987530e36030c02b822d04663e441408fb280233a541f08037017a005401f803d1f223bb406b8fb10a5203747d280c303d21acc00892d681bb0f8401b80991eba034c06e873f08ae0d3206ec3e1018a02647ae86b30ea61e4c212815502ba13ac1018f3e81af00cc5dc40d38822103c7d98cff1f5d02f6019805a8133026409a8eec814b00cc03140998272385c019914080a711cc4a440338066014c70b80b1129204dc77684731cc1014e05880d301b63a547ae805302aa057c0ac85651dd9014e0698e95129e3eb40298fa907c2036c7ae84f701ba3e940198429017a1e4c35c86c5085a015c2fd8fb31f6204bc1d5872d08e63c5a029c0dd1f4a00cc214894f1f5a35b419783a5070233a47d885fb142900ce4a78fad1f5e13c47d780530066425c7d540598d522fa2019c94f1f5a103c05287530ea21aa493b918b00663e9407080dd00b100ce214894f1f5a35b4132826704c23e9c7d98fa301323a541ed80c31f2207640798fa9009a2fa470b80db01ae00cc7ae40f3a0821e4c24f8155201a3cfa06bc0af065e0e94079802881333e8c4a78fad01a6385c04c8fb118023e4412590a081333ecc4a78fad151e02647d440a58852253c7d680bd084a0f6c1ea8e951f52035c7d282671029014e0298e9501a6035402cc9131c2d014e4a78fad1f5e103c21480bd00d2016478b8053031a243202cc94f1f5a3ebc2078429017a02cc05781831eba036c0ad8e171f4a00b402c876f0d5a0f843628fa9014a205669389731f65060e7d7818300d2253c7d6840f085202f440a890d8dfa1d3c5498424902b069c4a78509102910a64a78fad1ada0e2c1cd838d0732385c7d48fb101ba034c06d832f151e3e9474a8f5d07023ecc2fc84f704ce24347d78183211a10a423780531e2d24364a78fad0736385c1c68fa90716036c7ae890d025e3c5a214c94f1f5a103c03480bd08522a4e1e983db21323eaa4b9ca8f1f6115966648f3e85030a047d140f381e615924a7c0df1c2e038c489c1391eb900ce0198eec8c17189c2dc869481eb145c0488c79083203d2213c63d060a175c6d942eb8ba2198c33382eb084e1bbc30587d5198d1a463988ce306061eb43da81a70d1a1bcc7b2831f051604ec3488d6491b317245f54825856603a23f2c2391bb917562ea856a8fbb145c3318667164e183c21344b9a3fe396c4128d64893b185c16a8601182a087a1abc28b05b50ca6823804a83ff191416a867903fd091e32086588063187401881f3264d00c63378031048e14f412590970a1d091e01886f721ca439c30e86170c3e171c194835d06ae12e4985824704ba421c03f4247a3f2127402a822d07f2091c2a784d90fba40f42cd47dd8bf22bdc93e8a4e806318746b786f70b8e07cc12d8cd305b600c403f417d82fa0f623a5c09f0e951e568ac90d68def02442e381f304f63a9c13a87bd054245546a7455b8996042c76443dd9b1e4cca194c5470cda188a040c32907ba156c37b808081f7188407d470fa5a210bc41046f1861e1b2e64f8a868a8723645a944e78ae2430a21ac01b0866326c66d4433879e017c06f8ae108150ece32091be86cf190460742c7a5aa1b2a151c1f3022d0a4616a8c2e847f2f64155423d8ae2446a0e5c5b10ae246ba0e4cc2f0cb5070e60689fa82a7070c224861f0c36072c2c581c90382178c26186890cba366c11e8153047e10cc1b38913032a40a465b82638c36150a11ec68908922cf20e4c1cb0392162c30f8cbb0555072e30d90ab1ba207020e4c44b0892044c1c041c38892187c0e190cd2309070e6a281c2829f00545b640cd95262cdc2448b56810b0c245d18ab680bb27bc3d088e48073280c18189ec801f031c042814f0396017400782b31a5a34fc16183b304c63a1c37891372316)) (q (ReplayFast.packedGroup 6 0x1740af82d5185e06249688417142a27bc0b08803119d06260c382d5030628444e281f3135627bc2b6815b1429058602e81870c4e18a45078a0702bf1cac5a587670a7a072202ec05d138a057c300818680bb27bc4728161141a06c40c38639060a063450381bf1412190c224818900ba45345d784cf0e6a182469241bf91ca058450689ef12d21e820c6c9ef11ca058450681b1097618a46d6818993de0c1415988e502c228340d882f9030e285462885b90306283a0b0c15f02c2062461782a882c3058450384c3030e23944f781ad0d120be46028ccd099e1fa486289c482c323944f780ff141606244e2816113b50626933818682bf057c0c48ecd141d06260f989e882bf23940c3815f0ada06340c48a07037e072616a82a7185e07165ed8673059106fe4f78a1511ca0be40c3916b212a0dac5048a0d0e52453c271863712d212ec1108da11b8906360d689ee831327bc0af856d11ca3e543998187229a02644e2415f93de23940d689ef11ca0be40f2815f03e6283c50981892451057e50a815f1619061e50b8187140a27bc50985b5031a239417c84c1222906360c38a05142616d450b857101d206340f2815d0f5a1de46e78a0f054603ec8d78a14831b061c5098a170ae2045c507862d19f62d2c1a24187942e061c4ad89ab142a03ec0c6418793de06fc47282f9142e0a8c0c38a0e837f285c0df85c90dee283c074823902ba1ecc50a852f142506fe4d58a1701f615c450a818d8b7a46bc509418b8b6618ca0c3c5271bca285c50a85b90f8e061c4728189896a282a0c3c9db13de1cc43da86f30d2203ec8f641838b0e060c97d86710592161c320818325f619c40e44183938a18e450a815f03e627bc07d89ab060a4a9a0afc5d114250346068840f0e95057611c873082b718f42eb83050c75056618480bc828b0d4c36a413b86b61e8c2178abd042e46a48648c4e825b172472d8b5104b9046671283951fb103ee50a8e6b13dd03d632587ca81e7161c99440ed8bfe49843cc40df861e0ee201bc58d006d03762c3824681af10bc48240cd92aa0332069c61b089a2f8a066c95f091625ea065c51d0a8d03161b483728187255c83a40c18ba213342e480f4817f4bb490f8edc817b0854175883c8067036401940a58ae233ea04fc2150fb90266322921080a7014c5cb4085898a32ba040ce37025a3e0203ecab9141901661d18384808f011c3a04055a3662b542de8c8e80570df401f802b043e169c02c8011056600ac234807300ea019c038807702ca3acc7188fbd1fea3d4405f826900aa01f47928ffd030a03b420a405580560164008807502ca3ef41348e3100e23acc05f80731ea201dc7fa8055006e11a403e8c1f08e63fe4249818880fb02dc1be85ee80b30df401f802b215a1e9405b821f0b4d00fe3618117006e4b0401f8a6d14de28a44df837d14d201642a4867510de28e448d8d690dc627b4179869280b300dc361811706fa29a401f835f147228a425e834114da29bc2e78519137e294402c891b088a09bc03c807d1ad204ec3c587910eb61bcc22c80fd02e2069c7488a0280a333546c9403f806e1b0c08b8da9264e171c1a0836306be146c534803f00a225c45944059a58229b45378a291236173c1bb85a480a301e4960821314da29bc5148a39028a12f43c786e512360f9201fc5c721da128a015c037007e045c028807500e200ac2e3825a8057059403880751a3600ac41f4051874a014401f80370a8a07f4310861d0c32147c15782d7007a45045fe811b0166084434f82d280a3031c01f86c3022e00dc10d80df14520e9484c8d72807f014401f805b015e015e1bc904680a30e9402840538bae17445324051968601445f9837d007e00dc02d81d51b560a24074877f1b4e3f32028c451003a008c5a1837d007e00dc1d480510c96046c36082d3099e009415384631956421c15382fd05d21f94029405187520ba42288023007e00dc02b847301de04640ea8509018e016c2318cab0166089418b8051113e03340428b1680af07cc1be845107520ba4012801d004600dc1538b8d210e03a4029c77f0bca031c0ea840300a6161461a40539d522edc53e807c80a315c45db4037806e484c924403786fa17948b592d105aa0c3c01b82ed101a07048948f82806f0b248b582d5061e19c401b867325a2473402983a506c64a2415380511931014e8b582d50ce619c49688c2b0a820a9c783907c80a30b24335864308de370201bc03703ee0b24338916b0c8619ac1bc846d006e37042a0895308e64b441539227016a067407d8028806f11cc1be82c90ce2190c9688549006e1b0c1d2836300a2070482e84e51b0a2b9c69580b90456128c10682d30de101461d182c90cd619c42388ae300a2014c9448537089d014e02883a322d60a9c5a5805107460b2457186730cd619c41d083a506fa0cbc1ba8e6722d611b423882a708e6133c6888ea70c020a6c3aa9249061e014c0b68a8680a7101c1db869b1372461c4dd405187460b24339847108da11cc8ee819d244d00de28f8c5c80670ff40fd8cb4805b0e9c846401181323d740088fad00a2453c01980991eba014c70b8949032604dc77680ef0656244479f8051080a192c01b8e95005a02fc0088fad1ada14042828faf037a055427f805705520b2c45c8c2719de3ea40408fab07d6) (q (ReplayFast.packedGroup 6 0x332c22682a317662ac20c7c0d101ae02942b8818f0f8e16c47f5418f81ae125488691250af2497413440d1a24a1a0c24a910d01ae03441af8ccb089a112c08b84831152411a06bc0a50ae2035c0c784830f8e16e4639418f81ae449424186650ae21cc43d6877917820be4073898281af08bc116912503ea130c06b851701d20acc05285710c4a1edc31687310ba20dbc76287ad0f56139c3bc90f3041a063c18c81d30e2108be06b80a5046215c4052912501ae07d426185b30f8e120c2b886250c5a1cc42e887ad0f56139c540877905b208320fac0d7014a19340fa8231158507d606b85170b6602942b8862d0e6244542e88cfb0f5a1ecc0fa90f30d4203041ef8b0283eb25fc17a8a2481af145c2d991250ae2035c316903f03ca2d2c49c40d78b66029488a40d1890631ba052c1f5053e08bc25980d701a2120c60b91d5068218b405241f583ea034406b925d12ae0e0214fc0d703ea034414f925d15461b4214fc0d701a22a8c11784b30ff508be11780d10ae218b432787ad0ef2035c14f8b5d1b9d0a7e2418c5e845f035c0688aa30906316a06bd26b09662c1c11781f5095a193461d8a830b8a035a117d2630ae2445c22a926c81a315c419480d1069611e414f834b0c62193c3d687791b9e145c3d986a10c9a2584256885d045e2c942e48900853f310c25a897681a3120c333833d053e12d424a88a111460344630429f867a0ca40fa857112fa12cc41d829f028204ec4c285c922e50ca6241834b069a25f44c084b3065220ea1a6c34b098212d4608832918b50d2e598896c8653255c4409323089a0ca219ec983096a317a0fac1f517de105c19e848318b212cc6628b02867b19342578ae883eb07d42b88bc5131617444cb41f58cce13b41a5833d082e19341a6882f06a6319c08b81ed03ea2e044914353869a308420b86630a2e2d7411e434d867a13b420b84ad0ae21bdc04885c912ae120c5fb91c916ce31a219ec571224613b419e89e30d1a120c62c8c69093246dc5de434b931637cc35a84b508fe22b445580d1041d0cf691c8aca865b362c8244317814220342fa42ff85e2328a176c9ad051a27c2175c907233a23ea173cd450ab50b8e32185d305022aac2c942cb8c4e1d5a163c58d12e10ad625e8cb8848f16fc3bc84bd0692091a132c1f30c0103462d885710e6218b42e881cb222a1ecc79990c3178a099426086a101a217f2140c61b08920a4432e426f8832133c45742699a8a042c17f809684cf0d048ea42618b720282073d1d50216039a12fc57b0141092e3bc82478a5a39c42994243898e36e206bd15106ba035a0ecc6410b0e42aa0afc11302bd061e16a8c0681f706d416340a19402012c05089d480970764521818714de191416a804b14b2209c32e86010cd619cc90580fb046711240ed86cc83b3012c0ec4187a056012e025818684431a2440b421ba19a1c3a10bc38b069508561af8bfe8423132c5d341c985ee0722106c5b3092d080e2f2858e83fb0d7c548403d807a2eb20f4ccd10ebd07262de824283070e2c5444161809a24f2025c16124ce012a0b0ca010306072451b816113aa07a45f88a6e83d3450c0e4c7670307060c0c3c9d5014228020c1c2d514de450c16a8cf1203229ba025ca6f228629bc80c8a6f00962984074815d0f5a1de411c862d14d6373c67d81e5068218bc66884c90f462ce2025ca6f009615c4398404b80961eb481282e2814302840da81ad14b223d40b08a37030633c4521418382c228dc0c390e90f9e1c1c182863f13d505860b081828313122c02e4187830e290c26b8a4e830f02840d688f5036a33c452c40a18392290c0c380a114b1061e0c384cf0fd20bc44f541878392290c0c38a3702c31234537848b02c201720c3c2b30f521a240c440a1830e28dc05087a1217223d20e4c1c903b311f452c41c9904e293c26b87e9090211ec17b82f900ba28dc4de88f502160bfa0dfc72f216a21fa0c4c0e914dd061e2448a58830711ec521407d80fa196a0b0c16114b222148668a370306014c86d4183a19a299c32190ab0ada00dc53083050f9a1f543bc86f3056a289c262842f18ca069c67b805314d626f42e4871682c302843d088f5217203ee2448a368143134c527407d85aa43349688c2e80bb061c4f780fb141e02840f28a1502c227144018639030630bc02e92d10ada460c509405d80ba05840c18c2f217201f20c1c05d03061d9c503418388a601f40c380a103ca03ec50a8a0f13de0584401830b162628420b0ca150142079407d8a0f00ba061c404864522fa0b549058301140e154c07e81070202087c50883f3088205845f0833d140a12f42988a1282c3061c16a805d22fa437403e40a1942a061c3008161140a03ec50789c513de284c90085d10f9a43cc050922c82c305844d580fb00ba061c30089c50c7227bc4018a0f1d4e084c61b8a1282c3061c30089c513de0bdc1468551142503ee4f781870312180450a89c5030628440b089ab01f6063617b842682c3061c02e81890c02271450a815f140e27bc0b086f70b8e281425e85bb153e276a0c4c18700ba057c4f7816103e626ac0c4818d0ada14ec2c38a1501f60a6c6c69273082e4ba43ce418d901207bc02e818915b227bc0f989ab05ee061c0af8a0702c2350450284bd0b8619a437980fb0fe506260f989ab030e) (ReplayFast.packedGroup 6 0x3a44050407799a2350c01f80050892022c03b85090656075203bc08b000a01dc0d5803f1a864c1c87d8cc0811701dc00281ab19a200fc6ca8cdb06b2171c5be8d43217211241c184710a362fe493885f3005101de84b8005007e001c6a18077061e2a740458cd107f203a457f82d7258e389c1cd8fe280ef001466d80070b92130c20384fb01d2130c00385c9080e350c668803f000a11246608715216619ac68e80070b9200fc002844901860c3c57f82030c8e076c12d4007800e00fc3698077217233440e04077800a0b5c003803f0da603d485c800519a201da07ac007217200fc0028d4901ea465c66881a1141e3c540c980e90b7e2c7a0d0c03f232e334421b81ec81eb03d47448007007e00147b881a11ee60f6c0c981ed9ee61b4c1c68f6e834300fc3a38436832703a45f34007807e112465281a103aa00fc65292ff2172112400280f51a86068408f92a91b2a075448e807703260b5c3588edf1ee63dd47448f37000e3dc20eacaa508e906866a190b9000a07540d0819705ae01dc76f812b1e1907566a184e481eb42e453d800501ea0f141e180b103aa43ec0e641d5800a0b5a07ac005246101de074899880e743ac01f8db90dad00fe0398361000a112485c803f003a02bc05a805b023e03d405780b5037a007408f82d7039900fe1be807703d601cc1a88fdd055600141af803f0892210432182d6825331b40988ed082074924587407780ee0aba07ac643110a489a03bc37d217201cc1af803f0f4611243178d95074601dc32186590ce20a3a03bc6bb0bca1dfc556901a80e71efc33a807716f2329403982a706f22e2a03bcca50f7e19cc039807703aa0df466887a307d234342c883b480ef0a9c33c40738f7e19cc6688005089201dc07a86791ae2486408f807281eb001437340778f7e19d441187a3194a00142248cd104ba29ec1e183c5016243ec0e6807385ae190c913403f800a1e8c33787bf1b2a336a002c4490c9607b401f80050f4601cc1a880770c3a41e41e5801306fa192c55386c7009a192c08d8279057e305203bc03f03da0014039864b08920df456440738c9611243df866f06fa0de4420400580e600fc0f681fd0c9611240028077159100161738073007e07b40fe864b089201dc6bc8ac90a26334407a81c103ca00142ca81291eed03d6224864b03da00fc03981fd00ee2b245464077800a165418083ae80e700fc0f88073044601dc5f982a7007d01de07a8077020643aa111c0f500ee17242f98f2e80ef112407a8cd70c9600fc0f681fd20960dc403b8465020a232c05784391196053c1538599050904a64cc899116de08f203bc44901ea335c039803f0c9619d403b810511960a9c05a8b79220e0b3203bc0f50892335c0f68371194901ce224864b03da00fc07a8cd71af2155c03b84c9099601cc26181fd0aae2d0c15582c303823794094407383b60a9c48f88b900e501de07a8d790aae00fc224822308ca12dc153807100ee22e42878072844703d401f844903da462466b83710b9241bc08185f3096d040e0fe8d430d1503d6337844906fe117c94c8449007e19bc8c4866d03da0dc407a8d150f862de207ac449007e19bc8c481ed06e2425c30e8b8b03d64aac83b82a70122302201fd0b901ea040c3d184490c5e0a7c22f8df106820aa411182bd176a00fa111c64b0cda09545948d950446004c95882bf08e90af60fe87a303da192c6bc85130bca1dfc2c886bb163a2d6c4b5901b16c234a41de429f81ea040c3d1864b089219d4337828e82071e8c0f6864b08922f6c14f8ca5217e40d433a866f06c208d43408f2f065103d615780f50cda172433a81ed0c9611243e5919508bd03d605680f50d023f740818d7901ea0526291838281eb03d4081c14903da07f4448403f889235e41f98103007d09e684b8278851f0c6412a4279843e43c4009425b9a22096a0f6ccab03da35e42e381f30d0230920f6c66f10de187489880310cd6171c22490bf08be3654009805f057e0af444b82791b0a068c5bc911116c6360c147822303da473a02fc21f0d3e017a0fec2dd067a0d641af81fd0cd603741c141fd867a0b74224870d03f90cf619e8bdb089237c4325849d05aa18041568232867b0b7432584490cea19cc33784c9099619646bc83330aba0ca62928841063300645ea42dd8f7e19cc8624149879e052402f429f86a23292142c8ed00b908d61be803f17a24394854803f046a005c011801d004a0a7c6044235807e009400b801d004614dc604403f846a046c32583a3050a4b4422883a506fa0b7401f8c13215d0a1611a811b0c960e94228837d050a0b7615382dc850b203414242dd843e1c2a142c2350c960e8c1d2845106fa00fc0e083d9215d08d61428235054e0c0416c4285804a0a14082893e83a733cc0e942d988a22fcc10f8568850b005c0308451004a0074011864b1fba428c27982352106421c0188279093501ce0b2807700ea01cc14288571fe90a7e29a803e84630eac79a422f9d5a4c0c285420d8b1a32c20fac3a7219d074e6fc81391e21025604982db0129055e54d8156831f3d6c16e413d870a2a2a06bc61f0662332a068c4352531029605285710c9a449406b80d1027a3eec55182a312fe2b0c2db894c827b04f4892818f15460a8c35f413da24a063c06880a50ae21f1c2d8813d06be))))) (q (q (q (ReplayFast.packedGroup 6 0x20a4035806f00da2be40d886d90dbe1d8c39c8b7b0016099445890fd116d002e0058320832f189c45e41798c4e44820b5c06b00da219c656887c814f029c414800103b621ac6268876814f01bc0368b990f221bbc414800103b601ac65689e3189a214a032c06b00d20be42608009835a058a000c82900020022006c30500d601bc5bd871f257d002e18288488013002c16a800b001201ac03780691d5e06747a7400b8012002c037806900da0c3c00680651062210c1828fbf1d6a219c1468fcf04ea0a62032c00b00120034187806b00de01a41818f531d6a05ac0b48efd1ef601ac0368cad0e4e1ba4037806510962dec424406580d601b465687230e0e0c0c31c8064813b2dec41a4065854a24ca006c06b00de20cc4288877108e0bcc89387270dd22dec4394009801601ac00684cf001201944198851108e0bcc893872118910196004800d099e002c035806900da01944008cad16221c9431c831d03922132032c06b00da07f4418400980120034877864521ce019c03580692416040416a86011cf6361c8238bfa80130034877806b00da002403282d51e810196428806b00da0c3c42383091e85002600690ef1002133c035806d16220c0c31a86390c6e3d0c18781a306260a0c7a08f3d057e0024784400d80160034036809d014e01940348e9f02d23d840bc81b510a105e603680a7013a01940348e9f02d605e4905830f108e0c247e041798016029c032806900da027474f81691ec205e418181b882f320dc0da8832814f002c035806d014e20dc4198831195a1a343998c96814f029c037806900da05e4428886703921c1481686cf15ea21820bcc00b001a029c035806d05e60bbc34687330e4a1b8c18e86ef032e05e40db41b980d601b417982ef0e4a0c7403481c9014106de034806d11ae072443d419780de01b4277832110fa2e6443d417980de01b42db85ab0c0a19a2053c09d00ca065c0538179033b05ac90540a7832e029c0bc4197860a485a0bcc8470606210a053c06900da0b5474c409d83da0192046c5d701410196005806522a608a2032c06b00da3d245c3800b07de3d1c278800d80d601a4036887713c620dc6568725063a0724464400b801605e4649806900de01b474e800d1d6a1a7c461400d80de05e4034800b001a0234761400d801605e4649806f00d21d3475a806508d201bc0348c93237639d40368e9d04320274053806f00d2152c2b3800d1d2d0196005806900de05e4649874d1d6a46ec73a81971d7e11ac032408d832e02320bcc00b02f22e1c0ce90991aca486486b802501e2419466783ca833b02e456f41798d6e456488981ed032e002c03580691d0605e47424197801613940ce819719263d9484c41798cfe39f2046c67f1d7d0196438830310b100ee1538ac6801705e4048806b00de01b400588ad118a01945cc84d700761e3a005c06f011a002a0bcc8c900d601bc036887d10ce22ec3d38cac82ab21cc656885a811b01ac037806907c607543a492a3116d01960358887118a23240ef88ac80771ba44528aed217228ba005c88f0f12220a000c06b00de01b4000803b24e6002c12780651e8a05ac0b48ef3026a3d7a005c6890076234c00590991bad002e032806f00d200ec93982491d4a1a2446984c7045a023428585071d1a06e45428ec3013a002c037806909b64b74760877d1d2d0236034806f00ca324c01d9273049a0924752822d09d605540ce808d1d6a06dc74781bb0a02357c75e8ec302cf17e4050408da1c209fc18a86451601019601d868911a6426201dc06f00d201b4873803b19ce07b4676403ba1ce4a6c0489235253e4222000c68900de01a4036800121ce47046738d81237a1fdc68c850c800349cc0b38065007607d400083f507fa0f3c1ff808d044636444634001898e01a40bc80011ad6096a0fad2a5055d00ee93981670b961a740fa868901ba32fc11e803b0406088a11ec5e500de01a40008eb91d86115c5954203898e05a474992fc83eb08f41b6406582ce131c344820304aa480c6ca80650e86492a032c4c700de01a40bc8001037601940fa4255840609a40b3920b24e6131c034825502ee000448e806904ce04ac739426788ae203a12dc06900da04dc6ea425580d601b401d825502d2088c86a8ed3026e37fa12ac4c725fa32d498e8292844701ac03782228407059c939868900d601bc21789270376080c075816907ea031c111ce05026e3b6a101c06f00d20fc41ff8065000207d609b8dda82cf49cc34481f504aa080c111892707e2059c649425583ea042c083927300de01a4036823d06da0dcc1f883ff064e3a7211ec5390a7e4b4414882a883eb042c0fa805d0916203a111c4c702da144210dc39500b907d62638689219a2d24101842f124e086c40d816705ca07d46498379210d080e34484c71692041c11e822302ce142c101819d07960cfc3bb84e8847b0f143b84223a132324a101c06f00d23a3c09c8dda83fb20b431c8b1083db45743ca41dba1ca439a0eac06f00d201b41f18b911731068600281868327408438982b881eb0bc44ee408b811603d4074815d0f5a238c35e80c881eb03d431685c102160abc0f2825f0c9e1eb43bc82670a6503d607480f505ee184207ac239082e030e2e087c6811703a42e082fb04721f1c0aa84bb101a27e40ae87b50de6) (ReplayFast.packedGroup 6 0xe4c24585a118ad010e03882af0086067a038c2a718da04a46f5401599a2007c03a801500e2067c0fc80a308750116036802d05aa011405d8095892a20aa022c06d07020e0c0168199000600bc05a811d266a081c2b18569250a225423680cd054e011407281a5012a1f12072c1991bce22d2066c2930f8a05440d2404f83f62de405d811d266a081c2b1889503e2055c02182ae806700cc05b87bc80670a6c017806d070606641c08003005a00cc6bb846f266a0824150403399660e0c1c085230ac64cd408d811d005244640f88ed721ed00be01687af005a22e4036838303320e04001802f0066013c0cd80cd01ca024c01190fe81cb07ec12c40cd805a013c46188b900660e0c40e802901e20aba027c06d005a00bc45c83830702013c06682a71cce207488992af099a131c95440cd97a234cc0bb85031d35013e036802d03321d84072802d117201b401781570ec20afc1c181990702000c16a80cd096e19f40a5403380da00b401788b9057e0e0c0cc838100060b5400c8033009e12dc0a5815783f609720a5c5e10d36060a019c06d005a00bc01980950ec20664072c2a7019b0afc45a4095820e0a4c2a68171099a1cea019c01721fd00be019819b005e005c0228293029500be1c08033033600bc45c83830332000c21d82af21fe008c04980912209024e44a851b03f100ce45c82bf070606641c0800305aa0334019809300860a9c733889520be0252049c2d503320e0415f80cd006622e45e88e79005100ce1c1819900060b5400c8e63087600cc1fd8dc901260c4474d40cd91720e0c61c85610ab210ec8d38de503a5024e11b81730125000e84380032532168c83b82bf09b20f5c06683bf030a05fa066d1bd0e9a05f46ae402d83320364072802d07824a62016c38307020674016811b0d3e4cd2016c0af07060e04016802907e611bc34f8262805b067407180d9016206641c1838100da0b5401682a70d3e4cd46a68ca50296055c066402d833a0364057819907060e04036906b009e12dc07280d901660b5434f933508de35dc0168b010eba067a0cec0e501b202cc057819907060e0403682d5040e157c2b18895061a06741498dfd168a067e4598182833b0b0c071819902430a9c45a406d8242067483583830702066410f806d11720b64103856300520c348198aea833b41ac1c183810332087c03688b905b245ec23782ab11960aa2090c2b1024101b6654806d059904861c188ed043e41ac2ae85550abe4a3498a917b033e11bc090416b86ce19c497d41638922291a0aac1af035a2f1a053c5731495027650e8349145901ce63f90cd18e901be90d89b280cf16f40d8933b00cd01b6237856880af471c6728057110220fc3fa88bf112621a4431405780da041402b844b0892411c215826d0efe09aa036cca706be471c6728d9b00d7312c27089990382369c14d8f6680af0d7c665805714a2134c52d4057820a04345b8835f00d6015c4ca406b86be04345b8806b208e2652035c35f1996138467291a1238e0dec534806b0c6a34048e185e50efe371c3558dc480d70d7c66582a711b501a64d185d11341019e3998e90801b18a43cf4009815a2d2c0f58b808003003400080e90012000440280e900d601b40ae87ad0d1a0752006c00101d20034466815d0f5a1bfc0db82a31071003600080e9001a0004074815d0f5a1a340b540658b621a5a006c00100de01b4885815c8013057457d8afc800320140008009001a0be40358069035a0194416914d0e661b6c0b184b510690196004800110520b540328bf1106d01960048001001a01ac0378af90db21d8c04e4001801a06b400682f900d601a40008163096a2042000c6df0e7200043fe914d0019000600682f9001220a4000806b00d201b432280a1051a072414d831d0e6e0c7c17e82d5133e3d2a006c0010fad002e16a89168013002c414806b00de06e40068877115a12d40328a2f00121b7436c87070ec612ac25384a921962294267860d0c26190c0028475109604446164009801600340dc88ad096a21dc17c806b00d20022032c8ad10ee0be4035806f00d211140d68412801b20a434481b900d601bc036819d0f221e3c37786e903da019403384b515da12ac00682f917ba43f42d888d0801b20a4344800103b621b4006887080cf01ac036815480cb06e44148689033a1e44370800103b6019c43980651852220a033c1b910521a240ce878f0dd207b4879879b0f221bbc367800b0002076c033806b00de12d457684ab0952181c0ef84c3042a01cc06e8a0902d6029c30a881883bf21b444e82f90b621a520cec8290d1201bc036819d03da16b40ef80dd103107b6035806f116e12d457684ab094e226c45384cf000a1ea20efc06f00da07b20cec06f00da1d8c0ce81df03db2e648a341df90f622dc46682f9096a182c46b419d8ed21bbc035806d033a21ec0eaccad10c10676414806f00da16b40ce41b980160004037806d0fd606e43b286e30fde2e643f841b990521a2400087e703b601ac0378aed09561f843f1800d898601ca005c00100d601bc00587df0fce2dec00687650fb61b8c414800104ca1fb457e87ee801701ac037800b05f221cc5bd87650dc621ec414806f00da2bf42d68879033b03cc40c400b897601ac0378069001621cc5bd87690dc206bc0b1400b8976)) (q (ReplayFast.packedGroup 6 0xc0e9806d0ce61a2403c8c2f038a11243df90b30dae04341aa899a80f301748b5812520f6354c09e4065800602bc05a88b91a3a053c43a81bd108a0202018c813005a00c433886750b921b5c2c982911ca500c6001803103d601947ee8435054e0c0403c86730ca21b3203cc0030cf219dc97684c303820732032c02d006201940f881eb20521184231866f055619543c1406583e207ac81489590f0d00c61548d71000630bc32a86570502024c157810d24821f2c1c1402d825a07cc2e38d1f006242f48e38cab07d234040168003021a2d6422d8b8b07962ca416b8cdb0caa3442018c0a1025a07cc09380f700f200c45d086c30ada163448a8c4714d21dfc645862900ca16c45b4879b04260d5c2ff4031825a01e401885c7029202140b1805c8293000c5974079825a05240a5805d0006055c0a880791459055e2b685772652292a03cc62901ee1a5c3e6812d02aa03cc03c8c19164239dc5d440798c52107c1a182b507ce0a2c03c827a82ab049c528414b824e052c01b8a50829705440a58a2c82a316c42dd8c1a829704b40a4812701ee18a4347875b0296163423d8c628297171c655905101fa0d042218458825b049c528812d01ee044c01b814b22a22dcc567841702a205543148a2c82ab28ec34b87cd02aa31dc2ba8c8482ab13545234151882e31146308c89190e083c31486370bb9052e09680370226052c622847b18c1052e0968113006e052c4f9847b1775052e037812d022603dc0a58aa912ca302c2de8b3b1dc5052e037812d01ee23ac2dd8113145a00343798ee2829341c460584c112dd04b607b8129800602844e589f700de154452641278252049c07b80a1136616f488a41298252049c35e87d90232018a094d13b025203dc88a41299562049e0748129025a16e40ae87b50de62e4c09387d3131904a607480f7131e04b40ae87ad0ef208e4094862f03ca373c2c0412981d203dc4c784ad02521f64001842f02770d6c84b8250825b0a8c4c48b8f01d205743da86f30fa62f22094c0e9054605743da86f302522e3c4c48c75192a2f22094c12902ba1ed4379813b02aa1cbc09689e28277124c4c3412d82ba1ed43798c9513c104a600180f7024e263c20b821d0f460292093c5b91795046609d814081ef23ac17a89e081e323fc4b340e580ae000a06bc2910cae0b8a066d1eb0005032e1c6805c818b02442e4842f152a02a2051c1ad037d02566978a868127425c66d407fa31e0eea03ac28d257901c62b7815a80db196433086430521018e00180e880c313145e1842f1a29017e20e805c80a312d434b404f86662dd2022c2410d09010e4968df28067073c4a0402f89a6300a016c359019500ae18092ab0a8d008634f840a8003000437e401d8552146c2c4801d0a8219b401581650c920dec0109046803b162400e835f06fa41ec5df402b8056159c324911d059900ae00e858922a2146c324856b1cc6082484c802b074241ec8f78993109e4c742f38d5b21262b92015c5891fee146c2b59151213200b41d2802a805b16247fa91510a36264c2a08fef0bce19c41ea909306ce30ca015c51b0b1215ac6d1907b076a30740288d6301ee49c41004021a4e20aaa00ec5890056029200bc10117c5000e001805c802b34d41574003805a0054955832f20d6000c00b801d1172008200ec015065e41ac0168033003a0e0c00b92ab00060b4c167802f0ac60b541868043012a3362021c32f07064cc46f0401d865e4aac001906b0d0d005e91d832f2556000c9428017003a0e0c28d899d000a024c6b840038006087a019c0150066010c08d923a80874aac91d846f04f235da019c0152476005401687bb065e0e0c28d906b0066146c30e8621000a34d48528d1b0b3d00ce30e893f19de0aba016c015065e052401192ab065e41ac016923b08de09e4311402d803e0cbc019802d008642e491d40438bc607041c183812206035c8b2402d8046007c00c832f20d6478c1b99047008600b40968236805b0cbc00f802300320dcc82391e30b8a00b41578ee5219205bc2048383103a1fe40174043a21203841698ee5040a1bdc14e403380320cbc83581cd1a4622d4311916f054e116c772837300661bdc14d4033839a22d41538019065e41ac691862308b60dcc08b82d522de008c019812d1b4d00ce1628e5c805b008c00c80c523c500860148cd92661005600a8027004a008419c801b066e00b400983f306760fb41c3402d802a0cec19c801b004a00840138061005a017c1f683f3070d00b619b80250042009c16082bf0f960f5c87f807f0d3e4a7c1df84d9263e06141538d5d079a01ec09383d8802b00cc00a802d0d3e018c2a7838d09e900b60368015005a00cc16a8043032a068c1c0908d0a1211242474043802a00b4846838100da0054016803311720b5422880430b32411c157404380da0054016803305aa35d415385990b2e33ac08b91071b4e2b02019c381002a00b4017c3832532010a016d18f1515005603682d507020e0c0cc802d000600bc0198043002a02dc104933508de046c84191a5005210ec6f28119008a07c40478e58808b12546d340438aba157c2379334802b00b421f8045070233440368383005a0664001802f0066013c16a86710cea005405d811d09be226499a850b04c6159c5828b5f168a425c0218239073e) (ReplayFast.packedGroup 6 0x1d640618063005e03cc47340c38186238c06188dd01d2046447040c381d205743d680c3020e032425f89dd023305743da86f3060609f4025410781d22ad40ae87ad01ae149c31280f795b61a5a061c15d0f5a27cc25f80c314f233f454b40c38472035c06140f3a5960022073c4b1131d035e06b848d14fd035e316825f0cca193c3d6877901ce1afa069c2a3137102fe337866d09464a6c0ba40a78d1643aa04ec003196d025e0858b4b206a3ac404b407f80fe000a04cc1eb1dc9024e701849f1c7501f65208a3f1436258c515406ba19a2902021c12b1e1d00be3d1835b00d601f40a0810b017e024c5ca81c1061e405402187a300d601f408981410216024c5ca809d013200ba04ec30f0382319c4c889291efd026623e892e805f0024269807d01262e5400484af0c4e1e8c1ad8141021600bc2c5907b054e026434c86eb21a219ec33884c90882410c1db84010832203427c4099838216e410783230a5500be03e8093172a01ac1ad87a3017e050408581130012405404c84d3061e00bc23e83b0805f07048028f7f08322644191802f1295026618781c10087278c40b8043101a3dfa021c00900862a1c09f800f1e71024e03e8141021613243d184e125261a242178b3280fb01ac074807d012619c42e48abc812713241ad92bb12ae33140358b65023101f63d18bb080d7024c3d1806b00e703340c3406b8f4601cc217807d01320294035409386b6132444080931256340204ccce500fa01cc217835b0992042c8be8b4b08ca1a2c18d861f02860ff463e4093a2a20d6c26487a308be034c680407d80e610bc218835b0992172495d82e71d92043402d807d00ff471c06681a080fb070434590eb101a0f62039c073099204ea039c07d00e61e8c5c1407d86b64344225807d018e160a03ec11306b61e8c1da858b030d01ce92e811880df18841f640658eda0aba005c00f1ed900264fb800900162922027c6410d1201f2005c00b00e6013c07989b305ee04a2005c00b00e6057c03283050c72013c0ec851b0b0e03cc01b8e13136601bc5168a1d15620bdc364406580fe272a027c07f1396013c52580a11cee175c3e886a1012601940c689b2812701cc00586f712e20b1c50e856d1ab2017203fc07305aa000c03f8d7f009d01fe00580732416040416a80030c0219145f1801d009f2924004ca4d001601cc03f86450a4e002430081f1093a45f400182d5009e222c5168a1d05aa0d240668bf10bca3fc42448c8c801300244e5800b00e6149c322917d0c02482c16a810717c21274049829b00ca1e0412290dd262a105c17e832d05ee26ca027c4cd0b920244062804f239a2b1a03fc9cb0013002431380a11366278452682a502b1002605080090b720c1431c8627149a174468982f113c100260058073001242e4085809905220aaa004c4ad001201cc18282b30016105c3448a1d018a0c3c03f906e8013002c00484bd145a0f4c29382e712ba02660858211089a40d2004c3d300e6002c0508813013228ec04e80a70ada15bc2be8a4b00ba19048558a4708ee0024516409d80160d04173809c814f16fc29389e105e20b846944099814216fc1e9800b217228b404e8099049629343e69200813328b4039856d25a2122452340938b8216e4568408189220172039ca5100e60a8c5248081149a2944074815d0f5a1de42b88dcf03ca2e6c0058b4b01390206528862d00e603a40ae87ad21e61de42b8800b03162932039ca51014215c4032836f149901c618381a880db000c6174067883e0172018c34700b900b63138b22801700b4018815511d6002c03680710c4e433403389cb13ee26cc52383050b822eba038c073168d01b60168a4900e2002c07b87d900d901c603880310c3643440058067005a03dc03280811792320463f8427168d0206005808080e305540058067005a024c32c856d013202844fb89cb149601c44d94099959a2f246408c7f02b62d1a049c1550d12002c01680f714921af4036400b80ce055401682d50c8a0a6c0328d8d019a002c1568601218a301c339823317b5019e0aa803100ce43340538093131a2d345e58c7b10be0df4630409382aa00c403390cd101a02642dc815500ce00c486680a70132189c07b89f70d7a0f2439e406782aa029c04c806701ee01b435e80931899029e04c80670b92055401682d50c8a18042f981e5014e068451681ff0d12035c63d8477050e318206bc5531495029e0668154813300b45244067805a019c52440738a9601cc5e4885f06fa316a033c099043a019c07b80a10b72189c5238a1d149610842ce409980ce055434490c5010303dc89d806d8c4e02844fb89cb1646292a033c1550062433410e8a1d02aa00c4866858b01ee065c37989f711d6291c04c8c9d139500c60938a51006201742458a2c8063019c2b680310006017401688eb136629244fb89cb0b82189c05381ad0476190485586bc80cf00c4001802d01ee0a6c032806d1b1623ac4d980a1149227dc5eb89cb00ce06b40a38db504de291a036c06d005a0174001809302c601e60018c2f19a2035c6a1406fa4f2291a036c03105360194001805d1f9630bc968816280cb01bc5274031806200b4032816500ba085c320865f000630bc0e28093096d01968c78031005a01941d7806d0382313434484c325a207443cb406d875e))) (q (q (ReplayFast.packedGroup 6 0x53c21b813f1fed039e16b81c102923dca05acf23026204bc716908f1ee5026e00280150dcd00fe00a809b0f620df40a3800119a20d0401f802f02761aec85c806902322cfa04dc37d002a00fc017813b028e015c85c8069023218d40008627001202340738dc480f3391424f8e48802b00143218107016a00bc0ab8449002a42e40868079110a00fc14d8781020a1efc339862306f214940f085e505920e9c1d5809b03820284406810303d21b2a081c76b020504160e088890746028440685e50be902d603c905500f200543df86730b260b2203cc44906fa0dfc03c87bf0ce619bc84682c880f30014321810708920df4082810d002a0c3c1989241016a347423a84e5215601e486e4107802a190c5ed8ca51b8619bc0838783055d041e65283a3038900560d581130c860014224815711f2188a002c005002a044c001401581ca0016325800508920054086815b0002001485c84490c960054086815b02321124002864b002a000c086815b005e041c030837d028e189c85c80690d2a1b3c04c91330185056e24e87810c010056325800508922f6c652866f0029039e26980e682b339345508e0882af426466d40d782b20d7c00181570ada0b5c06b415782ae05661d08de482af0d7c49041558ada1aec855864502a32744050856f139d035e352821f029e059406b832f261241548488d4316fa11240a881cd08e613cc82691a5001238ac48e8d0682a311245be8d430a0214143d491a509e5053e0a786a51c622c2428085052612000c3d4414f9fee0ac40748e3080bb0e4402e4143873a0172094c39900b9049e1c7805c81e70e5c02e40ef88460172074c39b00b9035e1cf805c81a7121402e40cf8afa0172062ccf519d101be360861f00dd015e0898056817b12bc26840a38c4e1c0a04fc6ed06d901d603a83030c06183c05e4071800603d2034c143024e00bc0018069018603c4052808f0146022a034c12700e2002425a80d3000203140308077019e03a41818069013d034e093807119a20d940a1407181ae01842e880f3082e00bc00181490252490c03880d281af03bc25d80d680e312ec038414b9f9e3d3424f8fd2827b04f402e40018002298a072c00101c9015e000805680d300040344149800226620a3c00114d100e60008038828700044b5414180022d8209fc001121104ee00091c2825b000458e41298002464a093c0011229020e00080828233000435541178002369a083c001156503d60008afe81e7000461140f1800223da077c001134503a6000890e81cf000452d40d780023242069c00116ad033e0008950818b000449d40c3800227b205fc001145102960008a44813300044df408f8002280a045c00113ad01c6000892480c7000451c4061800229b2009c81f048628ba000c4930002004c52982a3014247dc0e58a56802703a403180130142045c0f781f7054618940ae87ad21e6018440389a913b22c6c2de82f313e61a5c25e89f1111a45444ff83b71ad227f2030c15d0f6a1bcc03180a105460184038837d014901c6069914513cd01860ae87ab205a1ecc35082391b7e175c61f89a68027000400988ef0c9a01840ae8fda80c30284000862d13f61eac81689e506063f12028c4b10011004e00089fb00c60be441289cf02ba1eb4009802f1462274c73f4013800218945108cbd14bd000600980510a4e1934000800701490146074848d00a2004c50c405180a203d44f9405182ba1d643128e5f001100a616f80c704b9004e074801300c600bc000823902ba1eb43bc90f3069e01c42d985171b9e07941578b9f1261004e074806100c600bc000815d0f5a43cc3bc82390b92149c02885b30a2e2e6c6e7834103ca2e7c1578ee50946023c01480ef011602648fc929f266a004c85480a481330abc07785c909460b6c12b87b904ee004c99a90a90711022e15780ef0b9216cc28b8b9f005e3b942518527076e2bcc10982db04ae1ee413b9299266a42a49784071891a28d2028c06300e210bc2628001005e193407480610116026404785c900a2425c200405180c6014400040718c9a000403180e900c2022c031802f082e057403887ac81330004031802f0c9a03a40ae87ad00c2022c04c85c9094602fc0e3841700e324dc1658071090e323a05fc00103e2018c028c0510149022e56380c5052e02440458ea71cb6426c46c80bf20ee4564956408b812213340f582a71f262fd48a4910f1ac90186031802f000205743d6877904721724293868100c207946e78d3880e32e144bb8cfd18a9014611a810f1749000606180cf04be03a40ae87b30d42000461f80a0800303a40ae87b50de61ecc35080c3011613ac02883d300c60e2c12f80cf01ae04640509023051a176c2ec81b3084a01c43a787ff0001033e06180e902ba1eb487989ff014215fc4ec40c381ae149c3128063018613ac074815d0f5a0b444d6802f082e03da061c0c300a103268fb8ad68187035c031802f135e03a413080e70011014602880e9018605743da86f30f661a843d6825f019227cc12389f08193097c0508063071603244d68c3f204609f47488411019e109413981810e9e202c00040c9848e26bc539827c8187351404b405181d2035c03180c3005e0324687815d0f5a189402880088193018c061802f0a4e03242df80f08193189406b80e902ba) (ReplayFast.packedGroup 6 0x6b417c8305066a28cc2c392d1145e0df40404045800227cc313804b145e011416a89c7035a09846d6404b800227cc0d886270a4e002c16a804b166a01346d6404b93e606c431385b9009501368808c54809736b44e34049935e1704518401d803a0124025804d01e601e4703404da016127c7aa404b8286049c04940498092050c0938e3e80933924079900e803b0564740805d0169005e0778067143d002e000800b000600748b5858b0c02005c024804d0096079401b848900772e74518401d8002002c02b860105560404001864517c62f3400e858b216223041bd803a80af000400580cd00ae00040058dab009a07fc33885f3050e061a02bc001009a002c001864500ae01646bf823e80b3013448b405780020334005404d8002002c0018005022601ca024c0010016012c022804914a6005c30081e50616033452a40498002011400589f90096000c00b826502260a6c4da91f7082e362c467401193fa0c2c4fd400b801601240228a55002200142448a32802301140058049148211f452a400b8002447c005830f002e016c7f09309002e463c02b8e2680170c3c00b918f1c4e015c000800b00b2001400b830f00b63f840308011009201143de843707f2018c1d9804d000a1d02031c0171d563f2401a8f9a80c30004569820b02d616a202dc30f002e463c10d8e2680b30c3c00b918f1c4e016410d8fe080b3005c187918f1c4e415c02bc0e91fc50126187800b0a96005c5c480531fd1002e022914901720c3c00b800b01ad005e0009249019a000492482fd0c8a0b3c1668001002e000c0228187000a19e408d811d0c0219cc57581d7239a482c02484e500dd005e00080030c8a00746bf81130552482c00b8902808b011402b9248808b015c187804500af499c00040458556000486e92ed2176479c005403d80021a2401e404189ae134c51e403f95de137447e80ff0a8500e60da89cc80571a9c5ef402980364bb490f84608037000433980050992130c26580090052196430d862b0c82191427081c1003600e420c8057206217a46869175005600fc02084d71f163d9c2fb8f8c8083070438484d70082355405e8bd28083135c6aa87e9017a2d5201fc9f5148200fc6358b41060a011201fc5d71f1e3dac2b78ac4805712b44c8832312960bac01586270ade175c3ce89f48073000433980290cb219040028039104200fa01cc0010ce600a432c861b0cc2132c00d84c3000a190414d806d20c601a402d402b8646252c2eb84ad1322252c17586270a2a170426b802b05ee3712015c4d708fa111c4a38b0b094a278a014c0010ce600ac32e8645000a130c26581c1005200e497683ab039900e6155802b800200a432a866f0ce619ec002922a805301840008029098619cc26581c1000a19d432e861b0c321914015803900c6118a01cc001005219cc00280dd00b100a6000867300c2251200dc02908ba32ac33a801b005211742648005007201040928237017202c490c822b17c9010603f80008073000433980390cf6130c0e0845d116a1a9402d8041213601a614480068073130c0e0845d000a4aac01c88b48053117c33a8ccb0e3a118c6cc801b00520f1c0348d0d00e30a9c12e4069800219cc002865d0cc219143c681c100c74bb40e640578002044c21b40298002117c3398ccb08c63664014865d0cc20004322800503824bb411881cc8053340c000845f0ce619d4231800500ae1964320806300520ed2031cd750279015e002805700da0aa202bc00108be19cc33d866f000a0e2419d82a90caa188a00dc001000a006c6f8867300ae19ec1c44057803600141c0403f80021964320813c8073000426492ff00fe048a000c039000a000401f805700da36aa01fc0390002015c072811705360b5c03886fa800300fc00080391a8a025c01fc06300d200e4017800500e200fc6f28599013a3f9a031c039005e018a034c039005e001403681171bca1664782406380060c3a030c00500d9000604780f10186050409680010c4e01a433486f30fa500fe00183bb015a10ca01cc06300c203c4047803f1f2a1ccc01c82f9035a0c82030c08f00c20bc4061406180c2026c04780a100ee00fc03180030c521a5c3e680c31b7e051c23d837d0149018606180a100ee018404180750dee000435d80c08107018400191510002020c2e480910ba203042b684b90072398c6d884a317d607942178dcd01520d041db8d3a8107018403ac083011e02642e8807480ef030c047808b00ee021c04dc0bf097a018a043c2a505e20c3c07a803f05ae367434b873d0e32069c00786391a5e079a03bc30f01ea00fc03b8087022e0a6c1ee408785e200fc11686f70002103431c80a1059605e468987c90e321bbc2e8819280ef0c3c07a841700ee172437b85f305ae2b1c54c85991bca3f9a03bc11701420bc42a88060807f02842d88060802b06ec043400783820c5a002c0150136000401f8005019e0282002c01500ee029c85c800505ae07040a48d4b000d01de053801500ed029e04d803f002a00142cc811705360b5c7e54007813600540038077014d035e7b68e2703ce04cc87d8efa816b3d6480e849f202d026e00a800505ae0aac0d5810b002a026c01f80e706b20a9c08180d7020a04a405a410582ca42da073c015007e00146688437027e039a081c53d054e)) (q (ReplayFast.packedGroup 6 0x5c1b68559006a38f40b38e42806b0064043804f01d2018a010c0190116021c00b8344803f153c06584f4802f013c00c80871ad6022c02b80170a9e032c84b84f5008e41da00bc00b00ae013c00c80871ad6026c00f804500b20c3c0e0804b0bc60dfc26287851036039c05d841b002e15541128087011e421c201816112860084031803f01d2387a00fc00b00ae0064043808b003e026c4698161011e174c157401f801600640438d6b009e007c1bf809b00c2411402a858307ea031401a800880ab013c8de80ea809f0064043805b01c6006426d8019010e453c027804501ce0c3c068404f80320a6c0438d6b011601540388045061e013c10d8e1e80e3015400c80871ad60a6c26c80e30bbe1554045808f008a0164187818f001211d4228807100fe09c43a085d30b520fe4149822925ce00fc0a5407f9c4204c478e4071801624d41538ef7026e388202ac0890032009e043818880430624044401f8032021c02c401980160064047809d013219c40e08c71003e05b4038401f808a023c04e80992292006411b820b18e20704571801d0ce217ac2b58297055e32840b48ea080330064047809d01320704085808f013a026400c8005038219cc0428bed005e0e0200ec099038219cc00f4019803a006424489f28033023c04e8021013207045718019008a105c0d38027009326bc4e38049075a08ea013c08f013a008404c81c1008a105c0d387c1011e027404c8ae30032009c56d862914e21cf2013c629004e0c9407b87328033002c339866b0ce2023c067851b00fe051482382a700322eaa00ec08f013a02648a490f9008a007420b81a7145e18a404f80a50126029c047809d0132015411d40a795ae03248d68305188217c47ea40a585ee26d204fc08f013a02644fc409396aa29dc2de8adc811327cc01389ae8043023c04e8099229e0114047809d0536026400e808900423f540948fd08113018c05080ef23ed02160728461240605a4078407f8106384a015c9b913fa009e14680a080470db4732809e803f0cac783401d95c2219200cc0f90c45005e00b80270705005e015808f0ce201fc0118017016200641538045023e22d200cc02b010a17240598227003a007c011801920a62afa042c02b0cea19c4336801f00460064829808f004e0e0404284371d1a11b40444085804e0e0400e808b00320dc434f808f005619b400f802320a6005c25080850113469406f4085800a157c045846f08da4cd4044402b808a009c1c08005002e00ac23680850a120074570808b0b5211bc044c0f5150e013c6848816810b00ac0138381003a0014237861f002e008c00c800b0136022405f80848113008c00c8437208a021608788b48057007c011801920a6023c0138ae10771007600f80230032414c047809d0cd6188c059801d0bd6398a00ec08f003e008c00c9053003a07742ea401d80b2029400f80230032414c00b801d03c611bc090401d8162023c04e809900b2002427280050ce200ac04286730166009c00c8e0d15a616a4789908701560072042c0b1029900ae0138017011e007c011801920a62cb404e86730cd605cc0ba80d9011245bc1c0846d252e00740044017816617ac00b402181e6034c5774017804e0e0400280d501c600840158675002e06ec06e89531dc9005e053802b0cea009c1c080d501c2038c1c1855f011600142d48101016a007c011801920a6152c05880b30382435c8e582a703c6005c6de8226802f001400b402b804e0e0406a80e301b60e0c053808b000a16a408080210162008c33b802b010a002427e92b70796018401ac0cb01d2024c71f402b81aa038c06d80270706029c0458381000a16a408080210cee01840e084cd079603a4015401781420d1400b8ebb1fae3edc01a8f9e8203026c00540a7804e0e04002909107060354071802101b602c4011801f0032029c83386711c1a23542d4800921ae421c00e4003800625d207ac30f01ea3ffc57780d3102d03d6187804f043638d2027caef006224a200dc01b000a0e243ba909e8003013c00040f38442000201bc03700010216042800081e3054c00040e7989a0002072c46700010376084800081af395c00040cfa5f60002066d0ab0001030e9688000817f49cc00040bda19a000205ac679000102b61648000815319ec00040a7a10a0002052d07b0001027632c80008137195c00040998d12000204bc653000102463218000811f1904000408b8b0e0002043c58b0001020e2c6800080ff19740004079854e002a03bc001006e4b44529406b80024b440354075947a0df452a4073800625e2037c00311d101b6001891880d301141874063808a0c3c92480631efa04e40078e3480c7018c7938045052a0cac71a81371dfd018e0958131025e3bfc71a91e71ef901868c78045061e492471a8131027204dc7938f7d06563bfa02ec189010228ba02dc00500b301b400540578002002c002802f0521000e4f98003008a015c517885f138d015e02289c70002015c31389f3060a000c23482f9001601b40d682610fd21cf42678b9511e5015e000800308d227cc17c8a3101420764026913d084e28ca026c0010b8e1a24005806d03e60832025c5e320c9000e00184b50011011600082d50015000e51580010096011451880370006271a025c04514620284515800113e6) (q (ReplayFast.packedGroup 6 0x1c14d80011ec604e470f4001800a002c02290fb0172001c00181e5000202240c480870bda00ac0468008802334f400c8ee0801b002c022800303ca0cac157400b808a492400080690016005c043918f150d002e0028011001a01a4005808d000e0a6c05089fd005628cc4dc8f1b091200a40988a55095a00f470f401180d200340098011150d004e000918f2282021c14440118b9a001c14d8045000607940d38021219234dc4d489a5134e18e4922400da3be000a003c00303ca0004003808700a6179400482af008a01a4924800b9e5a04bc0988f8323ce38e2004c04500d2492415790fb19f20cac71c81391f05001e00080070ab20624002800100b20114003837f0116492418780a1000607942b6806f146228d406080230ba2314a003c005231e0114924830f07760004080859303120204009806e8007001c159830f00120c1431c80a10002000c005800d011a44b418587cf003e279438381a7001e0a9404a400d860a021c31c856d14ba460c532400b8002463c02c859307760dfc00b8773150d000e00280010106000c0c4806e800700140038009060a0acc18780010106463c1dd808b0c720284080856d1daa000c51989e7144618a417884bd0b76003403388cf0d461bbc66f8192800700040808ed5000e002418280a1000619942d785bb066a02fc0da8a1e800702340008083000e002418280a10ada1d14076805f00ce000c1764009800e0acc0508001020215b400488e324de0c3c00580110106022c8c789fd07761d1476a806713e1004600289f3004e0042004c00513e618a44ec800b1a8e0022005c00513e616e400589fa800f0014003804500a2271a003c0050142000402289c7000e273c005c0830311001e02289c3000e0bc44e04007800a271c2b680a321162744043803080070004045808301ae1794029859b0602359a000c001000600d4061801a800301149248007000603fc050800b008a005448e8069022203f40008171018e04d400cc1371c1d000602288df11c218e415282bb0d461c1c3ea8735225a1cbc478800110190056005800701fa22d4003804501fa00649248014803301145708064802b002c003800f0085002e00380fd19c20054050800b051a005c022800701fa31b42fb85fb00c6038c00c801d060a269465581508033059407e807b026e006200ec0151906001a00ac0450029002e005801d05d2001c0228015004900767378006802b00740568eac80170a6c022800701fa31c402580c3019a3ab430b800b055d000e002800701fa000c655804501420eb451880050b7227cc4e389dd026a06fc17f8a2b0186105a005c0fd017e131c00a82530eda0092001c005008a001c07e829b0112002c0618001005a0094063800319c229f2001c00513e63fcc0368073084e000a016c0050132011411784c700dd009607e802e80170014044829b13e6011400380fd145e06d4012808f01220abc016800b1d5a00be09b8db680170114005402d99860ba40958f0a804b00b400380fd004a031c0c8809c805b00140374025800a27cc51781b501120a6c022800701fa04dc6db809d003a382a00dc0050035002e00380fd116a048c0128388800f00bc00280450142001c00580c300020334026861701ce4924016804108f600ec5198a310a521be2016c005018600b423d89f500fa0bc44ef402d800a0c3c57785e516564022005c0050072002c4f180a1005a0014517847b147900b600282f1082e011423489cd00ee00b403a400b800a105c05081b50912002c01b800500660bc43978733059628c2019c00513b9002e002800b08fa2dfa005c00501f628aa003c0a1000e00bc022829b0066030c05e800b007e0554020811508f6001414d8045008e3b2c37a8aef1de9011e00289f3017a055414d804525da01a41828f1a8083030c035856f147d00fe77c92ed1e3e04bc0988f6923ce3892005c0050066030c0058088806700cc002803993e600d624489f88067001420b8045000e00d431480330b7200fc14682f71862310401c403f806a12244da40338c52070c4db8005082e16f417b8c41006630c201ac005082e01140038a2f036a0122017c005005d001e0028007005f0164061805c80530a346c788ce800f001c0028037003727d423d89f2800f001401b804501421f0400385bd051a006c0149247084e01ac20b8c410c5230f2014c0371391006e00280a1000e1f04022801b08f6271a00dc28d1b6a135c0044007800a00dc0508007227a002e23d89b0800f1f0401b829b008a02840058a750c72001a005c0a1008a0a6c3e08637000f001418788fd063e3f5477a8d8f1b661ccc03c85d10be21a5c3618abb097a2aba002c007000a0164054801a800f006c02d802f0202026400580af016e3514690843d0bd6001a005c017008a19cc3358099001600142908623001200a48ea830f09c2492440680411efd00a600280450052016c1d2845b116900ce0da8b4e8043005c10c401f93f649144f240199bda04ac6fd400b812e002a00bc019010e016c00b804f0032021c6b5808b0a960db42ac855f0aaa007c010803f006a011c14d90651a42341413a9219045a426402a8e331c3a168401982b3056e37dc0c7812480ab03a48098fc702f6402a023ce2101d23f5a01fcfb701d2386201ac0210032021c6b5804f0116) (ReplayFast.packedGroup 1 0x28402280070536002c48e806924920004063800f052a4be468b81711ec6374c471400180d20114924800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33057 : (runProg 6 (evenMask 217) (s33057,get4 s33057 0) p33057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h89 h90 h93 h94 h96 h99 h103 h108 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7774,(R u1 Z4 1)⟩,⟨(R Z942 u20 20),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1971,(R Z5699 u120 120),Z1971,Z1971⟩,⟨(R Z2904 u64 64),(R Z6769 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z269,Z4516,Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5226 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5825 u109 109) u120 120),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6926,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4927,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1556,(R Z5431 u96 96),Z1556,Z1556⟩,⟨Z2489,Z6128,Z2489,Z2489⟩,⟨Z3522,Z7143,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),Z5023,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R Z5543 u93 93) u109 109),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨Z2683,Z6472,Z2683,Z2683⟩,⟨Z3784,Z7459,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5142 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2044,(R Z5734 u117 117),Z2044,Z2044⟩,⟨(R u121 Z2961 121),Z6831,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4589 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5251,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2313,(R Z5866 u120 120),Z2313,Z2313⟩,⟨Z3335,Z6980,Z3335,Z3335⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4960,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5456 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6224,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7248 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),(R Z5052 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1845 99),(R Z5591 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2735,(R Z6557 u28 28),Z2735,Z2735⟩,⟨Z3832,Z7566,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4313 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,(R (R Z5160 u20 20) u84 84),Z1098,Z1098⟩,⟨Z2083,(R Z5763 u109 109),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6861,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4652,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R Z5277 u109 109),Z1374,Z1374⟩,⟨(R u62 Z2368 62),Z5972,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,Z7025,Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z4981 u96 96),Z615,Z615⟩,⟨Z1712,(R Z5478 u120 120),Z1712,Z1712⟩,⟨(R Z2607 u122 122),Z6296,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3661,(R Z7333 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1888,(R (R Z5621 u96 96) u117 117),Z1888,Z1888⟩,⟨(R u62 Z2790 62),Z6684,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,Z7657,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4407 u93 93) u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5793 u109 109) u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6893,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1455,Z5305,Z1455,Z1455⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6044,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3458,Z7073,Z3458,Z3458⟩⟩,⟨⟨Z675,Z5002,Z675,Z675⟩,⟨Z1753,(R (R Z5509 u93 93) u96 96),Z1753,Z1753⟩,⟨(R u99 Z2651 99),Z6368,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3735,Z7431,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z5655 u109 109),Z1937,Z1937⟩,⟨(R u63 Z2839 63),Z6732,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4083,(R Z7733 u28 28),Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4144 u20 20) u84 84),Z7796,(R u1 Z12 1)⟩,⟨Z961,(R (R Z5129 u20 20) u84 84),Z961,Z961⟩,⟨Z1975,Z5708,Z1975,Z1975⟩,⟨(R u57 Z2937 57),Z6777,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z288,Z4528,Z288,Z288⟩,⟨Z1177,(R Z5235 u96 96),Z1177,Z1177⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u126 Z3302 126),(R Z6936 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z484,Z4931,Z484,Z484⟩,⟨(R u63 Z1566 63),(R (R Z5435 u96 96) u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2502 u108 108),Z6160,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3531,Z7176,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z5030 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R Z5551 u93 93) u109 109),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨Z2695,Z6492,Z2695,Z2695⟩,⟨Z3803,Z7482,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4183 u20 20) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5146 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2054,(R Z5740 u120 120),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4608 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5260 u109 109),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z5886,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3353,Z6991,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z548 12),(R Z4967 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1666 1),(R Z5460 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6240,Z2576,Z2576⟩,⟨Z3596,Z7262,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u99 Z1851 99),(R (R Z5600 u96 96) u109 109),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2743 u61 61),Z6580,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3854,(R Z7589 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4339 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1106,Z1106⟩,⟨(R u121 Z2112 121),Z5769,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z6875,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4663 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z5988,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4985 u96 96),Z625,Z625⟩,⟨Z1729,(R Z5483 u109 109),Z1729,Z1729⟩,⟨(R Z2612 u122 122),(R Z6309 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3671,Z7340,Z3671,Z3671⟩⟩,⟨⟨Z811,(R (R Z5093 u20 20) u84 84),Z811,Z811⟩,⟨Z1897,(R (R Z5626 u96 96) u109 109),Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6708,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3880,(R Z7688 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z5798 u117 117),Z2189,Z2189⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6899,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4911 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,(R (R Z5418 u93 93) u96 96),Z1464,Z1464⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6060,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3488,Z7084,Z3488,Z3488⟩⟩,⟨⟨Z680,(R Z5008 u117 117),Z680,Z680⟩,⟨Z1757,(R (R (R Z5513 u93 93) u96 96) u109 109),Z1757,Z1757⟩,⟨(R u99 Z2659 99),Z6404,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3741,Z7442,Z3741,Z3741⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1951,Z5663,Z1951,Z1951⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6739,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨(R Z4092 u109 109),(R Z7740 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4159 u20 20) u84 84) u109 109),Z7810,(R u1 Z17 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5133 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),(R Z5717 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6791,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R Z4544 u120 120),Z293,Z293⟩,⟨(R Z1203 u20 20),(R Z5240 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5850 u120 120),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3320,Z6950,Z3320,Z3320⟩⟩,⟨⟨Z493,(R Z4952 u93 93),Z493,Z493⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5439 u96 96) u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2506 u108 108),Z6180,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3548,Z7200,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z733 71),Z5036,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1831,Z1831⟩,⟨(R (R Z2714 u84 84) u120 120),Z6500,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3809,(R Z7491 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4199 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R (R Z5151 u20 20) u84 84),Z1078,Z1078⟩,⟨Z2069,(R (R Z5747 u117 117) u120 120),Z2069,Z2069⟩,⟨(R u57 Z3021 57),(R Z6846 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4627 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5265 u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z5910,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R (R Z4971 u93 93) u109 109),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u65 Z1692 65),Z5468,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z6256 u28 28),Z2585,Z2585⟩,⟨Z3614,Z7267,Z3614,Z3614⟩⟩,⟨⟨Z774,(R (R Z5064 u20 20) u84 84),Z774,Z774⟩,⟨Z1860,(R Z5608 u96 96),Z1860,Z1860⟩,⟨(R u62 Z2774 62),Z6600,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3861,(R Z7595 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4371 u93 93) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5779 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3102,Z6885,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z344 7),(R Z4683 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u89 89),(R (R Z5289 u109 109) u120 120),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2402,Z6008,Z2402,Z2402⟩,⟨Z3445,Z7051,Z3445,Z3445⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4989 u96 96),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1740,Z5489,Z1740,Z1740⟩,⟨Z2631,Z6328,Z2631,Z2631⟩,⟨Z3690,(R Z7360 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5097 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5634 u96 96) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u63 Z2827 63),Z6716,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3884,Z7700,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4435 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5208 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2232 99),(R Z5804 u120 120),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3201 126),Z6906,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4916 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1504 62),(R Z5422 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u44 Z2459 44),Z6092,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3500,Z7107,Z3500,Z3500⟩⟩,⟨⟨(R Z699 u94 94),Z5014,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1761,(R (R (R Z5518 u93 93) u96 96) u120 120),Z1761,Z1761⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3759,(R Z7447 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1956,Z5674,Z1956,Z1956⟩,⟨Z2879,Z6753,Z2879,Z2879⟩,⟨(R Z4111 u120 120),(R Z7747 u28 28),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4171 u20 20) u84 84),Z7841,(R u65 Z22 65)⟩,⟨Z1041,(R (R Z5138 u20 20) u84 84),Z1041,Z1041⟩,⟨Z2030,(R Z5727 u109 109),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,Z4572,Z297,Z297⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5245 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2299,(R Z5858 u117 117),Z2299,Z2299⟩,⟨Z3325,(R Z6972 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z532,Z4956,Z532,Z532⟩,⟨Z1608,Z5447,Z1608,Z1608⟩,⟨(R u57 Z2518 57),(R Z6196 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z742 71),Z5040,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1835 44),(R (R Z5578 u93 93) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6524,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3826,Z7520,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4239 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R Z5155 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z2078 u103 103),Z5754,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6855,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4636 u109 109) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2362 62),Z5956,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7010,Z3380,Z3380⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R (R Z4976 u93 93) u120 120),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5473 u109 109),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2598,Z6276,Z2598,Z2598⟩,⟨Z3618,Z7298,Z3618,Z3618⟩⟩,⟨⟨Z788,(R (R Z5068 u20 20) u84 84),Z788,Z788⟩,⟨Z1873,(R Z5615 u96 96),Z1873,Z1873⟩,⟨(R u62 Z2783 62),Z6664,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3868,Z7634,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4387 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u94 94),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2161,(R Z5789 u109 109),Z2161,Z2161⟩,⟨(R (R Z3118 u108 108) u122 122),Z6889,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4712 u117 117) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1448,Z5296,Z1448,Z1448⟩,⟨(R u63 Z2415 63),Z6028,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3451,Z7060,Z3451,Z3451⟩⟩,⟨⟨Z654,(R Z4994 u109 109),Z654,Z654⟩,⟨Z1746,(R Z5495 u117 117),Z1746,Z1746⟩,⟨(R u99 Z2645 99),Z6348,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3708,Z7390,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1927,(R (R Z5643 u96 96) u117 117),Z1927,Z1927⟩,⟨(R u63 Z2833 63),Z6723,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7710,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z247,(R Z4447 u96 96),Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5222 u93 93) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2245 44),(R (R Z5819 u109 109) u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3228 63),Z6920,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4923 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1516 62),(R Z5426 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2478 u64 64),Z6112,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3506,Z7126,Z3506,Z3506⟩⟩,⟨⟨(R Z704 u94 94),(R Z5018 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u99 Z1793 99),(R Z5536 u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2674,Z6448,Z2674,Z2674⟩,⟨Z3776,(R Z7452 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z5691,Z1963,Z1963⟩,⟨Z2888,Z6762,Z2888,Z2888⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7766 u28 28),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7775,(R u1 Z5 1)⟩,⟨Z943,(R (R (R Z5125 u20 20) u84 84) u96 96),Z943,Z943⟩,⟨Z1972,Z5700,Z1972,Z1972⟩,⟨(R u57 Z2933 57),Z6771,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z270,(R Z4523 u109 109),Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R Z5227 u93 93) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5826 u109 109),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6929,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,Z4928,Z473,Z473⟩,⟨(R u63 Z1557 63),(R Z5432 u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2495,(R Z6132 u28 28),Z2495,Z2495⟩,⟨Z3524,Z7146,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R Z5025 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z5544 u93 93),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R Z2689 u20 20),Z6476,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3799,Z7460,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1050,(R (R Z5143 u20 20) u84 84),Z1050,Z1050⟩,⟨Z2047,Z5736,Z2047,Z2047⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),Z6834,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4591 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5254 u117 117),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2316 u61 61),(R (R Z5869 u117 117) u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4962 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5457,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z6228,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7252 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z751 71),(R Z5054 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1847 99),(R Z5592 u96 96),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2738,(R Z6564 u28 28),Z2738,Z2738⟩,⟨Z3833,(R Z7568 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4315 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1100,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1100,Z1100⟩,⟨(R u57 Z2086 57),(R (R Z5764 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z6862,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4656,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z5278,Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z5976,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,Z7026,Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z4982 u96 96),Z620,Z620⟩,⟨Z1723,Z5479,Z1723,Z1723⟩,⟨(R Z2608 u122 122),Z6300,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3663,Z7334,Z3663,Z3663⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1893,(R (R Z5622 u96 96) u120 120),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z6688,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3877,Z7658,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4408 u93 93) u117 117),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5794 u109 109),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 Z3191 62),Z6895,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1458,(R (R Z5307 u117 117) u120 120),Z1458,Z1458⟩,⟨(R (R Z2449 u103 103) u109 109),Z6048,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3469,Z7074,Z3469,Z3469⟩⟩,⟨⟨Z676,Z5003,Z676,Z676⟩,⟨Z1754,(R (R Z5510 u93 93) u96 96),Z1754,Z1754⟩,⟨(R u99 Z2655 99),Z6380,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3737,Z7435,Z3737,Z3737⟩⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1948,Z5656,Z1948,Z1948⟩,⟨Z2848,Z6733,Z2848,Z2848⟩,⟨Z4087,(R Z7736 u28 28),Z4087,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4145 u20 20) u84 84),Z7803,(R u1 Z13 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1976,(R Z5709 u109 109),Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z6782,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,Z4532,Z289,Z289⟩,⟨Z1182,(R Z5237 u96 96),Z1182,Z1182⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z5833 u109 109) u117 117),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z6937,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4933 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1574,(R Z5436 u96 96),Z1574,Z1574⟩,⟨(R Z2503 u108 108),Z6168,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3545,Z7191,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5032 u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z5552 u93 93),Z1818,Z1818⟩,⟨Z2700,(R Z6493 u28 28),Z2700,Z2700⟩,⟨Z3805,Z7486,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4184 u20 20) u84 84),Z35,Z35⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5148 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2055,Z5741,Z2055,Z2055⟩,⟨Z3018,(R Z6842 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R Z4621 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5261,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z5894,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3357,(R Z6992 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z4968 u93 93),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u1 Z1677 1),Z5464,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2579,Z6244,Z2579,Z2579⟩,⟨Z3609,Z7263,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z5061 u20 20) u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u99 Z1854 99),(R Z5601 u96 96),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2744 u61 61),Z6584,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3858,(R Z7591 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4343,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z6876,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4664 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u89 89),(R Z5285 u109 109),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u126 Z2393 126),(R Z5992 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7042,Z3428,Z3428⟩⟩,⟨⟨(R Z646 u93 93),(R Z4986 u96 96),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1735,(R (R Z5484 u109 109) u117 117),Z1735,Z1735⟩,⟨Z2613,(R Z6312 u28 28),Z2613,Z2613⟩,⟨Z3675,(R Z7343 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R (R Z5629 u96 96) u109 109) u120 120),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6712,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3881,(R Z7695 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4427 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2196 44),(R Z5799 u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3195 126),Z6900,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u61 61),(R Z5419 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3489,Z7086,Z3489,Z3489⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨Z1758,(R (R Z5514 u93 93) u96 96),Z1758,Z1758⟩,⟨Z2661,Z6408,Z2661,Z2661⟩,⟨Z3754,Z7443,Z3754,Z3754⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1952,(R Z5669 u120 120),Z1952,Z1952⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6746,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z4095,(R Z7742 u28 28),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7811,(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨(R Z1205 u20 20),(R Z5241 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5854 u120 120),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3321,Z6957,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z499 12),(R Z4953 u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5441 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),Z5037,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1832 44),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6504,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3823,Z7503,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4203 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5152 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2071,(R Z5748 u117 117),Z2071,Z2071⟩,⟨(R u57 Z3022 57),Z6848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4628 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5266,Z1341,Z1341⟩,⟨(R u62 Z2356 62),Z5918,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,(R Z6999 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z557 12),(R Z4972 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1694 65),(R Z5469 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,Z6260,Z2586,Z2586⟩,⟨Z3615,Z7278,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1863,(R Z5610 u96 96),Z1863,Z1863⟩,⟨(R u62 Z2777 62),Z6608,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,(R Z7596 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4379 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z5172 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2136,(R Z5780 u120 120),Z2136,Z2136⟩,⟨Z3104,Z6886,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1393 u89 89),(R Z5290 u109 109),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u63 Z2404 63),Z6012,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3446,Z7056,Z3446,Z3446⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4991,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1741,(R Z5490 u117 117),Z1741,Z1741⟩,⟨Z2635,Z6332,Z2635,Z2635⟩,⟨Z3691,Z7364,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,(R (R Z5635 u96 96) u120 120),Z1924,Z1924⟩,⟨Z2828,Z6717,Z2828,Z2828⟩,⟨Z3885,Z7702,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4439 u96 96) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5209 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2233 99),(R (R Z5811 u117 117) u120 120),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3202 126),Z6909,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1509 62),(R (R Z5423 u93 93) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u44 Z2461 44),Z6100,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3501,Z7112,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u94 94),Z5015,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1762,(R (R Z5519 u93 93) u96 96),Z1762,Z1762⟩,⟨Z2669,Z6432,Z2669,Z2669⟩,⟨Z3762,(R Z7448 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1957,(R Z5677 u120 120),Z1957,Z1957⟩,⟨Z2882,(R Z6754 u28 28),Z2882,Z2882⟩,⟨(R Z4112 u120 120),(R Z7754 u28 28),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4172 u20 20) u84 84),Z7842,(R u65 Z23 65)⟩,⟨Z1044,(R (R Z5139 u20 20) u84 84),Z1044,Z1044⟩,⟨Z2031,(R (R Z5728 u109 109) u117 117),Z2031,Z2031⟩,⟨(R u121 Z2956 121),Z6818,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R Z4575 u117 117),Z298,Z298⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5247,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2304,(R Z5860 u120 120),Z2304,Z2304⟩,⟨Z3326,Z6973,Z3326,Z3326⟩⟩,⟨⟨Z535,Z4957,Z535,Z535⟩,⟨Z1614,Z5448,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6200,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7239,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),(R Z5043 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1836 44),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2722,Z6532,Z2722,Z2722⟩,⟨Z3827,(R Z7522 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4240 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1087,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1087,Z1087⟩,⟨(R (R Z2079 u103 103) u120 120),Z5755,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3032 57),Z6857,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R Z4639 u109 109) u120 120),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R Z1364 u28 28),(R Z5273 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2364 62),Z5960,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z7011,Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4977 u93 93),Z599,Z599⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5474,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2599,Z6284,Z2599,Z2599⟩,⟨Z3619,Z7299,Z3619,Z3619⟩⟩,⟨⟨Z799,(R (R (R Z5069 u20 20) u84 84) u117 117),Z799,Z799⟩,⟨Z1876,(R (R Z5617 u96 96) u109 109),Z1876,Z1876⟩,⟨(R u62 Z2786 62),Z6668,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3873,Z7641,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4391 u93 93) u109 109),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5176 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,(R Z5790 u109 109),Z2171,Z2171⟩,⟨(R Z3119 u122 122),Z6890,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4716 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1449,(R Z5299 u117 117),Z1449,Z1449⟩,⟨(R u63 Z2417 63),Z6032,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3452,Z7062,Z3452,Z3452⟩⟩,⟨⟨Z656,Z4995,Z656,Z656⟩,⟨Z1749,(R Z5499 u117 117),Z1749,Z1749⟩,⟨Z2646,Z6352,Z2646,Z2646⟩,⟨Z3710,Z7408,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R (R Z5644 u96 96) u120 120),Z1928,Z1928⟩,⟨(R u63 Z2834 63),Z6725,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z4063,Z7724,Z4063,Z4063⟩⟩⟩,⟨⟨⟨Z259,(R (R Z4455 u96 96) u117 117),Z259,Z259⟩,⟨(R u71 Z1165 71),(R Z5223 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z5820 u109 109) u120 120),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3229 63),(R Z6922 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4924 u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u62 Z1520 62),(R (R Z5427 u93 93) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2482,Z6116,Z2482,Z2482⟩,⟨Z3517,(R Z7128 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨(R u99 Z1794 99),(R Z5537 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2677,Z6452,Z2677,Z2677⟩,⟨Z3778,Z7455,Z3778,Z3778⟩⟩,⟨⟨Z917,(R (R (R Z5121 u20 20) u84 84) u96 96),Z917,Z917⟩,⟨Z1965,Z5693,Z1965,Z1965⟩,⟨Z2897,Z6763,Z2897,Z2897⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7767 u28 28),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7788,(R u1 Z6 1)⟩,⟨Z954,(R (R Z5127 u20 20) u84 84),Z954,Z954⟩,⟨Z1973,(R (R Z5702 u117 117) u120 120),Z1973,Z1973⟩,⟨(R u57 Z2935 57),Z6773,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z271,(R Z4524 u109 109),Z271,Z271⟩,⟨(R u71 Z1174 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2253 44),(R (R Z5828 u109 109) u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6931,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4929 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1560 63),(R Z5433 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2500,Z6136,Z2500,Z2500⟩,⟨Z3527,Z7147,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),(R Z5026 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5547 u93 93) u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2691 u20 20),Z6484,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3800,Z7465,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2052,Z5738,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6837,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4595,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R Z5255 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u61 61),Z5874,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4964,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5458,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2556 u117 117),Z6232,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,(R Z7255 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z754,(R (R Z5058 u20 20) u84 84),Z754,Z754⟩,⟨(R u99 Z1848 99),(R (R Z5594 u96 96) u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2740 u61 61),(R Z6568 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3835,(R Z7578 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4316 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5163 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R (R Z5765 u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6869,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4659 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨(R u126 Z2388 126),Z5980,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7030,Z3390,Z3390⟩⟩,⟨⟨Z621,(R (R Z4983 u96 96) u109 109),Z621,Z621⟩,⟨Z1724,(R Z5481 u109 109),Z1724,Z1724⟩,⟨(R Z2610 u122 122),Z6304,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3665,Z7337,Z3665,Z3665⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5090 u20 20) u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1894,(R Z5623 u96 96),Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z6704,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3878,Z7659,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4409 u93 93) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2187 u122 122),Z5796,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3192 62),Z6896,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4909 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1459,(R Z5308 u117 117),Z1459,Z1459⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6052,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3471,Z7080,Z3471,Z3471⟩⟩,⟨⟨Z677,(R Z5004 u109 109),Z677,Z677⟩,⟨Z1755,(R (R Z5511 u93 93) u96 96),Z1755,Z1755⟩,⟨(R u99 Z2656 99),Z6392,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3738,Z7439,Z3738,Z3738⟩⟩,⟨⟨Z864,(R (R (R Z5109 u20 20) u84 84) u93 93),Z864,Z864⟩,⟨Z1949,(R Z5659 u117 117),Z1949,Z1949⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6737,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z4088,(R Z7738 u28 28),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4148 u20 20) u84 84),Z7806,(R u1 Z15 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5131 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z5710,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6783 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,Z4536,Z291,Z291⟩,⟨Z1197,(R Z5238 u96 96),Z1197,Z1197⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5844 u120 120),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3318,Z6938,Z3318,Z3318⟩⟩,⟨⟨(R u90 Z486 90),(R Z4934 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5437 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2504,Z6172,Z2504,Z2504⟩,⟨Z3546,(R Z7192 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5033 u109 109) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1829 44),(R (R Z5559 u93 93) u109 109),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2706,(R Z6496 u28 28),Z2706,Z2706⟩,⟨Z3806,Z7487,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1076,Z1076⟩,⟨Z2056,(R Z5744 u120 120),Z2056,Z2056⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6843 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4623 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5262,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2348,Z5898,Z2348,Z2348⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z551 12),(R Z4969 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1678 1),(R Z5465 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2581,Z6248,Z2581,Z2581⟩,⟨Z3610,Z7264,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5062 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1856,(R Z5602 u96 96),Z1856,Z1856⟩,⟨(R Z2745 u61 61),Z6592,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3859,(R Z7592 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4359 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z5776 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6881,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4679 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u89 89),(R Z5286 u109 109),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u126 Z2394 126),Z5996,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,(R Z7043 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4987 u96 96) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1738,(R (R Z5485 u109 109) u120 120),Z1738,Z1738⟩,⟨Z2620,Z6316,Z2620,Z2620⟩,⟨Z3677,Z7344,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5095 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5632 u96 96),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2825,Z6713,Z2825,Z2825⟩,⟨Z3882,(R Z7696 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4431 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2226 99),Z5800,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3197 126),Z6903,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4914 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u61 61),(R Z5420 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u44 Z2455 44),Z6080,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3491,(R Z7097 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z689,Z5012,Z689,Z689⟩,⟨Z1759,(R (R Z5515 u93 93) u96 96),Z1759,Z1759⟩,⟨Z2666,(R Z6412 u28 28),Z2666,Z2666⟩,⟨Z3755,(R Z7444 u28 28),Z3755,Z3755⟩⟩,⟨⟨Z897,(R (R (R Z5113 u20 20) u84 84) u93 93),Z897,Z897⟩,⟨Z1953,Z5670,Z1953,Z1953⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6747,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨Z4099,(R Z7743 u28 28),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4161 u20 20) u84 84),Z7815,(R u65 Z20 65)⟩,⟨Z1032,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6795,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z295,(R Z4560 u109 109),Z295,Z295⟩,⟨Z1206,(R (R Z5243 u96 96) u117 117),Z1206,Z1206⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5855,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3322,(R Z6961 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z503 12),Z4954,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5443,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6188,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,Z7204,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z739 71),(R Z5038 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1833 44),(R Z5570 u93 93),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2716 u84 84),Z6512,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3824,Z7510,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4223 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1080,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1080,Z1080⟩,⟨Z2074,(R Z5750 u120 120),Z2074,Z2074⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6851,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4632 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,(R Z5269 u109 109),Z1352,Z1352⟩,⟨(R u62 Z2358 62),Z5942,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z4973 u93 93),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u65 Z1695 65),(R Z5470 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z6264,Z2589,Z2589⟩,⟨Z3616,Z7295,Z3616,Z3616⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5066 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1870 u108 108),(R Z5612 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2780 62),Z6628,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3864,Z7603,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5173 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2147 44),(R (R Z5783 u117 117) u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3106,Z6887,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z362 71),(R Z4700 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1424 90),(R Z5294 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2407 63),Z6020,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3447,(R Z7058 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z652,Z4992,Z652,Z652⟩,⟨Z1743,(R Z5491 u120 120),Z1743,Z1743⟩,⟨(R u99 Z2642 99),Z6337,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3694,Z7372,Z3694,Z3694⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,(R Z5636 u96 96),Z1925,Z1925⟩,⟨Z2829,Z6719,Z2829,Z2829⟩,⟨Z3886,Z7703,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4440 u96 96) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5213,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),(R Z5817 u109 109),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3207 126),Z6911,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1510 62),(R Z5424 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2463,Z6104,Z2463,Z2463⟩,⟨Z3503,Z7119,Z3503,Z3503⟩⟩,⟨⟨(R Z702 u94 94),Z5016,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1763,(R Z5525 u93 93),Z1763,Z1763⟩,⟨Z2671,Z6440,Z2671,Z2671⟩,⟨Z3763,(R Z7450 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z909,(R (R (R Z5118 u20 20) u84 84) u96 96),Z909,Z909⟩,⟨Z1960,Z5678,Z1960,Z1960⟩,⟨Z2884,Z6755,Z2884,Z2884⟩,⟨Z4116,(R Z7757 u28 28),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4173 u20 20) u84 84) u117 117),Z7846,(R u65 Z28 65)⟩,⟨Z1046,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1046,Z1046⟩,⟨Z2041,(R Z5730 u109 109),Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z6821,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4579 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5248,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2306,(R (R Z5863 u117 117) u120 120),Z2306,Z2306⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨Z538,(R Z4958 u109 109),Z538,Z538⟩,⟨Z1620,(R Z5450 u117 117),Z1620,Z1620⟩,⟨(R u121 Z2541 121),Z6212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7240,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z746 71),(R Z5047 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,(R Z5587 u96 96),Z1837,Z1837⟩,⟨Z2729,(R Z6533 u28 28),Z2729,Z2729⟩,⟨Z3829,Z7537,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4244 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5158 u20 20) u84 84),Z1088,Z1088⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5757 u117 117),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z3033 57),Z6858,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R (R Z4640 u109 109) u120 120),Z334,Z334⟩,⟨Z1372,(R Z5274 u120 120),Z1372,Z1372⟩,⟨(R u62 Z2365 62),Z5964,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z4979 u96 96),Z606,Z606⟩,⟨(R u65 Z1703 65),Z5475,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6288,Z2602,Z2602⟩,⟨Z3620,Z7320,Z3620,Z3620⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1879,(R Z5618 u96 96),Z1879,Z1879⟩,⟨(R u62 Z2787 62),Z6672,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3874,(R Z7650 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4392 u93 93) u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1128 u94 94),(R (R Z5178 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2180,(R Z5791 u109 109),Z2180,Z2180⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6891 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4904 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1450,(R Z5300 u120 120),Z1450,Z1450⟩,⟨Z2423,Z6036,Z2423,Z2423⟩,⟨Z3454,Z7070,Z3454,Z3454⟩⟩,⟨⟨Z657,(R Z4998 u117 117),Z657,Z657⟩,⟨Z1750,(R Z5500 u120 120),Z1750,Z1750⟩,⟨(R u99 Z2647 99),Z6356,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3713,(R Z7413 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R (R (R Z5647 u96 96) u117 117) u120 120),Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z6726,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4069 u96 96),Z7730,(R Z4069 u96 96),(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4459 u96 96) u120 120),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5224 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5821 u109 109),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3230 63),Z6923,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z440,Z4925,Z440,Z440⟩,⟨Z1553,(R (R Z5428 u93 93) u120 120),Z1553,Z1553⟩,⟨Z2484,Z6120,Z2484,Z2484⟩,⟨Z3519,Z7139,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z5021 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1799 99),(R (R Z5538 u93 93) u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2678,(R Z6456 u28 28),Z2678,Z2678⟩,⟨Z3780,Z7456,Z3780,Z3780⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,(R Z5695 u120 120),Z1966,Z1966⟩,⟨(R Z2899 u64 64),Z6764,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7768 u28 28),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7789,(R u1 Z7 1)⟩,⟨Z958,(R (R Z5128 u20 20) u84 84),Z958,Z958⟩,⟨Z1974,(R Z5705 u120 120),Z1974,Z1974⟩,⟨(R u57 Z2936 57),Z6774,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z287,Z4527,Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5233 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2254 44),(R (R Z5829 u109 109) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6934,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4930,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1563 63),(R Z5434 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2501 u108 108),Z6148,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3528,Z7158,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R Z5029 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),(R Z5549 u93 93),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨Z2694,Z6488,Z2694,Z2694⟩,⟨Z3801,Z7481,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2053,(R Z5739 u117 117),Z2053,Z2053⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4607 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1328 90),Z5256,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2319 u61 61),Z5878,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4966 u93 93) u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1659,Z5459,Z1659,Z1659⟩,⟨Z2560,Z6236,Z2560,Z2560⟩,⟨Z3595,Z7260,Z3595,Z3595⟩⟩,⟨⟨Z758,(R (R (R Z5059 u20 20) u84 84) u93 93),Z758,Z758⟩,⟨(R u99 Z1850 99),(R Z5596 u96 96),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2741 u61 61),Z6572,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3837,(R Z7588 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4319 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z5766 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6872,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4660 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1377,(R Z5282 u120 120),Z1377,Z1377⟩,⟨(R u126 Z2390 126),Z5984,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7036,Z3425,Z3425⟩⟩,⟨⟨Z623,(R Z4984 u96 96),Z623,Z623⟩,⟨Z1726,(R Z5482 u109 109),Z1726,Z1726⟩,⟨(R Z2611 u122 122),Z6308,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3670,Z7338,Z3670,Z3670⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5092 u20 20) u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1895,(R (R Z5625 u96 96) u109 109),Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z6705,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3879,Z7662,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4411 u93 93) u120 120),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5797,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 Z3193 62),Z6898,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z387,(R (R Z4910 u20 20) u84 84),Z387,Z387⟩,⟨Z1461,(R Z5310 u120 120),Z1461,Z1461⟩,⟨(R (R Z2452 u103 103) u127 127),Z6056,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3472,Z7083,Z3472,Z3472⟩⟩,⟨⟨Z679,Z5006,Z679,Z679⟩,⟨Z1756,(R (R Z5512 u93 93) u96 96),Z1756,Z1756⟩,⟨(R u99 Z2658 99),Z6400,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3739,Z7441,Z3739,Z3739⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1950,Z5661,Z1950,Z1950⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6738 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4091 u109 109),(R Z7739 u28 28),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4151 u20 20) u84 84),Z7809,(R u1 Z16 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5132 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z5712,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6784,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R Z4539 u117 117),Z292,Z292⟩,⟨Z1202,(R (R Z5239 u96 96) u109 109),Z1202,Z1202⟩,⟨(R u44 Z2259 44),(R (R Z5847 u117 117) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),Z4935,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5438 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2505 u108 108),Z6176,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3547,Z7193,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z5034 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,(R (R Z5560 u93 93) u109 109),Z1830,Z1830⟩,⟨(R Z2713 u120 120),Z6497,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3808,Z7488,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4197 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5150 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2067,Z5745,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z6845 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4624 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5264 u117 117),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),Z5906,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z4970 u93 93),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5466,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2582,Z6252,Z2582,Z2582⟩,⟨Z3613,Z7266,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5063 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1857,(R (R Z5604 u96 96) u117 117),Z1857,Z1857⟩,⟨Z2772,Z6596,Z2772,Z2772⟩,⟨Z3860,(R Z7594 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4369 u93 93) u96 96),Z87,Z87⟩,⟨Z1112,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1112,Z1112⟩,⟨(R u121 Z2123 121),Z5777,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6884,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4680 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u89 89),(R (R Z5288 u109 109) u117 117),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3443,Z7044,Z3443,Z3443⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4988 u96 96) u120 120),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1739,Z5488,Z1739,Z1739⟩,⟨Z2626,Z6320,Z2626,Z2626⟩,⟨Z3689,(R Z7356 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5096 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5633 u96 96),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2826,Z6715,Z2826,Z2826⟩,⟨Z3883,Z7699,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4432 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2230 99),(R Z5803 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3198 126),Z6905,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4915 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u61 61),(R Z5421 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2458,Z6084,Z2458,Z2458⟩,⟨Z3498,Z7098,Z3498,Z3498⟩⟩,⟨⟨Z691,(R Z5013 u109 109),Z691,Z691⟩,⟨Z1760,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1760,Z1760⟩,⟨Z2667,Z6416,Z2667,Z2667⟩,⟨Z3756,(R Z7445 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1954,Z5673,Z1954,Z1954⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6749,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4107 u117 117),(R Z7746 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4168 u20 20) u84 84),Z7835,(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5136 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z5721 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,Z4568,Z296,Z296⟩,⟨(R Z1207 u20 20),(R (R Z5244 u96 96) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2297,(R (R Z5857 u117 117) u120 120),Z2297,Z2297⟩,⟨Z3323,Z6965,Z3323,Z3323⟩⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨(R (R Z1605 u93 93) u127 127),Z5444,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6192,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7217 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z740 71),(R Z5039 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,(R (R Z5577 u93 93) u117 117),Z1834,Z1834⟩,⟨(R (R Z2717 u84 84) u120 120),Z6516,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3825,Z7513,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4227,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1081,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1081,Z1081⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5753 u109 109),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6854,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4635 u109 109) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨(R u62 Z2360 62),Z5950,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z7007,Z3378,Z3378⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R (R Z4975 u93 93) u117 117),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5471,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2596,Z6272,Z2596,Z2596⟩,⟨Z3617,(R Z7297 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z782,(R (R Z5067 u20 20) u84 84),Z782,Z782⟩,⟨Z1871,(R (R Z5613 u96 96) u117 117),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6656,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,Z7607,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,(R Z4384 u93 93),Z141,Z141⟩,⟨(R Z1124 u94 94),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u44 Z2151 44),(R Z5784 u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3115,Z6888,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4711 u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5295 u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u63 Z2413 63),Z6024,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3449,Z7059,Z3449,Z3449⟩⟩,⟨⟨Z653,Z4993,Z653,Z653⟩,⟨Z1744,Z5492,Z1744,Z1744⟩,⟨Z2643,Z6340,Z2643,Z2643⟩,⟨Z3696,Z7375,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5100 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1926,(R (R Z5639 u96 96) u117 117),Z1926,Z1926⟩,⟨(R u63 Z2830 63),Z6720,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R (R Z4051 u20 20) u84 84),Z7707,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4443 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5215,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2243 44),(R Z5818 u109 109),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6912,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4919 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1515 62),(R Z5425 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2472 44),Z6108,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),(R Z5017 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1764,(R (R Z5534 u93 93) u109 109),Z1764,Z1764⟩,⟨Z2672,Z6444,Z2672,Z2672⟩,⟨Z3775,(R Z7451 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R (R Z5119 u20 20) u84 84) u96 96) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1962,Z5687,Z1962,Z1962⟩,⟨Z2885,Z6756,Z2885,Z2885⟩,⟨(R (R Z4121 u20 20) u84 84),(R Z7761 u28 28),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z5141 u20 20) u84 84),Z1047,Z1047⟩,⟨Z2042,Z5732,Z2042,Z2042⟩,⟨(R u121 Z2959 121),Z6830,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4580 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5249,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2310,(R Z5864 u117 117),Z2310,Z2310⟩,⟨Z3331,Z6979,Z3331,Z3331⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4959,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5452,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),Z6216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7246,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),(R Z5048 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1838 44),(R Z5588 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2731,(R Z6536 u28 28),Z2731,Z2731⟩,⟨Z3830,Z7541,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,(R (R Z5159 u20 20) u84 84),Z1089,Z1089⟩,⟨(R (R Z2081 u103 103) u120 120),Z5759,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z3034 57),Z6860,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4644 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨(R u62 Z2367 62),Z5968,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,Z7024,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4980 u96 96),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z5477 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6292,Z2605,Z2605⟩,⟨Z3635,(R Z7322 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5071 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1885,(R Z5619 u96 96),Z1885,Z1885⟩,⟨(R u62 Z2789 62),Z6680,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3875,Z7654,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4405 u93 93) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1129,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1129,Z1129⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5792 u109 109) u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6892,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4906 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1452,Z5301,Z1452,Z1452⟩,⟨Z2434,Z6040,Z2434,Z2434⟩,⟨Z3456,(R Z7072 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z663,Z5000,Z663,Z663⟩,⟨Z1752,(R (R Z5503 u117 117) u120 120),Z1752,Z1752⟩,⟨(R u99 Z2649 99),Z6360,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3733,Z7428,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1936,Z5653,Z1936,Z1936⟩,⟨Z2837,Z6731,Z2837,Z2837⟩,⟨(R Z4071 u96 96),Z7732,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨Z268,(R Z4484 u109 109),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5225 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2250 44),(R Z5823 u109 109),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3231 63),Z6924,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z453 12),Z4926,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1554,(R Z5429 u93 93),Z1554,Z1554⟩,⟨Z2488,Z6124,Z2488,Z2488⟩,⟨Z3521,Z7140,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),Z5022,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1805 99),(R Z5542 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2680,Z6460,Z2680,Z2680⟩,⟨Z3782,Z7458,Z3782,Z3782⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1969,Z5696,Z1969,Z1969⟩,⟨(R Z2900 u64 64),Z6767,(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨(R (R (R Z4133 u20 20) u84 84) u93 93),Z7771,(R (R (R Z4133 u20 20) u84 84) u93 93),(R (R (R Z4133 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33057 ok33057)
