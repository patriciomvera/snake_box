import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641602578033813061672) (lf 57349) (lf 57349)) (node (lf 4094074901) (lf 8634112156672061128762) (lf 4094074901) (lf 4094074901)) (node (lf 123710025179297) (lf 134705073340464) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375457) (lf 118754638495782) (lf 3375457) (lf 3375457))) (node (node (lf 139275) (lf 8486313016404165951532) (lf 139275) (lf 139275)) (node (lf 15235326147) (lf 1117010363385823316) (lf 15235326147) (lf 15235326147)) (node (lf 7584211047) (lf 1044925282630533128) (lf 7584211047) (lf 7584211047)) (lf 774711497837576199)) (node (node (lf 18143888236565) (lf 9150638997438796218412) (lf 18143888236565) (lf 18143888236565)) (node (lf 1495237412451287052) (lf 137997837049864) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577650871) (lf 7231799293808627335180) (lf 16577650871) (lf 16577650871)) (lf 105565330604086)) (node (node (lf 2751782949) (lf 7896071254737473241142) (lf 2751782949) (lf 2751782949)) (node (lf 119311441748119) (lf 1130525562327777302) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326247) (lf 7969885235038023893014) (lf 3326247) (lf 3326247)) (lf 131956428636256))) (node (node (node (lf 106663500726404) (lf 8043591156435308150824) (lf 106663500726404) (lf 106663500726404)) (node (lf 3691421737) (lf 1053947873035190336) (lf 3691421737) (lf 3691421737)) (node (lf 1053968771877191842) (lf 1130525565817438282) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3359083) (lf 108859033698352) (lf 3359083) (lf 3359083))) (node (node (lf 5436219409) (lf 8264979109117012951084) (lf 5436219409) (lf 5436219409)) (node (lf 13691822212) (lf 1080992560946430036) (lf 13691822212) (lf 13691822212)) (node (lf 16175136976) (lf 74774173007880) (lf 16175136976) (lf 16175136976)) (lf 10469802012)) (node (node (lf 6375612447) (lf 864790090139303988) (lf 6375612447) (lf 6375612447)) (node (lf 5436465223) (lf 1130511267736879112) (lf 5436465223) (lf 5436465223)) (node (lf 16779215084) (lf 972854491231895564) (lf 16779215084) (lf 16779215084)) (lf 123157785346106)) (node (node (lf 10994520700901422022666) (lf 1035927976699134006) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 66526426882133) (lf 137999447015456) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178809) (lf 7674728328156437577760) (lf 3178809) (lf 3178809)) (lf 7084306414808068325404))) (node (node (node (lf 13221601413) (lf 963862685006069800) (lf 13221601413) (lf 13221601413)) (node (lf 1414163272303001626) (lf 1080969471202197568) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1108013067185963206) (lf 630578717441228808) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3391859) (lf 909835983762571334) (lf 3391859) (lf 3391859))) (node (node (lf 10182836931262867980292) (lf 918828887621337132) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 5436399625) (lf 9150666042126304673878) (lf 5436399625) (lf 5436399625)) (node (lf 2023635) (lf 7453376393276635529224) (lf 2023635) (lf 2023635)) (lf 126455112319016)) (node (node (lf 15033958561) (lf 98962758074420) (lf 15033958561) (lf 15033958561)) (node (lf 6510223377) (lf 1130493675819008012) (lf 6510223377) (lf 6510223377)) (node (lf 3227913) (lf 738671705970737172) (lf 3227913) (lf 3227913)) (lf 13690896460)) (node (node (lf 11611177100) (lf 9150593966940080570422) (lf 11611177100) (lf 11611177100)) (node (lf 1558297154224275530) (lf 1130514568150859812) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342663) (lf 972867685371478052) (lf 3342663) (lf 3342663)) (lf 6862999529118679597084))) (node (node (node (lf 106507) (lf 1035920280117870632) (lf 106507) (lf 106507)) (node (lf 1581239) (lf 8634058123372137234508) (lf 1581239) (lf 1581239)) (node (lf 61030076604459) (lf 693629112224530440) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 14362787991) (lf 9150548925446248644652) (lf 14362787991) (lf 14362787991)) (node (lf 120410282221763) (lf 1080987063388242016) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 999873891449683976) (lf 2023543) (lf 2023543)) (lf 131952938975276)) (node (node (lf 95119098552453) (lf 9150566944242804670516) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933972369429) (lf 1103489670777962516) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293463) (lf 1044953870738587668) (lf 3293463) (lf 3293463)) (lf 16643981396)) (node (node (lf 3691421747) (lf 9150449853951027707962) (lf 3691421747) (lf 3691421747)) (node (lf 6376054815) (lf 138001863180330) (lf 6376054815) (lf 6376054815)) (node (lf 3391829) (lf 111055640854566) (lf 3391829) (lf 3391829)) (lf 8633913981795782049820)))) (node (node (node (node (lf 286727) (lf 774711500521963560) (lf 286727) (lf 286727)) (node (lf 99517816152213) (lf 9150666026733141884986) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709958062240) (lf 1130514570298343492) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490145) (lf 936856480001851434) (lf 3490145) (lf 3490145))) (node (node (lf 253959) (lf 6863008545114027376684) (lf 253959) (lf 253959)) (node (lf 14161633475) (lf 123152013983828) (lf 14161633475) (lf 14161633475)) (node (lf 7449927759) (lf 882780298319020040) (lf 7449927759) (lf 7449927759)) (lf 1053968763756265479)) (node (node (lf 33537319477269) (lf 7896026217641687826484) (lf 33537319477269) (lf 33537319477269)) (node (lf 112713566560397) (lf 16845283438) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456473) (lf 7231844329804901122060) (lf 136905775456473) (lf 136905775456473)) (lf 119858981978166)) (node (node (lf 2751782921) (lf 8633941017687197483062) (lf 2751782921) (lf 2751782921)) (node (lf 135804250415255) (lf 1130493676758532122) (lf 135804250415255) (lf 135804250415255)) (node (lf 3391789) (lf 1044953870872805398) (lf 3391789) (lf 3391789)) (lf 16107044964))) (node (node (node (lf 2483101701) (lf 7084387486198430908456) (lf 2483101701) (lf 2483101701)) (node (lf 8120623145) (lf 8265105220901695832128) (lf 8120623145) (lf 8120623145)) (node (lf 1603345245796859940) (lf 1130525566220091472) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3162479) (lf 122053173428272) (lf 3162479) (lf 3162479))) (node (node (lf 1812127763) (lf 8855274919476792344620) (lf 1812127763) (lf 1812127763)) (node (lf 6912925767) (lf 8855419057754612645974) (lf 6912925767) (lf 6912925767)) (node (lf 974947) (lf 936823494652854280) (lf 974947) (lf 974947)) (lf 136349911810076)) (node (node (lf 1318945) (lf 864790091213045812) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 1103500665089097736) (lf 6375989323) (lf 6375989323)) (node (lf 25636487262) (lf 127552744456204) (lf 25636487262) (lf 25636487262)) (lf 131953878499386)) (node (node (lf 1417261) (lf 963870382527004726) (lf 1417261) (lf 1417261)) (node (lf 6510288981) (lf 1130512368859136032) (lf 6510288981) (lf 6510288981)) (node (lf 3309881) (lf 90162772361252) (lf 3309881) (lf 3309881)) (lf 6641602571436743295004))) (node (node (node (lf 73735) (lf 1053934678895657000) (lf 73735) (lf 73735)) (node (lf 4362575931) (lf 9150620994035402981440) (lf 4362575931) (lf 4362575931)) (node (lf 135255501365446) (lf 7453115184498247565320) (lf 135255501365446) (lf 135255501365446)) (node (lf 3252619) (lf 1044953874094030918) (lf 3252619) (lf 3252619))) (node (node (lf 98966516703378) (lf 8633995055385167888428) (lf 98966516703378) (lf 98966516703378)) (node (lf 5973254153) (lf 1035947767908565082) (lf 5973254153) (lf 5973254153)) (node (lf 2056371) (lf 1044943974328483848) (lf 2056371) (lf 2056371)) (lf 98967589650476)) (node (node (lf 12013838499) (lf 1116991671688134708) (lf 12013838499) (lf 12013838499)) (node (lf 15034097868) (lf 137998104920076) (lf 15034097868) (lf 15034097868)) (node (lf 3195149) (lf 81367082024980) (lf 3195149) (lf 3195149)) (lf 13691027532)) (node (node (lf 129753983254668) (lf 8634112154473037873206) (lf 129753983254668) (lf 129753983254668)) (node (lf 1126021967331868874) (lf 16844668966) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195211) (lf 8191237164420267802660) (lf 3195211) (lf 3195211)) (lf 7084369465202851627036))) (node (node (node (lf 1155085) (lf 9150620980841263448104) (lf 1155085) (lf 1155085)) (node (lf 4362575921) (lf 1035940071327170636) (lf 4362575921) (lf 4362575921)) (node (lf 1126029664987136202) (lf 693629116787933192) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3359103)) (node (node (lf 50031738740763) (lf 9150566939844758159404) (lf 50031738740763) (lf 50031738740763)) (node (lf 119860459299010) (lf 9150639026026098540640) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447)) (lf 105565196386356)) (node (node (lf 810742502202319010) (lf 8855446060660679245876) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12544308436063486623764) (lf 137998642298900) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3522845) (lf 7231862349700968775702) (lf 3522845) (lf 3522845)) (lf 126458199326806)) (node (node (lf 12550840499) (lf 1080966172667183162) (lf 12550840499) (lf 12550840499)) (node (lf 123160269373654) (lf 138003205521450) (lf 123160269373654) (lf 123160269373654)) (node (lf 3539285) (lf 15569649702) (lf 3539285) (lf 3539285)) (lf 7896071240443822080028)))) (node (node (node (node (lf 286739) (lf 8633850937998068514856) (lf 286739) (lf 286739)) (node (lf 134152566636692) (lf 918839883811356736) (lf 134152566636692) (lf 134152566636692)) (node (lf 6913040483) (lf 138001863524420) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 127556636950570) (lf 3424613) (lf 3424613))) (node (node (lf 1140957193) (lf 819749696892747820) (lf 1140957193) (lf 1140957193)) (node (lf 5704884293) (lf 1117015860944044116) (lf 5704884293) (lf 5704884293)) (node (lf 202317723713616) (lf 972852292208607240) (lf 202317723713616) (lf 202317723713616)) (lf 98966515908636)) (node (node (lf 86322065875085) (lf 8633895980591412068404) (lf 86322065875085) (lf 86322065875085)) (node (lf 130306155323533) (lf 1130488177992351752) (lf 130306155323533) (lf 130306155323533)) (node (lf 1121531563521933528) (lf 1044925282898968588) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 128655075131446)) (node (node (lf 3288670217) (lf 918834386253217846) (lf 3288670217) (lf 3288670217)) (node (lf 8191327264458147414166) (lf 1130511268944838682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211569) (lf 936833390257422362) (lf 3211569) (lf 3211569)) (lf 136354877866086))) (node (node (node (lf 4630618117) (lf 8633913988392851816488) (lf 4630618117) (lf 4630618117)) (node (lf 8120705065) (lf 981890278594658368) (lf 8120705065) (lf 8120705065)) (node (lf 65428391780423) (lf 138003205701720) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342703) (lf 1044943978355015748) (lf 3342703) (lf 3342703))) (node (node (lf 14161191059) (lf 7896071249239915102252) (lf 14161191059) (lf 14161191059)) (node (lf 15436669122) (lf 9150593984532266614870) (lf 15436669122) (lf 15436669122)) (node (lf 679987) (lf 74774173057032) (lf 679987) (lf 679987)) (lf 102265856147496)) (node (node (lf 10625756950164884652048) (lf 7896125296833490157620) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449862223) (lf 138004279656456) (lf 7449862223) (lf 7449862223)) (node (lf 3285391) (lf 1044942875085275148) (lf 3285391) (lf 3285391)) (lf 117660629778496)) (node (node (lf 33538124898341) (lf 981884781036519478) (lf 33538124898341) (lf 33538124898341)) (node (lf 136904298930391) (lf 1103500666699710496) (lf 136904298930391) (lf 136904298930391)) (node (lf 3473723) (lf 972867685371396132) (lf 3473723) (lf 3473723)) (lf 7527046286976412385308))) (node (node (node (lf 1122313) (lf 8855401018067335692328) (lf 1122313) (lf 1122313)) (node (lf 4362575925) (lf 112156897607756) (lf 4362575925) (lf 4362575925)) (node (lf 136904835915945) (lf 6051198663690790535176) (lf 136904835915945) (lf 136904835915945)) (node (lf 3449251) (lf 8191291228506517274698) (lf 3449251) (lf 3449251))) (node (node (lf 10256777031044682629126) (lf 94564711563308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1477229061658411016) (lf 8634112174264247173210) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 9224480056518695862450) (lf 7969930263337716285448) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112161729380396)) (node (node (lf 55528357437477) (lf 8634040095779488186420) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839167571) (lf 1103500665357533196) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 81371242823700) (lf 3244303) (lf 3244303)) (lf 136353133035596)) (node (node (lf 62125695672337) (lf 7527136375461634375738) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034775) (lf 138002265882662) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375437) (lf 7969930278730879074340) (lf 3375437) (lf 3375437)) (lf 819740900799725596))) (node (node (node (lf 81000834017446539126980612) (lf 6862999537914772619308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1581216) (lf 9150621000632472748108) (lf 1581216) (lf 1581216)) (node (lf 15906726093) (lf 738665108229881864) (lf 15906726093) (lf 15906726093)) (lf 3473791)) (node (node (lf 102814874558611) (lf 9150593961442522431532) (lf 102814874558611) (lf 102814874558611)) (node (lf 128657491845314) (lf 1117019159478976612) (lf 128657491845314) (lf 128657491845314)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679)) (lf 119858847760436)) (node (node (lf 810742502202318980) (lf 8855473082258443518004) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1761367) (lf 137998775926806) (lf 1761367) (lf 1761367)) (node (lf 3277089) (lf 909809593067372566) (lf 3277089) (lf 3277089)) (lf 123159932829786)) (node (node (lf 12282388643) (lf 8486484160886587736122) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 16845226026) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 972885277557686310) (lf 3359067) (lf 3359067)) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597573) (lf 6862999535715749363752) (lf 1597573) (lf 1597573)) (node (lf 7986405415) (lf 963875879145603136) (lf 7986405415) (lf 7986405415)) (node (lf 15504007363) (lf 138004280164422) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 936856480001851440) (lf 3359079) (lf 3359079))) (node (node (lf 2214731785) (lf 7084387488397454164012) (lf 2214731785) (lf 2214731785)) (node (lf 13691822274) (lf 136347495727188) (lf 13691822274) (lf 13691822274)) (node (lf 132507057856721) (lf 74770012258312) (lf 132507057856721) (lf 132507057856721)) (lf 112160655638556)) (node (node (lf 86321998758028) (lf 837768492375031860) (lf 86321998758028) (lf 86321998758028)) (node (lf 1062963875027697804) (lf 137997836402696) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056379) (lf 936825693676027916) (lf 2056379) (lf 2056379)) (lf 112162668904506)) (node (node (lf 15570641032) (lf 963870381587464246) (lf 15570641032) (lf 15570641032)) (node (lf 9076798001593970114710) (lf 1130522264061280282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326257) (lf 7969885237237047148570) (lf 3326257) (lf 3326257)) (lf 6346436651858344083484))) (node (node (node (lf 11074084997) (lf 8043645199630836695080) (lf 11074084997) (lf 11074084997)) (node (lf 1405189058732654632) (lf 8486511185782886891584) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 13208400242012121219110) (lf 5534653800828964536328) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457393) (lf 1044949475913236548) (lf 3457393) (lf 3457393))) (node (node (lf 12013756563) (lf 8486367059599694495788) (lf 12013756563) (lf 12013756563)) (node (lf 5436399685) (lf 8855473100950141190230) (lf 5436399685) (lf 5436399685)) (node (lf 2007267) (lf 7969876220142187741192) (lf 2007267) (lf 2007267)) (lf 117659019165736)) (node (node (lf 123708011454621) (lf 9150503893848021368884) (lf 123708011454621) (lf 123708011454621)) (node (lf 6510223437) (lf 1130485979237498892) (lf 6510223437) (lf 6510223437)) (node (lf 3514795) (lf 909804097925365772) (lf 3514795) (lf 3514795)) (lf 126456722931776)) (node (node (lf 11068316686594672508964) (lf 1008906378800791606) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16644833497) (lf 90167805607972) (lf 16644833497) (lf 16644833497)) (node (lf 3547567) (lf 972867685371428900) (lf 3547567) (lf 3547567)) (lf 774704904525938716))) (node (node (node (lf 1122436) (lf 8855419032465845207080) (lf 1122436) (lf 1122436)) (node (lf 4094074909) (lf 1117004865827668044) (lf 4094074909) (lf 4094074909)) (node (lf 131957033582760) (lf 7674521149379438624776) (lf 131957033582760) (lf 131957033582760)) (node (lf 3219847) (lf 1044953874765119568) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 1116987273641623596) (lf 118209782145171) (lf 118209782145171)) (node (lf 99739700883462732043010058) (lf 9150639022727563657306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958549) (lf 8191327221019652587528) (lf 958549) (lf 958549)) (lf 123156845821996)) (node (node (lf 95119098552483) (lf 981883681524891700) (lf 95119098552483) (lf 95119098552483)) (node (lf 14430134467) (lf 1130488178797658132) (lf 14430134467) (lf 14430134467)) (node (lf 3227925) (lf 8191237155624174780436) (lf 3227925) (lf 3227925)) (lf 819284)) (node (node (lf 11216124835161333661736) (lf 864793389747929146) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510338079) (lf 138003608223782) (lf 6510338079) (lf 6510338079)) (node (lf 3490125) (lf 107756703268902) (lf 3490125) (lf 3490125)) (lf 7084387479601361141788))) (node (node (node (lf 112160656171140) (lf 7896017206044386557996) (lf 112160656171140) (lf 112160656171140)) (node (lf 5033746499) (lf 1008923970718318676) (lf 5033746499) (lf 5033746499)) (node (lf 15906480301) (lf 7305649318299359805448) (lf 15906480301) (lf 15906480301)) (lf 12214255627)) (node (node (lf 119857237680274) (lf 8634112148975479734316) (lf 119857237680274) (lf 119857237680274)) (node (lf 42336231399437) (lf 8855491124144743727206) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 7969660049559096819724) (lf 16712130775) (lf 16712130775)) (lf 128654940913716)) (node (node (lf 10847144912192706764806) (lf 7896044233139708969014) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 103367511432038939215151174) (lf 1130511268676403222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559)) (lf 136354072559706)) (node (node (lf 6863008549520194945170) (lf 1035930175722520634) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1585320401457315872) (lf 134704133701680) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490139) (lf 972886377069330470) (lf 3490139) (lf 3490139)) (lf 1035913683048103964))))) (node (node (node (node (node (lf 155653) (lf 6715389554328785485864) (lf 155653) (lf 155653)) (node (lf 3557072917) (lf 8855473085556978401338) (lf 3557072917) (lf 3557072917)) (node (lf 123710025113761) (lf 138003608223792) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408225) (lf 118753161773098) (lf 3408225) (lf 3408225))) (node (node (lf 253969) (lf 8633886968994110799916) (lf 253969) (lf 253969)) (node (lf 13624729795) (lf 1053962166686400596) (lf 13624729795) (lf 13624729795)) (node (lf 7584211023) (lf 738665113061720072) (lf 7584211023) (lf 7584211023)) (lf 774711497837576203)) (node (node (lf 18143888236557) (lf 9150666019036560490540) (lf 18143888236557) (lf 18143888236557)) (node (lf 1495239061920055308) (lf 16845283366) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1117028512710705334) (lf 7305586270103599759372) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 112162400469046)) (node (node (lf 22542605918217) (lf 8043645207327418089526) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610110881991) (lf 138004279771158) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162411) (lf 7674755344256643710998) (lf 3162411) (lf 3162411)) (lf 136354475212896))) (node (node (node (lf 1089541) (lf 8855247895680004816936) (lf 1089541) (lf 1089541)) (node (lf 8120623157) (lf 1080969471202066496) (lf 8120623157) (lf 8120623157)) (node (lf 1603345245797105732) (lf 138004280197194) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391851) (lf 972891874627551280) (lf 3391851) (lf 3391851))) (node (node (lf 1204243) (lf 837764095402262572) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 1117021358502264916) (lf 1630279) (lf 1630279)) (node (lf 132506990739664) (lf 882780298319101960) (lf 132506990739664) (lf 132506990739664)) (lf 126454307012636)) (node (node (lf 2080595991) (lf 7896071253637961613364) (lf 2080595991) (lf 2080595991)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 210014640652382) (lf 127552744407052) (lf 210014640652382) (lf 210014640652382)) (lf 12483067962)) (node (node (lf 10994736873683535806474) (lf 1053942375477051446) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510288983) (lf 137999447048224) (lf 6510288983) (lf 6510288983)) (node (lf 3211577) (lf 7674737335355692335136) (lf 3211577) (lf 3211577)) (lf 756690504942682140))) (node (node (node (lf 11074183301) (lf 981877083783987240) (lf 11074183301) (lf 11074183301)) (node (lf 11584825526706189451290) (lf 1116998268758032448) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 135255501365474) (lf 630578717843881992) (lf 135255501365474) (lf 135255501365474)) (node (lf 3424627) (lf 7969930297422576746566) (lf 3424627) (lf 3424627))) (node (node (lf 99516339626131) (lf 7896125292435443646508) (lf 99516339626131) (lf 99516339626131)) (node (lf 5973270537) (lf 8486511200076538052698) (lf 5973270537) (lf 5973270537)) (node (lf 2023603) (lf 7674737322161552801800) (lf 2023603) (lf 2023603)) (lf 128654135607336)) (node (node (lf 2617548835) (lf 1035926877187506228) (lf 2617548835) (lf 2617548835)) (node (lf 101553901350691461298487312) (lf 137998104838156) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260681) (lf 7231862348601457147924) (lf 3260681) (lf 3260681)) (lf 117661435084876)) (node (node (lf 15839109284) (lf 1035927976699265078) (lf 15839109284) (lf 15839109284)) (node (lf 1558297154224275482) (lf 1103500666968145956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408201) (lf 127554355068964) (lf 3408201) (lf 3408201)) (lf 7527082315773431414812))) (node (node (node (lf 221195) (lf 1080956277062664232) (lf 221195) (lf 221195)) (node (lf 1532087) (lf 9150566957436944203852) (lf 1532087) (lf 1532087)) (node (lf 1630363545429098570) (lf 693629112627183624) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473789)) (node (node (lf 1269787) (lf 981879283478380588) (lf 1269787) (lf 1269787)) (node (lf 129206375243971) (lf 8855473106447699329120) (lf 129206375243971) (lf 129206375243971)) (node (lf 991351) (lf 5534689831825006821388) (lf 991351) (lf 991351)) (lf 136350985551916)) (node (node (lf 99517145063557) (lf 1008905279289163828) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734814781461) (lf 1130514567077117972) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162395) (lf 693636808805924886) (lf 3162395) (lf 3162395)) (lf 119861129461846)) (node (node (lf 3959857203) (lf 918836585276473402) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 138001997414442) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424597) (lf 114354578391078) (lf 3424597) (lf 3424597)) (lf 9150422815860589019164)))) (node (node (node (node (lf 548871) (lf 8043555127638289121320) (lf 548871) (lf 548871)) (node (lf 134152566751396) (lf 918839882737614912) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709957996704) (lf 1103500669115629636) (lf 123709957996704) (lf 123709957996704)) (node (lf 3514795) (lf 972885277557686314) (lf 3514795) (lf 3514795))) (node (node (lf 647175) (lf 7084369473998944649260) (lf 647175) (lf 647175)) (node (lf 15235375299) (lf 1035951066443415636) (lf 15235375299) (lf 15235375299)) (node (lf 13503521126143666995278) (lf 891787497707978760) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1080992560946429959)) (node (node (lf 10478020867438799912972) (lf 8043600170231632674868) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521933528) (lf 7231862344203410636812) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 123157516910646)) (node (node (lf 3288670245) (lf 8855301946572114755638) (lf 3288670245) (lf 3288670245)) (node (lf 118211661586583) (lf 137999044362266) (lf 118211661586583) (lf 118211661586583)) (node (lf 3457325) (lf 972859990266806294) (lf 3457325) (lf 3457325)) (lf 16643981412))) (node (node (node (lf 4630585349) (lf 837761895305265192) (lf 4630585349) (lf 4630585349)) (node (lf 4362510377) (lf 963875880085143616) (lf 4362510377) (lf 4362510377)) (node (lf 1892455) (lf 138002668830800) (lf 1892455) (lf 1892455)) (node (lf 3211631) (lf 15570157616) (lf 3211631) (lf 3211631))) (node (node (lf 10134659219) (lf 9150422824656682041388) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 972852292208689160) (lf 974931) (lf 974931)) (lf 94569274638376)) (node (node (lf 53328528793629) (lf 8633941016587685855284) (lf 53328528793629) (lf 53328528793629)) (node (lf 7449731147) (lf 1130522262853320712) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075)) (lf 136351925076026)) (node (node (lf 26941055131685) (lf 8486466144289054965814) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769429) (lf 1130514567882424352) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359035) (lf 90163175014436) (lf 3359035) (lf 3359035)) (lf 6715389547731715719196))) (node (node (node (lf 188423) (lf 1080956277062533160) (lf 188423) (lf 188423)) (node (lf 4094124085) (lf 9150639008433912496192) (lf 4094124085) (lf 4094124085)) (node (lf 135255434215622) (lf 7674476113383164837896) (lf 135255434215622) (lf 135255434215622)) (node (lf 3375481) (lf 1044957172628963398) (lf 3375481) (lf 3375481))) (node (node (lf 98966046916740) (lf 9150503889449974857772) (lf 98966046916740) (lf 98966046916740)) (node (lf 5973352457) (lf 1053962166686482522) (lf 5973352457) (lf 5973352457)) (node (lf 1859795) (lf 891787500392595464) (lf 1859795) (lf 1859795)) (lf 100067101294636)) (node (node (lf 15235063971) (lf 8043744285419708792884) (lf 15235063971) (lf 15235063971)) (node (lf 16107839692) (lf 1130512367516958732) (lf 16107839692) (lf 16107839692)) (node (lf 3244301) (lf 882786895388868628) (lf 3244301) (lf 3244301)) (lf 126457528238156)) (node (node (lf 35737416605737) (lf 8855473083357955145782) (lf 35737416605737) (lf 35737416605737)) (node (lf 1126021967331868826) (lf 16844718118) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244363) (lf 1044942876695887908) (lf 3244363) (lf 3244363)) (lf 7527091322972686172188))) (node (node (node (lf 42334217805837) (lf 8855491090059883266088) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575905) (lf 1080976068271964236) (lf 4362575905) (lf 4362575905)) (node (lf 137454793089250) (lf 7231844327605877866504) (lf 137454793089250) (lf 137454793089250)) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 1008900881242652716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 128656552321218) (lf 9150666047623862812768) (lf 128656552321218) (lf 128656552321218)) (node (lf 974951) (lf 666609713215078412) (lf 974951) (lf 974951)) (lf 112162266251316)) (node (node (lf 774711505958748292) (lf 9150593965840568942644) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 102762974708232082422267924) (lf 1130488178931875862) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178785) (lf 882787994900414486) (lf 3178785) (lf 3178785)) (lf 128657222615126)) (node (node (lf 12148170915) (lf 1116994970223018042) (lf 12148170915) (lf 12148170915)) (node (lf 15034212570) (lf 138003608223786) (lf 15034212570) (lf 15034212570)) (node (lf 3359063) (lf 7382368294) (lf 3359063) (lf 3359063)) (lf 864776897073512476)))) (node (node (node (node (lf 548899) (lf 8855211866882985787432) (lf 548899) (lf 548899)) (node (lf 1499191) (lf 8633995066380284166208) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 1130514570432561222) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 127557845057578) (lf 3457381) (lf 3457381))) (node (node (lf 2214731789) (lf 8486322023603420708908) (lf 2214731789) (lf 2214731789)) (node (lf 6778626117) (lf 126450683117652) (lf 6778626117) (lf 6778626117)) (node (lf 202317723713584) (lf 999873890375483400) (lf 202317723713584) (lf 202317723713584)) (lf 100066027552796)) (node (node (lf 88521223348365) (lf 8855256909476329340980) (lf 88521223348365) (lf 88521223348365)) (node (lf 130305886822541) (lf 1103469878763061256) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905574121688) (lf 76969035481100) (lf 136905574121688) (lf 136905574121688)) (lf 131953610063926)) (node (node (lf 128104447385737) (lf 8486421108292781178934) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076798002144061571222) (lf 1130512368456482842) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244337) (lf 891797393312710682) (lf 3244337) (lf 3244337)) (lf 131957099724906))) (node (node (node (lf 4630683653) (lf 8855274917277769089064) (lf 4630683653) (lf 4630683653)) (node (lf 1405158271735988264) (lf 8634058116775067467840) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 65428391780391) (lf 138003608354910) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375473) (lf 7969903274725300846660) (lf 3375473) (lf 3375473))) (node (node (lf 10403111059) (lf 8043645201829859950636) (lf 10403111059) (lf 10403111059)) (node (lf 126458200121538) (lf 1035945568885309526) (lf 126458200121538) (lf 126458200121538)) (node (lf 13651122103079349665842) (lf 7305793433487435923464) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 105564391079976)) (node (node (lf 87046201075363972919820304) (lf 8043699249423435006004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1712209) (lf 137997836992520) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 882782500161093644) (lf 3318163) (lf 3318163)) (lf 119859653066816)) (node (node (lf 24741897609229) (lf 8634058111277509328950) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034163414) (lf 137999447605280) (lf 15034163414) (lf 15034163414)) (node (lf 3522875) (lf 127554354987044) (lf 3522875) (lf 3522875)) (lf 774704903452196892))) (node (node (node (lf 2751602697) (lf 981877084455125032) (lf 2751602697) (lf 2751602697)) (node (lf 4362575917) (lf 1035940071327039564) (lf 4362575917) (lf 4362575917)) (node (lf 136905372803241) (lf 675614713715015688) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473785) (lf 936859780550099018) (lf 3473785) (lf 3473785))) (node (node (lf 10256777044238822162438) (lf 1035922479140995116) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1663051) (lf 8855473103149164445786) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 8191291192222633558024) (lf 2007157) (lf 2007157)) (lf 11543412780)) (node (node (lf 55528894308389) (lf 8855401024664405458996) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107603027) (lf 1130525561656688652) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455)) (lf 14362001492)) (node (node (lf 62126769446953) (lf 864793388674187322) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510338139) (lf 138002668584998) (lf 6510338139) (lf 6510338139)) (node (lf 3391821) (lf 1044953871812329508) (lf 3391821) (lf 3391821)) (lf 8486322014807327686684))) (node (node (node (lf 112710479093893) (lf 7084360466799689891884) (lf 112710479093893) (lf 112710479093893)) (node (lf 1597507) (lf 9150639015030982262860) (lf 1597507) (lf 1597507)) (node (lf 15906726061) (lf 738665108498317320) (lf 15906726061) (lf 15906726061)) (lf 3506559)) (node (node (lf 120407060603027) (lf 1053936877919043628) (lf 120407060603027) (lf 120407060603027)) (node (lf 1679437) (lf 1080992560946430052) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7305577262904345001996) (lf 7986798647) (lf 7986798647)) (lf 123157382692916)) (node (node (lf 56628540153895) (lf 9150639001836842729524) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232775721031) (lf 137998775959574) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293473) (lf 82470754451478) (lf 3293473) (lf 3293473)) (lf 14630551642)) (node (node (lf 12282388627) (lf 8634058113476532584506) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018337) (lf 138001863180336) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391835) (lf 999906875724562470) (lf 3391835) (lf 3391835)) (lf 8633995046589074866204)))) (node (node (node (node (lf 1335443) (lf 7084360464600666636328) (lf 1335443) (lf 1335443)) (node (lf 12282388631) (lf 981890277923520576) (lf 12282388631) (lf 12282388631)) (node (lf 15504007331) (lf 138001997742150) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 972885277557686320) (lf 3408231) (lf 3408231))) (node (node (lf 3288473609) (lf 7527109346167288709164) (lf 3288473609) (lf 3288473609)) (node (lf 112163408068740) (lf 1053968763756265556) (lf 112163408068740) (lf 112163408068740)) (node (lf 132506990739664) (lf 882780298319052808) (lf 132506990739664) (lf 132506990739664)) (lf 10469670940)) (node (node (lf 87971467526284) (lf 837768493448773684) (lf 87971467526284) (lf 87971467526284)) (node (lf 1062962225558880396) (lf 137997836435464) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25502318652) (lf 127552744374284) (lf 25502318652) (lf 25502318652)) (lf 12482936890)) (node (node (lf 127554691563656) (lf 981884780365381686) (lf 127554691563656) (lf 127554691563656)) (node (lf 1777753) (lf 1130525562596212762) (lf 1777753) (lf 1777753)) (node (lf 3424565) (lf 7969930273233320935450) (lf 3424565) (lf 3424565)) (lf 6641584557038233780252))) (node (node (node (lf 13221568645) (lf 9150449844055423057960) (lf 13221568645) (lf 13221568645)) (node (lf 1531963) (lf 8855446067257749012544) (lf 1531963) (lf 1531963)) (node (lf 13208400238163494748198) (lf 5682227753418909384712) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3482023) (lf 1044953873959813188) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 8633941012189639344172) (lf 1220629) (lf 1220629)) (node (lf 5973270597) (lf 9150621006130030886998) (lf 5973270597) (lf 5973270597)) (node (lf 2007219) (lf 8191237149027105013768) (lf 2007219) (lf 2007219)) (lf 119858042454056)) (node (node (lf 12886220956) (lf 963869282075836468) (lf 12886220956) (lf 12886220956)) (node (lf 7583965261) (lf 1130488178260787212) (lf 7583965261) (lf 7583965261)) (node (lf 3383707) (lf 936825695689637900) (lf 3383707) (lf 3383707)) (lf 128655746220096)) (node (node (lf 11068316684945203691532) (lf 8486511180285328752694) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1794139) (lf 137999715532836) (lf 1794139) (lf 1794139)) (node (lf 3211591) (lf 127554355019812) (lf 3211591) (lf 3211591)) (lf 8486276978811053899804))) (node (node (node (lf 11275411588) (lf 9150566937645734903848) (lf 11275411588) (lf 11275411588)) (node (lf 4094009373) (lf 8043744298613848326220) (lf 4094009373) (lf 4094009373)) (node (lf 136355080093864) (lf 7969669054559328321544) (lf 136355080093864) (lf 136355080093864)) (node (lf 3375485) (lf 999913473868283984) (lf 3375485) (lf 3375485))) (node (node (lf 12215050386) (lf 8043744281021662281772) (lf 12215050386) (lf 12215050386)) (node (lf 99740291179273090748661770) (lf 9150666044325327929434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958517) (lf 1044953869933281288) (lf 958517) (lf 958517)) (lf 11543543852)) (node (node (lf 99517145063587) (lf 8486484157588052852788) (lf 99517145063587) (lf 99517145063587)) (node (lf 14430134419) (lf 1130493676355878932) (lf 14430134419) (lf 14430134419)) (node (lf 3162391) (lf 1044942875622146068) (lf 3162391) (lf 3162391)) (lf 15435874388)) (node (node (lf 11216124826914660876304) (lf 8486367067296275890234) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6376087639) (lf 16846225446) (lf 6376087639) (lf 6376087639)) (node (lf 3244369) (lf 114354578341926) (lf 3244369) (lf 3244369)) (lf 7527109337371195686940))) (node (node (node (lf 112161729912964) (lf 8043591158634331406380) (lf 112161729912964) (lf 112161729912964)) (node (lf 13356277955) (lf 117654455763028) (lf 13356277955) (lf 13356277955)) (node (lf 1080994218401956012) (lf 7453223270889304653832) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 12482723847)) (node (node (lf 119859250954395) (lf 8855473077860397006892) (lf 119859250954395) (lf 119859250954395)) (node (lf 44535388872717) (lf 9150639029324633423974) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743)) (lf 131953475846196)) (node (node (lf 10847144912192639614982) (lf 8486340043499488362550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 103367511432038939215151126) (lf 1130512368188047382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 7969876227838769135638) (lf 3227943) (lf 3227943)) (lf 15033204832)) (node (node (lf 1482805) (lf 1053944574500438074) (lf 1482805) (lf 1482805)) (node (lf 12986944728738332016672) (lf 138002668585008) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211615) (lf 972891874627551270) (lf 3211615) (lf 3211615)) (lf 1116978477548732444))))) (node (node (node (node (node (lf 286725) (lf 6862963506918730334248) (lf 286725) (lf 286725)) (node (lf 33538661720085) (lf 9150620990736868098106) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622460577) (lf 16846225456) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440993) (lf 15569649706) (lf 3440993) (lf 3440993))) (node (node (lf 647185) (lf 8855247897879028072492) (lf 647185) (lf 647185)) (node (lf 14161600707) (lf 1080983764853276756) (lf 14161600707) (lf 14161600707)) (node (lf 7449960551) (lf 74769609572360) (lf 7449960551) (lf 7449960551)) (lf 810740295393411083)) (node (node (lf 15944730714125) (lf 7527091336166825705524) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082885) (lf 138001997799494) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 7453160222693544607756) (lf 2039929) (lf 2039929)) (lf 12214501430)) (node (node (lf 3288670247) (lf 864791190724673590) (lf 3288670247) (lf 3288670247)) (node (lf 122610110881943) (lf 137998776516630) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195179) (lf 7969930271034297679894) (lf 3195179) (lf 3195179)) (lf 15435874404))) (node (node (node (lf 872488965) (lf 7527091329569755938856) (lf 872488965) (lf 872488965)) (node (lf 4362526761) (lf 1116998268757901376) (lf 4362526761) (lf 4362526761)) (node (lf 1603345245797105700) (lf 138002266177610) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3441003) (lf 999913472794427440) (lf 3441003) (lf 3441003))) (node (node (lf 1543675923) (lf 8486340038001930223660) (lf 1543675923) (lf 1543675923)) (node (lf 6912794691) (lf 1117024657037197396) (lf 6912794691) (lf 6912794691)) (node (lf 974965) (lf 891787497708060680) (lf 974965) (lf 974965)) (lf 128653330300956)) (node (node (lf 6375596059) (lf 8043645206227906461748) (lf 6375596059) (lf 6375596059)) (node (lf 7449747535) (lf 1130514566271811592) (lf 7449747535) (lf 7449747535)) (node (lf 25636552814) (lf 936825693676109836) (lf 25636552814) (lf 25636552814)) (lf 126456320278586)) (node (node (lf 10994736881380184383498) (lf 1080963973643927606) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 66526963769431) (lf 137999447097376) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227961) (lf 1044943975939096608) (lf 3227961) (lf 3227961)) (lf 8043537106642709839900))) (node (node (node (lf 13221666949) (lf 1008898681950863400) (lf 13221666949) (lf 13221666949)) (node (lf 12550824091) (lf 8634112159970596012096) (lf 12550824091) (lf 12550824091)) (node (lf 127558852821190) (lf 7231754255613330292744) (lf 127558852821190) (lf 127558852821190)) (node (lf 3473779) (lf 1044949476047454278) (lf 3473779) (lf 3473779))) (node (node (lf 99516339626117) (lf 8043699245025388494892) (lf 99516339626117) (lf 99516339626117)) (node (lf 5973352517) (lf 8634085152666482901082) (lf 5973352517) (lf 5973352517)) (node (lf 2056419) (lf 7969885227341442498568) (lf 2056419) (lf 2056419)) (lf 131952670539816)) (node (node (lf 2885984291) (lf 1053941275965423668) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353741) (lf 137998104870924) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293449) (lf 7969732111551181389844) (lf 3293449) (lf 3293449)) (lf 119860458373196)) (node (node (lf 15839109260) (lf 1053942375477182518) (lf 15839109260) (lf 15839109260)) (node (lf 1558295504352788506) (lf 1130525563267301412) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 7305793448880598712356) (lf 3457353) (lf 3457353)) (lf 810733700471226396))) (node (node (node (lf 352267) (lf 8634112146776456478760) (lf 352267) (lf 352267)) (node (lf 12886425782) (lf 1008918473428697164) (lf 12886425782) (lf 12886425782)) (node (lf 1630363545429098538) (lf 7305604282303086018568) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506557)) (node (node (lf 32437673631771) (lf 8486484153190006341676) (lf 32437673631771) (lf 32437673631771)) (node (lf 129207314784459) (lf 9150621011627589025888) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495)) (lf 100067638165556)) (node (node (lf 99517413499013) (lf 8486511179185817124916) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933972254741) (lf 134705744871444) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 693636809208578070) (lf 3195163) (lf 3195163)) (lf 123159664394326)) (node (node (lf 3959873587) (lf 8855355991966666555450) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195735) (lf 138002265882666) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473749) (lf 118753161773094) (lf 3473749) (lf 3473749)) (lf 7527136358968959959068)))) (node (node (node (node (lf 286731) (lf 774711501595705384) (lf 286731) (lf 286731)) (node (lf 134152566751380) (lf 7896125303430559924288) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709555343520) (lf 1130525565414785092) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375461) (lf 127556502716458) (lf 3375461) (lf 3375461))) (node (node (lf 647199) (lf 819749695819005996) (lf 647199) (lf 647199)) (node (lf 8338874188302428700867) (lf 1053965465221333076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974385) (lf 909801896485896200) (lf 1974385) (lf 1974385)) (lf 92369446043676)) (node (node (lf 88521223397525) (lf 819754094939258932) (lf 88521223397525) (lf 88521223397525)) (node (lf 130306155323589) (lf 1130484879457419272) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905708437736) (lf 7674584201973245181964) (lf 136905708437736) (lf 136905708437736)) (lf 12214632502)) (node (node (lf 26940786647049) (lf 918834385179476022) (lf 26940786647049) (lf 26940786647049)) (node (lf 122609976533143) (lf 137999044395034) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522861) (lf 999881588031078422) (lf 3522861) (lf 3522861)) (lf 128658296356966))) (node (node (node (lf 1409392645) (lf 8043618178033072422952) (lf 1409392645) (lf 1409392645)) (node (lf 8120705077) (lf 8486466149786613104704) (lf 8120705077) (lf 8120705077)) (node (lf 61029808365639) (lf 1130525566756962392) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244399) (lf 7674737355146901635140) (lf 3244399) (lf 3244399))) (node (node (lf 10403094675) (lf 7527136367765052981292) (lf 10403094675) (lf 10403094675)) (node (lf 127008023044291) (lf 1008923970986836054) (lf 127008023044291) (lf 127008023044291)) (node (lf 811091) (lf 999873890375565320) (lf 811091) (lf 811091)) (lf 98967321215016)) (node (node (lf 53330676293661) (lf 9150449850652492824628) (lf 53330676293661) (lf 53330676293661)) (node (lf 6375989319) (lf 1130525561388253192) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 7674728317161321299980) (lf 3219847) (lf 3219847)) (lf 112163071557696)) (node (node (lf 33538393350187) (lf 8855401025763917086774) (lf 33538393350187) (lf 33538393350187)) (node (lf 8120901717) (lf 936836691275677728) (lf 8120901717) (lf 8120901717)) (node (lf 3391803) (lf 882795691481808932) (lf 3391803) (lf 3391803)) (lf 6862963500321660567580))) (node (node (node (lf 319495) (lf 8043744278822639026216) (lf 319495) (lf 319495)) (node (lf 4094124077) (lf 9150666030031676768320) (lf 4094124077) (lf 4094124077)) (node (lf 136905372803303) (lf 7969624018563054534664) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408249) (lf 999907976310145094) (lf 3408249) (lf 3408249))) (node (node (lf 98966516703364) (lf 963864884029325356) (lf 98966516703364) (lf 98966516703364)) (node (lf 1477229061658427460) (lf 1080983764853358682) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1859763) (lf 7674755336560062316552) (lf 1859763) (lf 1859763)) (lf 102266124582956)) (node (node (lf 1351717) (lf 963869283015376948) (lf 1351717) (lf 1351717)) (node (lf 16107962577) (lf 1130514566540247052) (lf 16107962577) (lf 16107962577)) (node (lf 3162383) (lf 909808493555744788) (lf 3162383) (lf 3162383)) (lf 128656551526476)) (node (node (lf 62125695672361) (lf 8855491097756464660534) (lf 62125695672361) (lf 62125695672361)) (node (lf 1126020317460381850) (lf 138001863180326) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260747) (lf 7674737337554715590692) (lf 3260747) (lf 3260747)) (lf 819740899725983772))) (node (node (node (lf 80999653353768227677749252) (lf 9150666016837537234984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477601) (lf 1117004865827799116) (lf 4362477601) (lf 4362477601)) (node (lf 137454725906634) (lf 7305631303900850290696) (lf 137454725906634) (lf 137454725906634)) (lf 3408255)) (node (node (lf 85232590831888008332066826) (lf 8486511174787770613804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 128657491853515) (lf 1053968763756265572) (lf 128657491853515) (lf 128657491853515)) (node (lf 974935) (lf 666609713483513868) (lf 974935) (lf 974935)) (lf 12080283700)) (node (node (lf 810740302977712260) (lf 1035926877187637300) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12544308434414017740820) (lf 1103469879702585366) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211553) (lf 936831191234166806) (lf 3211553) (lf 3211553)) (lf 131955757547606)) (node (node (lf 12148170899) (lf 963872581550260282) (lf 12148170899) (lf 12148170899)) (node (lf 15034212566) (lf 16846225450) (lf 15034212566) (lf 15034212566)) (node (lf 3424599) (lf 891820483057057830) (lf 3424599) (lf 3424599)) (lf 8486367050803601473564)))) (node (node (node (node (lf 1204357) (lf 9150359772062875484200) (lf 1204357) (lf 1204357)) (node (lf 3691405335) (lf 8855355995265201438784) (lf 3691405335) (lf 3691405335)) (node (lf 7181492323) (lf 1130517868967493702) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 122053173428266) (lf 3506533) (lf 3506533))) (node (node (lf 3288473613) (lf 8633895976193365557292) (lf 3288473613) (lf 3288473613)) (node (lf 6778691653) (lf 128649974808660) (lf 6778691653) (lf 6778691653)) (node (lf 1657386792661942320) (lf 127552475938824) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 102265050841116)) (node (node (lf 87971467575444) (lf 9150404814656219037748) (lf 87971467575444) (lf 87971467575444)) (node (lf 1062963875027697860) (lf 1130491476527284232) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056427) (lf 882782497342275596) (lf 2056427) (lf 2056427)) (lf 136351656640566)) (node (node (lf 11342741640) (lf 8633995060882726027318) (lf 11342741640) (lf 11342741640)) (node (lf 9076770979996205891734) (lf 1130514567479771162) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260721) (lf 999883785980215322) (lf 3260721) (lf 3260721)) (lf 136355146301546))) (node (node (node (lf 9463472261) (lf 7527136365566029725736) (lf 9463472261) (lf 9463472261)) (node (lf 11511308769138041061416) (lf 8855419045659984740416) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 61029808136231) (lf 16846225518) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408241) (lf 1044946177378304068) (lf 3408241) (lf 3408241))) (node (node (lf 12013723795) (lf 8265006130714777223212) (lf 12013723795) (lf 12013723795)) (node (lf 15436792007) (lf 1053959967663226966) (lf 15436792007) (lf 15436792007)) (node (lf 2023669) (lf 7453367386077380771848) (lf 2023669) (lf 2023669)) (lf 112161460944936)) (node (node (lf 10625756967207516225552) (lf 918833286741590068) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6510223439) (lf 1103463281961631756) (lf 6510223439) (lf 6510223439)) (node (lf 3416479) (lf 7674737324360576057356) (lf 3416479) (lf 3416479)) (lf 123158187999296)) (node (node (lf 33538393350181) (lf 8855419040162426601526) (lf 33538393350181) (lf 33538393350181)) (node (lf 136354476007638) (lf 137999715450916) (lf 136354476007638) (lf 136354476007638)) (node (lf 3350935) (lf 90167335764004) (lf 3350935) (lf 3350935)) (lf 7895981168451274506268))) (node (node (node (lf 9740061023700435124228) (lf 8486484150990983086120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362575901) (lf 1053954470104957004) (lf 4362575901) (lf 4362575901)) (node (lf 136355549880550) (lf 7231799291609604079624) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506553) (lf 999910175333400650) (lf 3506553) (lf 3506553))) (node (node (lf 10256777044239291965446) (lf 1053936877918912556) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 58829979623499) (lf 9150621008329054142554) (lf 58829979623499) (lf 58829979623499)) (node (lf 991349) (lf 1044949471886704648) (lf 991349) (lf 991349)) (lf 117659287601196)) (node (node (lf 55528894341157) (lf 9150548929844295155764) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107619411) (lf 127552745021452) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223)) (lf 14630469716)) (node (node (lf 62126769446929) (lf 7896071256936496496698) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510338135) (lf 134704670638118) (lf 6510338135) (lf 6510338135)) (node (lf 3440973) (lf 999889284612472868) (lf 3440973) (lf 3440973)) (lf 8855256896282189807644))) (node (node (node (lf 112711552966797) (lf 7527082324569524437036) (lf 112711552966797) (lf 112711552966797)) (node (lf 4765294659) (lf 9150666036628746534988) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 738665108900970504) (lf 16175177933) (lf 16175177933)) (lf 11274616843)) (node (node (lf 120409073885339) (lf 1080958476085919788) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535388921925) (lf 1117021358502264932) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575)) (lf 12080414772)) (node (node (lf 10846928731713944436742) (lf 9150666023434607001652) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 48934106488855) (lf 134700241125398) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195173) (lf 7305793441184017317910) (lf 3195173) (lf 3195173)) (lf 128657491050586)) (node (node (lf 12550824099) (lf 1008908577824047162) (lf 12550824099) (lf 12550824099)) (node (lf 53332689952801) (lf 138001997414448) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440987) (lf 127556502716454) (lf 3440987) (lf 3440987)) (lf 9150503880653881835548)))) (node (node (node (node (lf 1597587) (lf 810740297540993064) (lf 1597587) (lf 1597587)) (node (lf 135252212596886) (lf 105559827841088) (lf 135252212596886) (lf 135252212596886)) (node (lf 15772442819) (lf 1130517869235929162) (lf 15772442819) (lf 15772442819)) (node (lf 3424615) (lf 936857579513495600) (lf 3424615) (lf 3424615))) (node (node (lf 5435957257) (lf 837764094328520748) (lf 5435957257) (lf 5435957257)) (node (lf 112163408068740) (lf 1080990361923141716) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175169768) (lf 936823494652805128) (lf 16175169768) (lf 16175169768)) (lf 117658213859356)) (node (node (lf 2214846491) (lf 8633913994989921583156) (lf 2214846491) (lf 2214846491)) (node (lf 1062963875027648652) (lf 134699301601288) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 882782497342308364) (lf 2056429) (lf 2056429)) (lf 117660227125306)) (node (node (lf 58827831877675) (lf 1008906378532257846) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348821) (lf 138004279803930) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473717) (lf 8191291202118238208026) (lf 3473717) (lf 3473717)) (lf 6715371533333206204444))) (node (node (node (lf 10000375941) (lf 918826688598081576) (lf 10000375941) (lf 10000375941)) (node (lf 33539064422427) (lf 9150593972437638709312) (lf 33539064422427) (lf 33539064422427)) (node (lf 128108608643271) (lf 6051162634893771505672) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506545) (lf 127556503060548) (lf 3506545) (lf 3506545))) (node (node (lf 46732801187861) (lf 8855301941074556616748) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294601) (lf 8855491115348650704982) (lf 4765294601) (lf 4765294601)) (node (lf 2056439) (lf 1044942874816839688) (lf 2056439) (lf 2056439)) (lf 123156577386536)) (node (node (lf 15033704604) (lf 981883680853753908) (lf 15033704604) (lf 15033704604)) (node (lf 62128917192781) (lf 720652914045222924) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 7231799298206673846292) (lf 3178761) (lf 3178761)) (lf 131954281152576)) (node (node (lf 11068316686594672459788) (lf 8634085132875273601078) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232909905995) (lf 1130511269615927332) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227975) (lf 882795691481890852) (lf 3227975) (lf 3227975)) (lf 8633850931400998748188))) (node (node (node (lf 11275411588) (lf 1008898682219397160) (lf 11275411588) (lf 11275411588)) (node (lf 12953542839) (lf 963882477154910284) (lf 12953542839) (lf 12953542839)) (node (lf 136355549880488) (lf 1044917586049024008) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391869) (lf 1044957173836922968) (lf 3391869) (lf 3391869))) (node (node (lf 14362534034) (lf 8486466138791496826924) (lf 14362534034) (lf 14362534034)) (node (lf 99740291233317385855918090) (lf 1035951066443448416) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040053) (lf 972852293685411848) (lf 2040053) (lf 2040053)) (lf 126455380754476)) (node (node (lf 99517413499043) (lf 8634058110177997701172) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698569923) (lf 137998641709076) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 882786898207604756) (lf 3227927) (lf 3227927)) (lf 15704342612)) (node (node (lf 11216124835161333628944) (lf 8633941019886220738618) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6376087583) (lf 16845226022) (lf 6376087583) (lf 6376087583)) (node (lf 3342673) (lf 107756703318054) (lf 3342673) (lf 3342673)) (lf 837755298235498524))) (node (node (node (lf 112161730035853) (lf 8264952087519248678956) (lf 112161730035853) (lf 112161730035853)) (node (lf 13624713411) (lf 1053959967663112276) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 7674584199774221926408) (lf 62129856929895) (lf 62129856929895)) (lf 12482723851)) (node (node (lf 119859250946194) (lf 9150620983040286703660) (lf 119859250946194) (lf 119859250946194)) (node (lf 1495239061920104516) (lf 9150666050922397696102) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577781975) (lf 1044916486805815308) (lf 16577781975) (lf 16577781975)) (lf 136351522422836)) (node (node (lf 1384489) (lf 7527136373262611120182) (lf 1384489) (lf 1384489)) (node (lf 103367511405016791359471638) (lf 1130514567211335702) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260711) (lf 1044942875756363798) (lf 3260711) (lf 3260711)) (lf 126458870415456)) (node (node (lf 3557187605) (lf 1080966172667314234) (lf 3557187605) (lf 3557187605)) (node (lf 1585320401054597152) (lf 134704670638128) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277151) (lf 999913472794427430) (lf 3277151) (lf 3277151)) (lf 8634112140179386712092))))) (node (node (node (node (node (lf 548869) (lf 7084324435803647606824) (lf 548869) (lf 548869)) (node (lf 93091568025196665124454420) (lf 8855491099955487916090) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709958062288) (lf 16845226032) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473761) (lf 891820483057057834) (lf 3473761) (lf 3473761))) (node (node (lf 253963) (lf 9150395803058917769260) (lf 253963) (lf 253963)) (node (lf 15235342531) (lf 1117012562409111636) (lf 15235342531) (lf 15235342531)) (node (lf 7449960527) (lf 74770012225544) (lf 7449960527) (lf 7449960527)) (lf 1053962166686400519)) (node (node (lf 18143888187405) (lf 819754093865517108) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912724082829) (lf 138003608412254) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264583256) (lf 7674521151578461880332) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 117659958689846)) (node (node (lf 26940786663433) (lf 8486367065097252634678) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311441649815) (lf 1130491477735243802) (lf 119311441649815) (lf 119311441649815)) (node (lf 3375405) (lf 8191291199919214952470) (lf 3375405) (lf 3375405)) (lf 15704342628))) (node (node (node (lf 1409359877) (lf 819747497869492264) (lf 1409359877) (lf 1409359877)) (node (lf 8120705079) (lf 8043744292016778559552) (lf 8120705079) (lf 8120705079)) (node (lf 13134604253569890156580) (lf 1103500669920936016) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457387) (lf 127557845057584) (lf 3457387) (lf 3457387))) (node (node (lf 1812111379) (lf 8633913990591875072044) (lf 1812111379) (lf 1812111379)) (node (lf 6912860231) (lf 8634058128869695373398) (lf 6912860231) (lf 6912860231)) (node (lf 958547) (lf 909801896485978120) (lf 958547) (lf 958547)) (lf 131951865233436)) (node (node (lf 6375596055) (lf 8265006135112823734324) (lf 6375596055) (lf 6375596055)) (node (lf 5302214727) (lf 1130517864806744072) (lf 5302214727) (lf 5302214727)) (node (lf 25636552798) (lf 972854491231944716) (lf 25636552798) (lf 25636552798)) (lf 128655343566906)) (node (node (lf 10994736881380117200906) (lf 1116992771199762486) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120901719) (lf 1103490771094913056) (lf 8120901719) (lf 8120901719)) (node (lf 3277113) (lf 1044953871543894048) (lf 3277113) (lf 3277113)) (lf 9150341751067296202780))) (node (node (node (lf 13221798021) (lf 92365688307752) (lf 13221798021) (lf 13221798021)) (node (lf 137451504287898) (lf 8855473088855513284672) (lf 137451504287898) (lf 137451504287898)) (node (lf 1108013067185963206) (lf 7305541231908302716936) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3506547) (lf 8191327255104513048646) (lf 3506547) (lf 3506547))) (node (node (lf 85771907383428) (lf 918828888695078956) (lf 85771907383428) (lf 85771907383428)) (node (lf 5436383241) (lf 9150593986731289870426) (lf 5436383241) (lf 5436383241)) (node (lf 2056403) (lf 8191246156226359771144) (lf 2056403) (lf 2056403)) (lf 136350717116456)) (node (node (lf 2886000675) (lf 1080962874132299828) (lf 2886000675) (lf 2886000675)) (node (lf 131956429430988) (lf 76973666074636) (lf 131956429430988) (lf 131956429430988)) (node (lf 3178765) (lf 891794094777745428) (lf 3178765) (lf 3178765)) (lf 123158993305676)) (node (node (lf 129753983254668) (lf 1080963973644058678) (lf 129753983254668) (lf 129753983254668)) (node (lf 122610245001371) (lf 137999716040740) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490121) (lf 7969876235535350530084) (lf 3490121) (lf 3490121)) (lf 810733701544968220))) (node (node (node (lf 614411) (lf 8855473075661373751336) (lf 614411) (lf 614411)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (node (lf 1630361895557480490) (lf 7969687068957837836296) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539325)) (node (node (lf 50031738724379) (lf 8634058105779951190060) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314768067) (lf 8855491120846208843872) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479)) (lf 102266661453876)) (node (node (lf 6641602578041397330052) (lf 8634085131775761973300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12544308436063486623812) (lf 138004279754772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3277083) (lf 1044923084546768918) (lf 3277083) (lf 3277083)) (lf 14362116182)) (node (node (lf 12282405043) (lf 9150503897146556252218) (lf 12282405043) (lf 12282405043)) (node (lf 123160269373654) (lf 138002668585002) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490133) (lf 122052099309606) (lf 3490133) (lf 3490133)) (lf 864776895999770652)))) (node (node (node (node (lf 548875) (lf 8486276985408123666472) (lf 548875) (lf 548875)) (node (lf 1098977826827436180) (lf 8043699256020504772672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1859683) (lf 134703328641092) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 936857579513495594) (lf 3391845) (lf 3391845))) (node (node (lf 9961593097067841011718) (lf 8043600165833586163756) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1613893) (lf 1080987063388209236) (lf 1613893) (lf 1613893)) (node (lf 62129856716849) (lf 936823494652772360) (lf 62129856716849) (lf 62129856716849)) (lf 94568469331996)) (node (node (lf 88521223397517) (lf 8486322028001467220020) (lf 88521223397517) (lf 88521223397517)) (node (lf 114912724033677) (lf 1130485978969063432) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905708437720) (lf 7969732107153134878732) (lf 136905708437720) (lf 136905708437720)) (lf 126456051843126)) (node (node (lf 2751766537) (lf 8043699250522946633782) (lf 2751766537) (lf 2751766537)) (node (lf 9076798002144061571270) (lf 137999044444186) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178801) (lf 84665616875546) (lf 3178801) (lf 3178801)) (lf 131956831289446))) (node (node (node (lf 2483134469) (lf 8486340035802906968104) (lf 2483134469) (lf 2483134469)) (node (lf 8120606761) (lf 8634040102376557953088) (lf 8120606761) (lf 8120606761)) (node (lf 61029808365607) (lf 138004280311896) (lf 61029808365607) (lf 61029808365607)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 864785692092792876) (lf 12013707411) (lf 12013707411)) (node (lf 14362927298) (lf 8486511197877514797142) (lf 14362927298) (lf 14362927298)) (node (lf 811059) (lf 127552476020744) (lf 811059) (lf 811059)) (lf 100066832859176)) (node (node (lf 10625612834976808796176) (lf 918833285667848244) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449731143) (lf 127552476585992) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 7969876222341210996748) (lf 3252619) (lf 3252619)) (lf 12885590080)) (node (node (lf 26941055131661) (lf 9150548930943806783542) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120967257) (lf 1103496268653133856) (lf 8120967257) (lf 8120967257)) (node (lf 3440955) (lf 909817289648685092) (lf 3440955) (lf 3440955)) (lf 7084324429206577840156))) (node (node (node (lf 581639) (lf 8486466136592473571368) (lf 581639) (lf 581639)) (node (lf 4094124061) (lf 1008918473160163404) (lf 4094124061) (lf 4094124061)) (node (lf 132506789404841) (lf 630578722004631560) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424633) (lf 127556637278278) (lf 3424633) (lf 3424633))) (node (node (lf 10256632915856606773254) (lf 981879282807242796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1477229060987322376) (lf 1117012562409193562) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691)) (lf 105564659515436)) (node (node (lf 29140078370853) (lf 8486466143189543338036) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728595) (lf 1130517865075179532) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 972858889278455828) (lf 3211535) (lf 3211535)) (lf 131955086458956)) (node (node (lf 62126769446957) (lf 9150639002936354357302) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 138001997414438) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 7969885242734605287460) (lf 3342667) (lf 3342667)) (lf 7896026204447548293148))) (node (node (node (lf 81000833945388945089052676) (lf 6715425585324827770924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1441187618913386528) (lf 8634112166567665778764) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16175177963) (lf 7674566185375712411656) (lf 16175177963) (lf 16175177963)) (lf 3441023)) (node (node (lf 85232590957988797898440714) (lf 8855446056262632734764) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1053962173263995074) (lf 1080990361923141732) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974903) (lf 666609713886167052) (lf 974903) (lf 974903)) (lf 117659824472116)) (node (node (lf 810742502000967812) (lf 1080962874132430900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12544308436063486509076) (lf 1130493676490096662) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244321) (lf 82466593652758) (lf 3244321) (lf 3244321)) (lf 136353804124246)) (node (node (lf 12550856883) (lf 9150548933142830039098) (lf 12550856883) (lf 12550856883)) (node (lf 14967062742) (lf 7852638250) (lf 14967062742) (lf 14967062742)) (node (lf 3490135) (lf 936856480001851430) (lf 3490135) (lf 3490135)) (lf 8633941003393546321948)))) (node (node (node (node (lf 1335429) (lf 6715425583125804515368) (lf 1335429) (lf 1335429)) (node (lf 3691307031) (lf 9150503900445091135552) (lf 3691307031) (lf 3691307031)) (node (lf 15772475619) (lf 1130525565549002822) (lf 15772475619) (lf 15772475619)) (node (lf 3539301) (lf 891820483057057840) (lf 3539301) (lf 3539301))) (node (node (lf 5435957261) (lf 9150404810258172526636) (lf 5435957261) (lf 5435957261)) (node (lf 55531042086981) (lf 131948912345172) (lf 55531042086981) (lf 55531042086981)) (node (lf 202317723467824) (lf 74774172975112) (lf 202317723467824) (lf 202317723467824)) (lf 105563585773596)) (node (node (lf 87971467575436) (lf 7084387492795500675124) (lf 87971467575436) (lf 87971467575436)) (node (lf 936861435992506508) (lf 1130493675550572552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056411) (lf 891789696731234316) (lf 2056411) (lf 2056411)) (lf 105565599039546)) (node (node (lf 15570641060) (lf 9150503894947532996662) (lf 15570641060) (lf 15570641060)) (node (lf 9076798002144061472918) (lf 1130517866014703642) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309873) (lf 7969876230037792391194) (lf 3309873) (lf 3309873)) (lf 136355548954736))) (node (node (node (lf 10000343173) (lf 864783493069537320) (lf 10000343173) (lf 10000343173)) (node (lf 1405189058732671028) (lf 9150566950839874437184) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 13208400242012121219142) (lf 5460866824533992112136) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441009) (lf 7969930296323065118788) (lf 3441009) (lf 3441009))) (node (node (lf 14161207443) (lf 864785693166534700) (lf 14161207443) (lf 14161207443)) (node (lf 126458200121538) (lf 8634112172065223917654) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056437) (lf 7674728314962298044424) (lf 2056437) (lf 2056437)) (lf 11274977320)) (node (node (lf 10625756967207516209168) (lf 8633995059783214399540) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7583965263) (lf 1130484879725854732) (lf 7583965263) (lf 7583965263)) (node (lf 3482023) (lf 7674755338759085572108) (lf 3482023) (lf 3482023)) (lf 12885721152)) (node (node (lf 26941055082509) (lf 9150566945342316298294) (lf 26941055082509) (lf 26941055082509)) (node (lf 16644776150) (lf 137999715483684) (lf 16644776150) (lf 16644776150)) (node (lf 3522881) (lf 936838887815594020) (lf 3522881) (lf 3522881)) (lf 8043555121041219354652))) (node (node (node (lf 11275411588) (lf 8634058103580927934504) (lf 11275411588) (lf 11275411588)) (node (lf 4094074925) (lf 1080976068271833164) (lf 4094074925) (lf 4094074925)) (node (lf 1117024664621465768) (lf 7305586267904576503816) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3187075) (lf 8191327260602071187536) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 1080958476085788716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 58829979639883) (lf 8855491117547673960538) (lf 58829979639883) (lf 58829979639883)) (node (lf 958565) (lf 936823496666382344) (lf 958565) (lf 958565)) (lf 119858310889516)) (node (node (lf 88253503491431971867082756) (lf 8265123228703135580212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698602707) (lf 137998105427980) (lf 14698602707) (lf 14698602707)) (node (lf 3195157) (lf 7969876226739257507860) (lf 3195157) (lf 3195157)) (lf 15033172052)) (node (node (lf 11215908654132547092496) (lf 8265006138411358617658) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510338127) (lf 138003205521446) (lf 6510338127) (lf 6510338127)) (node (lf 3457357) (lf 3221569574) (lf 3457357) (lf 3457357)) (lf 9150404801462079504412))) (node (node (node (lf 94568470126724) (lf 810742496564248620) (lf 94568470126724) (lf 94568470126724)) (node (lf 5033730115) (lf 981902372551442516) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 7231862342004387381256) (lf 16175177901) (lf 16175177901)) (lf 12080021515)) (node (node (lf 102265051635858) (lf 1116987273641754668) (lf 102265051635858) (lf 102265051635858)) (node (lf 44535388921869) (lf 1117024657037197412) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 7674512144379207122956) (lf 16712130791) (lf 16712130791)) (lf 126455917625396)) (node (node (lf 10847144904496058220550) (lf 7084387493895012302902) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 52232641372183) (lf 137998776008726) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 7453367393773962166294) (lf 3162407) (lf 3162407)) (lf 131956025983066)) (node (node (lf 12550824083) (lf 8855446063959214129210) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457315920) (lf 138002265882672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473755) (lf 936857579513495590) (lf 3473755) (lf 3473755)) (lf 8486484144393913319452)))) (node (node (node (node (lf 1597603) (lf 7896017203845363302440) (lf 1597603) (lf 1597603)) (node (lf 4362526773) (lf 1035933474257272896) (lf 4362526773) (lf 4362526773)) (node (lf 15772442787) (lf 1130522267282505802) (lf 15772442787) (lf 15772442787)) (node (lf 3457383) (lf 972886377069330480) (lf 3457383) (lf 3457383))) (node (node (lf 3288604689) (lf 7896044227642150830124) (lf 3288604689) (lf 3288604689)) (node (lf 13222035588) (lf 1117019159478976596) (lf 13222035588) (lf 13222035588)) (node (lf 16175169744) (lf 972852292208640008) (lf 16175169744) (lf 16175169744)) (lf 119857237147676)) (node (node (lf 2214846487) (lf 7527136372163099492404) (lf 2214846487) (lf 2214846487)) (node (lf 5436465227) (lf 137997836484616) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 936825693676060684) (lf 2007277) (lf 2007277)) (lf 119859250413626)) (node (node (lf 58827831861283) (lf 100062269702198) (lf 58827831861283) (lf 58827831861283)) (node (lf 5973401685) (lf 137999044952090) (lf 5973401685) (lf 5973401685)) (node (lf 3522869) (lf 7305793446681575456800) (lf 3522869) (lf 3522869)) (lf 6862945485923151052828))) (node (node (node (lf 11074117765) (lf 918826689671823400) (lf 11074117765) (lf 11074117765)) (node (lf 1414163272303001642) (lf 1053947873035321408) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 135805324288199) (lf 630578717172793352) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359091) (lf 1044946177512521798) (lf 3359091) (lf 3359091))) (node (node (lf 46732801122309) (lf 9150449846254446313516) (lf 46732801122309) (lf 46732801122309)) (node (lf 5973352519) (lf 9150639020528540401750) (lf 5973352519) (lf 5973352519)) (node (lf 2023651) (lf 882780301137838088) (lf 2023651) (lf 2023651)) (lf 11275108392)) (node (node (lf 123158188531868) (lf 1008905279020630068) (lf 123158188531868) (lf 123158188531868)) (node (lf 7584096337) (lf 1130491476795719692) (lf 7584096337) (lf 7584096337)) (node (lf 3211529) (lf 7305586274501646270484) (lf 3211529) (lf 3211529)) (lf 136352327729216)) (node (node (lf 130303739076749) (lf 8855446061760190873654) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909840411) (lf 1130512369127571492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293511) (lf 936838887815643172) (lf 3293511) (lf 3293511)) (lf 9150359765465805717532))) (node (node (node (lf 1376393) (lf 8486511172588747358248) (lf 1376393) (lf 1376393)) (node (lf 1581243) (lf 9150548943038434689100) (lf 1581243) (lf 1581243)) (node (lf 1925227) (lf 675614718278418440) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 117659959222418) (lf 8634040091381441675308) (lf 117659959222418) (lf 117659959222418)) (node (lf 99740291233317385788735498) (lf 1053965465221365856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 1044957168468213768) (lf 2007221) (lf 2007221)) (lf 128654404042796)) (node (node (lf 99517413531813) (lf 8855419039062914973748) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698569875) (lf 137998641741844) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 7969930269934786052116) (lf 3277079) (lf 3277079)) (lf 16107044948)) (node (node (lf 1466419) (lf 8855301948771138011194) (lf 1466419) (lf 1466419)) (node (lf 6376054863) (lf 16844718122) (lf 6376054863) (lf 6376054863)) (node (lf 3375445) (lf 108856349163558) (lf 3375445) (lf 3375445)) (lf 837755299309240348))) (node (node (node (lf 918828892453707908) (lf 810742497637990444) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14161584323) (lf 1080981565829988436) (lf 14161584323) (lf 14161584323)) (node (lf 7584211051) (lf 7969732104954111623176) (lf 7584211051) (lf 7584211051)) (lf 12885426187)) (node (node (lf 1286173) (lf 8855491092258906521644) (lf 1286173) (lf 1286173)) (node (lf 1495239061920104460) (lf 9150666053121420951658) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577781943) (lf 666609718046916620) (lf 16577781943) (lf 16577781943)) (lf 102266795671606)) (node (node (lf 26940786663461) (lf 864791189650931766) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311441748167) (lf 1130517865746268182) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309863) (lf 7674737329858134196246) (lf 3309863) (lf 3309863)) (lf 128657893703776)) (node (node (lf 4094074917) (lf 1116994970223149114) (lf 4094074917) (lf 4094074917)) (node (lf 123710025179345) (lf 138003205521456) (lf 123710025179345) (lf 123710025179345)) (node (lf 3318163) (lf 127557845057574) (lf 3318163) (lf 3318163)) (lf 8855473069064303984668))))))
set_option maxRecDepth 524288 in
private def p27039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40460381af16ae06ac5e3803f00ee044c5b4807b00ca145c0538ef701de2e1402581231dde033c2ae852f0aa2023c1848ee3184a30cc18f8ef881df021c5f88101180e06bc5ab81ab178e00fc03b807b0a2e03bc1848c25077e30cc73d8c2b0a620e1461882bf071a306a298c51707dd0c2628b8515061103be60381af16ae145c28a80ef184a0c267528309060e306c60882b9185503be60381af16ae044c5b480a705e6019428b85150ad630ac18f8f010b9a14c42b380ef033a1dd2780c0650a32145c16e819d0e3d15ae17985171cf60c3c6198c111dc604942b54ef78202301c0438bf10a2e3bdc61280a1185639ec61983bf0a3a145c60381ab035e074404d8bc716ae2ccc01f8e81093a1dda77bc08717e2145c28a8c0705da06bc0508ef69ddf085c5ee456b84ee03b416c85670c5e1732097c56b026104065d9812f01fe03ec0808b9e825f2fc47818bdd028e084c5d98eef1e02301c026818504da05d409785770cae15aa780cbb3012602647804f059db23c0a07dc5190a2e03ea781c51904e2099277dc0ab01b50a9e0c3809f1dde0134097856b0ade14ac297854d0aee1504047817700aa10ac153802b183639f4608455f8abe18bc2be4b09819e01542ad86570a79021e04382d797ba061460340878a2e1b5c0438bf0826719ac31f408785ae099c043851700ca2c246198bdd180e01340994b0980ca0b5c1338b09010e3bea780cb5716663bfe01a80589df73b8c28b851502e22f746038b9f009a3bac1df8571012a3bec6124efd860e0bb216bcb09010e1b6c28c85170a2a09941098bdd02e2301c5f8804d028e05d45cf80650aee15e42bd852b0a5a14bc2c785850aa2068c20982d718663b8c1df808f184a028404a8efb85da3bde615830716ad0b5e5ee804d0a2e131425e83cf07de0e342258ef704da0b5c5d9808f1cf602846154ef7809a22e42b881d91dbf13ac7554b09810e145c5c28b0918663bec1f78bf106e23bdc05180a91dbd3bee5848c33170a012c043851704ce301c5f88065026704cc2b88bb31df339ec6154b09970a012c04385190a2e3b8c1ed8b0900ce0efc5cf80fd01462fc477b82670a2e146407d8087180e04cc7758bb3012a043c5ab4ef780961464132821301ae2f742b0814702ea3bd6299857e9ddb092428d4b0987b60f3c36d8b090a32145c28a84c7097a3094752839917e2227c46f841308c6188429d865b1dda2e7c779c0fd003a0bc2778c13908153bb611e851a85af3b8c16b852908c6188e33685598cbe188a2a5c57f011e14cc2a941718a32145c77640899cf630ca043c089010e2e7c36d817d02e22f740c08189178e2ccc021805682e305f426484b70a9608340b4c169002e05c22a5c5190a2e132425b8bc7041e054c43d80e910e1021e7778bb3010e020c36d85190a2e03ec07e810d01fe043c00a801b01462da45ab802d00da152c2978559011205f40b58bc702a60302777c5190a2e047408f8eee8f6f051c0ba40898112021c28c85171de22f746038bf11866051c1f783eb06e21edc132821302ea15e42be852d0a6216142af81a11de62e7c07e80a30166034c5c24ef38a2e03a436b47b7810e020c28b82671de6075c5cf858f023a14ac5d985830272068407480e50f6d3bce28c851701f603f409c80b31766047c5c24ef18a32145c09381251ddf2e145cf8eed816603f2775c1d71dd3023c2c78ee78cae15322b8c5170a2a02840eb858f0a561534047831f064218e2099c5190a2e027c0eb858f0b2a14ac298854d0ae2023c7718c3307d60fc409980ff020203ec5cf410181fe04040818b6916ae3b9601e80769dc7145c28a832d065218e660d8ea5184914de29b86389dc3138c2928e6d9cda141a02dc03b00b53b7e76d8b9e9dbb0e9c36a4edb8a32145c07e4ed9899212f410e464f875e0cfc32745398a72195276bc4e50a0d3b5627185269da7141c26a8ed18a6a1932763c4df1d8d3b3e29d8ecd8cb6146a765c65d07ed3b2627882a906f13b1e0f3820c9d8b13ec75f465d8c0614d629a865d0a35142e26e850a9d873a2c0104ec189de149a746c3f70bc2197c301459b8a363a342cd4ebf89ba143a321c6430965178e32885e29d7b137422684f70a193aee2ef85f18cd617c275cc5f10cd6192a285c44d0a153ade09c840c9d6b0de42ef85eb8cd617aa759c6510b353ac600d801d08413abe26284b90a413ab623882e506293aae29184911d5319a433586328c9f141c302c3f70c9e19443024ea789b20e7c1a883668293052412343e787060f9a752c28305e13a8e26f820a9d43076c74fc5770cae163a123c519048d3a7615f8cc89d370ac427e82ae9d3318bc2af4e9785623a5621e843f09a13a4e0f4820a9d23135c2148e8f8a361844746c6510cc13a2e0a4814b09a10e4627e82b107213a2627b85109cff0eec73d8e7e9d0f02ac063451389ba144a742c40306993a0e22e845909ee143a740c19300b50e5e1cb84c1072139fe59283bf165939e613e8e789cfb09ec1584e7b88060faa73cc30505d139de335865a9ceb1934307c65f0c1d39ce28d858b0c76198a738c4790a4139be16a83c49cdb192c735c66b0cd139a6511825311ad399e0e784969ccb0f441aa83c09cc70e8c19c8e5e94530e9c1d78a289cc3073c0dc450789aa141a533c33b067e299a72fc2a90599) (q (ReplayFast.packedGroup 6 0x2d2c60a8c1705da06bc1f583450fed0a9e04080870a2e0a9c287832506620cbc60a8e7b182d0a9e0b88517098e12f4050809b012a2d3c5858e7b1e5e016409e8015080a0a9a287c0ef01ca12f4262844b02e202040be80870a3a143c24f87f7035e2d2c59d8b4f091e0b043ff8f2f16151fde28a88f908fe23fa287cbbb02e2145c26384bd096e39ec08181af11ca3cf4287838f11fa23741ed83a71859040e0328b4316762d4c793859681cb2eec25e84c5089605c404380810a2e03945f18b1b065e026c79b8b45004a0b0416182bd17ce2fa45f08e7917ca3cf45a28b8d1836145c28a81171746040c79d87fd05aa1fda79ec171080a050409e82611df6046279dc11d0206023c0378f398a9a195c2a34f379e6e039458d8be305820af45f38be1061e010403d4f3781ca2c6c5f1851d01de070c01f82c1057a2f9c5f0830f054103965dd84bd098a112c0b88087010205f428e8c1b17922e345f1832f1e5e03943ff849d0326070c5db814302ee15dc295858f1e662d1479ac095036e076a799c03500ed03960be851d0a2e14545f6819303862edc0a181770af614bc2a88f3101ca11fc3fe40e581ca039c04781d111c93cc628c851508fe28023ffc5190a2e2b4c50180e70ffd3cbe02c8f2d806a00dc08c4f2b86560cbc6094f298a5e03a47904f278af60494791c52f1e4315440474f118c9216f25ffc5190a2a2be4501819d03b52eee026804f179d165e0a381768103021c5dd8f110b2e3bfc5e58bdf028e05c45c78081009a05f428b8b1f013202745d28bfb1cf60654601803f1e4214b42bc8177085610d45fa8e7d056a2fcc1c382c917fd3c8678d85850b923bf45fb8461077e068c16e81a91e3b0bcc03d4efd8a2e145477e45979e22020c5dd8bcb009a05f45bb8bdf028e3c7458f8099174a2e1410b8b8f02ea02a42cb857c9e3b3bfc5dd4f17833a280a788cbbb1796021c7938bdf1e223c5c7914f11828e3c6c026817d0a2e14540b88b8f1e2205dc215843517ea3a9478e8bf7011e11842a7852d0b92301460183bf05be09cc1584c058a2e3012788c171171e3c6c02685170af614bc2a8808f1e4204947888ba49e4f01945ef4f2396ee3c6c026817d011e1544297857b042e01343db8bde9e2f3c845ee8f13970a2e925ddc0871e362f2c02685190a2e2d240308bdf1e26099478b8bbb011e3c845d28f2316ee2f7409380fb18063c9609c83ea9e47145c0b88b8f024a3c466018e7b1e222fea790c11d023e2e3c0b88b769e3b145c0b88b8f024a300c602c38d07dd2eee0a38061009a05f428b85150a9a153c2a8852b0a5a14bc29e85850af605dc21a8c0517ea3a945fb8461034606cc5dd8193163e009402a4f1781de2f7c5a48bcb010e025c0488bfb163e3c5c78e8f1f8072016278ecb49177606cc78e8bf5086a1b7278ecb490a3a145c28a8ea51cfa2fdc5f9831b08c20be44644f178a3a145c28a84c5097a110c225844f1d4a0d2c18d8f1580760162789c0871e262fec5e58bdf028e05f4026821302ea15ec29785511692018478d84c9097a3c540478093174a3c5c10e4f1b8a2e1454195832f1e332fdc7528bf49e2f2d2403085171cf6300c198808f01222c7c130817102763c2408c4f158a2e3b640b88b8f024a04746018e7b17493c4e5e58bdf028e05f4026821302ea15ec29785511692018404b8325011e3b640b88b8f024a04746018ba51e23145c1f583ef08020e345ff82bf17e923fe28a88fb090a23fa787c48f1e1b1e3c24287929e17012c01280910a613c2601b8058801301940d7809500113c1e28b832506622f9c73d8bea9e03028c0548edb1719033e025809b0322023c2a685510a5614bc29e855d0007015400180ce9d0300e4740406d80da075c77cc5491def19642c84ba984da2ea2777c47f0d893b9e2ae8ee58c9215422cbce99019d14ce2998596986306445884c2b98562e6c0938b6a9857048c0928b808013145c28a81d71dd6163c004804b009e14ac5b98b7b0b063a940d1846116f9306e031806517193046050809b164d2f765c7812316ed2f1e5c6812316e52ece0898ee496af012c1018233019e15c62ad85a08acf172416d455b8cae156a298c055011e3b9c29e42d78a320674242882e811314544088485101d021e04480870a3a070a153c38f01b904060268519011e3bac2a882670a5e09942bd821302e902262b38b3317ba02245d985311e0502260808087180e159c5998bf117ba051c02682d7054e06a404d80ff01f62e7c032851702762d5c133852b0b06068407285711dd630ac771808896d3048c06742a796d2084c0808087180e159c5998049054e2ecc5f881a917ba061c3db85770a562d5a5c2c10f01f52d5e0c8809b009214f42c781d704ce04ec0898b5696d3021c60385671666026c0248bf103521464132826717ba06440a381d70b1e164c295852f0aee15040ba8217170a036c0558b5796d2173601380548acf040401f8058854f2f74153856716650a9e5f88bdd028e301c03285190a62099413382a68a63021c603818717e2051c026809f035214c22b5c26d03ad159e080808717e2051c0268c07013e04a401f81a900ae05f4781853184da084c0eb8e9f02e90c2632b85768203021c077c51d0389021e5f88101180e021c0d78b5703562f1c01f8077021e2e7c07f808717e2) (ReplayFast.packedGroup 6 0x145c28a8b8b172a10d47528b92847b03ac0b88c1b01ca10ac040808708c208f45c58435173a2e4c21681ab1712064c5888e7d056a2e441c382c9173110b60a3804d0c5908f604380eb01ca02042178171183611842198bd9180a2f3c218842d17762f6c5818461065605f428e85190a2a17ec47681ad047a0694453852b0386057c240858f123a09440ec45fb8a3a145c28a87f7029a06ac0e188e688670cac21585170a2a04941df8acb08662f3c73e8bcd052a2a0a219c5170a2a1a1c13c82a905be1724296854f0bf6023c1f1809f01360fc45d08b191e5e04f20d2c54d0b06068c0d2814501d22ed4047819301362c62217c08701d605c460d80e5010210cc21a842f0cb606b44768b05180a2c1a4f9c4b30a3639dc31f48ff8a9a160c04780e9034d23b63fe85268fff135476a87fd8a3639dc334453b8a7619a429347f78a3a145c28a848115ae12742298ad9159613542128ed50d1739ac3064689982a301461446619cfe2c5232dc147009a1184316c17d0a32068c2c185850a5614b42c785790f6e084c132826709020762099c4b302661832217c0e5010e10bc0758147009a11840b88c1b010205f428e85190a2e14541df89f3090208f456b849d08a62b6456584d50c5a239c0d181c302be16144ae852d044615e40ba462d835618ae74784248acb198428d40eb82e2306c0728087010205f428c85170a2a2f245c6804d086a2f8c7528c050aca2f945f5832b024a0efc047854d0a9e1544295852d0a5e163c2e4857b01d605d4314c21304ca099c24081dc81d7145428b843517c63a945f2832b0026121416f40e582e2021c040817d0a2e14540728ea5180a03ac5e48beb171a2f94198830f80ce15940268c0517d61464092830f011e3bac2a882670a5e09942bd821302f1159604d809516363bfc5a2430f980a2fac1df812500ce01340b881a9033e023c04d809516362d147978f32833f06a4033804d0a9e1544296852f0aca17242bd81770022004c07682d901fe0bcc035807d168903ae0728c0502e2021c040817d01d6040423081d51716067c5ec41d580ca01340a38597034615e40e8c6590b09067e043817d01020394075810108c20cac032851d0a2e145426284bd024a0efc3438ad111ce110c228844f0386057c56c8ad712ba067c1168eea833f145c28a81d51466088c13089b28203019460285150a2e3a940b88b9517a23084092814706620404081c09b012a2c9477f8b4c81d7019460285150a2e3a940b8817d035206ac0d780eb091a123c0e781d102062e545e88c21024a01342cb83310a9504ae772857a820705f428b8515065611840cf8103009a04ac343410382fa0cac230819f00ca145c28a8103061e14bc2bd859717a62e2c5da83bf007e0d3451980770acf04e4138430f8a2e14542a8808f024a0f6409083dd17122b145c38a33007e04e403b419f80ca2d4c5e28bd9185200fc026807b0b2e0bcc1878579181a14b413b856681d730140b8817d01d60cac230848b0c5a14bc2bd819f17b2131e0268596833f05f428e85170a2a131c24e844f0d12067c56844c78a2e14543458ad7033f165c095c3bf171503ae0d781ab0352019460285150a2e3a945a68bd1178230840268597007e0cc42bc857b0a5a14bc2b285510c5a122c0ce85150a2e3a940b88b9500ee301407f8c210662049404780eb013e029c5d58bb316c503960b88087010205f428e84c5097a112c072812b033e06a40d581ad0906131c24e849f1dfa18a42308c13178200fc0c9807b164a0c3c15e8c088c533cac0328bbb0a2a122c576862b0c5a14b429785c90af6165c5e78bd104f20b6c287c2931d21120e0d581a900ca2eec0be85170a2a123c79881cf03a206745228ad10a1e120c77e8629011e03a41ee8b9b1cf609c2314c0651776153c2a8852d0a5e17242bd8597179e2f445da827905b600fc78e450f80ca2eec5e98c15172e165c1978f290af5131e28c85151e2e2be20cfc12b01ca01945dd84bd098a112c0b88087010205f428e819f1716051c2cb85770af214ac296858f0b0a068c2308b951dfa127c5cb80a1091e2ffa0cfc51d01ca067c0e1814d025601945dd84bd098a112c043808102fa131c24f850f0c52196c2478bd3028e165c2bc852d0b0a11fc0d1465b8a2e14543ff807505d918a603285190a2e30747958bd10142123c0a3810115a603a450144c78a3a03940cf81c3029a04ac0328bbb097a13142258171010e02040be8efd1e56131c2878bd1028e165c2bc852d0b0a068c23f87ff1e5e0a9a287c5190a2e14542308a0115a22bb411e80e71d221ff4149807514dd131e28e81c302fa146428b8515091a12742298193054e11845008ad115da2bec24583bf09ae18a476a852b0cd2163c29d81d90cb63bb2153cbd1164a165c04d8ea0833f04ac0728065097a13142258171010205f4043851d0a32145c28a88e5114a23e43fb819f08c2121c24f8efd17a22e5407480e702021eec04f809b1e5e39fc5d5412b81ca01945dd84bd098a112c0b88087010205f428e85190a2e145407782a7022e131c47f81af012a239445288f90fee1eec0cf849f01ce143c5c58b8711da04ac08048ff80ca2d0c59d8b3f0b2e027c08e854a8a1f146428b851511ca229447c87f70f7611841a280e705da2e52263c5170a2a0c94198832f1e56))) (q (q (ReplayFast.packedGroup 6 0x145844003809215142b080028cb70cc4771412b825605e22e0c5b50b81076679c808e81830764060462995920b5453441a180ca06822d6cedb015a046a25bc65f0b59082e25b81711db2082a25bc629171e30c425b8b590c5205f42a0456f8df21d7405e86a4896f02ec2b78629096e12f428a865b045e080c3ca8b890a1a3a0458881891715196e28a86f88adf12dc264820c8a7314e42f3420b8a2a1c44105862902fa3c0c32d856f171d196e25b84c90a5e3b6c5c2820d003600540778166841712dc264820b0c52145411086f88c5b19b42f9c65f0be5154e2a9808e8bc3197c2f046298012145436145fb889e128a2e6c51d0b570d1424f459789da0f542934583976609c22bbc1e50481155e76785aa8a7f19ac3348ed483b3155c32c853e811312dc28b84c9098a12f428e85150a3200240438577100a202c40886830d0202240ec847f090e110c225881510263a9426a84e3093e203420985830b2e163c2978171043a200c111820d1001165e074852d0136027c330458f971a11845ca45838a2e202c28c8805096e1324740820b1002092c0f1880906a627ca2bbc009030a062c0c88bb51632017601c805c8adf06145c543dd81d20f745cd4541806e0172297c0ad1db514ae5d5811f16f910ce5d1811d023e2e340b88b728207040c3168b448863145c28a8be51d4a2f8a183c04d011e1544297857b0a9a14ac2c785190866165a11ec6490af5076628a84c5097a02244088443089a11fc4094103836e06bc5db41018ade03ae324854081cb01340c385cc819f145c28a832b065e2f447528bce8103012c0478ee701ad0026043817d0102039411e80cf17a2145428b8ea5179e0cbc5b8804b0862146426484bd043a3c14132826702022f2400480651686023c77e854d17a614ac247858f03b9033e07580e5010e020428c85170a2a132426284bd043a3c1413281031d4a0bc42258019003a09f476d80cf16f62de415e8059161d033e60d826702fa085c0ec8bc71e0e033c02c8b1a83b3013428c87b70aee14ac2c7858301420254183843512f611fc0ce81d88207039428c84bd099208741328267009a03ac11e8087010205f45be8be5042e051c0ba85770a56163c081858388fe0772241c66b0b5507562028140834b09f418e40eb81ca146426484bd01d6087413240eb81ca03ac5b980eb047a039404385170a2a131425e8be51d4a112c5e485150a2e3a9426484bd043a160c5f140eb847a039428a84c9097a08740758b7d17a2085c38840eb81ca3c1425e806504ce021c040817d0a2e14542628ea505e2112c00e8edb0bf607545b880eb179e04040c9832f034a2c620eac4bd098a145428b8ea50896132410e817d0a3a075424f83331dfa39ec61584830c520c1c60b8331001118a628a8583886a085c4e4448396f62ce4197800883ab05f428a858316f610d457c81d5090606bc59c4583897a132410e82170b0517ee25e84c9043a147424e858317b6085c5c143078a2e145475282ed16960c1c60a442f813e026c58a423d847a021c19580e5010205f428c8517099212f410e8f0504ca099c2fd8b7308c210bc0048b39170a2dac32d81a903562dbc01f807702720fac5c083bf0c51196e230806702fa196c0ea46298a2e14543ba442f810e039478285fb16e6118428c84bd0992087413280810a2e145421780fb170a04e40778b3907d606bc5c083dd11cd10be041808701ca3c142fd8b7308c208f41958067010205f428e851716d630ac73d849f085e2dfa2fdc0e51e0a146425e84c9043a099411e8081010e147428b85150bf6048c09382170c522f1c61584611cf6127c5cb848f139918a628b851501f604e41f58beb08c21c42217c48f085d17ee0728f050a3212f4264821d04ca099c094823d009a021c19582d300ce02040be85170a2a085c06785fb0c522c6c23080090f6e26cc585857b170a14bc58885510cc2304404746298a3212f4264821d04ca099c195817d0a3a14540c981c31dfe3c24314846100122254316c1ab168118a67808bb716ae2d7a2fdc51d098a12f424e84430b0611845f645838a2a273424089c8847b021c195806701ca02040be8519099212f45b88bc908c20874782826504ce03ac08081a51632064c5ed41a58096026c0478eeb1e1615340d48b430a562ecc29e85cd16b9040628b8123024e2e2c5ec8f2501f503ae5e4851d0a2a070c5da81ab0dbd03960728171010e306c075823d085a04045e884850349152632c85488a5b3ba40ed41a5810210c40438bdb09020692218c0a1012a2f4c77e8b42834b021c28a85171d4a2f3c1978bbb010205f428e843103b6163c29581a511ce2b5c0778efd093d10c628a85171d4a2f3c0d581af176a2d0c0c98efd16320b045e94101810e05c4072823d085a03ac60d808102fa146428b8515009a10c47528c050202308c61081ab066204945e08193164a026c047854d0aa214ac297858f0af610ce31487b68863021c21a8147009a02040be8519182610c421981a30b061614295852d0b1e15e43db821304ca099c0ec81d7091e025460a8efd169510ce24280868863021c21a8c19010205f428e81ab035e2efc5a581931dfa127c60a8c11064a123c242842f828e013428c85170a2a2b5c50388ff01d214ac047858f0aa2077429782670af6099410987b6885b) (ReplayFast.packedGroup 6 0x13641b441a780ca069a16fc06705bd0d9e26c83668c5f094c730442989ae10a2211c4d70845109626b84248c3b194432146118ca218722f6c6510bd9182e32886108ba7197c2e945898cbe16222d2c6490b4916e632b86808b6f16e42db45b38b7216ca2cfc5b90b3d16362dc858c8ad316e42b446098c1618222fcc60b0bf117be30585ee8bcf182c2f345d98c1617622e3c60b0b8d189e31d86268c3f18ec30f45d78c76175a2e2c63b0b89184e31d86128c4319ac31f46198cd618822ffc66b0c3116d62da86308bbb16d42ee45a98bfe16a22fec62f0bf9169e31785a68aeb19642ba451b8cce146a331c6650a35191e331851a8967191c25946458c8a12ca31fc63f09651a2602687b68d0f02a40258b688d0700d402b43e788020f9a334c4dd1d11083e26f820e88d7145423543cb8a2e0f2a1e6c51707990f2628b83c888db145423644698a2a11a2106c4df0419084626f82108a1b1374286451189ba1442285c4f70a15198626f8e928c730a0c157401180222cca2e7c011165917260088b2a8b770044593458f80222c8a2c5c011164116160088b1e8af7004458d456380222c622aec011162d15460088b0c8a9f0044585454d80222c422a3c011166115160088b008863044c218452f883a0082295c4710a4110ce31d858a886301e47388076885b11e40e142d79dee1612153c4010279082e0c3854483b30fac1f68357079903960c280e482cf026c0c381230207085c00140e58312329a067c5b50b9d03062a386570ac5023e11688b2810713bc4f9405384522782028c1d900e1004628b85150a3201447798011171a00445c78b8b030e145428b80511d4a2e4c169820b098a12f40438009089610b416b880f01de3bf402940518a2e146402880fd002a006c0b880110416021c00482a701ca2e1407780890206059c0fd808308c206bc5a640838a2e146407e80a301f603fc297808f01062d7c0678027018103960478011041610cc230852a811f039404785170a2a1464779808f0a2a145c752801100922e2c5c98b8f030e021c19784350cd1023e04780e581ca026c0088b8e811f023c008820b090e021a047c08f00ca019c5f2408f8022082c02882a7010e0124047854d0cae14f4067846110162f42153cbf717be1184603419f88020e52072c09901363c4c3fb40cf8a2e146407e80ad17be2d7c0728bc880a70b045cb40518b1e004628b85150022014404d809d0fee2fec77e8813010e00245ef846100a6215a028c011033e021c00482a7065e033c343818700a10c3e0248808854f3c6c603419f8022153c0438009033e0644028c04900a2145c26284bd0a2a14644168857090a0674230847f10aa0a9c752844a833f0024043854f0022018c07180490a2e131425e85151792061c42b848508fe215422582a308620c3c5e3808f033e14b22a7c54f0022145c28a8bfb180e00245e5855d0aa22f7c230818910ad15765e58c070a2e131425e851d0a2a1464151843508962b444f88bdf08c206745fb88e51dfa07122a7c54f06420c9418f86388aa3145c28a8f188a9f0ccc00885170a3a127c04380090aa20b0404380090cc20ccc28e849f00c6038c024854f011e04945ee8c051805153e2a786590b922f7c28a85171d4a2fdc008806308c20b7419d8ad68aa3123c0c8885887bb01240c48055000a05d2095c12b011d0c1e2dd80818cb21722008c0110102026404d809d0d11020604083dd0a2e00441e78087060e39ec2a88c051e0915460048bcf17ea061c5d482710d650c1e03185170a2a2f4c5fd8c150d06061c7528123183a0cac1838be681030ccc1ee851700220fbc1b8851d0a32021c192849f0012198460283830102123c2a8812301d22dc40c388328aa30c940318049011e1544324855d0af60b2c0c3830717d1020603180e317962f745bb80a9042e0202330c3330a3a127c26284bd0a2a2f3c5fa844b030e123c41845bd811e3b9c06843dd85820a8c00880630092145c26284bd0a32021c225832f07ba16f43248551011e047407486890012198473d8ba1086a061c4174661897a0a8c262844b0a3a2f4c24f843510190f7628b83eb07ba09cc13c86610a2e145417843dd865e145c1f7837107d6012415582c3086a0f72418c867090a21aa406c5191e62280a344c517174a39ec5fd46838d122dfa330c2c30582307c1ff8c1c8af7012428b8bcf180a2dc434183ee87bb2f5c1ff8bd2802300441ee85150a2e3a9460b82bd0582303473c8c2887bb00441ee809b18050f760088c3318420cac5f5846117b200446198beb00c6038c28a8519180600240c3830707ba20c2008c80d0022026c04e88fe8023203433080870a2e1454178827d1d4a196c0928063123a15ec21a8010923b021c5e7880b17e9198640685170a2a0bc413e866091ff1fdc77e8bfa901b0efc32d812500c630945f2880d1027026c5fb480d97a22fdc405c187060d20260c381dd1d3e1eda2bdc049065a3c8c2bd47f7813602445a4457b809215ec15e8bcd17e6051c0c381768cc30efc33045558aaa023a343c43106562fc231cc5170a2a18e22c7c20b0b1e2e7a341c37101520342340c54d011d19a660d8b8d028e152a330cbe1057a10c22a5c54b02ed190674f81dc8aff197c32084b28a8b026c0014011857a2f32001c049000617fc2bf81750022)) (q (ReplayFast.packedGroup 6 0x112466a863119b5112673f84489dfb2a7c14b8a709def10a4779cbeb09253bb63d887b9052e1eca773c41b004139b62718e6d0a453b961e383ea9dc711c420e82e308d13b6e02080769db309440f089f29d9f10d40bb4ea18572334a730c35306cd01be30183fc805b00b40374c6d8286398232ec65d07f90346093837701a1029e71882c71c8900ce01980a680df041c0374c6b98d631bc15c8c6c9d3b0ae462c4b7b96f61242038c1b700e13a4e24084369d1712045c345398a72141a744ce3105923922743c2bd058638ea73fc2c30582396273dc1470a9515d62ba85909cef11dc2904e6182fe152a6d0cccd05f2312a6cfcd9f05823682224ce4505963922222c449097e11126f5c47900ea0c722dec1230b7937a60aa84289aa310442114d4d86a23b226a4c4f90a1934ee1a883669a7305fc0c18caa8c0311d41a4453b8a761802321c5270c8619ca69bc4fb0a1920ce07a81148ccf031c10843bf982e2c3a060c4f10cce3b22053c097024a04141df88330182029a076c14302ed035e3548697045a1a42053c0a7020a03b2054c1230152035a692c04b024e154a683c359195f0a2c2684c3389be39c2618c6470c4e118a616c6f50d4230ae05e8758985314642904c258a021342611c2951843104c2114c1f86ae0f245a28398983b0a4c2114b6387a62d8c25684ab1837118c311852296c70f4c5b18bfe9833138c2834c178752305614a8b2a86c712b41b184269813096c6044c1385ca0c6a608c41108460bf4606c5d90c2930260358c078c8e175c1814c058a020e3a601c47f1687104c5a1846297ff0f4c1e04bfb8826183430c846297ef11e45fac07503892fce1298151039606f25f8c48508712fb622c850c97d7182c31b4be982be07025f3c4611bd52f1626c8bc497cb35a410b8dac97c705442144be1849a13641934bdf867612425eecbdd1a0e0bd46804bdd85ee0be46bc4bdb89ee14325ecc33d1d952f5e19c83f697a70ec45994bd19cd614925e7c29708452f3614b8bcb89662f262f38366978f179c2594bc583ca0c1a5dfc6130b392eee05d8118976b104c2124bab86a60da22f4c59f0bd12ea60128054974b0f3c1e14ba38c8e14dc2484ba1833a090c2328b9f8c4e16c25cec6470c26108a5cdc15116bd2e663fe8524860f09341834b978c8e14dc24a4b95879e1ffa5c9c3d307852e461ab83cc971f18743374b0986a6211e5848564907b2ce41b34557908e0a4c41e4327890a14d43368b86860f06742ab4279864e09e4155830705bd2e3620083ec97170cac13c8435055516f605485bc970f13ac2924b85803a031a5c1cb83195e06246f44b83830a064464a453f8a7e192a5c0c2951d212dfe1ab8b0c96fb104c2134b7b8a6e194a5bccd4d1aa211846a4462d8c5a0f0a5bbc46d08e20ba24f8c9f11a760cac69b42d9877e0b625b9c2cb058e35ea4f8c31f13e12dc602180ca96df11c423545bd809616f25b5c04700410b5e20c84ff09a106860eb82d70341068e0a281ab03452da624781dc96c717e433985f70c4e11fc23184a90a452d7e208842496bb1044240842508722d662ff860c969f0d445a74b5787f22d4e3048672969f0e742cb83690bc619ba5a6c3570795033605680f68193033400a80c8969711fc2924b4988de14825a2c28305612d0e2118b3f8c161892150c14d1d450a6614c801905412cee29b84969673179c3314b3389f23afa598c5d706012cb61728a02965717843078423095a0d9a593c5170a412c9628a8520964707a41074b2183d2083258fc0f502312c6e323862708cd2c660f3820e962f137c2904b1585ca0f22588c5e107aa2c3e30183f6961b03d41e54b0b8bea2c262f183688ad315a428d4b0782be2802582c1e304852c0e033806105ff0cf417f43c586a60f12006c04d0b7e3c4477a8f21001a05da580c61f0c89069617681a505e12be604e80910136349256bcad71c3e0b2470b4ad7857a0b0c70d4ad3806a01e2568c35707912b2e05980f6958b11e418d4a07817207a407b4a0386ae0f941e4452f815a043407b441f82d205ac0f5820c850f107c2974285850e0a142684a0183ce3a8a4f8c3251a7127362cd820692f711c42344403880605022b6c0c7019a02bc751454986e20372098c4750a41009e013805480df04c403785490ad9247606d88ff802a01622abc557047d21ae13d82ae90cf085c343855f02f1216623784688d031a043444855842e1a1a419c2fb00dd20c600f816c905f12642904813803e0a72406ce8b02d516e626e8520825f16e4097480b8186056c010480984fe0a7a3fbce8b02dd1ede23981c28d0315f42d382328cd7006c05a820d02dd199e2f784b28ccb156c343465f84f60a7a32cc4730389195e0218e868ca318ec2c9427f850209fc2684649837e1482321c60907ed18fe0bf8095005e06dc0364431807a10c231dc0eb00a901b6030806c80a30184028454b809a152a095c04d02550f7604c83dc87230e441c9463185963a7202ac04900a9109e26b842682eb01340ba407180c201c20d1c065034503b603180ec85b7019c16d42ab809e0aaa0bdc04d02f505de026817682f301340bc40d78096035a068c04b01a1034e02580d281ab012c06a42d980ce0b6216ec06705b901be030806e840f136c103436b89b20daa1b7c4d906dd0db626c836c86d3) (ReplayFast.packedGroup 6 0x2572844c25320f921d643a8253123d421e43d82531249421620a847d08c9420e27484e7121142061ea83d3129541fe4418253125541f616a9060a0f7206c1298800a0f31bcc1d286eea0ef03c41235075874e1d92839c1f503ee0082838c70104421aca4c0c4e909ce2602837d06f04ce413410f8714a0df413439f506d85e20c6a835c27d05d541a6111870aa0cf0b545b14bbb85aa2eea832c4810921418e10f899aa0c33b342f883d317fe3df625588ec977711fc23184a90a4906ee26d85650c8e3acc2198207037601a45dd466988a219a2733c3531ef937a66f48beb1ccd35a66e283771ad1417e1548e86936726cc519505d84a21cea82dc25104ae22ea82cce6b0b2d415e271825b1da5415623b8c28a0a7094412b88be883713fc20d84d0a0a30f6c1e98ab09f773eec51b492789961304225487d90fa094c493480f82a6203a827c25904ae1ee2826c22d04461c02825c3af084a412673a8506a08f11d4614504589fa1342821c4d51ead410623a85b8a07f137428c81ef09f6134281dc93d127e40ec4a1503d86aa233281dc3d30c4540e623b849e8c0b181460c5037889e111210ac3a504293f4e1498fd29fd7094c47646239fd6188c81549b3843e26ca5e6c1e1179939961a88bc9852a400a1bdcbc90c2908561e88e650bea17b430e821506f540d612b903382aa3a427cccf990df140c614a883ca05f0a5c41e502d852a0d9a7fac25110792596493887d12ca094c7fa502b890a13ac291502986a620f2813c2971655400e80185e506cd40961298f56a047094c3315021868a0bb280fc4f909a1407614a83ad1ea9406e11388aea033191c2b286131d66081c25784249fab02f47ea8b7c9f9f3f3c30a50179fd6189c3388fc4a02b10542428f6a9eff0ebc7ab45ef8c1217bc2f384ed1efd404e1ea88ec9eff0d441ea8f7ea02313fc10e4c0586ae301241ec4d910793d4626c86470c263d42807cfd1184520464809009102140361118710a01705547a8500989f63fca803c34509353f9627f8fe49fc313647f049a39346087c5105005860230342134995843e2652801c6131841400626d8fed84ae3fb27ffc03f00fd3f2e7e585649ffb0e6c2854ffb83c2020a7fcc4c30a192c6e14b84d90cc6159458d85d90c160c040d98f069fef0d441b44caf851232ba7fac6470c4e3faa7f9c4530a193fc614582ea9fdf13647f6c1551f6d3fae20a848508c53fa62098b9c9fcf01ac1804fe5889a14327f1c297082613645ce4fe19eda15927efc25104ae22ba7eec60b1e0d3f6e05d8fce9f7b25247de8a249fab185430b859f0bce3f541034fd9838607147ebc03f00f13f56258836c9fa7108c7e8ce7518313f3e2f3836e9eab2cac7aa4421851610827e6ca17043e265a7e5c60b18393f2619c8c109f8f09643504fc5890a2e1a220c44d08812ce659c836e9f870d444234fc1852e34ea7dfc28305d53ef610f89a69f77087c4db4fb9829a3ede209862a9f6b070c309814d084930c62098c309f6713dc2254fb1825a1dea7d7c4fd08953eb627683db11d93eae1d7877a8c4b18943058c209f530cfc1fe4fa78be62c3a0b6c01902d93e96116872e9e8708b47a14a419482089c4e349c5947e089c4e24fa386b200827d0c4ef0a493d767ae89289f3f007400c80ca9f3b060421c4f9b8bce18527c3c93d1f0e25127ccc22d0e753e5e1d5877e871f132c25f838e9f2b0d4c7b383688ad33ddc60c410b8ad2042a7c9c41117393e4675d836c9f1f0cfc32e4f8d8c6a12427c5c33f092139361ed8e4c9f1313ac24085229f0f251c5b1893e9f073e0c5504f85852a10a2220c4f7088139361548e4c9f07120454d4f818a1a144c27c83b295c711fc2428ae2953b11fc2428a9c92e311fc24289709d730d4c5ff83ab1d713dfe1b3837905720fda7bdc35b09a10f161a98f7b07893df65ff8f7b9d760d9a7bcc0ab04393dde14a8b2b0c993dd605e86969d73138c75c4f73808e0a7a7b8cae907a62b6275cceb90a0d3dbe20984670c4a3db63058c22960b092c5824f6b855210da736c47f1cd93da614a8ea69ecf179c32a8c189ecb0abc2254f6388fe3b827b0c4db017a211a4c4c22d1311273e525821f139d3d7e31386710a493d76113890c9eb7145c2dc4f59873e1d927abc5351eab193460c4f53967e10927a8c29516f93d3e11486e49e9b19342834f4b844608bc3574f499e92096412887e69e931f1412a89209e8f0cfc24b4f4582a63a427a1c22313093d0611187049e7f1d841d287529e7b1a4c11186a89e77092c12c87dc9e731bf4749c6e9044e1b9258dc4131635262611189889d13246c12787c690170eac1ce89548cd7058c4054093815619aa036c09500d900b6049802c9d0f13ac74944318a3a10c2081c189020530461498c10974309345d04b6981422da22b5c09f0ad50c3e04d830e814f0ccc0534071805e01c2707ce871d112d8e23f8b629c13383c70482bd19393cde19e83f69e6303d41e58f2f899e091a795c2571e5305540dd4f2780ca33b2792c12904e13c8e31a847f09253c762088c1c9e3711445ed4f19852610a278bc2171e252dde5bb846a9e27050c0c081749e17092c12486e89e0f0a5c5be4f05817a0eb437e4f038d360eb43544f018f1239fe3a782970ebd18c62fa85f90c1619cc21284a90a4d029e16080a68893)))) (q (q (q (ReplayFast.packedGroup 6 0x26540f78f7c94171b4426b8fed09ae43d484444a790ea0944253495d8eee188c43e84d712ba282c83e873a9417438c505495d8eee188c43e807321d2129c4568257123d21f603986d700e61ddc3118b9714c2135c12986470c2621f44ae8f1982aa3c6243ec0730eee188c5cb8a6109ae094c32386130eaa3c1c0aa887c94c32984462900112652e5e26b8925141e28cc459825702aa191c3098f0721d5188e49f84d70eee07a45cb90dd07a643dc88a82d520fa188c12986dd0dc21b4c285839b07894456746875ca1ef1b443a0825321eb0d4c1d4903096370b5458d50dd80e61dd4039877709ae1d145cb81e921ba094c323875521df184c1508f06a1bb01cc3bb8b9703d2437446750bf81760534107508b89f63e2e1068f538186441a5cbc73b172e1ddc0f4872d0e5e0ea41e24b9780e61cca49fc77700e624fc5cb90bf1ea61b7c1e984d704a644627bec3d3048e038c7be4f53a22a09448454b979f163d4c5cb873a9f1728cc8778924972f445412b908a927f1ddc0398b9721ea24fc7c586de927f07a426b8253222a15942f1874d0eba0d4c14b893f06d9419e19e865c972f2e5c87b4f53915a419c45d4b979f161cea3bbc51920821ddc3c4877700e61cdc3b987590f0e11fc294891384a61b6a294c4d90a511dde28c9041172e1e4c039851920822e5c3bb8f530e7a446c37083d309ae094c811853520c214a42fc866d08c22e4c76080e3048e077c0f781bb1225446e28c90410ebd3d4e28c9041172e1b8428c904103d201cc5cb877709ae3d4c81185f921561d7a7a9c51920821cf45cbc4d7172e42fc1e98f532236220c82d85351d9a19b42f88ec1112a07bc85588d4a23742fc7c5c3d31f15445626b85350cda44527a9d0bf1ea6135c12985350cda44541e991198a6a19b47608ecd0be21d745c980e3048e07bc388511587a6445285fc0730dae3d4c03990be972f3d4c03990f522321b7c7a9807321ea0f4c88c8b971f16235288cc1e909ae094c76685f121561d745b182a10c5d43d685f88cf172e239a85fc4d704a61d54323861318461dd2855d0bf048d14a61e985289ea701cc87a873b00e643dc1e984d708fe3d4c294c5350cda14a27a9c07321ee0f4c23f90ab035b104c24981ad036a3d4c8844f8b88fe42ac7c550f79466286c5cbc47f21e518be16981cf04a6135c28d858d037a01a431786470c262df4230828f21ee2e5a88bc3c30bf219cc293511588fe14a2889c069051e0b4c87b51118ce6165a7becf7d07853fa626b8fe8a21f11fc884510d89da13bc48441bb82aa06ea885c3d307aa1d8a7afcf5f221141c6838821f04561aba884c41308c9441e06e821c9e5f094412b88b680e703d40398f2f06ae0f3412382eb03d207dc85ec019217901ce07a8f2f06ae0f34170824720e601cc0a081169e5f03d47979102a02713b48095105928a405c4a1510387da2c32880c30b022d43fe0a886aca1fb0a5473050f5917643d445750fb97d6125a87cc29520510efe19f83bea1ef0ccc18b50f5916643c445b50f3867e305c7c650f18752400e14a8353200543be26d88b31fda28c2876c21f0e0910e60b9843891c728c412988e2a1770db47cd8c20a13f42ec84f50eb85262df40aa88aea1d3095c36750e786a2400a872ca11214a28fa7eecfdd0ac9438e871892b07520a5482d9028a1c7429439650dd89ae438c14b8c210c2a184c304864704a60ea486e8339069e0fdc1e78b0d0dad438e3a290e181ea091a86fc14d0cc10f1616a82971f0e0f1286ec3a9179142ce859893ca10f25644a58933210e2a4614b8a90a1b7087c4cc487584a221d241cc8b302a220e286cc4d71f6d435e14b8e6121ab3e6c21450d389b20a5c78386150c26179c323836706a2255a868c0bb07360da2867c3eb072538ce1488e371c660bdc6974b3186760bf22fbcb310bed433608a8117219700f406550c981ea2c42863c23110494316114870097ff179c5ff4b97839e094c5cb50c3839e073441c50c186b2134285fc0e3172540ee81d85649dab0f4c1a981e9075640ec3378ed4a077178c5ff4ffd85a60a3c18a4f8781c6091a5ffc93f06d12eee05d8ec6962307a41234b0f87b625a62f883c292cf0e8c3a9496587522c447534957944e094c46d493f8176083243ecb0f12ce24fc4ab887d05220b5426c8ecd20522594735861907362eec2858968961f1bc4253c2f3161e251416a908906723e1c81d84a71ffa2ffa587c3a9161d42f6065909c9d1b0a4419c83a91d1a398285dc5f50bc6398285cc6090c7942de792865ca16b0a4441e50b3a0c6286a858c47f1f4142be0e78492a15b08ac42150ab8c6639ac294492d84a624b2854c47f09de148a853c0bb0229428e1488ea6a117419c43a5089925e21dc84489209f4f088c3844b0f86a60a4419c90a31cc20b542f0908b161d2ffe1e98fa717fd42961a982d50752428e148833906ce0bf4850c5d70bc9427e1a983c2a13b01ec08c4e6f86a639ba84dc4ab10792e4e1a98b92a133414c4968253110d425e4ae907f205127061d489c0a12b42544b583a9129142561d783ad127d424e1d6899ca12308b411786b2a11f1e0c79fc3a90ec13ce611586c6956341bc79c4a9186a220f253cca7907523cfa53cca79075a2ac253cca79074e2a42222c2af08892ac61cf8ab0a11b088c365508b87a6) (ReplayFast.packedGroup 6 0x9744d34abd88fe1e5a316ce65155506b63ca8073035a43844cd8345048e043c2c4c3ef081506b626b90e10b1206b4526890314622b020d6c47f0c5a06b44704589946e2e4c4748aab15b6073c276847f157a25840aa85890a492af655584ed11d22e4c51b8aa988fe073c29282a10b1126be27684ef135d266e23a834512bf069418c462f8a3201cc82090770c5e266c51a80e312be1d741a9829506ce17942ef86130be20f0c1e783db1de22af446f8333085206d61a983670bca14dc81481b5092d257e31785192082257a51ac07302722c448664a218826135c0aa81e1172d257e801824701c6257c3af499b8c5e266c26b8a2106a6091c0718a2f146a237a517c353052a40a41b382530bbe2c3c5174a21944223545188a7c946b0f6c4d8499b933618ba518c2531f5926d612990f89337400c28c904109ae266c7348fad14fd18b67c3862c9337091c071895f88fe18b40d688cc8c5b13b41ed83550c5a148a317c25f04c618ba459c351111f094c81847fd86a240c236bc7fd1d1518be87087750a32410487088b313361b5c10f8251111e26d40aa847f0c5d1b5e28c90410dae223c87589b48daf146482088b309ae1b5c25583511552255c23f8b988daf146482086d709ae094c81185350bce19b41b480bb041a42c44af48b3946a28cc87588b29337146482084d704c643845428a83119e286c4cd847f04a61ff47d049b1878617d42f190fc932b0a4c5f1492d9546292c5398253205d241644688af21ba2332478c3c30bf2408c39748c795562a445314885a10e24f2294c4d70c8e184c41e8b7d1545129e1a9903c83770d4c1aa8a80811f11f40d6407380e61dec039808f11e207bc0f483a4811f023c12e88f100e606ec1d2c70d04461bd20ddd0e100e623c43b98ed50eb1023e47880730376098c03988f1011e01cc47890e1074a089c4cf8ed513610e9650e8ed5146106ee0f781e9011f3d0c7ae4073837601cc04781e90de506ee4788073011e07bc8344073811e01cc1d281bb03de4032067c0cf05b50e960478073042b07a437c4073842a23c41d7807311e2023c0f489950a7d01ce03988f116fe0f3c1d7853e80e701cc10ac08f11e207bc496908c80e7023c267910311e207bc0f484bb03be01cc1d29081094e21ec7368215208e2212253d0812106129c8758215208e1bea10ad083042a241c48282d51d71085620984d7042a0d4c29444a78826135c49e894b21d60d444af84b3208e179c463408f9fd63e9c253808f04ba41a27f5cfa7094e08b404787349f4f023c8524f1989fa1344773c4191dcd129e047877f094e023c37944a7894e3c627a8c2290e153c660478f1897ff2ffc811429d808e0a74783c01f02d524be36782270d9524b620984e31e0d023e47883af011e23c41e9853f8a7e306210ac93b125e0d5410a408f811e097449690e11f4e23c2405c60f18450e961d2880b12753c1e0aa904a811f23c449690e1011e095c1168a1b1fde28ca496c92d21c21bc24b5d06f0df924b6478896b1daa43844968774972728dc12988e896af056c0b18020925b0eac496496b894e25aa4f9c247021a08324b5d0e111e2138c26a896b1506288446a83d31fd525ae47883af125b138c0d848f180e61e2c03981bb11e23c1c4b5815504ae2ba47a890e28c3b0784277861c8a532e3c76041bb84be01cc3718b5700e6438c783900b03be07bc86f90bf09ae24b476685f11726038c1a9841313e6418429484ef08c206ec48a500b80e61e5403990e31e0e2d5c49684d71d9a191c30985f1048e038c5c9900b12c12d5e78390e101ea07dc5ab492da0a624b2783d0a521560974039879500e6438c0f484df22120f4c330814d048e038c5c985f50bf2182c3398f070e2a42a43a890470f2d442603990c90ef143de14b8fcf1e0d43ae23f81aca157438c03986e3219207a403984d721d6408c2fc90ab0ef143d61ac82d6a1d701cc39f50df939e25ca85fcfbb12c1225611388949f6f0a5c7ee90bf06dd06c686f8e74835b135c0d685351d9a3edc31a8619092606ac88441ad835a18d43078559176a06c488446258c4a4422872c2270e5d438e0398760a1bb13d476c4fdd89ae3f7273ac5071cea2ed285ec60f0bc22ed485f8368a14b01cc3c1421585aa085283ecf9b16f920e65078a2710720a5c1a88bd186f63c1a319cbd10c6501ce83e80730ef541f683e80730efd41f603990a520f92f1e5e3836ca14b01cc3bb81e91e33135c78c507d8db241f4379815521b1422626b862aa0fb095c379462f89ae18bc6184fb983a63bcc5da48f388fe23cc2924f7d89da0d541ed91168b13104c33686710c1e16242ac853716fa06f4231911309293c6639a86d904a63ee47514b978c4218345da4b5782824332476c4d911d929860f084f50c390efe1d483be9417036c1ca499587a61bc24aec5c70c2901ce12f8072927f42f4175493396ae149a479c68b1769231e4a5893d126620461ce8fc08eef07a4253cb11041a0434138407380e61ddc253881090fb136426d8940902320443b9874910fa13643ac487da0fa1e1a408c8e31022094c46388f3214a2342408d0e51439188e494825310fd129e3bb80730a0a135c49f862310fa257425385350c8e19b430983d31d82265483e87930df23c6444a88110526054c214499589ae3b342f88a0b126e)) (q (ReplayFast.packedGroup 6 0xc2e29c836883df138c73a41ad910a06b20ddc351109906b60d681bb03d207bc27a84b2837706ec0d684f50eba0ef418584d708810ef626f90470dbe14a426b825321c20ef43ba452994260a5c8708a331ece398227ac1ad201e06ec0d684f50a5206b411686ec8a5313d449088af09c6055473a44f58e5e1b4c12984df208e104c26b86470c2630743a044b38966089c116891089672624495430b861608b444144a789ce3b4a220c92b20b63d5a0ddc1ad0ad206ea1e2cb571d450ef61a9903a8617135c81241bb8eba06d47b188d6836b43ac3af41ad835a06d40dd88850976411c0f781e909ae42641e28fbd0616273c209844106a60ef47fd8896888323a44618a628617426418543bd82aa17ec14b8fcc837706b40da84bb0a3206ec462430b927225cc4438b1b12c106ee0f781e903be01cc0dd84950616020c1de8441120222cc56c444180e61254801880a877b25cc80189608107135c46c8aa31292269c5528a8704ae104c041847f09ae14d4618866d077a42a2185c073037612540f781e921323ef418590f91f750c2e4b9897521d6221a0ddc1ef03d212ec0ef84cf00e6146422081390a420c2c25384f50376240455f825702aa0d4414a8528837701cc09c84d7082626bc31681bb0c4212cc2ef85f906d202ec08d81150622038c5d28ef089eb03d488083cc894f01cc09c81e915022a8c2538a8703760f6c56044a783d207dc07a90cc888307bc0f481df061607bc837430b89ae25244b9897512aa2454209847f06a213b425341b580e62f4c03981e903ee11040da85190b7211ec18581ef098614342299070861701cc0f481f70616110609c824521990c2e0f481b5061624dc4a8894520fe2a42185c1b5078a07a40f781df09ae104c185883906a6443414a8bca878b07a40fb84cf01ea24fc1e6430b836a14642dc847b03de07a418583c510710c2e0f484cd099e03d41e682d31f7e110488241b580e62f4c0da421588fe308c3458fa0836b07dc27a81b503de07a446d8215061626cc1a9887491b7268c4a241b583ee06d427ac245146906d603981ef03d2077c46d81b5200613d4384821f0e6513d620984d71296242c1a884f50266308a46dc1ef03d20c2c46d44a7971e3e821e2c41309ae0f1425348db8be222bc43b821f1119223e23e8f6a8be342cc1e2c6ed21da0f12253c4a7120a21da1e2ca1912fe0d54447430b80e606d628c85b90986133c07a8b0d079a0c2c08b84011d7d06b60d6862f0f2a06b40da862f00e617c42b383c4918705547ee43c580e6125446183c5119626d450b48c588f61482461c4d7172623a453185651fba178c0aa8fb712c117c60d6862f0ec112561f28b7e836b06b431790e1036a1254551890115b222cc4b94495836a12548708073054217c41a2900304ba202a2f8c07321c204e483b8ef1079e4334071877906a626c2150c4d711b23fb44a441b5892a438426f904705422a8c4808ad915fe17c419982951cc206d486a45f1a1c2230c56c42a1892a137c82385f100e6438412e84df208e202c1a98519162e04e44618311023602ec1b485e50c260a541508b7c91870d4c0398ef1079e091c07189b090172b6c4db847f10160ccc611885b8c1e3e32405cef1079e42a4405866c8be3230c46c4495a1c21d8424a8901149626d456c4495a1c21d8424a8073068a11d428c8b17133617c484c90f88bf741f473045f180d228dc474896102aa0a545be860d0c2e39ac2c68fc517e62b542fd885a892b1d8487085f121c21d8424a9099118a43e43b090e112c22b6c0aa81cf08fe231e14a8ef6892b12542f8d00311d112562f88333118a094c87c8adb039e11fc6118beb092917c626b88c7118a17c41a98bfe8be3140426f90770a322b6c23f85f110b60834751824716ae0444683827f062d231e462825321f2094c4db8adb09de2aa2462d003146d230e8758aa490eb0a5484b905b107918be5e980728be305447dc41ad835a21d446288c721c218bc55f8a7315b20d4414b83db06ce177c2f88f87078518be039813909ae104c31788db078a0a5c4748aab1186258246dca6314be24e40dd83db09da298412e89968c5f1d441e282970c5e2aaa463c1ad10ea1d82462c8c521c2231c0dd84d711b60f14496890091b7232c52f8a31142d231e5c988c6918b135c54088d9144a094c8708fad150d22ce12b90f8911f13d4510487590ea22162b3807290eb21d412380f501c622143ae82951cc2177c2f8888f145e237a447c35507b60f0a442ca33154e239c4598a8290eb091c07a85190b7211ec4478839110a23141e28a0d10ea43e2462ca191276087c4cc900904562102442c24701c63df241cc83914ee236c52d894b02aa434a41cc4130a3216e423d88c506a223c4804829510723fd444248f186a213b426b88f1110a3b644c78251205d23c626b8a0f13062f3449248c5943624f483190092159230e1a8815517a1223e12380f501c6098c44788c50ea60f1450689b51185231626b83db06aa26c41aa83db078617e43398ec111e22232447c4d7111e29dc46d8a2712ae296c81185e71f6d223e3aa8351111e2c3c462488f911e283c587c2a121a518be1a8836721de17920d6c62f04be06b24b4c9691d99298653081e10bea12cc1e185e701c6429c1b44ac189da104c26b8aa5129211fc291866f14c2) (ReplayFast.packedGroup 6 0x134e26e84b90a3e1274227879108d612143ca420589ba0e6c3c1878b1daa134c3cb82050c6a19b476c851f0972137423f846b0f293b6626e878b09a612441998407081a0f3c09c85230e7e12a41288b9c9dab0eb47464eb989be1bb426e87611d723d02755c13908113a4e26f84dd1d563a4c78286ec9d930ebc3ab4e939d5602f47348e931d7308b4130872e9d5713747814e9389ba3a4c75580bd1e793ad609984229d57137c26e8f050d213a4e26f86ed1e8239a2746c4dd09be1bf2736c6fd02aa1e2a734c4dd0ec1394e377869d017a1d4a5cbc0a1172d090e0f1819d0485231622e88c49c4313bc1278b989c3b105c235443989e610e2707c1511769374e1c186389b9b03341e641b9849a06e26dccb2b1e9931f663e82c31b99204e00b88129b2b00f403f4d93a0d21bca6bcc2c71c3524e649c80209aeb063c0c88c6fa1f610a2522c2911ea925561ab89548aeb22e4522819d13b5013e024804e82af026c04f80a118dd013e025804f18ad051619083251c4100a604d8145005206ac0c681d70aea055a6b2c03f00f5349e61183ad2091348669d83511d69343e26c84db0dd9317620b8a1698ab02b405883ca984b120476f4c138d2e1aa4113869297ff114c2894bd189b214d2437c86f121a053c448486f82a605444374005830e00125e6c1af03ad04060808054974b088c37d4b979dd22da20d0c145035606825c7c4730b712dc601b80ca96bb079c021820c801f003c009854a964b0cc419283f6963711dc0e14b118156037a0b7c04702dd2c3e237849c961b3fe4751444788320ab4223462b89ae3b4c254862a960305345004adb89963fc41e64ac79dba1b8a16bc4df05ad2b0628a84710b712afe23f885b17692aae19d8293155312445f58422954f130c7514aa5852a0eb4548d04908512a1e2408ef316bd2a0e580843694fb105c2214a778c3e19c2345ce8b0d162d7a530c4131f69177619483230662394a102c60f0bc214d4214820506d916662ee859894b7364c6b283771b2928f62f085c2946f105c50d4a3585a611a2519c1e304960902518c2bd1c7128be05e836e8c43078c3104a2783be1882510c4770939286e239846a834b0bb423a9021034928662758b5c8863147c218420b842e082a288c4f90a21285e237846a942701d45624071812a01c2507c471182505de05580dc800b15f42a18055000a05da506c4d70a6914461d8851093e7057c75149cf808a0a6a4e0c1ed041926de1278534936b057c330488d911a0f944d9cf970eb926c6376822f0d6d26be7078cda872b03641588394934f036410e4939925a24e229cc4e30a71268e09c811a93370d4c1b6495189fe111a482c9511209265e08d8117015a2dc2492d051124a2b1a146c3590519263e28090c091cf374c66d81831bfd237e46f88e692970f5476548df9296424446f4989860e2afa4c1d0c50d650b5e0f382d6837306740dc497f849221c24bac3e51699257e16a90168a9f16144af854e92e713f47bd496b92d6380c69381b31b8125ae4b581ab036e34824b5cd0f035e36e24b3c35718491116462844492c316b4290495f811206bc2bd45ad8b5a045a4abc27d0041255614482e892a30ebc849494ba1221ba22dec3770b7915de12685769293172458b49459952386415e8e1c81e70d7c07982eb0799186630c8464927f09ec497493d875e41d249dc21d016e134249cc5011ef524de0618020925f07ac0f68020925b07c4496438987120e04268492d83e60082495cc5d06ee33220ecc11103b124961ea8aaa922b06d439f435b8a020d6c0f984d092230d541ed8ec8921701d418c43a7874e1bba482c9c1134d240637883db0ddd23c6885877107b61d92474c3a912cd239e37e8f390e7d237e11886ac91b71cfc405c715044a1b1a3bbc22704621aba317ca3707a628f22fad0710d5902be05780b109a117c61e98e8c897711cc59243118e5e0e7c39841b58be20e843984083836a09740d681b5010601cc1cd813908120f3c20683450666233c1d687050ebe13a4150c47f1d55020e0d681b511b6020c3bb862f154624044b982952069020e03981ad073606d409c840911b612542068345079e237c31782a103be12ec0418c2910160c441a981170236038c05d82951f220f0a150c073092a091c15080e310160d4c1e18f6d0be9237e3bb81b491b701cc1cd8139081210341f780f521c2045c25d8311185106d613181b4912f225c3ae41b5835a0e6c03981b508ea0d14823840d09764384123810f12bd08561d686d2836b06d44978214836b08540d681b5119f0eb43ae41b5875a06d2466c3a7075a1d4a459d0db127522361d683a714f917c61d38a18842b08544b585f1042a06b436f807317a6104c26b88db116621dc466888d119e3f7c1aa8ffa91b70e6c29490e08be301cc5e98215035a17c444b85f109ae3fb4461c39f0ddd17c61cd852911b643842f84897873e1daa10ac1ad118618bc3b088df1202240c10a889691bf06b4461862f0f2a06b4461862f21d61e5a462c4fd0885230e1cd888300e643241f78408910f221c3b048b3873e1b52443c39f0edd220e0f489f290eb35e462a82c11ae9213638a883984421b1a316d04d1d2517ee07a83cc8bf30434123453989da13ac55d452989863afa27ac27b056512ce2098462888306641decf1f032d))) (q (q (ReplayFast.packedGroup 6 0x33ec0698e8119d202a467383f319de062c09585730a66117a095c54b0269034e0548ce70242035467d40b7800a0372026cc97186d003e07e8ce4800b0014679800f00270cbc67f400f802633ac0028cf3001e33fc21a8cef19da3a340ed84c719ee16042e08b8b04ea33d473c8cf0801f33fc0268ce5001e33ec1e38cf50776004c675800519e610d413c846119d9004e009854b19dd004e0028cf30026338c1ba8cf906e2003c67d80b7023e2e3467340b78026338c675821706e2003c67d804d19ca02dc0338cf5078e0fba05bccef19d6004c671804b1e4208f467f800519e610d47468178801f33ac6778cff0a96004c6718127000a33cc1bb800d886a3a34006800f0555013667f8ceb0026338c0918063000a33cc21a832f19de013405b8c36800b001467540b799de33b42a581871cf500160098ce3042e0012059c21719d5001600a8c8519de152c00e82b108560abc0598e99000a33aa05accfb0706050a059c01319c6028c1b880d2802733fc6778ceb002a004c0be81870435004e2a582b719f60cc4009404d8a9610d46368f1f19d1004e1c6804d016633940318f211e22154c77a80b519e610d4767812b0026084c155837101c102d605b80b5003a2cdc59a8e9719f90ade00e82b7065e15ac67942b7809a152c1c680b319ca018c05b80b5003a154c77a8ced028e3b3c15b8cf2871b02cc67280b7016a0074092811d19f6339c0548c37056e33cc16082c3057a2dac67b8cf919e20d241c283051da90ade59b8b35071a33f474a82b68ad70e34157441b87960bc20f8c1f1124e106a0a1c2cb19f1035606a8cf319fa3a046748cef031633ac6778cff1d0233a40548ce702863b3c11e859308bf117c67640d581aa006402c40d581aa33aa2afce7b19d90356157838d0152339c671811f01a9152e04f809b19ce02a461b445f835615aa1f1c53303b90e464358cf08437015c61b41a38b4e1652054ccfd015233aa0bacb4519e902a60548cf30b7e33fa054cced1d0233a402f8cef028605f42a581750af207440d1845f0afa17f467f846119ea2d1431c8451090e18e4752835707760dc45a2842b0506086c67180a919ca36cc67d8391024e0ee41f883e28a97084c6758217123a338a0edc48f014233ac6768e691d1a33a42638e9f03b505ee032814718da38dc2a540a982f6157c054448799fe0c941978331065633dc6798cfb19ea0ab41c18cf9090e105c62e8b7707ca0d32243c3831d4a0f941a6850b090e223457483a915453b6606d8ce29dab0f341f740d586e2035467e8e811e2e33a206ac57d1d32085c06a4b6b85820b0c67b83ff19f123fe13f8b6a826b09b409a45bf99de016478a8cf111fe00e4674817f99d605fc13a84350b7e3bd407648ff86e23b5467188ff01b93b561b8837506ee33e4764cb8d19f5325664a82c1186d076e0d5817f03b539ee0328e7a9d73048408f8cfb19c60ffc1c283ec9d1b05fc71bc18719fa38dc6744e6999fa0b0471bce81186d3886182906a9b670f1c7524c978416338a64ac2b91e2a33c2642c059186d086e02f8059002a006406d838b166e2cd410d8e97088109d621a8275065e0aaa0cfc19f073131066208cb9058238da620c2b9057a334261ed08f18630eb47644c279d463b1c600c043018d2ff623b8136922f2f541268253122d2fe6369868f017a1b225eac25104ae092c44c4bb19e161c5c12886e6975f1d44375822d0e592e9e77e8af0972f1ab435b80bd0d192dd613e829e961736cc0c78c9487830d4c58583c096db02e407b4b5185820ae465e4b29802e007c14f4b1d867a0ff230cc35107420da20d0c0a10341161e26b8c30837306e40ce86190b0d147e28f8b1d187a06ac6214b1d835e06cc63a4b13990a118464b451f988231cc0db8c9887eb11dc2dc41c3803a0d7407b83cc826f057c0e14101820204da102c297184102fe05f851f040a09c45948ee90a3e02fc102827116520fd426f86ed1652185430985e70ca6141c255902c87eb137c3768ed508462cac2548f4c817f147c26f84dd0dfa1d8405f876f040a09c446f8ab116a205f41098b9716263ae402a853d0ab602941fa8bb1175e2db41c382c1174d0fd626e826d17fa2fe45ba8385081630041fa878296272c4c1368b1c972f02ec5cb8eff02352e5e26e8e69017a1aa25a8c4dd0e7d2cb623f8e208a3f147c746851f09ba1d8428f84dd0f16080c1008b8080df305c037451f8a3e081476f8b2916a2137c376829509c6306476c8d270c9a1be42f08c171cc21bcc59686f096a30804101862b1653137c31fc737045a1bd228fc20504c2137c1d284b90a3e18fc27482230dda306476c82951a4e193437c85e108d20b9473086f08c7f099c26e8b9701fe04e41dc8b2917fa3bfc78f8b51178618fc5ea4b9789be1b9438280bd0d252ca626e83b9184e2ff45948049032219e43858ee10a7e0cd45cb4ee98402080c3154b9787b22e5a76fc4dd09be1bbc3b7822d0e613b6626e84df0dda1bd437e8a450dd53b5626f82950de93ae604e809b17f1029605280d29063011c418829e9d271a0c0e244d382a221da102c20509ba137c26987610dfa0d9410084df09ba1bf43c58f450d8d303e1d686ec89a7081426f83ad13610d8611786be840b3a4c75c836506c20eb426e8f3f09ba147c3c1820509a6127c1a28299181d) (ReplayFast.packedGroup 6 0xae472c47d7945e02f42f447a78396074c48147a189ae136454c479d852e301a2dec98f1271018e03185bc86bf35bc6b984611ae10c861af835d0041014e12a824f12ee014c41442d785ae0c843e482290fe10c8611282310fad0b5e3ce87a7044e1e82144c28905ad09e65ee82791a0a0bec6c1431f86420c9418f8e40902b21b440a81cf1075060e30985c50c3e109c167818308751f0e3e1825104b21f923e1c91f04aa1f0a584c73d045a1bea495c92b19bd2c160af821095c72b8c5734afd87421d7a534c24516d9294e529829514d12ba66db8d0d035e36fa554c41102a6109a231c2f508c5291671e8e0d08c238d251ec121024e359a3d6c24b0f59283e73f8a6a92d3088c376496796423b1c13248fd91ee240c34588fc8d4f1a9c05e86fa92b71c1438a83a10e0d25661329073048d01960328f2088870a5c7e78bce8633130c2668442862b0c6476d831487a30e7c7538a3d059904ce78e8411026503061d1835507a2030249dc4eb07a6149a493c6f307521bb248ec33d092d01c60388ef91e69245e023865e8a6714cc692415982b20584010409181222ea217bc755017a1bc2028c2f7063e0142485c7610d5202f437e410797a2180c26c829106720ea416d83fd020e301a474ce6b170d221e4438736911b1cf4362822b0df517a62f48206910f1afc11586f490f70e145658b4c90b718fc3c5437986aa0f6c1bc43f389d60fca2f7c39f0bdd211e110832883870b840e1483f812a2f320dcc4b9037120e60d489168a9f03bc2a7480b8a2a2e3a223c4fd088d1f6623b81c88f5f044c03c463b89b22f2a2dec32d0b7918ce0f9893a8c3b13dc7b2460589b618722fec2591fa9024e00a80928b97145c4b345c1919a221a2dfc777101516d611188388587010c761410b8216310416182bf057632da085c10b0b6a0b241628cc28b6b38b41658cb28217042c71741b9897e133426281b88b2b0a5c1d58db88b0318241fc457f92ba398a2bcc57907f915f61ea86428af32cec303457389ca3b4a2b5c5c50c0d157e26c88468aaf136458444b5896a3da22a9c0e712d1152e1ed85ce8a9311e4614453d882210e2298cb7b0a0d14b612a85648a53135c2088fca898f0d4485a44b59f36108a245c4f71d7d121e1d68a448217042c721404185320a7c020831888cb10945df839088bf117c57e848515fd117e23f848115f50fce20a8bf0837b096c0358e73037905fe0e6817e87af03d484e403d85ca37341af80c7008a00f450743c788fe216c61043bb8c661242069c48101a50ebe4748f590ead0e460f1824b040d0e362948ea286eb11c4614437183ca15fa19ac6111d0d0cbe0ce8b04865308943744305875e0cd41eb860485bb0b743d782490f590b76129824d0fb10b6e26c8b38856f0adc16cccb705ee32d215bc18f031236b213ccbdd1aed00c613c82b7107d00be012802f006231da00dc285055d005e00b801b018d0ade1488556855703140618ee6851701144044279852a155a13ac4511a6d09ce351875b017a1bda121c32905b108f6021803f023108ee0ce908484370a5c85d41db9cb238ec1638cda83a302c47d141c788ca2e7c11f40f9815a03e203cc03d00f106e614282b2836f2c2c0c48181190106ce25a84bd1ce1069e00d801502d505fe2408ef3173505ee23981c682f30cf4248417585160bba08fc0c5023d051e4ac882110f62e6c4ad41438a2a2d2209acb5d140104ae23c81c8823f05945914007800e34a468881ab1a45042e62082c7198903a659e810a81ab01840d7852c81a7104455440b583c609640aa8243033a3ca40828206816706740f2824d047d02a60718b0480cf0a3c0a68b7c809b094c506404b88e611a2009c2e512f5003e23c890a801b11f420a81b8800f001c70281b31b85001e0db81af1b750016006800519ee001c679804b186e0b1c1c8400d801a001467b800719e6012c61b800f19c6049c05a400f800a33dc0038cf3009630dc1c38142801b33b40028cf7001a001c6798cef19d6012c61b81870a9639ec21582c71cfa33c2002c00719e6012c61b8cef19d6061c2a58005085639f4678802b001e18ec2e5400f800e33cc002842b056209cc0098cf519fe33b42308cfd001a2cdc59a82db05e620bc1a54005802633d467f804d19da11846758147001a33bc0258c37030e001426385790b02074404085b5034e122c11d848d06960bcc16e83bb01d2003a026c00d19de33ac0258c37030e152c2af8cef19d6152c0098cf500ce012c61b8049001a001c6798187085639f4678802b0a61004e0038cf3050600340258c3719de33ac2a58ced055e2d1421580a902f633c41648cf9070e374c671812719f500360038cf3001a33fc1958174801b001c6798cff065633d42438638800f0014003808d0019001e002800704263b64059800799d6325467b8013009630dc677818702f20c2429e85810b8201342a582c319f2001402a80071d720aac673837101ba338c0938ec8809b0014006c04d0a920032009c43519fd00360098cef19d6152c0068cfe809b33bc675804b009902a60548c5d1c4102de738834a81530c141a5404b99fa33bc67f80b719c602a467380d519f60cc47408ce9023e012c2a58ceb042e3c4c11e8f271e4102de05b83711d0233a467f80d319f20e1c78a8cf319de05fc67840d381aa)) (q (ReplayFast.packedGroup 6 0xe841b8461989fe17ce0f38f8a86e3215c45c85070c96193443984d5082618641b8824d13a617cc4ea437189aa406c45883711131186645c84130a0e192c326887309aa094c124901b113e17ce1a88a2721790f5e1eb88bb049a27721ebc2530492229a0d8c13701262f5404989c5026e0f5c0d880831226260450e8a2b06a22f320d8c13701261fbc3dc89c50fca26040d843d78126271409b87b1035a1ed43f389810a0e19342f085f303d2284450e861901762c8c0b1824707ae038c73788e28fcf04dc04987b104a606b436d47b5947e024c12988948f63024c4e287ef0f721ec43da8981188222bc12d87e68f6b094c12a87b51dda439c3d949c583d225e627f80dc8fcb094c12a82270f551ec63d887e504b622b23d8c25304aa1ec23f7c9791176096c3f7497984a609543de413782be2fa409b43a18a0a2454124871b07421c7245cc4e709d226041248978826f26d458388b9026e138c04985070c9639ac4e28a411ec6332462089e504922852664c9e90492288a4e2c4e30e9a1d7462089c494832d2c5204be9889e3322049c09302be19845f44da182be2c146d68da10ad936b601b81949b4713f42668d83125d368658280c502be01640ca4be981263684582813717d21ebc1384da18126363e58382649a470a541498740999311dc691495b9e12066245cc50512b502ce45c89a4812702cc0f384ff043a28040498cc89b070ab42254cc983ce13fc10e80ab026a13fc6648ee7055a3eba6bbc009119b233458cc1e709fe087426f80d921ea2d5a466cb191e120652059c0b3119a410a059ccb709aa3b342419043075a0854467870501661c6a6b9ce130d0237fa6b8c39b081a29e2688c2270e7533d63368b4a99e73b4c25584e919e5256e48a822712b533ce751820d029a02ec315855f133d201e83d825704a2201a490cfdf10ee094c4904bd58a0a3b745d0c2531229188e797862293b30f3c854492999ea2764125892895fb1b6c12687228c3328ac30c8a1c93b701cc42b413788f204da45ccaa111ae02cc4f448718e2608a436247c195fa1db23d4c8710f5209343e048b7882a2e82451c9db04a609244524857914633ca400c48510ad1ee63dc88b70fd51fb640087bb04a61fb2400c25504b622e23ccc80104b2095c3cc48018f36096c4004b6d803e007400c816b16d9275e53480cd041925fe12689d692ef246c0b1815b1111246e7518211018a24ba43fcd111236093443f4889925e24dc106487390e6094c124888890e725dc126888a90732f5441c897f10e53006751820d034e3002438c25b049e21c26b7c297145d359e0f281c6860342841804d59844e1ce25d2cba50e25277e35982270d5d22f635782230d5922de12d88b6915322f41248253115122f645e824d13bd354e12d8255100d17a612c85e89a7b096c12b87c09a53089c39b48a38492094c4514d2383923bfc0cd4a6b852229aa689cbc513f934461258257114534361d687589a0b02bc0634829849620a267fc2570496096445280730f7533f67d286ec872b14041ca4c958a323252674cce90ecd1ee612982550f7133ee350874900d61b6a67bccf70eb533e628c8b7699ef0e843b44cf58492094448d4cf3916e09344ec49db917209344ed46298c522bb2678c2591ec10d6e758835a99db08b437b494f845a253a16ec2dd19da093c12d889899df007c00c816a900b33bc12b824b100933be40c824d10010d861b086f49143094c4504b8580322e1206ec21d0157079c06e80ab041933b612a82dc99d724dc763435586aa0f6c5bd4c0587ca3012674c3a10eb1154e1aa83db0aa5339e0a6812a99cb095412c892899c703645ab4cc983ce3b1c7bc8cc88c6718cc8834cdf87aa24ca2f4c351017a17a41b44cc996ae280265bcb2103d23a8c0ad816309be146465b82ab189132de0e89044920b4254111890499672d5c642c3591e3131260f48ea302c6091c5908b9d815a031a0bcc47f02f1047e0f4811f048e03c464245b18a2e04c22d7c475200d119e0ce8f5e825b105c5b740e9825a01ac074443389ae2e7217ac4130b5e16c430584330c4e109c79582f908cd0b6616c8da105ea0bec62440fd81fa04621bbcd531ab20ddc69e4c978ab2186a64ace77028606b2642c28714352f365e6830a990315241ba808298ef0ecc7624c7589be050a0e3c19d038d31b60c88c888b2b11e42dc437b852e165425484ab06f6108a620d0271e9930de76290d11d8d2c0658090d896870b545a14c1f82be0844784819a97e3133c2fd404180823ab25eec14d01762c8a5e6c0bb16412f2e14384d0977f2f3c7cd8fc0975342e40bc4b9f821a04ea49bc0c5126d0b6616c8c44971f0af46f7488f882a223a5c6c471162d2e2e1dc810a86e30d441b84b879b1e37746898de31bc200cc6f34b7b849e154a5bbc475162d2db6063820e96d70af46d14625833a189225ac295082212d25aec4851ebd2d461f28c1e825701d40954b3d89b23f0a59dc18518e92ce62458458966f11dc58b4b358026132c58a4b0b831a3242561c4d71f2528c6827887f04b61f1a05ac60d0c2e120c2c6859f0169263e0538cd5146239124aac2931521029e0538b5119911f5e12c87d6830710440c1493992820a4449a491f92aa18e2195c06b00090c96192833106563942436cac31cc22a2a41dce3b1c92) (ReplayFast.packedGroup 6 0x2e1c5bc4033863e07944e88031048606140728b7918c600cc65649dd98660a6220fc41f003218724eac0a308b1025e6278c5f18d2335c6658ce1012e018a4e9c0550bb706242d4c5a9058e0b046f645a9971e37da2d1cd19058e34522b8cc4518960ae462345619bae2f9c6f0441b993e33742308cce882b0ad4085427799460ae46524243987e061462141e5962632320e3c19301ef084401b856c81473c6c09e80a30a2614342618ea3041a058c78f80c7003a0a7c068c2b3066e263a051c2671e3605f40fd8c4901ee3b141c68ebf01be058c0c984c1098609c4106852f018e0ad400e80a3053e042c742834b08360bcc0688ad701360e846248f1b02fa099c0fd82390b4a164c0ee8415038e0e7c0f240d1863e08e42d185a10102156c12182bb01a2316a121ccc1198e319413b824281a30aec0688cd881ef04f407b8337880a09c218fcc9b197e118465a40f781ee3c2418f40558472169c2a180550122027469a82bd1a590c7e78d80f70a1202c40218194828b0b1c15e8d7e81630e8426f8077018e07b40588eb10a9e134207bc31f073604f413383a107e205f426f81fb041a0844264816300ee148423d82f3062e18e401389dd01ed009e4ea802681ef164c10681ed1892084407b81931d8e05f413381fb107e08e42b885db0b26037c0be826710aa274c04b833703ba051218fc13d04e21014133817d03f6277418f85610b5208e24eec5a504710c7e09e82670742011403b817d03f60c7c4eac5430b4e08e2022c045008e084218fcc4913ae176c14c82f31e2a3c6c27a839b07e205f414f801d04fa1f9c063802713a20c7c4e9c0df1892215404b8343130e071a4e2c9c515f2024402a802b1a5d215661c8c3f10aa30ea41fce09128a20fc62549d199ae33342308c9c938b33446558b6919b9009e57c8091004e0012435c86b089116ee7278e3f08c238422c5c5bb0b160ae42c749b788fe0eea4dac54100ba084209ec13d04e1262e3b78e650f15261e4c3869d0e0e1c74277824f17a233d24c3c351130a2f24386498586a213645e486a1165a1c8a44ac7530eb21adc23f84ed082633d4555860f0e822ed461981510da5079644a8414838f3124382871b03ca071a20ac7690d3a1b54383871d082a11f412d8d66912b0d445e488950db61e143918c970475071e34d824f1e360e843ad86d3082a11f40e34981852a3f3c611497f833a2362431c33914e9214642588631cca214232bcea30cae083207ccb2103d203e249ec68b0f0d244e54d868b1529234614a90d51ed1233627d80dd83ce03723f0c7e1042122ee26c86470c260a5421184ad107922e67e78d5091630cec45848b588b2143426181b31801110e208844291630a4415483d08967183c2ac8c211ffa12ca44ac7890f6a1e12414c4e509ce28b240dc829103506c644a81b0915f183c2f088ad88462286256836c912303d456d4439882a121421c4835845220d21d5c6190756224412488a0914f11fc5ef40f981f2091a448c97f11690dc61b88891075a1c12448c2270c960dc2447c25104a61b222b9c517166d0dc61b885730eee1c022b9c3710ae5222e1dc8a0a8b7f3dd439745738a0a16fc2b948739bd6255c007457384521aca1b8c3710e220dc444588730c5a04dc2b9488b86e22244445862c8ae713542b9888f112a3b422b9c1b10ae6261a448cbfd0c59223e76b870e90e70dc4439862d026e22b40f481ad130a22441298cf290e721cc31683711117138c44589b50dfe0924769488b9ec6262a439c3710c5a222c4478873114d223e316888b026e0dc40d689851122094c447488b89be222a456c873111d229e09b888f8ae61c3a1b8c3711a211a9e54d8f1d14a913a6353875e86e3229c447822709d20dc2453cd29111e18b409b84e9035a089c6ac86cf0e2e06745ae489b8492094c44d489f915a09344e8488f844e34a4316815f113e13a426a85070c9a223c33089b70e2d227e31690e502be13a40958c410e590dc61b88ed2913b0cfc5324899905e127a44ac25504a61eaa447c5051825222e82a8264910b1a847d887368c43136c310437b87560dea3f7c5170a550de627683788f43093469e41c98a2a2e32079c01d01e503f626a87a081f7005479640358a3a072200ac01501f6146428b8035006e03f206ac09501a91f9e0f38c268203026408047e589aa3dfa0fbc1f720ed1f7667b87908f6b13c444740938fce368409b80930f6a32dc10a8c3104b609342b383ad0fb91ed609b87e71b42024c3da87e50ace24f23f3c7b51b42024c3f387ef201e2bf23f7c6d3049a1c6a3f3c6df049a1c9a3f0c0450ad9037e58889c101bd1ef63de825b049a1f823f2c7e504b6093434a47e58d1e093c36647bd914e093c3de47b59b4204dc4428c4887432c140af8dad0ad904de1d080930f6a04da3e4c25304921b323dac21504a6192e1d6872e826f0e84049813707ae1864325814d10ae2ed473a8615095613a42f38369177621ca325c093074204dc30c8a0110e613a4283864d182a215a30cc619115e09344e9461984a6092444e4137826e137c28c81e90c961864078c66102c6091c0788cb28f6323441298a1c8c971464466461981260e843f78661029a1ee473a84ab09d22f2438243a1936a363a1b8c69704b61b3a0d8c7c904b6222a09bc093026e06c416e83d70c32))))) (q (q (q (ReplayFast.packedGroup 6 0x82a235ccd11b0a390c6cd8e5715f2018a218c431191e0b246f7443185960b14644435f8b4a169c2c98543138902964da80a4863f365c4338d7a814b029463a8024826b145458b40a5863e029409a85c1076e239c3f08e3b0d6e0a5435f431f88ba04d60528b0d1d460844266856d0032187422c40a5814a07a45908043018e02b412340af99763a84663402b8056085c68040a5814a02bc2e083b7029a336c09a81911c4d04d636386b10d1a1afc127862a81a30a1c23540af804a1434261820d0086031c40581a6814b11740128459101602ba012c0a5004a00ce7848210804b02940ca80a5004a2c342e083b704ce07ec4bc81b7116900960528025071a170409a827104222ecc4b581a30d55009609a80a504e200cc1db83b30a0a1134200840506be3a8c1088a07086211d4267856d0796006415a82ef042215b401187e104ce07ec1f380d1004a0394018831e830f129c69c8c7f030e3702253cde5161636c218ccc7f1ba20b046e74135814a2c6c01940a59e3e02940cc80a5026a129c28985c10066156c23a8c0105320c643f3455b814a04d425385130ab5129e1db850d098606646004135814a288401940a5814a00cc25381350b82172426f81fb12f220bc2b08c4913ae16a423a807d061516a624f80328ac3137c01980a5094e04d42e085c9105e158423a8c0108b601f414c84c3099a112c31c81a30d6e38cc35a456189be00cc05284a7026a17042e48898826b2ffc09a44a7814a00cc23b84a70ab717044a444a7806611dc05284df1d7e12f429040a584e20534019848d04ce07ec1cd83b707661414229844d080210144bc903906be300423a84cf03d60824503807d07960ad40b5801905d60a6405282f087431c5434990570d9504d609a8ebe86bf0edc60084c90b710cde6bc8e22861705f4133849f08ea0a6415e830b046e085c5b98d84857b0af4648430b98b6085c33242bd9be20b1c6fd423783121a0411985a70a86024468e82c71a3d07966518ca9194a32c462182fb086a294a072c185031203920e3c1e5032215820d1c1a3030a062465541a3992206446f240f7992237e41608dfa816f026c0c3865103b9029605b80a5030a08e42d085a50ab6164c0ee809b012a2152052cb7906be085c11b85a10ab61a1c52d80a4816f079405b809b032207740d18238816f377415e8dde804b274c012802b130d00ce01980b7112e071c1858979066e0edc4c280f6866f14342618f1f1d45071e05b81c7061702dc19b805d016f00cc05b83a1112e307c62487bd06161dac253879486170e84019850d17b6130c1858ea287cf16a41f343a1816e1b7c33083a100661ef444b876b0eba1ff43c346df806605340498795016e00cc78d828086170534140c793127a1e3205bc033112e02dc14085130f2a1dac3ae86c306a2139c114830b17761c42324c7950eba1e1c2718aa48503117405b81759672144a068c26703f6225428f86de816f0edc05b8ea30986143422c80b702ea0eda05bc3b7016e0344286813589863002068c0b7180211640f5816b0032133430e83b6802f3b1c09a801702d502de0b283b7076602dc2868bdb098606cc1068299018e007406840b782ca0edc2848459016e0a7c48b8281089502de12f839b006605341d989d704e2100405b820d099e13241e58c3305e31d743c3877521ae1d3205bc3b304e2101420083b7006611640b284df018e315400e861d055e0bc42628c330c921b0c2ed82d90e9900ce26f80330a0a0edc2e080b710d625e44c28ea3042213244c7c4c3099a00dc682498582fa099c0fd8193116921ae4da80b7806614142e083b704ce07ec4c780b702fa25e445a47e7856a26ba333c27b089102de4c780330a0a0edc2e085c9016e0a6458b830d10d502de4c780330a0a17041db80b7135e0abc00e80190ccd02de0198505076e17042e480b7008f011c14c829f18663c1a05bc0330a0a17041db898f19b6172426f8e3b0fce07a44d782c71cb20abc05b8b6c8fcf00cc28283b70b82263c71d85c90fce26bc157801f003205ac6198d23130a3c023f3c14d026a1f9a438c2af135d1f9e01988710fce007414f87e7003a263c01985050b820edc21f82b3135d21c628285c109c621c473a89858e1a1d644c28766931f024c019466584661a042d08c530cca31824c5c5430121261e68e8d2b08c234ca049c50508aa024c22e48b59b1237fc10b8d72806700cc45a497981be079c32b48b58b82262c3b0443f83ce25e219bc5410421006e21f801a85371d8439586e3178a1c52051c3b70b821722019c0a3136a00cc5ed85130a1a130c751820d00863e04063801d05660cdc45a829b131d00ce051803308b1225602a88518322063c0c48daa883f31ec641846118e500ce019817487cf0f9c6474175842215b400c8ea3099a187207cc18f031236d46d484611b5d00ce05189d5006602be60084cd0412107a019c2670146275427b8ebf076609c420284df015e2c8410689d7099e13242668c330c92277401940af82ca13dc75f83b304e21004202839b018e007405784c50c3902be0b280c7003a0a7c62a820902ee087426f80af1866192407c843d02ea225442885db05b2283c18f4895930e22524f2cbfb17690f9e64482b91915039607282439962118464c403383f6112c31c83cd07ce00cc01381910312) (q (ReplayFast.packedGroup 6 0xbc264820d0b06153a017c1c709be025c73b813d04e2137c04b8131005e3f5c0a6806101b600942468bd307e2099c677829d1802133c26184cd03d229a4497819f12ea008c11b82b108da10ac222882f00ca06bc10c80b703b60354031406580ca0394198402f827a09c403080db012e009426f8131091a2f4c133866104223a8c63a89d7099e130c26681ed163625d40cf8239018e00641588445105e00bc1e7840100fe0c7c0dc86c680c304f413880db012e137c0988025032a3f5c0ad8163014208340e881b7088220bc030409588de127a030c0db091a127c237829904e205f413381fb018e02c400e8e9b015e042c1f38571054e079404a80608143009409e819502c6057c13884df012e04c47eb814d02fa036c2468bd307e2099c0fd84cf098613340f48a69125e067c4ba827b088208dc417846d00ca101c10c83cf06160c3c031831f01aa028420d406587360a9c1d082f100ca0c942ee8d8d042e00aa04bc13d004a2f4c04b829f1866057c22e8b8301b60a640188df5014a35f214fc097027a009413880db0582083426784c3099a07b40cf829f19de0ac45e988c4853f00945e98b57055a0a7a160c13d012e0824600804304e2036c0128bd302b6074414f81b789fa0b0204bc211036e30cc04b41b7832a084409e802517a609c45d9845d036e001c355431f842a3c0c12d87fe861f233c3ca42c18582067a186c45d0a8d0b6642283d31085071e15e802481cb03940e34187869a061a160c4df032a010c104815b01be10f40cc42bd8a020a6a157c1e7028b195c80840a5842e1aba014c3e7028a02940148217100503ae1dc8c3d01d50a7e22a81988537079c32b821c84f30f9c0a28217014a1aba121c4fd1dce112a11cc045127d08de7df8c5d168902be1f381c9015d086621882bc83b7068c15e8031063d02be1f380af05820b1c703830f1c2d02be704830f128902860fd8217046d01861f38145042e08dc2b880af00c2028411c8d2507c609da06dcefb1382036a0dcc1af030a10c20d7c1af03720b241658e18837332a41628ca2835f0cdc65541ab987a17220d2c667053d061e1dc808481d7117407540f98f120a543af40d581aa0b1464d8ca3035e3112076c515082e037a075c3470532076a06fc973190a008206acca9189606bc64e40a1865a0c8c661408d858e0b0470b40298a3e023416382c11c2e381c0148dc4811b147c4a28e0900522ba2045c4ef136d02160ed808505920b1466a4085997a0b2c71c4063842a1b8a019cf1f0065009601280631e3e0842012c063004a031402c4063804a022c012808d0ace3afc261820d075e3b1406f848b010a09c40868113069a0ad41f68062812736145b98c5a811b023402280930b821724050829f04f60c32049c0a1004a159c53c808508ba115421f897701aa05340af8ee3012601cc14d864881ab084405d894908e2024c3ca878b13021d82050c299011b00942b385c1011a076c042834c811b02342e085c9162e11c40428455012610fc1a682bd014208440a687950e2a1e5c3c5821911e5028605d87610f062d3c3b7408d804a0214046834b1d6d02362e08085068e076c042834709be00942e085c90a42117422a8977011a057c23d810b083218e4236408d810a065422e4085804a022c042808d1d7e12f4048d0410531023604285c1053217245bb4085810a0094045c5670765021604580850a261704510819919de21c2045c0850a2617042e48b1708ea38ec0cd81b70061021604580250ace0ebc2e48b37010a023422782b4811b33bc157408b804a159c1d785c909be20bc085408589be1234133838d0b82172458b882f08ea065403fc45b0856061c15e80311b8e32e470d80ed0136190202ac0550f020cec3a340518372042a017c6611402137c75184c9026212341088271176614bc1f8826703f60694017809100fe019416c402f811a021404589f1064a17740178dd51cb6385472a8e290356014203fc0f90486062c03f409186621b0a032c0a100ca085c13c86d10d321d141a1871880cb2be4024802b0b46035404882c701d635ac6ec812700c9106e13c87f513ce232c5318343833a039c6b141c9842e051643a81450391048e20d8af9046616842d283090b261a240ee8e0281ab35b46c88ddb1bc6346409180d4805700ac6fe42d9883e02864e882d9048602840ee85990685090e1218ca6883f08cc11b85a71316168a186cb17061a1122198c71104521e5211cc57119ae32a441f8c5906620254299420b8ede0f6c3bc41c99d3a315a0dcc54f003502961f381850bb632944a282b91945025e13887af038101fe07c841e80ab0ce419f874e8057324c1638df2804b137c012851500560154751898f0421015678f802b804a31d40528195014a00940b1802b05323b8c14f402b804a11ac02a820b0056042a02ac639037211b2015c2b5076e09c4052815f02c600941d981c900fe1004282897902fa0f9c13381fb047216942c9825f13ae00ac0f2883f16d2025a015c2390b4e150c11b8055012200aa235c0a5032a0294012816308d6105c14c829f04fa25ea235c20b014a3c6c1db8025021618e420b846c841700940e4834a82cf0a644ab897a81ef334c6ce8d8702ce3892031c0f708d6082c6338cc5189a32ac62d8cd9012a018a105c2c11b3236047238e1f024a) (ReplayFast.packedGroup 6 0x4665518619064e2a7a028c05100f207a4330801d004a006c0a689f30a32137c0f6837121c204645e985b9056a0fbc23d8c810ece1dcc3c387890f0a11fc726411988be04620f6c07903d22c8400e801b0bf225dc26f81df03da0dd41a5858883db006c0288bd301e31154019819880a3007401280f11e3601e40f489f300a20dc42e081ad0f1504663cb878b0ec21b8c08c873e80a301e4590895b01e2007403c81e90cc2058c4f989771e36137c1db8ee3053201ec1a5805083d7093412989e083cb1cfc124872a81e3007426f80790a3207a4078401b803a137c03c851903d22c844bb89f3017601cc20e81df003611bc23482d3195e13840f281eb0a06114c5ff849b07360ccc47886430eae0f043b841eb80f207a400e897716423bec4f98073083a006c237846903be0fac141806f072d0796141903683bf03d41ae82e70799006e2208079003a07a44f9807312ee3b8c20e866102c6056c28c84df0326006c0ef8299068e07941d9841483cb0d6480f401b80f219840c9801d03d227cc03989771dc610740b1815b0a32006c22a40df8f622eac471401b89be037c00d8299068e2e2a0efc66901be0eca0edc8ab049222fa0e4cf771dad071e208843716b210920dccaa312fe27aa0dbca9d1f05022e0458786835f18a45768aef16c62b720d2ca771d15067e32382db107a184c1b141878a6a3a4433680e482cf276c0afc61907ae43dc091c89b113d043e0858193021d04660e788c6822709543df410f9076043c71c82bf1c61043e16282bb1c8903de0e483e681d7073c54340518326014205bc0b3016e2a62072caf71d162bc206dc4d70aca4364748860b052a1a9a06acb5f16fa2bea05bc291052a29b2059c293052a2962058c9ef13122382057c25b04a61fc2052c4110f21028628a852a812722ec3a9871b0eaa154c34d408588224222037c3b3077213e47f9401d80de058c0ad8025010a00740638966810b24bc010820d015a256203fcfab0f1501e6012826480df0094330826480cb2ed45af8afa80c32bfc86c8af680571f74015404585c625ea01fc4d709b22a5a017ca9717562b32015cad517562a7a014c2970ec100960198261005e159c01780250992083413881130a9d009e1dc81aa804b009c59b802f004a00ac0138d4909f200c4014801d003211647738d828063246c0ae8165111100ae013802909be39c4075402982be0652013c0270052127430084a08053009c01280db006213e48208ff31d7a0a641a4802900560842014c271005e00941a4849f08de0a6475e84f91fe62ccc06d812904ce043408980291d4600ae67782b104f100a605d8299073607ec1048029070608dc5a6803f00560f4c022877501ca214a015c02b01ee24cc19c84ef09d6264a022c3d30eea03944c082d8807f1dec03f807901422f940a880a480530a640144031805e009c13880db004a099c26f81fb0062083426784c303da30f41dc888b0346433c11c8b77105e08dc10c80931722085c087835f046500c6017827101b6123413384df03f6044c61e83b918ea2ddc41781a30532042c10c8093046e085c0918710804f00bc013820d018a00940188d4907720d340d28084806300bc013820d018a030c751802509be00c427c8b3304e22024089834d0b7200fc33582c308b20dfc121403f86b2341c2688317083a11ea018c4df08ba11546428976804f07b426184cf004a009c6a4888b0472061a013c1e9099a130c0ef802f004a009c22e8459166609c41cd8129069a368c2258019008a0a8c48d814d007e00c403081af00ca0cfc0378097957e1d72032c0f9085202cc30640618ef61c84032831705a6018404b8295036d025e0dc8a8c80c32a3c57388ef033a3dba018c14d158208f407180af012e018401880b70b86171425b86071f52067a018c0310162073436d40619a46018204bc06510ba23ac0e68ae080cb01fc030c42912ba02da013c1eb03d207b426684c303be133c017802504ce05f44bb8019032a053410481c70a0a2ccc78d8271073604a406d834d012e0a3c14c823902ce16e41cc8313079e0464071806103d203542148065067e0fec2b5802681ab160430a406180c2035456e88eb15be27d423e88b681ab10a43068e6b0d163b044dd402783f6009c168409796660e6c26681df099e076c1518283070611b41e4809703ca035414041e583ca305414a85c308520b34306833f0167120c05941e589ae079419f8abf1225079655089e9060e235a04bc09715122b744758adf17c227d204bc09700c210a430a85e70d1621b204bc097052a26745468a8b09e623ca0edc019099a130c267828d07323b941f582e12139071e44582ad08a906e623f89e4836f10a430686150906171c16680b3067e300c3bf40b381661c4c3c98729178a1b820d7c78701ab1b6c3ac870d178a1c8a032c8f500ca271a057c0af016e170c2e3860f096e18f421480d51e8e067e47a89c70aee27f206ac9f511d6093412040b780aa0b32057cd23015e02c419f8578816329ac54b40af95120a4453240a5814a261c4c082b71181029647c88d508862322050c6c31302211204bcae1052a2a3a03fc293052a293a03cc99d137226044de4065952e344c579406195c22b8c4fb88ef0c4a2b9a017c02f09923a8c1068025027a2f4c030815f061a03bc2e6807880c3))) (q (q (ReplayFast.packedGroup 6 0xf40ab82350b4216942d383090b26150c1ee868903ba32742478ca080a30024145403d803a09b4119402b801a008400d81e7211500860c3800c803b25140468276801b03c400e8cf9003a137c01580210036079c7638a010a020314061815b001a11d401e8ceb077201640d585bd11fe341c142838f03b20c6a01ec15f003900360128079007a006c500814d160e03f407b808f0aca01843058065001900f6015801b047a0072010c01d005601e4012801b160e3b1c50080c5018605340ad802100a200f203bc32105c20fb41e4405188ea3b1c06181e7162e12f4883403d88be00f4504890315ee2bfc29c8466807b00f445f8a43149227845258b5f033a2cfc887403d88be003401e868b15f614e47af40458c1a00fe7358e8a807b117c006803d11fa1a2c0ce8afa807b22ac01f8beb215d00364ff8af111ee2bd40e7800c805700ac0f6801a805700ac012801b160e01e400e803d008a02ec06f816300ee29e4028407788ea01da028c2dd01fa04642af8b3d096202c201ec02b003a137c28a81308057009400d8b0705ba01e4015845f03be037c0a685651d9a182c735806501c900ae00d81ed003a009400d8b0700f2011407e80bb05ba00f43cb85651d9a178c735802b04163e2201fca0516be27fa00ec01d04c6006a00ec0cd0036079c76380c3003a086459984df00362c1c00e817b201211ec59380250036079c0668a011d8e007458380c304322f4c804817b029a02ec1cd8167029a036c02880d509b2129401f8a8914a20ce40db83ba81ab14d4331866d0bce3a2c0174051835e2b2200ec17b00362c1c500815b029a3b1c05d81e700f2009426f80f7016e0a6400e80d504720ee461e80511c15035607b8122803b0a642e080b7076e382c0dc801d1f9e03520bdc17b035a006a0bdc0cd00f2009426f814300362c1c0f38ec7140202ec061814d043203dc0bd421989f6441a0c9c33b1139033662480cc830f064c00d40cd8036064c06640e989da13ac55940cd80362c1c0c38219008a365405d8079004a0b7407480cd12e9071e15481c6843301e4012801b160e0b742e083b7053202dc02280bb170a0acc71782db15020aa454f41878036061c0f6c5010536006a0d6c1ad01bd077e26c81b917dd061e00d8193004a01e40c380df00362c1c0a682dd024608dc26b85350a72186c1498a7114e6405452f4123846e135c091417b81fa14d4323866d0c2603940bd8b5f174d061e00d8187032713ec14d4187808a037c0a6801b160e009416e8079030e006c0f38b850cae087425f82e910b1061e07e85350c8e061c3368613174e2d7c072417b8cc6191c2f38613084e12b4208836d153d007600e8af4826f2aec54f839d15c903a609f80e882473a3c06a40e98e7e1b8c3a886a901d21e0a047ca4d1486023c52440eb84aa09243f140799b4201e2055c247022205ea03cc025015601e42278137003613fc53e40798036098c01280ab003603ac091815f00f20eac282807f160226ca0afc4750b5501e600d80ab024611d40f385051d4601bc58b8027032630ba03bc07700f1048e075801b03ce009426f80df029a056c10c8ec70176057c0ef88570c320eac45183d7024608e424282970f922d0c39941df804a006c07580df029a3b1c05d815f03be34320afc1ed02be215a11cc5cb0842280a10cc0df029a03ac28280250b82138c82188570a0e19342f0860f1cea2d7c55b8a6f1f822a6a0f6ced3095213948448784835b058c0ad851503ce137c28085bd043a107467140eb89be14545a480aa808b3b1c00d4021850e011401040ab8036079c01284df015613fc09b8515082e35dc31940ab8156006c0f38505004a137c07581ad0a0207b428c835b078a09fc683828508aa233c52282bb0b7507b600d80250156079c751814d1a1a07b4454868b114507b600d81e701d63a8c0a681dfa1b24224208878c81d702ac1cd801b03ce009426f851503be1984590814d02b6058c07585bd03a210741ca828681d714146748915158e1f0407587dc83bf1454055801b03ce009426f81ad01be056c0b185bd083a25dc26f8025003602ac0d681e70a2a037c0ad81630b7a1074265802505ba006c05581ad0a020e6c3ff83cf19c60e4a0d6c505122a2b1c3e087dd1d16120410c41459fa2109206fca01003502ae00d81e7004a3a8c06f9011026e02ac28a8b1881bf006c0f381451d46056c0a68ec70176009411c8ceb03be06b48708c190c9a178406f41df83be138c283864d0bc207b406fc0df208507b6307842516be12b42f0836903d908e6012801b03ce3a8c0a68238847b079c751815b1d8e03140618287008a33aa11cc23910ae3b4c2728784847308e425484e51146422211cc5071da61934307885716be228a0a2c01b03ce0514012823d0cc2053411c84e50fda410a11ec02505ba410a11cc5070c9a183c76987b916be1fb211bcaf514da2bc44af8ace8227289412988d8815f02bc45f80af022508ce6358d9f058e2daa0d0c1a10925023e525808f117d086675490ae84130f3c59a41ed91a6013450f41eb91422f3a0edcabd0f2906663c582950ec103de0f581da80f30d1418e8b750629014616d81b8803b27fc0ce88f68037007400d805100f2137c0a18cf9164214644418efb004a0dc414c80330332114c4178715081a102c1db838301ed) (ReplayFast.packedGroup 6 0x18da04fc9710df102060ce8233065d018e0318a01001a027c0408479162e01742a3408180c600940318a0102ba0534763804303ce003426f809f0502138c0198547010216f420784250c26194c60c864b0462121c35b40818a0a17044aa406384c2027c28288df00c6035c0408161032d035e0db8cfd075a0722040c447032e24b4040815880c7141446f809f00c603f467e83b7052a38ec0cb81611ee6197c20c895080c7018c0db841101fa035c282809f0b5e3f4c5d740d781fa06dc2088b091dae1934329860f0c3e14dc13d8d5080c7027c0da806309fe141446f8a7d032e3e640a681ee814709541424063813e06d428283b509c6018c09f80d701923b4c6d381091ac1027e282809f01be05b4051845b01b215cc500815d03ce137c0b280ed1d8e0abc061888905560ab408c834510e5046614c82ed0519028e0b6850509be036423b80330146148206fc16d004a05e4280816d03ce3a8c0ae814d1d8e010c28284df013e138c08c80ed187a0ee4019817b055e172406f828082f739d4620875c82f305b40128505013e05b41da8a7903ce3a8c0a68ec709c6046427f82af0066172406f8955050105de061887282db027c282814584c2237a08cc505013e116a06cc09f0a0a117204fc261001a407467e408181b24042036c177202101963368e8a80c714140bd8cfd036e03f46208411028a339c5d740418c3619b40ee403985ca11c40204037804a007e0038567003e364c01b806306f600e201bcd9300720dec375401f800e159c01b801f142e138c08c8d27007100de0d88ba5045a3d8c08c401f88ea3aba005c01f02d9000679b8b1d123a2c0c0bc83d307b2027c0eb8eeb0b220004005808100da0b7c17f4007800e01943168007800e00da073c51b0b66039c12040358f4a093c4164007800e003411340079832194c104800d000e00d423c8a61023108b62828904844f0eb401c4209800e06c623885150a4212e45b740d1830a2862029c2090a7d001e116800d000e009411340078a0a08b40068007029a0a1c1b882d70a1e06c4029816508e607a41238b21015a0342113c289044e20d2144d0c712f906c628282d7036208a46a94287804a08b2141cb5f11d2183205ac0b5176908b6141822d00c50a0e11686ea84f3204c0b7422d845a001c0a6827904b2143a13cc4e3000e05341498c0f152108b634882230d25058e67282510f8d001e11680070c7e001c13c8163050628043e1428384f228041414285924609643f44283800e058c2438f4885031cb411886b4835f0a540d7416382c608b6500827882c70a0411681628503001c325904284f3001c13c808e84f7419415c8e8684f3001c2828277801a2ac2136c7c5049e246211ec4110c1618447ce8b5e845f0764105421582aa4222108c00d0de507ae7e386f4835711bc227849c800f001c09e40eb82aa01ac6854007800e2804075836109aa06ac11786b50d1a096433185650bce182c4d88297017a07aa0d5c007140203ac1b089b1090e1baa075c0eb035507767c483731d0d06ee208905e8357001c50080c9035630b467d807d000906ae0038a010246001c50081631a46410c819821482c7303c82141578e920a443ac410594062d140d540eb832a2b4c0e04007800e00de0128018800f00340038ba5074a00dc08280eb0df2104c271815708fe26dc30785590846118c3754105806e00341d2810504461c443818fe30071041601b800d000e2e9426a86f90a6a055a01bc00d006e048c2398fd8806f003401b82230e0606ec01c40378f6e0034607803681f7077474440eb84460964349406384461c0a01cc9690e0900de0919042800f001c3ec827115a61ebc10881950031001e075800700333d2c7a788bc800f00341d28037001a048c1cd83a5042a01f400c8007172a101a003c499000d006624f8333003100de0068035983219340b1904280330eb428284d500c63c0c6918c090e81005602b80fb0d0600e401a84c9006e083c01d8b5b17f2145428c8bb7177a145c00c851d20da0bbc5e08b4105f200545c481050fe606743ed423989ae3ad211bc0d50fed08d626c879c8267135c099423382aa0bd210cc4ed0af9082e348824f0dcd07b612c824b0f3d077e14b85fc83bb096412587de83b309641258694839f12045ef4163982a058a0ddc3ad052206ba0dcca35166106de6768738836b28a41169078835f135429a864d2136141a0d6c3510c4106ae2808b5110f630120c3c36f1cc20bdc34f417b89ce13944a7882882cf1ea43d082590f59058e0b1825904ae1eca0b1c87704b61f120add0a11fcd055e2718cf48247048c12c82570d1d048e364825b0d21046680686f881fb06d411683a681e33984517882081d7009403240e58a2a2f2a06fc0c303ce137c0ae893711fe0a2450940db8d7e08c439b405180a2205206ac00d09be2032066c77905aa1d42058c8db011f1ddc4c140518f4e29343d38050811b1c3411486be80f30934765406580ca08c48624065801a277a030c3a9117501460e688be807b0d4c0dd402b9ea21af2010cba91639006e38482250e65003600d80211aee0032010c00d087e006a00ec0eb0fe2093c4f0400d801a00ac59984df001a00ac27c8021004a2f4c4bb801b03ce3b1c028801900b23fcc109807902fa07ec10e838702820d3411983e7003a)) (q (ReplayFast.packedGroup 6 0x32404982b7111a05440e68d4103161bb40f6c8d10ddd062e11585be812713ec75f839b17a609740b384d7012503c63aa871b0d360d543a9405d82a6134a01ec049032e2f4c01a802500ba28040a6880b007a03c4425403d807a30dc2f286131f0903c60cb883710922ed486c860f04d23c8a02ec4fb03ce2f4c02e4035809213ec75f839b032e09ec01a880b0ace07bc35b835317921b0a01ac4fb1d7e065c1cd84d7006a062c35b829501e2178c29686b2806b012427d8ebf07362f4c0cb825d09ae08f426b88bb03da00d440f879b06aa206213dc4fb1d7e0e6c0cb827b0ace0a0e35b8807117509ee0cb84fb1d7e0e6c3cc817e847b210c3d1884106aa20aa0f7c6bb0de208ac39941b184561cb20c5c28d0d19046614b81ee812f3e6c7b4404d82a62342024c049009a3b1c500815d012e1d5c0b280bb03ce13ec26e828b03a20af40618ebf01ca0e6c4c0877e812f01340248ec7140205740128165029a079c27d84dd18ee074404b8d3708ee113475f82bd0736030c7ad80e501da00cc05d89810eea0bc41e98b1700ea05dc2e784030b5903b63ad82630eb9025e0268049023231dc27d827b0a1a1374500815d02ca079c0768ec7032e053405d8e830736025c15d89810f25025e3af833f012d04660cb86bd032e01240268ec7140205740b2814d0176079c27d84dd119a074408c8d3708ee3afc226839b057a3d6c06180e50d6e062c4c0886483172d7c3068e6b050624ec4004119809a01240cb88cd09f613742868a0102ca05740a681e708b203b408c40d189d6120411e86370926062c068409b84a21b5a024c261009213ec286844d009a026c23b81b10dee1bb423b84dd18522ec47f085290df21bac28a9040836313ec286844d1d7e0e6c115872f0e720a5455486150bce39847ad87328137065c35684fb1d7e0e6c0cb86b7052a22ec10081ff1f9e10a2024c04d0352065c04d829d111a01240d8892704560ac20d8c2c704560aec3974049911a0a7435982a30362012440e41b184a205fe45d86b681370134762839b04ba05fc37981b10eae0a5404d417f832e3b141cd825d050e05fc37d8ec507360b1e15d86ec858b0a5460b8288858320f4256843282ff054c0bf875f0e520a541258e9082ff05fc125871b05770a5460b833f0513170c6ba82d0850f1af40d48287103a208c024c685009222ea143c6b70d62092c45d42858a2e0fd2107c81b0492094440c40ef80ea03bc2ca41b184961c820cfc33f216d05fe7928286825b203c440408789ae067a042cf690306179202ec28b041e069c883404d84c20a14144804d1a6e11340cb805d09f63afc1d981e709f613746008a011d8e33bc49b814b043a0e2428c87c91d220a54042875a80bb13ec75f83b31a6e11340f38c0103ce13ec26e8a011d8e33bc02e8937029608741c383890a3214542bd85630b1e021c21a8574809b0a2414282610576013439a87810eae1b640e98295118e31bc02a817f08fe1df4096877e809b135c160804d0dc21d7c07c8253036101360e9833f18de125c14a8635009a1b4a160c2c114460ac414a84290c2a3f6c76342c1867e1b3c39781cd052a31ba15dc261032e1af435986b70d560ea412988ba856f1b3c11586c8853f41643064289832e0984142829f051208ac44786ed124e22ea144c29d05620a2487486e885630ea4397428989ae0a24397429f853a201c14f82a387521ada14fc4d705121ada14ec6bd0e6a08ac379428d8d2e08ac3484285829a2804142428b9ef2441a144c295033d0a1e26b8f8e82331b1435e81190d850a160cb80de85031ab435b868d0d8602f44c041818302214459d8c70831f35a46e44181831606040c78c8681bf037c35581530d9109ee69b819708b1098e2428282832f098c1308197001a2ec2136c4eb09020cfc1dd426b801216520f9c1f3134d093e25484131ee2149a119ca69202108c61f489251cb906d60aa81c6832f08c4804823317a609d412781b50eae065c3af424f8efa01843ad4233846213ec1198ebf04830e6c45d412182423542119c231201209d43ad8753034a1d7a118c0630ec2018c006829503de1bf2116c4f118462d6480a42278cde184480a4219852615fc78e42158f06165c3b7420985263fa205ac15501690486090861483df135c74885650406182c2f188ac83bb0d441cf8bc883af0cec63741c99e7609b2024c295009106ee2088214832f0cfc0cb41b7867e08620dac295158506c61d4819e8207027408141a5834a06ea0d7c4811731065e26b817b89022e8a022c0451aa105e61d484eb05520f5469041218bce0daa04dc4d705b6080c0cf4049867e0efc60b90f30752170c3018635164a0b441fe84970092026c13581211dd505b619c896482c30cfc1ea8c2482b3135c36b4119867e2afa084ca6710c62baa07ec33f01a5018e031802502d9037e0aa90fe81b3055426b901880c7036400680df03ce018c60040df81b2079c00684df00c63a8c763814d19de069c05d89370296037c07e85cb0e5e1ccc3258f9481fb018c2828915220e306427f864d0c1e1b3c3598b9b0e71037e03182310d6e1aac1298e9121b20a5c3618b6f0501036603184d701be1b3c67e80d90dd2095c0aa856521123a4475984af06ca081a06cc06301b1037e031888f19fa0eb40d740d9a08615a449040d7866a) (ReplayFast.packedGroup 6 0x30b43c580031d8a3c6c12e8ac107361b6c3c486470c3e189c0368b3d156627b411d8ab480db29ec54987b51529018e3a880c9121601f419586a8804f01b401380630006097443f87e5004d026e27682272055024e15a8e4680f713ac4994027804e01de001878a80db000c3bd4063800618fa02ec33f02f501462f7911080930fdc5a98f88807b000c44340278006098444382750006098401387890dea00e626d873701361e12013c0032012221a00ac87d1d9a39ac00a80178cba0cfc3c4401595c23a2c56e4003802e00e40018197002a13fc013803d1d8e0aac0248d830061012676382ab018a030c50081e709be33bc0b590110092015c2a788c50b9a01ea024c4ff05860e2c0f8403d8146009e0758015802e00e400184df032e018c02e802500da280476380c5029a02ec013803d08b6012473b80150a8d00f628080390006137c0cb806300a21e543b080770b9a015c01e4077846e04c41a7821b0ea101b601c82bd00bb000c01c84df032e018c02e8a011d8e03740a680bb097a009c0248e7702621b8c3ca87510ec23f745d090f680931e5c22f80490f2a3ee4068405188ae014404940278072000c26f819700c628040a681430f2e009c024c68b10d1009e26f814308ae00760198b82802f00e40f3801d016a005c23b8a0102ca137c0ae80491d8e0744001819700da030c78c8e93004d01b601c82bd0039012601c8017140205740b28ec7003a0744280814d00ba079c00184df00c60af406180e50f2a2ed43068e6b009243843c1879112761de2024c1e521b1007601c8ec700da00e400b8a0102ba05940a68ec7017602d402e81e70006018c14584c1097a12fc1da8a79003a01243a880772206286c07690d721ee2b6203bc1e50149012649b84df02ee01dc4178230803b00e476380bb1402079c0b2814d173a091c0318003003a012200bc0b5000600e402e81e709be065c03180af002e2804763814d19de24dc0a585cb01e2317403980f7141a4224336824e81e3053437180a501ee044c5c9825302920d4c31780e30c620f0a052c0a5211102be001803909be065c03180af14023b1c2f9814d008602ec27f816b01e201cc0a4846f022204344b040f181ee0122057c00300c602bc506866d042902d601c8003032e018c05a80f114023b1c0218797024e079c26f8ec701862804021850100620d64072814d025a43d428e8e93061904b622b845f186a39c413f8e3d0d163bf2093c14d02d6052c46287970d161e42078c0b501470af401c40178072065c00b80a2816b02d4075c43f007101b60f3806c81a3034452440b5832e000c03186c70f2e03443c840a3940200e2049c45f1c55017601280388093135c8448565095a10442f18a9f026e0da201ec07b0a9d00e60cb8003028900d612b80d8805b0f4c5bd400389f601245e980dd006a145c01e83f50006012427d8ebf0072062c14a850d007a11341cd8bd307e2137415b8be30c1a185430b85e70b6e163402e828d192a20e42f5829501261bbc37b86e906a235340e58bf306d60f8413790a30059024e11587390e621c5c20884eb0359017614a8be30c2a179c0a88a2f03d900e627d8049007a00d428b8ebf17a6137412e8e770072159c0cb85171cee0e6c2d880df1a4610a430a88d10bce1bbc3a18d6f0d3900e60cb81690ace1b4c376871b0d3602d43ae803900fa0a643a08d2301d500f601e84fb1d7e00d4001818b052a0174049880b09ba145c738839b047a0b041a78bb1112240fa049c04909f63afc001803d03160a5402e839b17a6137414682c104b2028c25d809c80bb065c4468169056e05440e68dbd00b6060201ec04909f63afc00180350a2e0e6c5e9825d007a202c2ca856700ba024c377809d83ba1be2049c1d9117501760e486ed1a463d1201ec04909f63afc12e8003006a159c01e8167048100f602e875f0d36135c36981cd21d606f43ae80390e81000e0cb84fb00922f4c75f850d007a11341cd82130d6e1b0414a84111aa2183430a85eb0bfe171c35c8351055213c472f8d4d059e0df421d809d024e000a01cc1c3007100f627d804917a6037401e4039966a0ffc01c403d89f63afc0cb839b09ba00f4049888d0d6e305431a88bb041e12ec2a486b5114e1b0a049c03d009213ec75f81970736202c2b38280807b13ec75f819707360a0c0cb84fb1d7e0e6c12e880502fd00d627d80490a1a3afc5e984dd032e00f422680dd006a024c07881b107360a545e483670bca177c30985eb025a07bc0a386ef12221bda0a3c22b15521ce2096c4770ace017c2908143019215bc2a840f197a6065c27d8ebf0a1a113406e839b036203c414a83670bca184c5f1814715522392078c29506ce17942ef86130bd62f8c078842708221b72078c153025a244443c409389f601245e980dd006a09840c5403d89f601242868bd3032e116401e81e71d8e3d4c157403d80922f4c01e809301e206c427d8ebf0736061c405823d979222ec82e86f8830f012401e80f10ace061a0d8c35306a21d8a0c3c4fb1d7e0e6c45d825d09f63afc1cd8295030e1794309842902a6082a078c04917a6135c0c5825d0ace03c2049c4fb17a6037427d8ebf07362f4c26e81970126159c15b81ef02a2062c86b81b1190208f20d8c1b111a224c211ec8391175062e376822b0e5d024e0cb816917a6)))) (q (q (q (ReplayFast.packedGroup 6 0x3b40cd40198002006442686fc809302c402440ed9dfe014a017c001005e159c132402f81da143426185110ace0004870844117060fbc2fa840b005e2c82076c3bd00bd0296052871281d70f3c1cd8eaa803f11d400086e5003e012442386ad1fe612f42dc401f803e057c073801f1d7a1bdc00086e50d5a05cc02f85632081039e0378bfe803f000437e801f0de9035645d86f4811b099c024405d801a023202bc7d509021f4a021c06504ca1984590804300ae3bec0d186af00ba039c06a86c50a163afc36084bf090a285c36140d5964219840218519090211fc36086c309ee28dc20b8b6f01aa3ecc48f846c81cf380410b8d8a80cb41c403240e58db61bd40a786be818f032406380430cc103765b38b650a41036e0f18155176a06743068483047d034627b84fd076d03165a586710a6e3d7c47981a1136d0236000808c813f000438386b9013e089401287308133026409740b58ece1da43a187530eda0a5419d80d28163003402e40af80020e92052c6fb043e1cf204fc6b904421bba044c6f501a61bea03fc00104c901ee2298a2080db0c6463e82cb057e31e2032c6e506521ab202ec0010161014e08d8117015a2dc2024c001156100fe67390d8807b09dc46d4039848a07e2016c02d0d9e074c0e586e0806343841f7402f973e091a016c1cd03961cf2010c51904c900563af839f0ed9004673686e2800713a42408272800300040168a01004214040f3820d00861474008800d09be000c02b8015002e2f4c7f28ebf055e00bc0ae8031055a00e40bb807503aa258201cc299068e162a017c0210a0200b40018001001a005400b8ebf07361d6428b80111fca079c500820d0086015c2a280bb0a32215c331855f0b0a179c1a98089218600ba016c0210002079c26f801121ea14040168031053500b6000800d002200840f3802d0072010c28081a701aa40441c5824280230084280800103ce0034001803d041a005400b8bd31d7e150410e856302e20e141c3854d0b9e163c00881410b0a15ec32d8125086a06142178e7a807b00f401085010002003426f8003005a02ec012801717a63afc3ac839b007e11dc59387731756177c735878512761dea01fc0210a0200040f3821d0702031400684df007233bc161403d802a00842808001001a000c5f680168043000400a802080732804000402d9d8e0002010c00d0006233400bc0db0f1500560128001802e0004001802117a60052010c0210002000c00a84ff002e000475f80030ece0e6c01e825d0ace1d6461680fb1679009e69d803f0bbd008600b8001004e000c44380151a6e3b1426e8bd308b21d9c23b8271164e100402f85210a961dca00bc0010006221c01680170002009c001801500061dec69b8ec504ba1d641cd80391d7a1e2407781930e9201241e783d30ee60d5c1e5880b01c63c9458e80210c0611fc25b89fb14661be2024c87d07ee2f6430185e104e204a449984ab06ce0da410089388073116423b82711eb604a43b983d300f61e12016c0010006221c0008003002a09c40948038802f00040018887005a00040138003002e0a1400a403980063b141cd8064805b000400188870002009c001877b002e0054001887d1d8a003c12e8c2d0eb20e6c07d82db033e3c0200bc0030ef60974001801700fe000c43e80fb20862b3c4ff87fb15320d4c01640178006097407d8ec5185a1d641cd85570ee500561b0878a801f145c2ca400180024024001826110b50006000800f0ace00e45e98048801f00e40008bd30092003c00184e304ba03ec05a400f807202bc000c00f00061e240018505002a009c42d817d03520974282877b0e92138c42d826700fe141c00b83050c9a194c32a80ff0ba614dc3048000802f03ec3f240158006138c00a878708fe14143bd807f067e14c200ac0030a0a1dec271807f0c9e0f4c0298772801f005400780170093000c42d401780720d1c00187890ef61d240c9801710fa1d641d482750f0a01241e783d30ee62dfc494805c802f000c3bd813f110a01b45d6906707521d62007c015004e11e4001801700ea0d3418e800f04fa3dcc09540178ef61d641d4887d110a005c036cce502c61faa00ac003014a1e2c013800304ba3b1478d839b04e204a4405801500da258c12589f480db01b4125896f126a027c010406d93c627f403689f8818b14040f940a5804e11e45fa813c807300e400182610c7d00e6052803881870e8c499409b87aa026a01cc00304c21e243b3885b04ea1d643c2803911621d2201cc2610006009c42d84dd0a9209d4001892910fa00e43c4406d89020082032c76709da337c3bd402780ca000c31f80270ace030c013806d12ea09745658233020901b60018a3100ca1d646168ce900d9030e03280270ace000c26a8a310dea1a843b9825d0e46078c07340b59a1a3b4a03bd0a30522056a032c027000601945e9878a80cb019401e80030f16009c2b380030eb2097443f8ec5073630b4036cb3d0ecd01960368077000621f4804827500061e2431180398a6a00e4032896c80db009c03680af97a601da036c06d014b402403b40a39e663ffc0cd406380c61b8a036c027000601b42b38a3080db000c036878b004e000c7628f1b0736159c43e8c2d0f12191c29b80a3167a0b6c1488a5c81472a4c0e78a5080db009c2b3800310fa) (ReplayFast.packedGroup 6 0x432436190bb06a61aea072c60f115e2f7421440d5803e092c358851904ae1aac35f80c50b2a202c1fa86b50d861b142098eef155502e6012801e807302e401c40a1852205b201bc505006d023e000808e807b000401e409d8bae184c60e8293081e06e2044c411090219b433786710c1e184429b8d511d0e0ae4248407986760a4c6044049840e00040f08714806f00dc02440658a0a006200fc6f500761bf437680650dd60a5c00f86fb06760224379892700f2305c14486ac81131bb403286eb0dea0a5c00f86fb0676034c37b803b0dfa02241cd83b116561bbc2e1863511a23c6c1688497031a1ab2044c6f500761bf437680650dd60a5c00f86fb0676034c24586f680cb035403286ef0dda230c37a8295011218542f38d3a81131bd437684dd1846028437c406581aa1bb437a80e5003e1bec87983bf08fe0f3c1e986f9166a1bc200fc01f0dda1bac37a80650dee03b4377807b9ed23e6c78e40798dda1bec37982f3067a0a5c04486f708a20a641a38e3880cb1bb437a803b0dfa142c375806507621bbc62e809c80cb1bd401d86fd0de601e434881070416048c03d806480f31bcc01d86fd0a160ecc03c85f10de101e619c829700761bf4285839b09ee135c28b835707ea1b2407782fd00f20b4c05d85fb01ce0b6a077c6c900761bf42ea860b132a3fcc356407986060bf403482d3163e2b4437383cf00f103b637a86ed052e3c7430a85e70c1203b437989271f922f5c73082d3079e2b4437840ed80762f4c37e4041852e10446a88bbf0c1e0102073c24d0dcd03965e986f28077141401d406581ce1bec03285190032317407283f50145039e35686f505260cec1e386f901ce28dc05140e786760a4c63781cd146e1b22072c6f50032097437286ad0df22ed4306860f0bfe18d421c86f701ca039c45386fa81cf113437a82f305260a646e540e58d5a1bd400c825d0dca2ed430685ff08721bdc0b480e508fe1bec2268a2081cb2ed43068e6b04ba3e8437240df86720c0c6068f1c81bb14f45ac8d5081ab1bf401dc03b0091033613982a91ca5031e0668794818b012401280188163136c60340afa05629dc1f940ad90de205c4018155104d028e06f80e481332fc4123407d89da0d445e3407780021c52035c47f018900ae003806b00021e0c0159069042101ae003806b17b61df403b850d09f21d94270807d0efe02643c08a210db206d43bd40999d1629dc3da407d805e01ac003850d09f21d945ed877d0a260aa41cd84bf04421af403e87811d1619bc33885ed0a6e0de40e7877100261d1a03ec00701cd01de24084850f022c3c3bf406b80b2001c3794059805e001c00686bd044a009439a403b800200dc1d2402f80021c340038f81004f000402480370e29001e0008007004e1c5428885130a1a13dc383839b0e0a138438782a906a200bc6908ea707c217942ef85c50c3e17ac1be870d08220f441678103087500be14a870c804f001c01780270d521444289850d09ee1a741cd869b0982138435182a900761a8411682950d4a34841e783db162a1a7a01dc02f004e001c354850d09ee1a8c288869d0d361a6485185e50c263c743504027804e00ec288850d09ee01643a587430e8212d43a440598076143425e85950076143425e8513073614440178059024601ac0f0807720821b843af876d0bd205543c4407780760164017812300d614342708513073613dc288807d00ee1d6c1398b3c80fb1d4c45d876680ef01dc3698481036a1d6203bc0bd06a2013c1b4406b8a260e6c06a86ec80b300ec28684c3005e000401282651642091c05680c6807701240128027000e1d44017803b08f2242c06480dc8077001c37e81e10022001c37e825909b600bc48589cc804f009c003804905e600bc012878b0526242c06482991ab5009e01d8a210a1a144c1cd84f70a22009c179834a804f0bcc05a8299004e1e3c07c82a9056a38c2013c2f3067601643ac87850522009a02ccd231c7100ee003803b0dc6144428684f70daa1b4c36e90a30bca184c78e86da80770bcc003802f0132028c03b807d0f1601ac1798293015e016478f803b1a1502be006819b04f234c203ec00d000e004203bc02f05e60264051800d00d60324002807d0dda080c03b407d805e0034064806b000a144c1cd851104b602f426386ee80ef143427084c10a260e6c27b85110132003403582f3005e000403b87530eb60aa403e80e1056a340c10b8d1680ef02bc37786f7052201dc15482d31a420f3c1e48900815f078414887d68133096c00380b1013202bc2f386b709b2198a04cc14d044203b428885130a1a02641cd8aa7098e1bb2076c0070092009437e40b180d60bcc058802f09b21adc0768b471ffe2ee2076c19116aa2b4c59740b180d6096c00381bd0cc6179c057818517061a0c68d40af8d8e144435c90a30d6d001e2828049004a00bc0008007015d013e2ef8e6b09021492017c3f101fe159c02485110a1a13dc0178513080a0ffc15a800101c202c478f804e8133027c00686ee809f013c00080ef01e2089410f80ed001a027c3608675013103c602786790e0e026438740ef809e1cc433f80990e7103b602786ef0dee19dc04cc2a91256392c6d28a3d07be0262032c00100c902c62b38049000214342618ea300ca159c024850d09863a8c289802f080a)) (q (ReplayFast.packedGroup 6 0x884430405d80ba3afc270848b0026217c599884f00f70f5413881290185017600980b909162ccc762805d1356270c4dd889302a6202c4e4829f1769017611080b880af004c05c8ebf0982122c599825904ae092c67f87bb11f623744528ac122060e8c1ea833f068e0fa472b40418a26114c02f401389161d6c2b380b900063afc24580410ace1a8c12c801301b21d2c0d986dc808302e42458b3315661fe41a8839f19e1004e12c811880073afc26180bb041a007c26d801300063afc26180bb041a12f424584dd04e6159c0208ac11ce233fc809877c8083000c245874b00063afc26180bb041a122c139856700261d6c050877c80272ccc24587690007144c001845300f5000e599800300ae29fc0448a7a800702ec0018ebf09860172001c07b17fe015c0208ebf097e136c0f08003010a1d5c0b0809b15422a5c009841101822a12042c00300f62ffc02b875702c2295c10c8a968007080c03d8bff01763afc2b3805709860834270848b0d36000c0e38c2a80f7003c05d8ebf0082130c1068221003d015e03d808506a2015c2b384d900823afc26180bb041a13842458b3303c202f4110800f17fe1a8400180cd08222a0a042c0570ace2ccc03d80bd0d39015e0208ebf098602ec10684bf1666015c04286f301fa207c081894d052a253406e8485142e1be2081c057010a3afc26180bb041a1bcc0ba80fd96662ffc4a980ed1299021602b8b33010a2ffc3b287670eda03b614a80fc810b03b4020405780ae01ec02080ed17fe1e0407c817880f73afc26180bb00bb083400f4057896a05843bd404180f63b140828085020e02f43ea8b330f9e122c02b81031d7e130c05d820d00ba138402087cb036606d43d541079d8a1c12082c56700f6040c5998ec50e0e0414385410389163b1438740859d8a3afc26180bb041a241c762848b1d7e130c106890f1666242425a890c80f73afc26180bb041a1384245851316663b14229807b1212243c40b890d05520214483407b9d7e12f48208ec500f6267c24589a1166626644c682190eae159c08187cc80f73afc25e8b331d8a410438380bd0a26114c75f84e109163b1403d87d31326159c050870a80f702f403d87d11322159c05089b880f70e7c154835109b6104403d8295104a060c0fe8644810b0e7c14a8084820b3b140b0871282073afc26180bb041a007c76280bd0e09017648680bd0fa100de01b805d007503ee14a80ee81ef1b14078c713044a1cf2038c2fb00e103be0778ca303123772077c18518d9039e26f81e90cc209fc7b940d588ee114c25140cf84b23a42062c3a31295026607a8098807f00fc00780cf0e2e009400f80010189033e077803f807e3c6c055402f843e00ba01fc72501aa1c6406780f10e5211d405584eb01ce0e6c01f872109ba03dc38f83d30a4619b4339860907ee0ccc39184b302861c9a07bc0d50e321c94078872908ea3d6c05540cf81aa1c6439284850e4e03dc275853b0e321c94242872701ee02ac073839b007e1c8426e83f707f20ccc1a087ef0e4a03c439480ab0e3211d424d8453001e121439380e701ee1c8c244839b007e1c8433e867b0e3e1c6c27582951cc2399c84f85e5023a060c2aa82a5019d03de01f8721079e0f4c59a871e81ab1c94073839b007e1c8419c872318223c7410c82d30c2a1c7406a871b007e1c842f88ad10e3d03c601f826d0e41039e39180ab007e1c8407383d516661c72073c71b01ce1ca401f83bf0e41039e0558513015603c400f8453001e3b14062403f807e1c5c07380f7176100fe07380ab09ba00fc1cd83b10e36009438e8351003e095c36684bb0e4e2f24391403f804a02ac76286ff09de039c26e801f045e095c75b8eab0d9a12ec19983cf0e4e0a8401f872881ef0034077c0ef001d039e07387270e363f8439140e781ce2b0405540e78e321c8c14980f701e2007c07380ab0c8e40d4366803f08e6027439440f78e321c9c104872281e30034012800f0e2e03be00082250dfd03b6110800e81cf135c39140e5976a383c007800d02aa007a06ac609079e2f5a055c72b000202ac37f40c584421bfa055c2230452028e00f800d001d025e14981d68017025c01f80a3001e054c02f8bd303f611e42dc84c50a8e157422c800b0c39028e13580968113022474540978146025c5e986d4812f0fc43698097052a354436e8451005500fe01f800708a6028e007800104421b2a01fc4dd07e207ec000802b1d7a2f4c229800f013e0884387805f0552060400582b30b1e39da007c6bf001e02ac35b86b5011e046400f400f807e023c00f80ab0d7e135c00780a30a36167c00086af03c22e5c103400f818a1b1c05586bf09ae003c35d80d50d86104c2b280e500021aba072c08f003e18141a986b681ab031456086c6807f023c01f8ac1003100fe047801f0d7e1b0c01f90010d5500fe35f86c3015600fa047c6b701561afc04780610d79023e04780250d65023e35f86b70156135c133808f0d8e198c2f38f6917a61ae2062c6bf006f000401b40ab8d7e035401286b304921ac412a868d018a1adc14a851904a61aac26f80e50cda02ac0a6842911a2185435c85e701ce3b1c357811f1f421b0c73b8eee81cf1afc14a80bb06de2f4c1d486bc81571afc06a80250d66092435882550d1a1adc14a81e904a61aac59180ab0176) (ReplayFast.packedGroup 6 0x1d44063814d00d20a5c4088b2701320c0c01f8333017e0e4200ac78b006a18542f3860d0906005439f802305a61d8400587830032004c00f8bf70ea2031c408876f04be2e44054803e806b008c169876100321e54102875100ea04ac0338ac48047005439f80110ec2002c009801f0046053458d878b085a07043a8810900d200f411a402380221d8400c87950026007c3c58413006a096412586a901562fdc011875108ee0a5c0e28069200900d600c87950ec2004c00f84db0a363f742cf875100922fdc48540238f16005439f825d0e2a1e5c00c87950826002c3c18013003e076c2778b630b0e306c3bc8259079e3cc4354401180260044009801f004600fc0f1801900531e5437184db060d008e00c86e30026007c12b800b09b601cc485805680171e2c01187790ec20d4c0058013121600d43a8801904361e52011c00b006a004c28b80230f2e00a40088e771216032414c80b716c100a63c58013003e002c35480350ea200643ca81df0ec1008e01a875100321e5423f878b08262aaa005c02901761e2c00a873f027200d43a880190f2a1d8414b800b00d2045c07180230ef2266c75d8e6e8047005439f8139001601a408b878b006a1d443b08297002600a47cf80bb00321e54209801f09b603d401f81e300fa1dbc1758a02801700a401a80131f3e273c3c587510ec20a5c05d80150e7e04e407f800b07e2006400f804101e6432c5b880cb1a123114685802302a60402020c75100321de40638301133500a600c87950f16104c00a873f027200d43a889a3022a01a4071802900961d8414b80510ef2031c0204051807e005439f8035001601441f28ef116360d2a028c0350ea21d84009801f03c6005439f81390ede0d44276863b0c4235c42e883330605012e00a873f0272045407189a300d200d43a880190f2a20cc3bc80c70ec2010614b85f71cdd00a600a873f0272045407189a300d200643ca878b082600d43a88013003e1b8c0088081015620cc0638029200900d600580190f2a004c00f803502561b8c12b878b0106010201ac03500961b8c354878b0026007c12c84db02aa015a025c00b085900d6009890a8017002c00a873f00260142005c14d002a1cfc009801f0016012c30b859f009209642b386a88017005439f8035029a004c00f84db00161aa412c80578b360122005c1390015012e3c580190f2a05340598b7c806b004c00f86e304ae00643ca878b029a00d4024859d0c26039201ac0130dc61e2c00a873f00321e5400f890b0176095c4d180350083036c01f40358106359200cc78b002a1cfc009801f007a00d43a88471003238743cb8a0d0cda3a2c3c840358026007c01a84730dc600643cb84db008201e435440418082000400a873f002600d42398011003e1b8c12b871509de1d8414b808701d623b2020c013003e00d423986e304ae00443b08297187a021a01ac0150e7e004c00f8035007b092c12f80aa806b00643cb8013003e136c04e86468033004c00f878b00321b8c12b80408033006420b8791007a1d443c580350f060a4c06f80690cb1006601e87510f1600d43c1801903561e447e482d3009500f6009803d029a1edc0084041803206ac0dd8790807b00d42378515077230f477181990a422f0c7b98c0a806b00d41a28094806b004c01a814d1636004201ac78b0ea2004c00a873f006a1de401e879109d6104400f80010e2a07841498239008200fc23280518ace242a020c013003e1d841a880cf0ede125435440198026006201ec1ab003100d60008013003e1c5427781e1006a1e443a8878b02660d4c3b040358e2a004c00f81ab0b6900560468013804a00f2005c075132d001610f82250145000e012801f001600d45998015001600d400981fb000600142b380c900a1001600580350082004c001848b16660012028c0f91aad00160be82b5069a043c0858eff1e12353c0028d571abe01c46a240419d8a00d400586c504421c4a01acb3300a20ebc0288057006a054c2898453002607ec0018ebf097a159c1fa8041019205a46a182c918a1014602b803502a6144c22981fb00063afc25e8b331d8a01442b383f5019205a46a240518442027c38580510e0900d601a851280af016c28940138a26015c009805b9d8a114c38682210d7d015e009800b0f11004e00580131d8a1c4c75f84bd07ea2ccc245851309ea3b14229805b002607ec75f84bd09ba05a4056882f00d9004e2898221002600d6229800e802707840098411051e002c0018ebf097e00d421386170b3e081c02b826314361e4a02bc25700161b8201ac01308220a3c0ff8432801700d476280030016004c0b080571372159c3e8899f04b20e7c59e40578112004a01ac00b00262ccc76280891351002e009826d0026000c75f84e11666002c3ab8035155a013e34581ff02b100d6027839f1fed002e762848b0026000c5998567091a07ec06480e1056a00d41548767016a1a2c0aa800a806b351c10b8d3e80272ccc2458ebf09c202e4009803517fe01740358057010a2aca035c07b1571015e599848b0172004c01a805d09b6015c19f80c50ed1015e5ff817d1d7e02e427084bf09162ccc133824b00ae01ac0428a1b156d02161d181b680bb136c5578add00ba092c12f872080bb198c2f38f690ead00d605c800309163b1402e80351386))) (q (q (ReplayFast.packedGroup 6 0xcc0df80410031004600b801f004e005c004801f001e00dc00683330022004c3658705009e0a546f44013802e007c00780050026005c00f800f000a00dc014801a804b003c00280370176006e00180430736005c00d400d8006010c00b803908150026005800f000a000c021839b002e002401b800d0176006e00c801f008e009c1a8829502421c3c009c21f00ad002600184050012001402182b5014d0036007800500860ad400780370006100400280430736005c00c801f008e009c14a801b06ed002e00780050006010c1f880171dfe0ad4015801f1d0200dc0138019008e0a5478a805308023c2402040058006010c028803c8007003c000806b000a0194001800d00de015c02e82a90822120406b8490800b004c0068009069a002c204806f079e000c0028c250e1d000e00b801300050036035800c8023005c001400d80020ccc005806f0026005c2068011005e003400f803109020094745866f0c2210dc208877a801b00bc19f800d05520e8c1ea83ed012500be00f802f043e26ec19f89ca805f015419f8066804b0ae4154802e803300bc0128295003100c64df821f009900be3b4800d008a009603289a9043e2532006c065004a26b2005c06b0096002c036800d0986017c01884068017004c036834b0076017c19980130015009610f89528017002c012802e807701b40304003800600ea010c0030041004e5ff801280df19a4009406d9d8a004a035cb33002501a627c801280cf000c51c406580061cc2031c0030e5d0186001826480bf000c09d405d80061cda02dc0030e790166001873480af000c39c40558006291a028c4510025013e0018700809b000c51d404b8006050201cc00304ca100401881f703ea00e48664031800600c4132403f80061cbc14a803f0037080416040098006004c00b800f003e136c025845301aa2ffc004802b00361b3c1cd873104ae252a025c0030026005c00f800f000200ec013804b08a2013c10f870f00020134382404f8026000c00b800f0096114401d801f004e1ce4397804d852a034a025c0130006005c00f80270076006c02581ff0d162f6c39c404b800600ac00b801b00c21cba013c0030002009a024c50d0025011e001872f008e087c4a38943034a2502023c9a5134206944cf404397a6004a00cc00300261cbc000801717a622ca004c0190025000e001800f001204f201fc2951171004627584ed0ed1000e12f8001002609c409c812900860044007803f1e36092c00180430e261c3c0ac870c8007004c008824b001e3c6c27780030efa1e04027877a8007004c00884db00060e6c32e8b99067e01545608f0c8087003c0098003001201ba020c3770406063a00ac015002500be386808b0f11003675f80128013004c2b3800d1a1e010400183b11e36011c004812300922e043af868b0eb500262b38043001a343c020800307623c6c017880b001209c401184050532012c69181eb0091011e021800d003e343c020800307623c6c01781ff008e202c00482710046101414c80491a46012e6ae8d551e1e352a023c1ff008e01263c4878501d206ba023c1550dc2056436e4043801a159c06440339a46055a017c567001e0034019802f0083114c003402f84e2003c00685670066000c20282a71e3600ba01ec3b701a2143201dc001014900de2298012806b3fcc0094033806e242a017c01f1de200b61398c2d09d200a6101868a804f1c3410f87368017002c640402580160dd2011c00b1ce100760058520803700bc00f401989f23fcc00740118022028a00bc00d0022023a005c4df09ba00ec00540159e36003a009c0370015003e00780118032007c012801300220894000802304ca19840a6801501e213bc39b88f30e76105c51b802d16de025c3964015802a004c0be8458802b006400e801e8027008c01280110452002c00882250e6e3af439c8173004600cc2b180130e5e0a5403f80e701dd004e0088225002600040be84f90a120c4402140138022089475e873902e6008c02c850d09f21cc41ea80af161e1cea008c01107e2004c00b8015003d004e012817d0026006c33080470066000401380fb0e19006e012807e8027000401040118022145c0148017002605f400080f7004e1c3414a805f012203ba008c0110052006c0be8013000203dc01180270be20004386870321e211d409a87108053006405c401782fa01dc014817d002d00a60128064804f000438240238032007a00bc027002d004e00d80010025006e000870a803308840fd817d00021c34382829500be03bc418818080271c340098704802b0884000870b044200045e987070e0a01343864011802a088405c8010802b00043844013867e0ea416240118002006a005c0110026007c00a86a904b2242c26d8019085a004c00f80150d52096448584db001600660a68056801700a437180190046031c3ca8013003e0054354825912160b4c005876109b602dc01e803500d21f643cb853505b619b453c800106ae1c544ec83c8807b002c1999039021100d63a88013003e00543548259016100a600980150352018a00ac013003e0064005801500e600fc0f18028802b008c3b0800b0f0600643ca878b006a1e5c00a846121e500d63c5802305a6002c3b087830032004c00f8477006a185430b85d90bce167c5fb8b1b038a) (ReplayFast.packedGroup 2 0xe6c10f8009809e1c3438282511175001e00183b3000b001c002800e800f001c1f88017001e00ac004801f006e00b2004c3f1001e00ac01b801a800f005c007800b0042001c5948299004605bc0ca4007801e001402182b5000e003c01b8009000a010c0018021002e00341ff8025003e0044011801d0236)) (q (ReplayFast.packedGroup 1 0x1c0708004800f01a4024400580060e6c00b801f0012001410f8062800b003c0038069006a0054002800b00ae016402e80ed00b5002e00b801f0006) (ReplayFast.packedGroup 0 0x1001e005c001801f004e0014028839b0012087c01f8056800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27039 : (runProg 6 (evenMask 217) (s27039,get4 s27039 0) p27039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h79 h87 h94 h95 h100 h106 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u95 (R u87 (R u71 Z1163 71) 87) 95)
  have u85 := (R u95 (R u87 (R u71 Z1169 71) 87) 95)
  have u83 := (R u95 (R u87 (R u71 Z1172 71) 87) 95)
  have u119 := (R u95 (R u87 (R u71 Z1175 71) 87) 95)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5057,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z1300 28),Z5577,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2487,(R Z6522 u88 88),Z2487,Z2487⟩,⟨Z3758,(R (R Z7629 u83 83) u119 119),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z302 7),Z5203,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1695 65),(R Z5759 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2830 63),(R Z6804 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4121⟩,⟨⟨Z653,Z5308,Z653,Z653⟩,⟨(R (R Z1949 u46 46) u54 54),Z5874,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z6909,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),Z5434,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨Z3506,Z7274,Z3506,Z3506⟩,(R (R Z4886 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5080,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z1396 28),(R Z5613 u106 106),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2556 u114 114),Z6664,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3801,(R (R Z7717 u88 88) u119 119),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z344 7),Z5228,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5783 u106 106),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R (R (R Z2929 u88 88) u119 119) u128 128),(R (R Z6828 u85 85) u119 119),(R (R (R Z2929 u88 88) u119 119) u128 128),(R (R (R Z2929 u88 88) u119 119) u128 128)⟩,(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨(R u7 Z714 7),(R Z5342 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1984 7),Z6000,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6978 u85 85),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R Z1044 u23 23),(R Z5468 u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2245,(R Z6300 u83 83),Z2245,Z2245⟩,⟨Z3581,Z7463,Z3581,Z3581⟩,Z4908⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5148 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5640 u114 114),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2660 u119 119),(R Z6719 u85 85),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3835,(R Z7822 u119 119),Z3835,Z3835⟩⟩,⟨⟨(R Z461 u12 12),(R Z5258 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u36 Z1825 36),Z5814,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2956 121),Z6863,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5376 u106 106) u114 114),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z2048 36),Z6048,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3353,(R Z7084 u88 88),Z3353,Z3353⟩,(R (R (R Z4849 u12 12) u76 76) u106 106)⟩,⟨⟨(R (R (R Z1123 u85 85) u88 88) u94 94),Z5492,(R (R (R Z1123 u85 85) u88 88) u94 94),(R (R (R Z1123 u85 85) u88 88) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6380,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3651,(R Z7518 u88 88),Z3651,Z3651⟩,Z4938⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5178 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u87 Z1584 87) 95),Z5728,(R u95 (R u87 Z1584 87) 95),(R u95 (R u87 Z1584 87) 95)⟩,⟨Z2735,(R Z6767 u85 85),Z2735,Z2735⟩,Z3876⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5283,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1902,(R Z5840 u114 114),Z1902,Z1902⟩,⟨Z3018,(R Z6882 u119 119),Z3018,Z3018⟩,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z902,Z5395,Z902,Z902⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨Z3428,(R Z7168 u52 52),Z3428,Z3428⟩,(R (R (R Z4866 u12 12) u76 76) u106 106)⟩,⟨⟨(R u57 Z1239 57),Z5519,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2420 63),(R Z6464 u85 85),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3708,(R (R Z7582 u83 83) u88 88),Z3708,Z3708⟩,Z4975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5063 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1322,Z5584,Z1322,Z1322⟩,⟨(R (R Z2503 u110 110) u128 128),Z6608,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3762,(R Z7662 u85 85),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z311 7),Z5208,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u65 Z1703 65),(R (R Z5768 u106 106) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2842 63),(R Z6810 u83 83),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4693⟩,⟨⟨Z664,Z5318,Z664,Z664⟩,⟨Z1957,(R Z5950 u119 119),Z1957,Z1957⟩,⟨Z3105,Z6938,Z3105,Z3105⟩,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z5439,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2225,Z6240,Z2225,Z2225⟩,⟨Z3528,(R Z7288 u52 52),Z3528,Z3528⟩,(R (R (R Z4891 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1403 28),Z5618,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6680,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3818,(R (R Z7731 u88 88) u119 119),Z3818,Z3818⟩⟩,⟨⟨(R u1 Z398 1),Z5232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u36 Z1773 36),Z5793,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2939 57),(R Z6834 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z758,(R Z5346 u114 114),Z758,Z758⟩,⟨(R u7 Z1992 7),Z6014,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z6990 u52 52) u88 88),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,(R (R Z4823 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z5475 u114 114),Z1076,Z1076⟩,⟨(R u36 Z2253 36),Z6324,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3586,(R (R Z7489 u83 83) u85 85),Z3586,Z3586⟩,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5153 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 Z1504 62),Z5645,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2664 u83 83) u119 119),Z6725,(R (R Z2664 u83 83) u119 119),(R (R Z2664 u83 83) u119 119)⟩,⟨Z3854,(R Z7828 u52 52),Z3854,Z3854⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z5264,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u36 Z1833 36),(R Z5823 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2960 121),(R Z6867 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5380 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z6060 u88 88),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3373,(R (R Z7107 u85 85) u88 88),Z3373,Z3373⟩,(R (R (R Z4853 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z1128 u88 88) u94 94),Z5499,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2342 u110 110),(R (R Z6404 u83 83) u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3663,Z7543,Z3663,Z3663⟩,Z4953⟩⟩,⟨⟨⟨Z247,Z5185,Z247,Z247⟩,⟨(R u28 Z1617 28),(R Z5738 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2766 u119 119),(R Z6778 u119 119),(R Z2766 u119 119),(R Z2766 u119 119)⟩,Z3880⟩,⟨⟨Z615,Z5290,Z615,Z615⟩,⟨(R (R Z1919 u69 69) u103 103),Z5848,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3022 57),Z6887,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R Z912 u114 114),Z5400,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z2159 u46 46),(R Z6168 u119 119),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3458,Z7207,Z3458,Z3458⟩,(R (R Z4871 u12 12) u76 76)⟩,⟨⟨(R u121 Z1268 121),(R Z5548 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6480 u85 85),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3715,(R (R (R Z7586 u52 52) u83 83) u88 88),Z3715,Z3715⟩,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5069,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5602 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6628 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,(R (R Z7671 u52 52) u85 85),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z335 7),(R Z5216 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u36 Z1723 36),(R Z5772 u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6814 u83 83),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z683,Z5323,Z683,Z683⟩,⟨Z1966,Z5968,Z1966,Z1966⟩,⟨(R Z3121 u92 92),(R Z6957 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R Z4809 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),(R Z5458 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2237,Z6264,Z2237,Z2237⟩,⟨Z3546,(R Z7327 u83 83),Z3546,Z3546⟩,(R (R Z4896 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5111,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z1412 28),(R Z5626 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2630,(R Z6700 u119 119),Z2630,Z2630⟩,⟨Z3825,(R Z7801 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z422 65),Z5238,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5800,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2947 57),(R (R Z6838 u88 88) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z5364,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1997 7),(R Z6024 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3324,(R Z7014 u52 52),Z3324,Z3324⟩,(R (R Z4829 u12 12) u76 76)⟩,⟨⟨Z1081,(R Z5482 u114 114),Z1081,Z1081⟩,⟨Z2274,Z6334,Z2274,Z2274⟩,⟨Z3594,(R Z7497 u83 83),Z3594,Z3594⟩,Z4926⟩⟩,⟨⟨⟨Z141,Z5162,Z141,Z141⟩,⟨(R u62 Z1513 62),(R (R Z5711 u106 106) u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2701,Z6734,Z2701,Z2701⟩,⟨Z3861,Z7834,Z3861,Z3861⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5271 u106 106) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5828,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2964 121),Z6874,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z877,Z5386,Z877,Z877⟩,⟨(R u57 Z2086 57),Z6086,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,(R (R Z7127 u88 88) u119 119),Z3385,Z3385⟩,(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z1198,Z5510,Z1198,Z1198⟩,⟨Z2402,(R Z6428 u83 83),Z2402,Z2402⟩,⟨Z3671,Z7557,Z3671,Z3671⟩,(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z270,Z5194,Z270,Z270⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5745,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2806 126),(R Z6793 u83 83),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3884⟩,⟨⟨Z631,Z5296,Z631,Z631⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5855 u114 114),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3032 57),Z6893,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R Z916 u114 114),Z5409,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2189,(R Z6184 u83 83),Z2189,Z2189⟩,⟨Z3472,(R Z7242 u88 88),Z3472,Z3472⟩,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u121 Z1276 121),Z5561,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R (R Z6492 u85 85) u119 119),Z2454,Z2454⟩,⟨Z3733,(R Z7608 u83 83),Z3733,Z3733⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5074,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1350 28),(R Z5608 u106 106),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u121 Z2547 121),(R Z6648 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,(R Z7707 u88 88),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z339 7),Z5222,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R Z5777 u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2916,(R (R Z6818 u85 85) u88 88),Z2916,Z2916⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5330 u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1974 u110 110),(R Z5980 u83 83),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6966 u83 83),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1021 u83 83) u88 88) u92 92),(R Z5464 u106 106),(R (R (R Z1021 u83 83) u88 88) u92 92),(R (R (R Z1021 u83 83) u88 88) u92 92)⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,⟨Z3551,Z7379,Z3551,Z3551⟩,Z4904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5119,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5633,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2635 u52 52),Z6714,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3829,(R Z7810 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z430 65),Z5242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u36 Z1819 36),Z5808,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2951 121),Z6859,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨Z800,Z5371,Z800,Z800⟩,⟨(R u36 Z2041 36),Z6036,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3337,(R Z7026 u119 119),Z3337,Z3337⟩,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R Z1098 u54 54),(R Z5488 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z6357 u88 88),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3620,(R Z7508 u85 85),Z3620,Z3620⟩,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5169,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u62 Z1519 62),(R Z5715 u106 106),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6759,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3868,(R Z7844 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z535,(R Z5275 u106 106),Z535,Z535⟩,⟨Z1893,Z5833,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6878,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z891,(R Z5391 u114 114),Z891,Z891⟩,⟨(R u121 Z2123 121),Z6108,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3415,Z7149,Z3415,Z3415⟩,(R (R (R (R Z4862 u12 12) u76 76) u106 106) u114 114)⟩,⟨⟨(R Z1204 u23 23),(R Z5515 u114 114),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u63 Z2411 63),(R Z6440 u83 83),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3677,(R (R Z7570 u83 83) u85 85),Z3677,Z3677⟩,Z4966⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5199,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u1 Z1672 1),(R Z5754 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2818 126),Z6799,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5303,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1931,Z5863,Z1931,Z1931⟩,⟨(R u121 Z3047 121),Z6897,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R Z942 u23 23),Z5422,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2210,Z6204,Z2210,Z2210⟩,⟨Z3500,Z7267,Z3500,Z3500⟩,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z1282,(R Z5572 u114 114),Z1282,Z1282⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6514 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3739,(R Z7614 u83 83),Z3739,Z3739⟩,(R Z5042 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5058,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z1302 28),Z5578,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2489,(R Z6524 u88 88),Z2489,Z2489⟩,⟨Z3759,(R (R Z7639 u85 85) u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z304 7),Z5204,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1698 65),(R Z5764 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2833 63),(R Z6805 u119 119),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4123⟩,⟨⟨Z654,Z5310,Z654,Z654⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5902 u83 83),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3069 u127 127),Z6910,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z973,Z5435,Z973,Z973⟩,⟨Z2220,(R Z6228 u52 52),Z2220,Z2220⟩,⟨Z3517,Z7278,Z3517,Z3517⟩,(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z5085,Z35,Z35⟩,⟨(R u28 Z1398 28),(R Z5614 u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6668 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3803,(R Z7723 u88 88),Z3803,Z3803⟩⟩,⟨⟨Z387,(R Z5229 u114 114),Z387,Z387⟩,⟨Z1765,(R Z5784 u106 106),Z1765,Z1765⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z6831 u88 88),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z5343,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6980 u52 52) u85 85),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z1046 u23 23),(R Z5469 u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u36 Z2247 36),(R Z6304 u85 85),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3582,Z7469,Z3582,Z3582⟩,(R Z4911 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5149 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1472 u61 61),(R Z5641 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2661 u83 83) u119 119),(R Z6720 u88 88),(R (R Z2661 u83 83) u119 119),(R (R Z2661 u83 83) u119 119)⟩,⟨Z3837,Z7823,Z3837,Z3837⟩⟩,⟨⟨Z472,Z5259,Z472,Z472⟩,⟨(R u36 Z1827 36),Z5818,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2957 121),Z6864,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5377 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2054,(R Z6052 u83 83),Z2054,Z2054⟩,⟨Z3355,Z7087,Z3355,Z3355⟩,(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1124 u85 85) u88 88) u94 94),(R Z5494 u114 114),(R (R (R Z1124 u85 85) u88 88) u94 94),(R (R (R Z1124 u85 85) u88 88) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6386,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3653,(R (R Z7520 u52 52) u88 88),Z3653,Z3653⟩,Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5180 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R u87 Z1590 87) 95),Z5730,(R u95 (R u87 Z1590 87) 95),(R u95 (R u87 Z1590 87) 95)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6768 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3877⟩,⟨⟨Z599,(R Z5286 u114 114),Z599,Z599⟩,⟨Z1903,Z5844,Z1903,Z1903⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6884,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z904,(R Z5397 u114 114),Z904,Z904⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨Z3441,(R Z7176 u85 85),Z3441,Z3441⟩,(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R u57 Z1242 57),(R Z5536 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,(R Z6468 u85 85),Z2423,Z2423⟩,⟨Z3710,(R (R Z7583 u83 83) u88 88),Z3710,Z3710⟩,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5065,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5598 u106 106),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6614,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3763,(R Z7663 u85 85),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z313 7),Z5209,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u65 Z1704 65),(R Z5769 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2848 u23 23),(R Z6811 u83 83),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4709⟩,⟨⟨(R Z678 u46 46),Z5319,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨(R Z3118 u128 128),Z6951,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),Z5440,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2230,(R Z6244 u83 83),Z2230,Z2230⟩,⟨Z3531,(R Z7289 u119 119),Z3531,Z3531⟩,(R (R (R Z4892 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5105 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1405 28),(R Z5619 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2613,(R Z6688 u119 119),Z2613,Z2613⟩,⟨Z3820,(R (R (R Z7732 u52 52) u88 88) u119 119),Z3820,Z3820⟩⟩,⟨⟨(R u65 Z415 65),Z5233,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1791,Z5794,Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R Z6835 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨Z762,Z5348,Z762,Z762⟩,⟨(R u7 Z1993 7),Z6016,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z7010,Z3318,Z3318⟩,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z1077,Z5476,Z1077,Z1077⟩,⟨Z2254,Z6328,Z2254,Z2254⟩,⟨Z3589,(R (R Z7490 u83 83) u88 88),Z3589,Z3589⟩,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5154 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1507 62),Z5648,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2665 u83 83) u119 119),Z6726,(R (R Z2665 u83 83) u119 119),(R (R Z2665 u83 83) u119 119)⟩,⟨Z3858,(R Z7830 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5266,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u36 Z1836 36),(R Z5824 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2961 121),(R Z6868 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5382,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6076,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3375,(R Z7120 u88 88),Z3375,Z3375⟩,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z1193,Z5500,Z1193,Z1193⟩,⟨(R Z2344 u110 110),(R (R Z6408 u83 83) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3665,(R Z7544 u52 52),Z3665,Z3665⟩,Z4955⟩⟩,⟨⟨⟨Z267,Z5187,Z267,Z267⟩,⟨(R u28 Z1618 28),(R Z5740 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2767 u85 85) u119 119),Z6785,(R (R Z2767 u85 85) u119 119),(R (R Z2767 u85 85) u119 119)⟩,Z3881⟩,⟨⟨Z620,(R Z5292 u114 114),Z620,Z620⟩,⟨(R (R Z1920 u69 69) u103 103),Z5850,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6888 u83 83),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),Z5401,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2160,Z6172,Z2160,Z2160⟩,⟨Z3469,(R Z7219 u83 83),Z3469,Z3469⟩,(R (R Z4872 u12 12) u76 76)⟩,⟨⟨(R u121 Z1270 121),(R Z5549 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6484 u85 85),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3716,(R (R (R Z7587 u83 83) u88 88) u119 119),Z3716,Z3716⟩,(R Z4985 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5070,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1341,Z5604,Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z6632,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,(R (R Z7683 u52 52) u85 85),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z336 7),Z5217,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u36 Z1724 36),(R (R Z5774 u106 106) u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6815 u83 83),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z689,Z5324,Z689,Z689⟩,⟨Z1969,Z5970,Z1969,Z1969⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R Z6960 u83 83) u88 88),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R Z4810 u12 12) u76 76)⟩,⟨⟨Z1012,Z5459,Z1012,Z1012⟩,⟨Z2238,Z6268,Z2238,Z2238⟩,⟨Z3547,(R Z7346 u88 88),Z3547,Z3547⟩,(R (R Z4898 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5112,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5628,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2631,(R Z6708 u119 119),Z2631,Z2631⟩,⟨Z3826,Z7804,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z424 65),Z5239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5802 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6856,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨Z782,Z5365,Z782,Z782⟩,⟨Z2030,(R Z6028 u119 119),Z2030,Z2030⟩,⟨Z3326,(R Z7015 u119 119),Z3326,Z3326⟩,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨Z1082,Z5484,Z1082,Z1082⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6348 u119 119),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3596,(R (R Z7499 u52 52) u83 83),Z3596,Z3596⟩,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5166 u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u62 Z1515 62),(R Z5712 u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2710,(R Z6752 u85 85),Z2710,Z2710⟩,⟨Z3862,(R Z7836 u119 119),Z3862,Z3862⟩⟩,⟨⟨(R Z517 u12 12),(R Z5272 u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1871,Z5829,Z1871,Z1871⟩,⟨Z2965,Z6875,Z2965,Z2965⟩,(R (R (R Z4774 u12 12) u76 76) u106 106)⟩,⟨⟨Z879,Z5387,Z879,Z879⟩,⟨(R u57 Z2089 57),Z6092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,Z7145,Z3388,Z3388⟩,(R (R (R Z4859 u12 12) u76 76) u106 106)⟩,⟨⟨Z1200,(R Z5511 u106 106),Z1200,Z1200⟩,⟨(R u63 Z2404 63),(R Z6432 u83 83),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3672,(R Z7562 u52 52),Z3672,Z3672⟩,Z4961⟩⟩,⟨⟨⟨Z291,Z5195,Z291,Z291⟩,⟨Z1659,Z5748,Z1659,Z1659⟩,⟨(R u126 Z2807 126),(R Z6794 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3885⟩,⟨⟨Z632,(R Z5299 u114 114),Z632,Z632⟩,⟨Z1924,(R Z5857 u114 114),Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z6894,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z926,Z5413,Z926,Z926⟩,⟨Z2194,(R Z6188 u85 85),Z2194,Z2194⟩,⟨Z3473,(R (R Z7247 u88 88) u119 119),Z3473,Z3473⟩,(R (R (R Z4877 u12 12) u76 76) u114 114)⟩,⟨⟨(R u121 Z1277 121),Z5562,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2461,(R Z6504 u88 88),Z2461,Z2461⟩,⟨Z3735,(R Z7609 u83 83),Z3735,Z3735⟩,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5075,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u95 Z1379 95),(R Z5609 u106 106),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2548 121),(R Z6652 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,(R Z7708 u88 88),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z340 7),Z5224,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5779 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z6821 u85 85),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,(R (R (R Z4741 u12 12) u76 76) u106 106)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5334 u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1975 u110 110),(R Z5984 u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6969 u52 52) u83 83),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,(R (R (R Z4816 u12 12) u76 76) u106 106)⟩,⟨⟨(R (R Z1022 u88 88) u92 92),(R Z5465 u106 106),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2242,Z6284,Z2242,Z2242⟩,⟨Z3566,Z7388,Z3566,Z3566⟩,Z4905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5125,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1447,Z5635,Z1447,Z1447⟩,⟨(R Z2637 u52 52),Z6715,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3830,(R Z7813 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z440,Z5243,Z440,Z440⟩,⟨(R u36 Z1820 36),Z5809,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2953 121),Z6860,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5373 u106 106),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z2042 36),Z6040,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3341,(R Z7030 u119 119),Z3341,Z3341⟩,(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R Z1101 u54 54),Z5489,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2295,(R Z6360 u88 88),Z2295,Z2295⟩,⟨Z3644,(R (R Z7510 u52 52) u85 85),Z3644,Z3644⟩,Z4932⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5170,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u62 Z1520 62),Z5717,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6760,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3873,(R Z7847 u119 119),Z3873,Z3873⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5277,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6879 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨Z892,Z5392,Z892,Z892⟩,⟨(R u121 Z2125 121),Z6116,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3422,(R Z7150 u52 52),Z3422,Z3422⟩,(R (R (R Z4863 u12 12) u76 76) u106 106)⟩,⟨⟨(R Z1205 u23 23),Z5516,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u63 Z2413 63),(R (R Z6444 u52 52) u83 83),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3691,(R (R Z7573 u83 83) u85 85),Z3691,Z3691⟩,Z4968⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5200,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u65 Z1689 65),(R (R Z5755 u106 106) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2821 u114 114),Z6800,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z3993 u12 12) u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5304,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1937,Z5864,Z1937,Z1937⟩,⟨(R u121 Z3048 121),Z6898,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R Z943 u23 23),Z5426,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2212,Z6208,Z2212,Z2212⟩,⟨Z3501,Z7268,Z3501,Z3501⟩,(R (R (R Z4883 u12 12) u76 76) u114 114)⟩,⟨⟨Z1288,(R Z5573 u114 114),Z1288,Z1288⟩,⟨(R Z2479 u64 64),(R Z6516 u88 88),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3752,(R Z7623 u83 83),Z3752,Z3752⟩,(R Z5045 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5059,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1305,Z5579,Z1305,Z1305⟩,⟨Z2498,(R (R Z6528 u52 52) u88 88),Z2498,Z2498⟩,⟨Z3760,(R (R (R Z7641 u52 52) u85 85) u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z306 7),Z5205,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1700 65),(R Z5765 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2836 63),(R (R Z6806 u83 83) u85 85),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4127⟩,⟨⟨Z657,Z5316,Z657,Z657⟩,⟨Z1951,Z5926,Z1951,Z1951⟩,⟨Z3071,Z6911,Z3071,Z3071⟩,(R (R (R Z4803 u12 12) u76 76) u106 106)⟩,⟨⟨(R u28 Z975 28),(R Z5437 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2222,(R Z6232 u119 119),Z2222,Z2222⟩,⟨Z3519,Z7283,Z3519,Z3519⟩,(R (R (R Z4889 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1399 28),(R Z5615 u106 106),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6672 u119 119),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3805,(R Z7724 u88 88),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z389 1),Z5230,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u36 Z1768 36),(R Z5786 u106 106),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2933 57),(R Z6832 u88 88),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z5344,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1987 7),Z6008,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6987 u88 88),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R Z1047 u23 23),(R Z5470 u106 106),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2248,(R Z6308 u88 88),Z2248,Z2248⟩,⟨Z3583,(R Z7472 u52 52),Z3583,Z3583⟩,Z4913⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5150 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u95 Z1485 95),Z5643,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2662 u83 83) u119 119),Z6723,(R (R Z2662 u83 83) u119 119),(R (R Z2662 u83 83) u119 119)⟩,⟨Z3839,(R Z7825 u52 52),Z3839,Z3839⟩⟩,⟨⟨Z483,Z5260,Z483,Z483⟩,⟨(R u36 Z1829 36),Z5819,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2958 121),Z6865,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5378 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2070,(R Z6056 u85 85),Z2070,Z2070⟩,⟨Z3357,Z7091,Z3357,Z3357⟩,(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1126 u85 85) u88 88) u94 94),(R Z5495 u114 114),(R (R (R Z1126 u85 85) u88 88) u94 94),(R (R (R Z1126 u85 85) u88 88) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6392,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,Z7539,Z3656,Z3656⟩,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5183,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u95 (R Z1602 u79 79) 95) u127 127),(R Z5732 u114 114),(R (R u95 (R Z1602 u79 79) 95) u127 127),(R (R u95 (R Z1602 u79 79) 95) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6772,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3878⟩,⟨⟨Z602,Z5287,Z602,Z602⟩,⟨Z1905,Z5845,Z1905,Z1905⟩,⟨(R u57 Z3020 57),Z6885,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z907,Z5398,Z907,Z907⟩,⟨Z2151,(R Z6162 u52 52),Z2151,Z2151⟩,⟨Z3443,(R Z7177 u88 88),Z3443,Z3443⟩,(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R u57 Z1248 57),Z5539,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2428,(R Z6472 u85 85),Z2428,Z2428⟩,⟨Z3712,(R (R Z7584 u83 83) u88 88),Z3712,Z3712⟩,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5067 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5599,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6620,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3775,(R (R Z7665 u52 52) u85 85),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z315 7),(R Z5212 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1706,(R Z5770 u106 106),Z1706,Z1706⟩,⟨Z2878,(R Z6812 u83 83),Z2878,Z2878⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z679,(R Z5321 u114 114),Z679,Z679⟩,⟨Z1962,Z5960,Z1962,Z1962⟩,⟨(R (R Z3119 u92 92) u128 128),Z6954,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨⟨Z982,(R Z5454 u106 106),Z982,Z982⟩,⟨Z2233,(R Z6248 u85 85),Z2233,Z2233⟩,⟨Z3534,(R Z7291 u119 119),Z3534,Z3534⟩,(R (R Z4894 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5107,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1407 28),Z5620,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2625,Z6692,Z2625,Z2625⟩,⟨Z3821,Z7798,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z418 65),Z5236,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1805,(R Z5796 u114 114),Z1805,Z1805⟩,⟨(R u57 Z2945 57),(R Z6836 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z774,Z5350,Z774,Z774⟩,⟨(R u7 Z1995 7),Z6020,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,Z7011,Z3320,Z3320⟩,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z1078,Z5478,Z1078,Z1078⟩,⟨(R u36 Z2256 36),Z6329,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3591,(R Z7493 u83 83),Z3591,Z3591⟩,Z4923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5157,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1509 62),Z5650,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2697,Z6727,Z2697,Z2697⟩,⟨Z3859,(R Z7831 u119 119),Z3859,Z3859⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5268 u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5825 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2962 121),Z6869,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5384 u114 114),Z864,Z864⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6080,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3382,(R Z7122 u88 88),Z3382,Z3382⟩,(R (R Z4855 u12 12) u76 76)⟩,⟨⟨Z1195,Z5503,Z1195,Z1195⟩,⟨(R Z2346 u110 110),(R Z6420 u83 83),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3666,Z7547,Z3666,Z3666⟩,(R Z4956 u106 106)⟩⟩,⟨⟨⟨Z268,Z5190,Z268,Z268⟩,⟨(R u28 Z1623 28),(R Z5741 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2771 u85 85) u119 119),Z6786,(R (R Z2771 u85 85) u119 119),(R (R Z2771 u85 85) u119 119)⟩,Z3882⟩,⟨⟨Z621,Z5293,Z621,Z621⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5853 u114 114),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6889 u85 85),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R (R Z4789 u12 12) u76 76) u106 106)⟩,⟨⟨(R Z914 u114 114),(R Z5403 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z2161 u46 46),Z6174,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3470,(R Z7222 u83 83),Z3470,Z3470⟩,(R (R Z4873 u12 12) u76 76)⟩,⟨⟨(R u121 Z1271 121),(R Z5553 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z6488 u52 52) u85 85),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3719,(R Z7605 u83 83),Z3719,Z3719⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1344 28),Z5605,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u57 Z2518 57),Z6636,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,(R (R Z7686 u85 85) u119 119),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z337 7),Z5218,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u36 Z1726 36),(R (R Z5775 u106 106) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6816 u52 52) u83 83),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5325,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1971 u110 110),Z5972,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6963 u83 83),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1017 u83 83) u88 88) u92 92),Z5460,(R (R (R Z1017 u83 83) u88 88) u92 92),(R (R (R Z1017 u83 83) u88 88) u92 92)⟩,⟨Z2239,Z6272,Z2239,Z2239⟩,⟨Z3548,(R Z7350 u88 88),Z3548,Z3548⟩,(R (R Z4899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5116,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1416 28),Z5629,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2632,(R (R Z6712 u52 52) u119 119),Z2632,Z2632⟩,⟨Z3827,(R Z7806 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z427 65),Z5240,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5803 u114 114),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z2949 121),Z6857,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z5367 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z2035 36),Z6030,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3331,Z7017,Z3331,Z3331⟩,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z1087,Z5485,Z1087,Z1087⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6352 u83 83),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3613,(R (R Z7500 u83 83) u119 119),Z3613,Z3613⟩,Z4928⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5167,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u62 Z1516 62),(R Z5713 u106 106),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6756,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3863,(R Z7841 u119 119),Z3863,Z3863⟩⟩,⟨⟨(R Z518 u12 12),(R Z5273 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1879,Z5830,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6876 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z882,Z5388,Z882,Z882⟩,⟨(R u57 Z2095 57),(R Z6093 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,Z7147,Z3390,Z3390⟩,(R (R (R Z4860 u12 12) u76 76) u106 106)⟩,⟨⟨Z1202,Z5512,Z1202,Z1202⟩,⟨(R u63 Z2407 63),(R Z6434 u83 83),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3674,(R Z7565 u119 119),Z3674,Z3674⟩,Z4963⟩⟩,⟨⟨⟨Z293,Z5197,Z293,Z293⟩,⟨(R u1 Z1663 1),Z5750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2812 126),(R Z6795 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3979 u12 12) u76 76)⟩,⟨⟨Z635,(R Z5300 u114 114),Z635,Z635⟩,⟨Z1925,(R Z5858 u114 114),Z1925,Z1925⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z938 u23 23),Z5415,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2198,(R Z6190 u88 88),Z2198,Z2198⟩,⟨Z3489,Z7265,Z3489,Z3489⟩,(R (R Z4879 u12 12) u76 76)⟩,⟨⟨(R u121 Z1279 121),(R Z5566 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2463,(R Z6508 u88 88),Z2463,Z2463⟩,⟨Z3737,(R (R Z7610 u52 52) u83 83),Z3737,Z3737⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5078 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1391 u83 83) u92 92),(R (R Z5611 u106 106) u114 114),(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,⟨(R u121 Z2550 121),Z6656,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3787,(R Z7713 u88 88),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z341 7),(R Z5225 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5780 u106 106),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2926 u88 88) u119 119) u128 128),(R Z6824 u85 85),(R (R (R Z2926 u88 88) u119 119) u128 128),(R (R (R Z2926 u88 88) u119 119) u128 128)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),Z5336,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1976 u110 110),(R Z5986 u88 88),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3197 126),(R Z6974 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4817 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5466 u106 106),Z1032,Z1032⟩,⟨Z2243,(R Z6288 u52 52),Z2243,Z2243⟩,⟨Z3568,Z7389,Z3568,Z3568⟩,Z4906⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5138 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1455,Z5636,Z1455,Z1455⟩,⟨Z2642,Z6717,Z2642,Z2642⟩,⟨Z3831,(R (R Z7817 u52 52) u119 119),Z3831,Z3831⟩⟩,⟨⟨Z459,Z5244,Z459,Z459⟩,⟨(R u36 Z1822 36),Z5811,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2954 121),(R Z6861 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5374 u106 106),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z2044,Z6041,Z2044,Z2044⟩,⟨Z3351,Z7045,Z3351,Z3351⟩,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R Z1102 u54 54),Z5490,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2306,Z6372,Z2306,Z2306⟩,⟨Z3645,(R Z7514 u88 88),Z3645,Z3645⟩,Z4933⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R Z5172 u114 114),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u95 Z1580 95),(R Z5719 u114 114),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6762 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3874,(R Z7849 u52 52),Z3874,Z3874⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5280,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1895,(R Z5838 u114 114),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6880 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z895,Z5393,Z895,Z895⟩,⟨(R u121 Z2126 121),(R Z6120 u83 83),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7151 u119 119),Z3425,Z3425⟩,(R (R (R Z4864 u12 12) u76 76) u106 106)⟩,⟨⟨(R Z1207 u23 23),Z5517,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u63 Z2417 63),(R (R Z6448 u83 83) u119 119),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3696,(R (R Z7580 u83 83) u88 88),Z3696,Z3696⟩,(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5201,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u65 Z1692 65),(R Z5757 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,Z6801,Z2826,Z2826⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5305,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5866,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3058 121),(R Z6899 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z970,Z5432,Z970,Z970⟩,⟨Z2213,Z6212,Z2213,Z2213⟩,⟨Z3503,(R Z7270 u52 52),Z3503,Z3503⟩,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u28 Z1291 28),(R Z5574 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6518 u88 88),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3754,(R Z7624 u83 83),Z3754,Z3754⟩,Z5047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5060,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1313,Z5581,Z1313,Z1313⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6532 u88 88) u119 119),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3761,(R Z7660 u85 85),Z3761,Z3761⟩⟩,⟨⟨(R u7 Z308 7),Z5206,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1701 65),(R Z5766 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2839 63),(R (R Z6807 u83 83) u88 88),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4633⟩,⟨⟨Z663,(R Z5317 u106 106),Z663,Z663⟩,⟨Z1954,Z5942,Z1954,Z1954⟩,⟨(R (R Z3092 u52 52) u64 64),Z6912,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z976,Z5438,Z976,Z976⟩,⟨Z2224,Z6236,Z2224,Z2224⟩,⟨Z3527,Z7284,Z3527,Z3527⟩,(R (R (R Z4890 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5096 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1401 28),Z5617,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2585 u54 54),Z6674,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3806,(R (R Z7728 u52 52) u88 88),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z392 1),Z5231,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u36 Z1771 36),Z5792,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2936 57),(R Z6833 u88 88),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z5345,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1990 7),Z6012,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6988 u88 88),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R Z1049 u23 23),(R Z5471 u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u36 Z2250 36),Z6322,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3585,(R Z7484 u52 52),Z3585,Z3585⟩,Z4919⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5151 u106 106) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5644,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R Z2663 u83 83),Z6724,(R Z2663 u83 83),(R Z2663 u83 83)⟩,⟨Z3840,Z7827,Z3840,Z3840⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5262 u114 114),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u36 Z1831 36),Z5821,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2959 121),Z6866,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5379 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6057 u88 88),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3372,(R Z7100 u83 83),Z3372,Z3372⟩,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R (R Z1127 u85 85) u94 94),(R Z5496 u114 114),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2336,(R Z6400 u119 119),Z2336,Z2336⟩,⟨Z3658,Z7542,Z3658,Z3658⟩,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5184,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R (R Z2744 u54 54) u61 61),Z6775,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3879⟩,⟨⟨Z609,Z5288,Z609,Z609⟩,⟨Z1914,Z5847,Z1914,Z1914⟩,⟨(R u57 Z3021 57),Z6886,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z911,Z5399,Z911,Z911⟩,⟨(R Z2157 u46 46),(R Z6164 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3446,(R Z7200 u52 52),Z3446,Z3446⟩,(R (R (R Z4870 u12 12) u76 76) u114 114)⟩,⟨⟨(R u121 Z1265 121),Z5540,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6476 u85 85),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3713,(R (R Z7585 u83 83) u88 88),Z3713,Z3713⟩,(R Z4981 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5068,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1339 u94 94),Z5600,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2507,(R Z6626 u119 119),Z2507,Z2507⟩,⟨Z3776,(R Z7668 u85 85),Z3776,Z3776⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5214,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1712,(R Z5771 u106 106),Z1712,Z1712⟩,⟨Z2888,(R Z6813 u83 83),Z2888,Z2888⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z680,Z5322,Z680,Z680⟩,⟨Z1963,Z5964,Z1963,Z1963⟩,⟨(R (R Z3120 u92 92) u128 128),Z6955,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z5456,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2236,(R Z6252 u88 88),Z2236,Z2236⟩,⟨Z3545,(R (R Z7321 u83 83) u88 88),Z3545,Z3545⟩,(R (R Z4895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5110,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1409 28),Z5621,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2626,(R Z6696 u52 52),Z2626,Z2626⟩,⟨Z3823,Z7799,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z421 65),(R Z5237 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5797,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2946 57),(R (R Z6837 u52 52) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4753 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z5363 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1996 7),(R Z6021 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,Z7012,Z3322,Z3322⟩,(R (R (R Z4828 u12 12) u76 76) u106 106)⟩,⟨⟨Z1079,Z5479,Z1079,Z1079⟩,⟨(R u36 Z2259 36),Z6330,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3593,(R Z7495 u83 83),Z3593,Z3593⟩,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5160,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 Z1510 62),(R Z5710 u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2699,(R Z6730 u119 119),Z2699,Z2699⟩,⟨Z3860,(R (R Z7832 u52 52) u119 119),Z3860,Z3860⟩⟩,⟨⟨(R Z514 u12 12),(R Z5269 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5826 u114 114),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z875,Z5385,Z875,Z875⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨Z3384,(R Z7124 u88 88),Z3384,Z3384⟩,(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z1197,Z5504,Z1197,Z1197⟩,⟨Z2401,(R Z6424 u83 83),Z2401,Z2401⟩,⟨Z3670,Z7548,Z3670,Z3670⟩,Z4957⟩⟩,⟨⟨⟨Z269,Z5193,Z269,Z269⟩,⟨(R (R Z1630 u31 31) u64 64),Z5743,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u126 Z2800 126),Z6788,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3883⟩,⟨⟨Z624,Z5295,Z624,Z624⟩,⟨(R Z1922 u69 69),(R Z5854 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6890 u88 88),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R Z915 u114 114),(R Z5405 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z2162 u46 46),Z6180,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3471,(R (R Z7227 u85 85) u88 88),Z3471,Z3471⟩,(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R u121 Z1274 121),Z5557,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z6489 u85 85) u119 119),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3722,(R Z7607 u83 83),Z3722,Z3722⟩,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5073,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1349 28),Z5606,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2544 121),Z6644,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3783,(R Z7705 u88 88),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z338 7),Z5220,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1729,(R (R Z5776 u106 106) u114 114),Z1729,Z1729⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6817 u83 83) u119 119),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5327,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1972 u110 110),Z5976,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6964 u83 83),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1018 u83 83) u88 88) u92 92),Z5462,(R (R (R Z1018 u83 83) u88 88) u92 92),(R (R (R Z1018 u83 83) u88 88) u92 92)⟩,⟨Z2240,Z6276,Z2240,Z2240⟩,⟨Z3550,Z7373,Z3550,Z3550⟩,(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5117 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5630,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R Z2634 u52 52),Z6713,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3828,Z7808,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z428 65),(R Z5241 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5807,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2950 121),Z6858,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4758 u12 12) u76 76) u106 106)⟩,⟨⟨(R Z784 u12 12),Z5369,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z2036 36),Z6032,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3335,Z7022,Z3335,Z3335⟩,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩,⟨⟨Z1088,Z5486,Z1088,Z1088⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6356 u85 85),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3619,(R Z7507 u85 85),Z3619,Z3619⟩,Z4929⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z5168,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u62 Z1518 62),(R Z5714 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2714 u114 114),Z6757,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3866,Z7843,Z3866,Z3866⟩⟩,⟨⟨Z519,(R Z5274 u106 106),Z519,Z519⟩,⟨Z1885,Z5832,Z1885,Z1885⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6877 u119 119),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z885,Z5390,Z885,Z885⟩,⟨(R u121 Z2121 121),(R Z6100 u119 119),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3413,Z7148,Z3413,Z3413⟩,(R (R (R Z4861 u12 12) u76 76) u106 106)⟩,⟨⟨(R Z1203 u23 23),Z5514,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u63 Z2409 63),(R Z6436 u83 83),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3675,(R (R (R Z7567 u83 83) u85 85) u88 88),Z3675,Z3675⟩,Z4964⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5198 u106 106),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u1 Z1666 1),(R Z5753 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),Z6798,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5301 u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1928,(R Z5860 u114 114),Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z6896,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R Z940 u23 23),Z5418,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2207,(R Z6192 u88 88),Z2207,Z2207⟩,⟨Z3498,Z7266,Z3498,Z3498⟩,(R (R Z4880 u12 12) u76 76)⟩,⟨⟨(R u121 Z1280 121),Z5569,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6512 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3738,(R Z7613 u83 83),Z3738,Z3738⟩,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5079,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z1395 28),(R Z5612 u106 106),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u121 Z2551 121),Z6660,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3789,(R Z7714 u88 88),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z342 7),Z5226,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5781 u106 106),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R (R (R Z2928 u88 88) u119 119) u128 128),(R Z6825 u85 85),(R (R (R Z2928 u88 88) u119 119) u128 128),(R (R (R Z2928 u88 88) u119 119) u128 128)⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5341,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1981 7),(R Z5988 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z6977 u85 85),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4818 u12 12) u76 76)⟩,⟨⟨Z1041,(R (R Z5467 u106 106) u114 114),Z1041,Z1041⟩,⟨(R u36 Z2244 36),(R Z6292 u119 119),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3570,Z7461,Z3570,Z3570⟩,Z4907⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5142 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5639 u114 114),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2647,(R Z6718 u83 83),Z2647,Z2647⟩,⟨Z3833,(R Z7821 u52 52),Z3833,Z3833⟩⟩,⟨⟨Z460,Z5245,Z460,Z460⟩,⟨(R u36 Z1823 36),Z5812,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2955 121),(R Z6862 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4762 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5375 u106 106),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u36 Z2047 36),Z6044,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3352,Z7046,Z3352,Z3352⟩,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z1121,Z5491,Z1121,Z1121⟩,⟨Z2310,Z6376,Z2310,Z2310⟩,⟨Z3649,(R Z7517 u88 88),Z3649,Z3649⟩,Z4935⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z5173,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u95 (R u87 Z1581 87) 95),Z5723,(R u95 (R u87 Z1581 87) 95),(R u95 (R u87 Z1581 87) 95)⟩,⟨Z2719,(R Z6763 u119 119),Z2719,Z2719⟩,Z3875⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5281,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1897,(R Z5839 u114 114),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6881 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨Z901,Z5394,Z901,Z901⟩,⟨(R u121 Z2128 121),(R Z6124 u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,Z7163,Z3427,Z3427⟩,(R (R (R Z4865 u12 12) u76 76) u106 106)⟩,⟨⟨Z1235,Z5518,Z1235,Z1235⟩,⟨(R u63 Z2418 63),(R (R Z6452 u85 85) u88 88),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3707,(R (R Z7581 u83 83) u88 88),Z3707,Z3707⟩,(R Z4973 u114 114)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5202 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z1694 65),(R Z5758 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2827 63),Z6802,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z652,Z5307,Z652,Z652⟩,⟨(R (R Z1948 u46 46) u54 54),Z5869,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R Z6900 u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z971,(R Z5433 u106 106),Z971,Z971⟩,⟨Z2217,Z6216,Z2217,Z2217⟩,⟨Z3505,Z7273,Z3505,Z3505⟩,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R u28 Z1299 28),(R Z5575 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2485,(R Z6520 u88 88),Z2485,Z2485⟩,⟨Z3756,(R (R Z7628 u52 52) u83 83),Z3756,Z3756⟩,Z5048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27039 ok27039)
