import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s25273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412670146501176623132) (lf 57349) (lf 57349)) (node (lf 6912663591) (lf 5682263784414951669772) (lf 6912663591) (lf 6912663591)) (node (lf 14966972615) (lf 7453367408067613327408) (lf 14966972615) (lf 14966972615)) (lf 3326221)) (node (node (lf 1138699) (lf 1116994970222805044) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 127552744783884) (lf 11879686289) (lf 11879686289)) (lf 66526963769417) (lf 3195205)) (node (node (lf 936845489248239752) (lf 9150485882748046737466) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1507504) (lf 7453340372176197894166) (lf 1507504) (lf 1507504)) (lf 127558718603460) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 9150612001129799385178) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933166964745) (lf 15569977376) (lf 48933166964745) (lf 48933166964745)) (lf 811059) (lf 900819985864507403))) (node (node (node (lf 1335429) (lf 918828887084269612) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 5682272791614206427148) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 127556637884486) (lf 123709085573321) (lf 123709085573321)) (lf 3293463)) (node (node (lf 95118293049477) (lf 116555346772020) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716796102272647188) (lf 738671705165398036) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1794205) (lf 3178833)) (node (node (lf 46732801122323) (lf 1116994970223198266) (lf 46732801122323) (lf 46732801122323)) (node (lf 8338874188302428700867) (lf 891797393312579610) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143297191) (lf 3375485)) (node (node (lf 2080595991) (lf 5682227753418909384712) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035209) (lf 7674737337554715590692) (lf 128107132035209) (lf 128107132035209)) (lf 8121147495) (lf 102263910383674))) (node (node (node (lf 4630585349) (lf 900814490588217388) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 747674506507845644) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 1044946176975650878) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 1187979) (lf 8264979114614571089974) (lf 1187979) (lf 1187979)) (node (lf 9076626847213796245654) (lf 1044931880505704468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018385) (lf 3440987)) (node (node (lf 1237139) (lf 9150611991234194735176) (lf 1237139) (lf 1237139)) (node (lf 125908377182403) (lf 936849887898239002) (lf 125908377182403) (lf 125908377182403)) (lf 59930565173291) (lf 837755301926486044)) (node (node (lf 1297089471455658000) (lf 747672310840082440) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 44535388921869) (lf 101166210547750) (lf 44535388921869) (lf 44535388921869)) (lf 16712122600) (lf 1026943869403299936))) (node (node (node (lf 13221798021) (lf 8412724198492798189612) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 1044928581433901068) (lf 3154468903) (lf 3154468903)) (node (lf 14967005383) (lf 127556637098054) (lf 14967005383) (lf 14967005383)) (lf 3522869)) (node (node (lf 1140957193) (lf 8412670160794827784246) (lf 1140957193) (lf 1140957193)) (node (lf 102816283967642) (lf 6051225692985136201750) (lf 102816283967642) (lf 102816283967642)) (lf 15504023779) (lf 3457381)) (node (node (lf 12349243528) (lf 1117004865827848268) (lf 12349243528) (lf 12349243528)) (node (lf 12027628456416746422278) (lf 909818389160312864) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16040902862) (lf 102263909990452)) (node (node (lf 3557072931) (lf 7453376393276635529224) (lf 3557072931) (lf 3557072931)) (node (lf 13758931085) (lf 1071971071664193574) (lf 13758931085) (lf 13758931085)) (lf 3350935) (lf 1116978477548339228)))) (node (node (node (node (lf 548869) (lf 8412697168098940895260) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 6272559594774731063308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523156041) (lf 8191264192615101841456) (lf 44535523156041) (lf 44535523156041)) (lf 3260687)) (node (node (lf 614411) (lf 1008916274136809524) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 7453160227091591118868) (lf 3959857203) (lf 3959857203)) (lf 1794139) (lf 3211591)) (node (node (lf 1812127763) (lf 8265096210403906191418) (lf 1812127763) (lf 1812127763)) (node (lf 6644342851) (lf 7674755344256643710998) (lf 6644342851) (lf 6644342851)) (lf 127558718357668) (lf 3424627)) (node (node (lf 15944730714125) (lf 9150612004428334268512) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852041) (lf 7453232293481722200100) (lf 48933703852041) (lf 48933703852041)) (lf 2023635) (lf 1008906381149601846))) (node (node (node (lf 1597575) (lf 1026915279751774252) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 6051225687487578062860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322191048) (lf 127556906319946) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244315)) (node (node (lf 7527046280383705464964) (lf 1035947767908483124) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 909808493555613716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1745101) (lf 3391829)) (node (node (lf 10182981046450943836164) (lf 9150503904843137646664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 46734412128323) (lf 127553683849242) (lf 46734412128323) (lf 46734412128323)) (lf 8781695141208057757862) (lf 3473789)) (node (node (lf 6375596055) (lf 666607513789169672) (lf 6375596055) (lf 6375596055)) (node (lf 1044949476249747592) (lf 130852890279972) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7986798647) (lf 1008916274136809483))) (node (node (node (lf 2483200005) (lf 8265060173910305767468) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 891789696731185164) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7674755369545411149892) (lf 14698569923) (lf 14698569923)) (lf 3457321)) (node (node (lf 1695889) (lf 8265042165009354391606) (lf 1695889) (lf 1695889)) (node (lf 16711622839) (lf 1044939577087213588) (lf 16711622839) (lf 16711622839)) (lf 1585320401457315920) (lf 3162463)) (node (node (lf 10671546515) (lf 8486457149184428113996) (lf 10671546515) (lf 10671546515)) (node (lf 125907571875973) (lf 8191210137324945391642) (lf 125907571875973) (lf 125907571875973)) (lf 1630362445917274154) (lf 94567328546860)) (node (node (lf 2886000675) (lf 828759097586614280) (lf 2886000675) (lf 2886000675)) (node (lf 59928551661581) (lf 7453340380972290916390) (lf 59928551661581) (lf 59928551661581)) (lf 25502318700) (lf 1117015861950873696))) (node (node (node (lf 319495) (lf 9150611975841031946284) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 882806691430170636) (lf 11879702695) (lf 11879702695)) (node (lf 14966907031) (lf 1071971074080112714) (lf 14966907031) (lf 14966907031)) (lf 3359035)) (node (node (lf 2214731785) (lf 8412697182392592056374) (lf 2214731785) (lf 2214731785)) (node (lf 11732412989545260630046) (lf 1044919786011836438) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15504007331) (lf 3408231)) (node (node (lf 85232590831888008332066826) (lf 9150566961834990714964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13490512067) (lf 909823886718533664) (lf 13490512067) (lf 13490512067)) (lf 131407076245678) (lf 119856096297012)) (node (node (lf 6778429477) (lf 7674755336560062316552) (lf 6778429477) (lf 6778429477)) (node (lf 5436465223) (lf 909828291207708714) (lf 5436465223) (lf 5436465223)) (lf 3547567) (lf 8264961085922410414108)))) (node (node (node (node (lf 286731) (lf 1008892085552283676) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 7231790286609372577804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 130857454403632) (lf 6510223439) (lf 6510223439)) (lf 3195157)) (node (node (lf 1663115) (lf 981896874993221684) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 6272586620770541846548) (lf 12282388643) (lf 12282388643)) (lf 1558297154224209946) (lf 3457353)) (node (node (lf 12013707411) (lf 8412697184591615311930) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 127553415872534) (lf 13624713411) (lf 13624713411)) (lf 131407277777095) (lf 3408249)) (node (node (lf 86322065875085) (lf 1117018059967381604) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595147973) (lf 1044928583044513828) (lf 128106595147973) (lf 128106595147973)) (lf 1728691) (lf 100064887128118))) (node (node (node (lf 1335443) (lf 8264961094718503436332) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 7010456379322219577356) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322158224) (lf 127557308973136) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391773)) (node (node (lf 253969) (lf 1035951066443415604) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 7674584206371291693076) (lf 105015777091751) (lf 105015777091751)) (lf 53332690034767) (lf 3539285)) (node (node (lf 954848892909928580) (lf 954873079279550536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042086981) (lf 7453223280784909303834) (lf 55531042086981) (lf 55531042086981)) (lf 136904835916005) (lf 3383707)) (node (node (lf 14966579355) (lf 7453178234893030866952) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 828759099599880230) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023655) (lf 1117004867103031372))) (node (node (node (lf 10000343173) (lf 8265096202707324796972) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 127552744325132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 999906875724726340) (lf 46734814781461) (lf 46734814781461)) (lf 3260715)) (node (node (lf 1302663) (lf 7822338321638029361206) (lf 1302663) (lf 1302663)) (node (lf 1414164371814629418) (lf 8191264177221939052564) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1859683) (lf 3342687)) (node (node (lf 12416376981) (lf 981896876067078220) (lf 12416376981) (lf 12416376981)) (node (lf 8412670172896167502018) (lf 7674755346455666966554) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315742797) (lf 954857688331354156)) (node (node (lf 15235063971) (lf 909828288926007304) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 891803991590617126) (lf 114912724082885) (lf 114912724082885)) (lf 25636356158) (lf 1117019160485757030))) (node (node (node (lf 1368199) (lf 918834384642424884) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 7453340366678639755276) (lf 12819226795) (lf 12819226795)) (node (lf 122059885166742) (lf 130857454616650) (lf 122059885166742) (lf 122059885166742)) (lf 3211583)) (node (node (lf 5436088337) (lf 1008906379203444790) (lf 5436088337) (lf 5436088337)) (node (lf 12819292319) (lf 7453232285785140805654) (lf 12819292319) (lf 12819292319)) (lf 59930162520101) (lf 3391851)) (node (node (lf 102814874558611) (lf 1026937270387376212) (lf 102814874558611) (lf 102814874558611)) (node (lf 15503843527) (lf 909831583300042784) (lf 15503843527) (lf 15503843527)) (lf 202317387923504) (lf 9060565044)) (node (node (lf 94569074278532) (lf 1071967771115995144) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 7674755355251759988778) (lf 6375989319) (lf 6375989319)) (lf 3227913) (lf 8264979100320919928860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913683316555804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 666609716570521612) (lf 3288637449) (lf 3288637449)) (node (lf 5436448785) (lf 936856486981271620) (lf 5436448785) (lf 5436448785)) (lf 3162391)) (node (node (lf 81000833945388945089052676) (lf 1117004865827602484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837769598262853778) (lf 7453178241490100633620) (lf 837769598262853778) (lf 837769598262853778)) (lf 999919527894007962) (lf 3391821)) (node (node (lf 14161240211) (lf 1008908578226700346) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 747682203089240090) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 3506553)) (node (node (lf 2214846491) (lf 909811794976522266) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147913) (lf 1044931881579446308) (lf 128106595147913) (lf 128106595147913)) (lf 958549) (lf 954865384912748602))) (node (node (node (lf 1089541) (lf 9150422824656682041388) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 693631314334793740) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 7453367415764194721854) (lf 5704933443) (lf 5704933443)) (lf 3211553)) (node (node (lf 385031) (lf 1117018059967332404) (lf 385031) (lf 385031)) (node (lf 105015642742935) (lf 7453250299084138692628) (lf 105015642742935) (lf 105015642742935)) (lf 15101321423) (lf 3277145)) (node (node (lf 1252030384766599174) (lf 8412724213885960978504) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 97926681115943860034904068) (lf 1044928582373425178) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 136355080093924) (lf 3506559)) (node (node (lf 1297054836638056464) (lf 1044925282630533128) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 981896882577490058) (lf 882806693175001126) (lf 981896882577490058) (lf 981896882577490058)) (lf 1693419988264583256) (lf 116557561544788))) (node (node (node (lf 11074117765) (lf 8265123224305089069100) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 828753600296828940) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 936857580050448454) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391797)) (node (node (lf 1695903) (lf 918834386655871030) (lf 1695903) (lf 1695903)) (node (lf 105015911211163) (lf 127553281654804) (lf 105015911211163) (lf 105015911211163)) (lf 6913024067) (lf 3514795)) (node (node (lf 10067542152) (lf 1026932872340865100) (lf 10067542152) (lf 10067542152)) (node (lf 8412670172895966150788) (lf 1044949473094664218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 892973) (lf 1116987274916986924)) (node (node (lf 12013887651) (lf 7305793433487435923464) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 1044946175365038118) (lf 112713566560397) (lf 112713566560397)) (lf 3227907) (lf 136348770959466))) (node (node (node (lf 9731907717) (lf 1035927976698888244) (lf 9731907717) (lf 9731907717)) (node (lf 16040583343) (lf 7674755338759085572108) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568218308758) (lf 127558247759960) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3350935)) (node (node (lf 14026940557) (lf 9150620988537844842550) (lf 14026940557) (lf 14026940557)) (node (lf 12752191664) (lf 7453277321781414592534) (lf 12752191664) (lf 12752191664)) (lf 13134604257418382180388) (lf 3375473)) (node (node (lf 6862900449933387776138) (lf 1117009263874359380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 48933166964805) (lf 127556636950560) (lf 48933166964805) (lf 48933166964805)) (lf 974947) (lf 136348770959412)) (node (node (lf 1026915284114751620) (lf 127552476348424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 1071967773397696554) (lf 16040730831) (lf 16040730831)) (lf 3195149) (lf 900805694495195164))))) (node (node (node (node (node (lf 90117) (lf 954848890023739420) (lf 90117) (lf 90117)) (node (lf 30239724199971) (lf 666609712812425228) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714439) (lf 7453376415266868084784) (lf 16040714439) (lf 16040714439)) (lf 3162383)) (node (node (lf 106507) (lf 918844280247222324) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 130857454108684) (lf 97318457409680) (lf 97318457409680)) (lf 1549291054346960968) (lf 3227973)) (node (node (lf 1204243) (lf 8265060181606887161914) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 8191210135125922136086) (lf 1597507) (lf 1597507)) (lf 127558718603428) (lf 3506545)) (node (node (lf 1286173) (lf 9150621008329054142554) (lf 1286173) (lf 1286173)) (node (lf 48933703852101) (lf 127558247759904) (lf 48933703852101) (lf 48933703852101)) (lf 679987) (lf 918834388870463542))) (node (node (node (lf 1597573) (lf 954857684640104492) (lf 1597573) (lf 1597573)) (node (lf 32438613270563) (lf 675616912067182604) (lf 32438613270563) (lf 32438613270563)) (node (lf 123709085556937) (lf 936859785516154954) (lf 123709085556937) (lf 123709085556937)) (lf 3326231)) (node (node (lf 112711552835717) (lf 1117009263874179124) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 765693303332274196) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1843413) (lf 3244369)) (node (node (lf 46732801187861) (lf 7822338331533634011208) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 909811792090497050) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 3391869)) (node (node (lf 4228112411) (lf 630578716770140168) (lf 4228112411) (lf 4228112411)) (node (lf 936859236700815496) (lf 891802892078989348) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147447) (lf 1116994971498381370))) (node (node (node (lf 1409392645) (lf 9150485875051465343020) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 765688905285763084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 7674737355146901635140) (lf 1794259) (lf 1794259)) (lf 3260711)) (node (node (lf 1187975) (lf 9150422830154240180278) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651826838) (lf 909828289731313684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018337) (lf 3473755)) (node (node (lf 12282224791) (lf 1117002666804592712) (lf 12282224791) (lf 12282224791)) (node (lf 125907840344261) (lf 127555698114586) (lf 125907840344261) (lf 125907840344261)) (lf 58830516477995) (lf 85769020735499)) (node (node (lf 1335331) (lf 1044926382142177288) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 999900283486847014) (lf 42336231399437) (lf 42336231399437)) (lf 16712122552) (lf 1035951068658057312))) (node (node (node (lf 1105927) (lf 1008900881645305900) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 7453277316283856453644) (lf 4228243499) (lf 4228243499)) (node (lf 14967005335) (lf 130857454583878) (lf 14967005335) (lf 14967005335)) (lf 3359031)) (node (node (lf 2214731789) (lf 954863183674900534) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 7010456384819777716246) (lf 1564735) (lf 1564735)) (lf 15369789635) (lf 3506533)) (node (node (lf 1269787) (lf 8412697198885266473044) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 91265370996768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040902830) (lf 112159514787892)) (node (node (lf 3557138469) (lf 7674737322161552801800) (lf 3557138469) (lf 3557138469)) (node (lf 936861435992506508) (lf 130857454321702) (lf 936861435992506508) (lf 936861435992506508)) (lf 3416479) (lf 7379517370382741323804)))) (node (node (node (node (lf 155655) (lf 981870487788011548) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 6493920523659648335884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412365) (lf 1044946176036126768) (lf 53331750412365) (lf 53331750412365)) (lf 3293455)) (node (node (lf 1155211) (lf 109958276907060) (lf 1155211) (lf 1155211)) (node (lf 3557187603) (lf 1044917586854330388) (lf 3557187603) (lf 3557187603)) (lf 52232909840411) (lf 3227975)) (node (node (lf 5570256915) (lf 954865382698156090) (lf 5570256915) (lf 5570256915)) (node (lf 5033746499) (lf 1044946174291296278) (lf 5033746499) (lf 5033746499)) (lf 1892455) (lf 3473779)) (node (node (lf 18143888187405) (lf 9150621011627589025888) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101460473106039095364) (lf 7674593222366639472676) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2023603) (lf 1008906381418037302))) (node (node (node (lf 1204363) (lf 94565113954348) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 6125012663782550487052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8265082710607389065360) (lf 130855441203274) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277083)) (node (node (lf 7527046286980976582794) (lf 119853881704500) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544503578646) (lf 936830091722489876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1745053) (lf 3424597)) (node (node (lf 14295408787) (lf 8043735289215570313288) (lf 14295408787) (lf 14295408787)) (node (lf 46734412161093) (lf 130852218732570) (lf 46734412161093) (lf 46734412161093)) (lf 9076843046387410583718) (lf 3506557)) (node (node (lf 6375858207) (lf 7453151213295266594824) (lf 6375858207) (lf 6375858207)) (node (lf 1044949476249731208) (lf 130857454305316) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16712130791) (lf 1008918476045942860))) (node (node (node (lf 4630683653) (lf 918828889097732140) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 909804095509102604) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1044946177378304068) (lf 14698569875) (lf 14698569875)) (lf 3162411)) (node (node (lf 1302667) (lf 8486403093894271664182) (lf 1302667) (lf 1302667)) (node (lf 2039993) (lf 7674728321559367811092) (lf 2039993) (lf 2039993)) (lf 1585320401457250336) (lf 3211615)) (node (node (lf 12282159251) (lf 954875278302806092) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 7453367395972985421850) (lf 125908377247941) (lf 125908377247941)) (lf 13355929156955920744490) (lf 819749699509993516)) (node (node (lf 11208532131) (lf 7453277314084833198088) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386436) (lf 7453367402570055188518) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 25636552798) (lf 1117015860944044043))) (node (node (node (lf 581639) (lf 9150620983040286703660) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 909828289194442764) (lf 12819243183) (lf 12819243183)) (node (lf 16577716375) (lf 999910174259609674) (lf 16577716375) (lf 16577716375)) (lf 3391803)) (node (node (lf 3288473609) (lf 9150566945342316298294) (lf 3288473609) (lf 3288473609)) (node (lf 12819325111) (lf 909809593067241494) (lf 12819325111) (lf 12819325111)) (lf 1035953273856082082) (lf 3424615)) (node (node (lf 85232590957989897477251082) (lf 8412724220483030745172) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13893181639) (lf 104465953177632) (lf 13893181639) (lf 13893181639)) (lf 131407076245678) (lf 123154362794036)) (node (node (lf 55528894341157) (lf 909801897425715208) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 127555698245674) (lf 6376005711) (lf 6376005711)) (lf 3383707) (lf 8486322014807327686684)))) (node (node (node (node (lf 548875) (lf 9150593952646429409308) (lf 548875) (lf 548875)) (node (lf 3288653861) (lf 7305577262904345001996) (lf 3288653861) (lf 3288653861)) (node (lf 53331750395977) (lf 909831590682116158) (lf 53331750395977) (lf 53331750395977)) (lf 3227925)) (node (node (lf 1155085) (lf 1008918473160097844) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 6493947549655459119124) (lf 12282388627) (lf 12282388627)) (lf 1558295504352788506) (lf 3162443)) (node (node (lf 14161191059) (lf 9150566947541339553850) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 1044957169407737878) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 3424633)) (node (node (lf 10537361549) (lf 1117019159479009382) (lf 10537361549) (lf 10537361549)) (node (lf 110514274869385) (lf 828759099465662500) (lf 110514274869385) (lf 110514274869385)) (lf 135255098540210) (lf 1116992772206690358))) (node (node (node (lf 1597587) (lf 8412535047308448284716) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 7305604284502109274124) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229187940496) (lf 15570763864) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3440925)) (node (node (lf 385041) (lf 123152416636980) (lf 385041) (lf 385041)) (node (lf 101717107859607) (lf 828753600833699860) (lf 101717107859607) (lf 101717107859607)) (lf 6510338139) (lf 3178841)) (node (node (lf 1237015) (lf 9150539933640156676168) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 828753601236353050) (lf 46734412128261) (lf 46734412128261)) (lf 128108608659657) (lf 3408255)) (node (node (lf 12819095703) (lf 909801896485847048) (lf 12819095703) (lf 12819095703)) (node (lf 8043708269824413548682) (lf 7453277330577507614758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781943) (lf 1008922873824018516))) (node (node (node (lf 11074084997) (lf 8412670155297269645356) (lf 11074084997) (lf 11074084997)) (node (lf 96768634470540) (lf 7453223273088327909388) (lf 96768634470540) (lf 96768634470540)) (node (lf 48933972254741) (lf 127556502880324) (lf 48933972254741) (lf 48933972254741)) (lf 3309867)) (node (node (lf 1433735) (lf 8043699250522946633782) (lf 1433735) (lf 1433735)) (node (lf 1414164371814629402) (lf 1044946174157078548) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6913040483) (lf 3408225)) (node (node (lf 12416376969) (lf 9150566957436944203852) (lf 12416376969) (lf 12416376969)) (node (lf 7822338331541218279556) (lf 909811793030365210) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315742765) (lf 981879286095626284)) (node (node (lf 11476983971) (lf 101164197281800) (lf 11476983971) (lf 11476983971)) (node (lf 14027432139) (lf 7674755353052736733222) (lf 14027432139) (lf 14027432139)) (lf 3162371) (lf 1117019159478976523))) (node (node (node (lf 1630343) (lf 954863182198259764) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 7453367388276404027404) (lf 16040452267) (lf 16040452267)) (node (lf 135254830104726) (lf 127557308186704) (lf 135254830104726) (lf 135254830104726)) (lf 3244351)) (node (node (lf 5436219409) (lf 9150593966940080570422) (lf 5436219409) (lf 5436219409)) (node (lf 105015911309471) (lf 747680007421476886) (lf 105015911309471) (lf 105015911309471)) (lf 13134604257418382426180) (lf 3441003)) (node (node (lf 120409073885339) (lf 9150611997831264501844) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486430125394151096454) (lf 127556100014112) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 202317387923504) (lf 9329000500)) (node (node (lf 125355869642914) (lf 936823495189987336) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 909820589123387434) (lf 14027448523) (lf 14027448523)) (lf 3260681) (lf 837755299711893532)))) (node (node (node (node (lf 1106053) (lf 9150620974244193681436) (lf 1106053) (lf 1106053)) (node (lf 162730942447652) (lf 8191020978444014092300) (lf 162730942447652) (lf 162730942447652)) (node (lf 6510223433) (lf 107764488273988) (lf 6510223433) (lf 6510223433)) (lf 3211543)) (node (node (lf 81000834017446539126980612) (lf 981901273039798324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 7674539170375017906196) (lf 29140480991253) (lf 29140480991253)) (lf 1843419) (lf 3440973)) (node (node (lf 7748434236364146507923) (lf 9150593969139103825978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235342531) (lf 765696601867157530) (lf 15235342531) (lf 15235342531)) (lf 131407143526567) (lf 3539321)) (node (node (lf 2214846487) (lf 15973417077) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035269) (lf 909828290805055524) (lf 128107132035269) (lf 128107132035269)) (lf 958517) (lf 981886982677020730))) (node (node (node (lf 872488965) (lf 7527172396562072010796) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1044919785340747788) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 7453376422963449479230) (lf 5704933395) (lf 5704933395)) (lf 3244321)) (node (node (lf 647199) (lf 126450951569460) (lf 647199) (lf 647199)) (node (lf 7010591510958326464662) (lf 765693306419363860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321375) (lf 3342681)) (node (node (lf 1252030385236402182) (lf 1008916274808094792) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 117111478853827) (lf 7453277323980437848090) (lf 117111478853827) (lf 117111478853827)) (lf 136355080093896) (lf 3539327)) (node (node (lf 10625756950164884652048) (lf 828753600028393480) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 981897982089117834) (lf 891813892429758502) (lf 981897982089117834) (lf 981897982089117834)) (lf 206716307161204) (lf 1117009264881107028))) (node (node (node (lf 13221601413) (lf 8412697176895033917484) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 7453232280287582666764) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 8191291226307494019142) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3424565)) (node (node (lf 1695919) (lf 9150503894947532996662) (lf 1695919) (lf 1695919)) (node (lf 104466155454634) (lf 1071978767037743124) (lf 104466155454634) (lf 104466155454634)) (lf 6913024035) (lf 3375461)) (node (node (lf 12349259924) (lf 9150611993433217990732) (lf 12349259924) (lf 12349259924)) (node (lf 8412670172896167501956) (lf 127553684307994) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7315693645) (lf 100064618266676)) (node (node (lf 15235113123) (lf 7674728314962298044424) (lf 15235113123) (lf 15235113123)) (node (lf 14027432133) (lf 1071967773129261094) (lf 14027432133) (lf 14027432133)) (lf 3252619) (lf 774704904928591900))) (node (node (node (lf 13490004101) (lf 100062672109620) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 909804096448970764) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 15973810264) (lf 53332287332425) (lf 53332287332425)) (lf 3547567)) (node (node (lf 11879456905) (lf 1116992771199942710) (lf 11879456905) (lf 11879456905)) (node (lf 1556664) (lf 1044931880639922198) (lf 1556664) (lf 1556664)) (lf 128108474425541) (lf 3408241)) (node (node (lf 8043492070650799079562) (lf 8486511200076538052698) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 40136939708425) (lf 936859778536783904) (lf 40136939708425) (lf 40136939708425)) (lf 974931) (lf 837769595577647158)) (node (node (lf 125355869642884) (lf 130851011231752) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 909828291610361904) (lf 13893198023) (lf 13893198023)) (lf 3244301) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 155653) (lf 9150539909450900865052) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 6051198665889813790732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 7674755358550294872112) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 221195) (lf 954873077803057204) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 5682272796012252938260) (lf 1466419) (lf 1466419)) (lf 1549304248956297288) (lf 3342661)) (node (node (lf 1543675923) (lf 918836585679126586) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 1044942875756363798) (lf 4765294659) (lf 4765294659)) (lf 1044961022799544484) (lf 3359091)) (node (node (lf 18143888236565) (lf 1117012562409242714) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120437257) (lf 15973810208) (lf 44535120437257) (lf 44535120437257)) (lf 13651122103079349665842) (lf 954863185889493046))) (node (node (node (lf 1204359) (lf 981879282806980652) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 7453160222693544607756) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556881) (lf 111063023157322) (lf 123709085556881) (lf 123709085556881)) (lf 3162395)) (node (node (lf 6346382602072256233604) (lf 1008926169741606964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 101165002129428) (lf 1499191) (lf 1499191)) (lf 1843405) (lf 3260753)) (node (node (lf 46732801122309) (lf 8265060189303468556360) (lf 46732801122309) (lf 46732801122309)) (node (lf 46734143692867) (lf 936833390257373210) (lf 46734143692867) (lf 46734143692867)) (lf 9076870068535266394310) (lf 3416479)) (node (node (lf 6375596059) (lf 7453115184498247565320) (lf 6375596059) (lf 6375596059)) (node (lf 8560226109437932765320) (lf 936838888352776228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 974951) (lf 918844280247222279))) (node (node (node (lf 2483134469) (lf 7822338316140471222316) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 101164465258508) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 891820484265033796) (lf 1728707) (lf 1728707)) (lf 3309863)) (node (node (lf 1302673) (lf 7527172402059630149686) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 127555698065428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332689952801) (lf 3490139)) (node (node (lf 1302679) (lf 8043735291414593568844) (lf 1302679) (lf 1302679)) (node (lf 125908377215173) (lf 130854232997914) (lf 125908377215173) (lf 125908377215173)) (lf 1630362445917470794) (lf 85771235967004)) (node (node (lf 2617548835) (lf 1071947979906400264) (lf 2617548835) (lf 2617548835)) (node (lf 59928551710733) (lf 127555698212902) (lf 59928551710733) (lf 59928551710733)) (lf 136905708339384) (lf 123154362876000))) (node (node (node (lf 73735) (lf 9150593961442522431532) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1044931879968833548) (lf 4228243495) (lf 4228243495)) (node (lf 14161600663) (lf 8191291228506517274698) (lf 14161600663) (lf 14161600663)) (lf 3424567)) (node (node (lf 3288473613) (lf 9150539923744552026166) (lf 3288473613) (lf 3288473613)) (node (lf 4228341815) (lf 7453178242589612261398) (lf 4228341815) (lf 4228341815)) (lf 15369789603) (lf 3539301)) (node (node (lf 50031738724379) (lf 8486484175180238897236) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736546106405347334) (lf 130853024088096) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 131407076245678) (lf 116557292929076)) (node (node (lf 6778363941) (lf 891787498916200456) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 7453277332776530870314) (lf 1695823) (lf 1695823)) (lf 3449251) (lf 7527091322972686172188)))) (node (node (node (node (lf 286727) (lf 9150566931048665137180) (lf 286727) (lf 286727)) (node (lf 1035927981061849222) (lf 828743704692031500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465229) (lf 1071967773800349744) (lf 5436465229) (lf 5436465229)) (lf 3326223)) (node (node (lf 1269899) (lf 1117002666804314164) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 6051225691885624573972) (lf 3959873587) (lf 3959873587)) (lf 1558297154224275530) (lf 3260743)) (node (node (lf 10134659219) (lf 9150539925943575281722) (lf 10134659219) (lf 10134659219)) (node (lf 97322144410151951708749891) (lf 1071967772055519254) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1612353544697692198) (lf 3252619)) (node (node (lf 1279039888305635348) (lf 1117015860944126048) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12101460473106039078920) (lf 1044926384021225508) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1859795) (lf 1035927978913873974))) (node (node (node (lf 1335435) (lf 1116987273641361452) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 6272586616372495335436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 941365585509941392) (lf 114361558040656) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293467)) (node (node (lf 7527046286980775231620) (lf 1117012562409111604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512780695877238806) (lf 81369766297620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1679517) (lf 3473749)) (node (node (lf 14295474325) (lf 8265096218100487585864) (lf 14295474325) (lf 14295474325)) (node (lf 55530505183301) (lf 6125057707475405668378) (lf 55530505183301) (lf 55530505183301)) (lf 9076870068535266164902) (lf 3539325)) (node (node (lf 10671579287) (lf 7453160220494521352200) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 828755801064947750) (lf 1663051) (lf 1663051)) (lf 2040055) (lf 112157300195339))) (node (node (node (lf 4630814725) (lf 9150503889449974857772) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 936825693675978764) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 936856480538820676) (lf 1744981) (lf 1744981)) (lf 3195179)) (node (node (lf 1433739) (lf 900819988146356278) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 7674737328758622568468) (lf 1531963) (lf 1531963)) (lf 15101321425) (lf 3277151)) (node (node (lf 12282224791) (lf 9150539935839179931724) (lf 12282224791) (lf 12282224791)) (node (lf 125907840311429) (lf 7453376403172240179226) (lf 125907840311429) (lf 125907840311429)) (lf 893035) (lf 837764098019508268)) (node (node (lf 11476967587) (lf 1044931879700398088) (lf 11476967587) (lf 11476967587)) (node (lf 12249124496039062568972) (lf 7453376409769309945894) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 25636552766) (lf 1117018061242564708))) (node (node (node (lf 1122439) (lf 1116987273641803820) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 936849886958714892) (lf 16040468655) (lf 16040468655)) (node (lf 16577519767) (lf 127556905533514) (lf 16577519767) (lf 16577519767)) (lf 3440955)) (node (node (lf 5435957257) (lf 8412724203990356328502) (lf 5435957257) (lf 5435957257)) (node (lf 12819325103) (lf 7453223278585886048278) (lf 12819325103) (lf 12819325103)) (lf 1876069) (lf 3457383)) (node (node (lf 85232590957989897410068490) (lf 1008922871877861460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503794375) (lf 111063023042592) (lf 15503794375) (lf 15503794375)) (lf 24696946768) (lf 123154631229492)) (node (node (lf 125905692565667) (lf 8191264170624869285896) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 7453340383171314171946) (lf 5302214727) (lf 5302214727)) (lf 3178761) (lf 819740901202378780)))) (node (node (node (node (lf 286739) (lf 1026906484061798428) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 7453151215494289850380) (lf 2617548809) (lf 2617548809)) (node (lf 5436448841) (lf 127556101013566) (lf 5436448841) (lf 5436448841)) (lf 3277077)) (node (node (lf 42334217805837) (lf 1026932871938015284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 828747003763834900) (lf 12550824099) (lf 12550824099)) (lf 14967070875) (lf 3195211)) (node (node (lf 10403111059) (lf 8412724206189379584058) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 130857454190614) (lf 15235326147) (lf 15235326147)) (lf 135805324288199) (lf 3449251)) (node (node (lf 10537312397) (lf 909801899371872264) (lf 10537312397) (lf 10537312397)) (node (lf 128107132035271) (lf 7453277329477995986980) (lf 128107132035271) (lf 128107132035271)) (lf 991349) (lf 1116992772475125814))) (node (node (node (lf 1597603) (lf 9150404810258172526636) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 7453178237092054122508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 127558248497246) (lf 1728595) (lf 1728595)) (lf 3522845)) (node (node (lf 647185) (lf 1117015860944044084) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 7453232284685629177876) (lf 135802102669479) (lf 135802102669479)) (lf 12913153249393756454942) (lf 3211609)) (node (node (lf 10256632915856606773254) (lf 8265123239698251857992) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926090784102505085681668) (lf 7453232287984164061210) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136904835915977) (lf 3441023)) (node (node (lf 14966579351) (lf 828752500516749320) (lf 14966579351) (lf 14966579351)) (node (lf 927853687049044106) (lf 1044931881713664038) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023607) (lf 1035944471588290644))) (node (node (node (lf 13221568645) (lf 954857686116761644) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 7674584201973245181964) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544308436063486623812) (lf 130857454567492) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3457325)) (node (node (lf 1695879) (lf 8265060179407863906358) (lf 1695879) (lf 1695879)) (node (lf 1414162721943142426) (lf 1071967771921301524) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7181475939) (lf 3440993)) (node (node (lf 12416360585) (lf 1008918473831350348) (lf 12416360585) (lf 12416360585)) (node (lf 8412634141899923931268) (lf 1044946174559731738) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 893029) (lf 1008900883859898412)) (node (node (lf 12013854883) (lf 127555697967112) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 909818390100131878) (lf 114912724082829) (lf 114912724082829)) (lf 3187075) (lf 1117019160754192486))) (node (node (node (lf 1122313) (lf 981884780365135924) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 7453376395475658784780) (lf 12819226791) (lf 12819226791)) (node (lf 135254024700054) (lf 1044957173300052048) (lf 135254024700054) (lf 135254024700054)) (lf 3277119)) (node (node (lf 9731940489) (lf 1026920777712959542) (lf 9731940489) (lf 9731940489)) (node (lf 860289795624386718) (lf 7453250300183650320406) (lf 860289795624386718) (lf 860289795624386718)) (lf 13134604257418382426148) (lf 3457387)) (node (node (lf 102815008776339) (lf 1035944469642133588) (lf 102815008776339) (lf 102815008776339)) (node (lf 1646665) (lf 909834881834975264) (lf 1646665) (lf 1646665)) (lf 974965) (lf 136348502523956)) (node (node (lf 1026915284114751620) (lf 1044949471886704648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 8191264189316566958122) (lf 14027448519) (lf 14027448519)) (lf 3326217) (lf 9150422815860589019164)))) (node (node (node (node (lf 1138821) (lf 1116978477548781596) (lf 1138821) (lf 1138821)) (node (lf 162730942447624) (lf 1044916486805815308) (lf 162730942447624) (lf 162730942447624)) (node (lf 101553310987325458780586000) (lf 127556503666756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927)) (node (node (lf 81000834017453136398098442) (lf 1008922871206674484) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387172460461703204) (lf 693635712381304852) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1794261) (lf 3457357)) (node (node (lf 1220629) (lf 9150611983537613340730) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 101165404782618) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 3187075)) (node (node (lf 4228128799) (lf 127557308424272) (lf 4228128799) (lf 4228128799)) (node (lf 114912455598217) (lf 127555698196516) (lf 114912455598217) (lf 114912455598217)) (lf 2023543) (lf 1008908580441292858))) (node (node (node (lf 1409359877) (lf 7822320301741961707564) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1071941383104970764) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 7674755366246876266558) (lf 1745107) (lf 1745107)) (lf 3277089)) (node (node (lf 647215) (lf 1117019159478976564) (lf 647215) (lf 647215)) (node (lf 9076653869361651925158) (lf 1044928581970771988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008928926708908190) (lf 3359067)) (node (node (lf 10256632915856606773254) (lf 9150593976835685220424) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907571876035) (lf 855785094605422618) (lf 125907571876035) (lf 125907571876035)) (lf 136355080077512) (lf 774704907143184412)) (node (node (lf 1297089471455674396) (lf 7305658325498614562824) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1679437) (lf 909828290939273254) (lf 1679437) (lf 1679437)) (lf 1693419988264583256) (lf 1117009265149542484))) (node (node (node (lf 11074183301) (lf 981879283881033772) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 7453250294686092181516) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 1044949476047454278) (lf 14295802005) (lf 14295802005)) (lf 3473717)) (node (node (lf 7600842271574581133446) (lf 8043735279319965663286) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104466155454618) (lf 130857454174228) (lf 104466155454618) (lf 104466155454618)) (lf 7181459523) (lf 3391845)) (node (node (lf 101165137297544) (lf 1035940071595622476) (lf 101165137297544) (lf 101165137297544)) (node (lf 1630279) (lf 909817289648668704) (lf 1630279) (lf 1630279)) (lf 7315693613) (lf 100064886702132)) (node (node (lf 8338730055520019054755) (lf 882780299661443080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 936839987864404006) (lf 114912724033677) (lf 114912724033677)) (lf 3260675) (lf 9150359765465805717532))) (node (node (node (lf 13490069641) (lf 1116992771199516724) (lf 13490069641) (lf 13490069641)) (node (lf 401453) (lf 1044946173620207628) (lf 401453) (lf 401453)) (lf 66526963769429) (lf 3457347)) (node (node (lf 14026940553) (lf 7822320309438543102010) (lf 14026940553) (lf 14026940553)) (node (lf 1556656) (lf 909828289865531414) (lf 1556656) (lf 1556656)) (lf 125909316706469) (lf 3441009)) (node (node (lf 8043618172539944263818) (lf 1008926170412744794) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 48933703852103) (lf 127556905418784) (lf 48933703852103) (lf 48933703852103)) (lf 974899) (lf 900819985864507399)) (node (node (lf 3691372583) (lf 130857454075912) (lf 3691372583) (lf 3691372583)) (node (lf 14966972619) (lf 127555698294832) (lf 14966972619) (lf 14966972619)) (lf 3260685) (lf 918820093004709916))))) (node (node (node (node (node (lf 286725) (lf 8265123215508996046876) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 6124985642184786214924) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 909823887658270768) (lf 1712209) (lf 1712209)) (lf 3244303)) (node (node (lf 352267) (lf 981894675969933364) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 675621310113693716) (lf 3691421747) (lf 3691421747)) (lf 12691900407449987481672) (lf 3162439)) (node (node (lf 1812111379) (lf 9150503897146556252218) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 1044943975268007958) (lf 5033730115) (lf 5033730115)) (lf 125909249589412) (lf 3391859)) (node (node (lf 18143888236557) (lf 1026943867457142880) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166948361) (lf 828753601907441700) (lf 48933166948361) (lf 48933166948361)) (lf 2023651) (lf 981884783653765174))) (node (node (node (lf 1335431) (lf 1008900880973856812) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1044917586317459468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085524113) (lf 999910180299456586) (lf 123709085524113) (lf 123709085524113)) (lf 3195163)) (node (node (lf 7526974222789667537028) (lf 1026940568519524404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 855765297221861396) (lf 34638307581975) (lf 34638307581975)) (lf 1843357) (lf 3342673)) (node (node (lf 10182836931262867980292) (lf 918844282260521032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55530236715075) (lf 84668301180954) (lf 55530236715075) (lf 55530236715075)) (lf 9076870068535266394278) (lf 3441021)) (node (node (lf 4228112407) (lf 5682263782215928414216) (lf 4228112407) (lf 4228112407)) (node (lf 1044945627757707400) (lf 1044949473765752868) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 974903) (lf 1008916276754251848))) (node (node (node (lf 4630618117) (lf 8043699245025388494892) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 855760899175350284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 8191246189211708604484) (lf 1728659) (lf 1728659)) (lf 3424553)) (node (node (lf 1433745) (lf 7822320307239519846454) (lf 1433745) (lf 1433745)) (node (lf 1515703) (lf 7453340371076686266388) (lf 1515703) (lf 1515703)) (lf 53332287299617) (lf 3539291)) (node (node (lf 1499287) (lf 8265096220299510841420) (lf 1499287) (lf 1499287)) (node (lf 117111478853765) (lf 7453340374375221149722) (lf 117111478853765) (lf 117111478853765)) (lf 1630362445917470762) (lf 1116978478823964700)) (node (node (lf 2885984291) (lf 7453250292487068925960) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 130854233096230) (lf 44535388872717) (lf 44535388872717)) (lf 16712007864) (lf 1117015860944044039))) (node (node (node (lf 188423) (lf 1026915280154820652) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 855785093665898508) (lf 11879702699) (lf 11879702699)) (node (lf 16577716423) (lf 1044949476315889738) (lf 16577716423) (lf 16577716423)) (lf 3522871)) (node (node (lf 5435957261) (lf 8265123229802647207990) (lf 5435957261) (lf 5435957261)) (node (lf 4228309039) (lf 8191048005539336503318) (lf 4228309039) (lf 4228309039)) (lf 15504007363) (lf 3359079)) (node (node (lf 85231410240267290920763402) (lf 981901274113589332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 909820588183601184) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040706222) (lf 116557561364532)) (node (node (lf 3557072901) (lf 1044943974328483848) (lf 3557072901) (lf 3557072901)) (node (lf 5436465227) (lf 1044931881982099498) (lf 5436465227) (lf 5436465227)) (lf 3482023) (lf 8043600157037493141532)))) (node (node (node (node (lf 155659) (lf 8486511165991677591580) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 7010429357724455305228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412361) (lf 1044949474571059248) (lf 53331750412361) (lf 53331750412361)) (lf 3178773)) (node (node (lf 1400971) (lf 954875276826345524) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 6125012668180596998164) (lf 12550856883) (lf 12550856883)) (lf 1558297154224275482) (lf 3342663)) (node (node (lf 10403094675) (lf 8265123232001670463546) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1044949472826228758) (lf 13356277955) (lf 13356277955)) (lf 128108608643271) (lf 3375481)) (node (node (lf 1279038238836817932) (lf 9150621013826612281444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 114912455614661) (lf 7453250307880231714852) (lf 114912455614661) (lf 114912455614661)) (lf 1859763) (lf 1035927979182309430))) (node (node (node (lf 1597579) (lf 7379517379178834346028) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 828747003226963980) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229322190992) (lf 999913478834339920) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326235)) (node (node (lf 139275) (lf 1026943867054456884) (lf 139275) (lf 139275)) (node (lf 101717107957927) (lf 7453223277486374420500) (lf 101717107957927) (lf 101717107957927)) (lf 1826911) (lf 3490133)) (node (node (lf 14295408773) (lf 8412670170690432434248) (lf 14295408773) (lf 14295408773)) (node (lf 55531042054213) (lf 828752501724708890) (lf 55531042054213) (lf 55531042054213)) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 12819095707) (lf 693629111553441800) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 7453250308979743342630) (lf 58829979623499) (lf 58829979623499)) (lf 16712130743) (lf 112159515033676))) (node (node (node (lf 9463472261) (lf 8043735273822407524396) (lf 9463472261) (lf 9463472261)) (node (lf 96768634470564) (lf 76971719786508) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972369429) (lf 1044949475913236548) (lf 48933972369429) (lf 48933972369429)) (lf 3244331)) (node (node (lf 1695883) (lf 9150485880549023481910) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 7674755343157132083220) (lf 34638576050203) (lf 34638576050203)) (lf 15101313232) (lf 3318163)) (node (node (lf 10134659209) (lf 8486484170782192386124) (lf 10134659209) (lf 10134659209)) (node (lf 125908377182341) (lf 1044943975536443418) (lf 125908377182341) (lf 125908377182341)) (lf 7315742821) (lf 918828891312324652)) (node (node (lf 12013838499) (lf 891813890416492552) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531337228) (lf 7674737338654227218470) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 210014640521278) (lf 126450951569419))) (node (node (node (lf 1237127) (lf 900819985864507444) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 127555697999884) (lf 11745452199) (lf 11745452199)) (node (lf 135254830104774) (lf 130855440416842) (lf 135254830104774) (lf 135254830104774)) (lf 3506491)) (node (node (lf 3288604689) (lf 8486511180285328752694) (lf 3288604689) (lf 3288604689)) (node (lf 12819325087) (lf 828753600967917590) (lf 12819325087) (lf 12819325087)) (lf 59930162520133) (lf 3359083)) (node (node (lf 102815008792731) (lf 9150593983432754987092) (lf 102815008792731) (lf 102815008792731)) (node (lf 15503777987) (lf 15570763808) (lf 15503777987) (lf 15503777987)) (lf 24696946736) (lf 126453166161972)) (node (node (lf 125905692565637) (lf 1044946173351772168) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 7453367404769078444074) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 9150404801462079504412)))) (node (node (node (node (lf 548883) (lf 9150611967044938924060) (lf 548883) (lf 548883)) (node (lf 3288653833) (lf 7674512144379207122956) (lf 3288653833) (lf 3288653833)) (node (lf 6510223437) (lf 909834889216999492) (lf 6510223437) (lf 6510223437)) (lf 3326229)) (node (node (lf 80999653353768227677749252) (lf 112157300195380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 7010456383720266088468) (lf 12550824083) (lf 12550824083)) (lf 122610245001371) (lf 3342667)) (node (node (lf 12013756563) (lf 8486511182484352008250) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 738675003700281370) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 3473785)) (node (node (lf 86321998758028) (lf 936825696159399948) (lf 86321998758028) (lf 86321998758028)) (node (lf 114912455614601) (lf 7674638258362913259556) (lf 114912455614601) (lf 114912455614601)) (lf 958565) (lf 954865384644313146))) (node (node (node (lf 7158066364012550996100) (lf 8264979109117012951084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 7674539165976971395084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107603027) (lf 15973810360) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 385035) (lf 125351439925300) (lf 385035) (lf 385035)) (node (lf 100617327796375) (lf 7674593213570546450452) (lf 100617327796375) (lf 100617327796375)) (lf 15101321435) (lf 3227993)) (node (node (lf 1252017190627065862) (lf 9150566955237920948296) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97926681079912863791333380) (lf 7453250302382673575962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835899593) (lf 3473791)) (node (node (lf 14966841503) (lf 7453223270889304653832) (lf 14966841503) (lf 14966841503)) (node (lf 981897982156300426) (lf 855785095410728998) (lf 981897982156300426) (lf 981897982156300426)) (lf 2039929) (lf 116555346771979))) (node (node (node (lf 10000375941) (lf 9150539918246993887276) (lf 10000375941) (lf 10000375941)) (node (lf 96768634421388) (lf 1044925282898968588) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308436063486623764) (lf 1044946177512521798) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3375413)) (node (node (lf 1433759) (lf 8412634131997808754742) (lf 1433759) (lf 1433759)) (node (lf 105015911276715) (lf 1044949472692011028) (lf 105015911276715) (lf 105015911276715)) (lf 7181492323) (lf 3490145)) (node (node (lf 101165137297544) (lf 9150593979034708475980) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412670170696942895236) (lf 1071967772323954714) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 893005) (lf 94567328989228)) (node (node (lf 15235080355) (lf 7453340364479616499720) (lf 15235080355) (lf 15235080355)) (node (lf 13758980293) (lf 8191264187117543702566) (lf 13758980293) (lf 13758980293)) (lf 3195139) (lf 136347495776267))) (node (node (node (lf 9740205138888510980100) (lf 1008906378532012084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 1044943974596919308) (lf 16040452263) (lf 16040452263)) (node (lf 135254830006422) (lf 130857454665808) (lf 135254830006422) (lf 135254830006422)) (lf 3309887)) (node (node (lf 11879456909) (lf 9150611981338590085174) (lf 11879456909) (lf 11879456909)) (node (lf 12819308721) (lf 1044928582104989718) (lf 12819308721) (lf 12819308721)) (lf 107598678076771388835266596) (lf 3285391)) (node (node (lf 120409073868947) (lf 9150621005030519259220) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 909835981346619424) (lf 44535120453701) (lf 44535120453701)) (lf 958563) (lf 136347495333899)) (node (node (lf 125355399856260) (lf 1071971069650927624) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 1044946175633473578) (lf 14966989007) (lf 14966989007)) (lf 3178765) (lf 7822320292945868685340)))) (node (node (node (node (lf 1204357) (lf 900814488306352172) (lf 1204357) (lf 1204357)) (node (lf 162730942431240) (lf 1071938084570038284) (lf 162730942431240) (lf 162730942431240)) (node (lf 123709085573325) (lf 909835988728627270) (lf 123709085573325) (lf 123709085573325)) (lf 3277079)) (node (node (lf 95118293082253) (lf 1026937269984591924) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460461703188) (lf 1071941383641841684) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1794253) (lf 3490125)) (node (node (lf 29139004465171) (lf 9150620990736868098106) (lf 29139004465171) (lf 29139004465171)) (node (lf 15235375299) (lf 855768595756744730) (lf 15235375299) (lf 15235375299)) (lf 135805726941351) (lf 3219847)) (node (node (lf 6375612447) (lf 5460866824533992112136) (lf 6375612447) (lf 6375612447)) (node (lf 128106595131529) (lf 7453340379872779288612) (lf 128106595131529) (lf 128106595131529)) (lf 991351) (lf 1035930177937129530))) (node (node (node (lf 2483101701) (lf 8265042159511796252716) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 738667307118886924) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 909831584239665214) (lf 14295916739) (lf 14295916739)) (lf 3326241)) (node (node (lf 81605370723245044590002182) (lf 136347495776308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925142) (lf 7453277320681902964756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843297) (lf 3391835)) (node (node (lf 12282159251) (lf 1026930673317609544) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311491) (lf 909828290133966874) (lf 125907840311491) (lf 125907840311491)) (lf 59930565173323) (lf 819740903416971292)) (node (node (lf 1297089471455674384) (lf 7453232278088559411208) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388921925) (lf 936849888703545382) (lf 44535388921925) (lf 44535388921925)) (lf 206716307144792) (lf 1117012563684425818))) (node (node (node (lf 13221666949) (lf 9150566939844758159404) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 765688908372852748) (lf 4228259887) (lf 4228259887)) (node (lf 117112082825364) (lf 999907975236354118) (lf 117112082825364) (lf 117112082825364)) (lf 3506485)) (node (node (lf 1187857) (lf 8265096208204882935862) (lf 1187857) (lf 1187857)) (node (lf 104466155389082) (lf 693636808134836246) (lf 104466155389082) (lf 104466155389082)) (lf 7181459491) (lf 3424613)) (node (node (lf 12349259912) (lf 9150621000632472748108) (lf 12349259912) (lf 12349259912)) (node (lf 56630151012419) (lf 101166210138144) (lf 56630151012419) (lf 56630151012419)) (lf 7315497005) (lf 102263641554996)) (node (node (lf 1351717) (lf 1044942874816839688) (lf 1351717) (lf 1351717)) (node (lf 14027432077) (lf 1044949473899970598) (lf 14027432077) (lf 14027432077)) (lf 3318163) (lf 981870486713958428))) (node (node (node (lf 900799099506311300) (lf 1008908577555300404) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702701) (lf 1044949472155140108) (lf 11879702701) (lf 11879702701)) (lf 66526426865737) (lf 3178821)) (node (node (lf 14027202705) (lf 8265042167208377647162) (lf 14027202705) (lf 14027202705)) (node (lf 12752191664) (lf 127555698081814) (lf 12752191664) (lf 12752191664)) (lf 128108474179749) (lf 3457393)) (node (node (lf 8043618171440365453450) (lf 9150593986731289870426) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453641) (lf 127557308121120) (lf 44535120453641) (lf 44535120453641)) (lf 811091) (lf 900819990092513334)) (node (node (lf 6912598055) (lf 5534689831825006821388) (lf 6912598055) (lf 6912598055)) (node (lf 16040714443) (lf 7453340386469849055280) (lf 16040714443) (lf 16040714443)) (lf 3293453) (lf 9150503880653881835548))))))
set_option maxRecDepth 524288 in
private def p25273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85c4eb4deb966a37a64d882171675379e1168d799af218aa6f2c2a715f2085c4d646778d9e19da6f1cbfb1a7f085c4e846978cf21a5a683c5f70c4b1c74312460381de022469f84c71a0e180a6f0c1050269377e2cf8ddd83d2324a1acc03506b1376e0e581f69bb3051423a4dd786da11d22b5c2730ad53756036805300fd374e200852e9b9304246e44dd18c1202fa69fc3e71a7d36460348d909b9f0e6403f4dcd81fe0fdc06e46158dee18526d9c3ff1b65372e043813c9b930a9c09a4dc78d0e17b22f0c065011217846d54dc5877a10b26e1cd7b037d370607f8dbc9b7f1a2434ac71f0d2936f6047826701b90ede04883b68d1701946de4607817e180c303871d0e1a17b43458dbd80ee00241b043bb81220eea6ddc07104d203726dcc385083936de0648db581b60a0a378c6f10e4a1ccc2e54db384ee159a6d8c22d002a059a6d7c03b013536ae1f38065061636aa6d6c0651b570dfc1b14da980ca0dfc1b24da784e6159a306c60d017d3696327870d0c3a04da6d1c239050504de03281369b4304340984d9f818a035c1414d9d8be21a8a6cdc603017d1c1e39287070b09366616782e881b3036406b85668bab019403b85d50bd9365e1ee842a9b2b144c2b54d9380ca04ea33ac6f70ce9364608481a1010e0b3c15381671b0a363e68f86289a130c141f48019017e34242eb4d8d8d9e194a341c70d0d051a3e33c868e9a5b34b405f4d8b839a07c2302c605017d362603280e1012e01dc6c3c5f10bf536160848134844f0b3c1134ced80e233b26c1c087044d360609a8d5d0455358e2ca8d629aff04740ac466b8e4a19aa6bec06501d2066c0dc81351af7347c31d4d798dee19426bbc6a70cf218026bac6530d9e17fa6b9c08b01ee09346994d71897a100423a4d6f849a0a0a6b6c269041135ae2dd8d698b921c4439287229acf1974324c7010c9135960a882fa99db09a46764d3d8b360a240f18d3c9ac7167c2dd4d61845233ee67d864e8d7f1c9435f4d5f826a357668f864e8e271c54389460b8c1602fa6adc2c705f51aa639286a89ab3166c144829e9aaf0a241694d5585120a726a9c1af05e9354614682e505a5353e1fc85668c23184438f85ee9a9b10142b34d4b87f203726a4c0f51a55351e0e581f09a8b08a405f8d090c99192e38e864a8c831c343204d438c7617c638685f09a83019c09b413d80ce04f269fc0f3017d34f614e8cd105a519a639886689a77036417a4d398b360a7466a85ba8bf31c7c2fc4c978b0a172464b87049a6f17ac2e74d3599121b6a699c059014934c638f864c9a5f06640c380bf013234b6301871d0bed34ae045804f0149178634780bf0bc21832694c607017d349e386868a9a4b0c2c1b34d2380a632a2690c09107e603722edc5db017d347e386861c8bb718743868606827b02fc30385db0c3a04f268ec05903e1346e38e861899ff019c67f4cf3817e33cc2f64d1984ea01c415882089a2f1bdc3154d15871e0d52689c1a10269344613a82c09a1f14cc0fb45d58baa186409b4d0d8e3e189a343c71d0d0d342e05f86070bb61a2c1b04d098e3e1812683c5d51a0b18dc0dd4d0381ba0f940dc80bf19e618da0bec08d02f9340617a826b060133fe0848cfd817e181c67dc5db0c3a04da321c61f0dee190a67cc6190e3a17b267bc63919631c7c3084645812232c22efc5df0c8933d639981fb8e4a1bc20f9c1f3004207ea679c71d0c0533c606280c705e933be038827519db072c1044ceb80e209d40e5820a8dff15bc2f3c5e70dfd33a62cf85cd1917322c2dc4ca180aa3282673c5a50e5f17342f5c72f0bd61c8639085c8830302340c04c8d8b3e3232333c481083633122f4c5e90ccd3346668866883af07540eb859299cb051c1604ce38b4216e2670c70f0bd61cbc66fc59f0b9d335638886598e4a1962265c5c9099633543914cdd8b5e0b242e14cdb83a200da2f1c6bf0bc61ccc66cc5a70b9d198e398866299af13243548cd58e4a1b4a669c72f19a31cc432b4cb3853e196e2e48cb30cb5333e2d682cb0b851c2638485848d571c543554ccd80ba07d2337c6c50db219ba35ec7310d7917962f28665055518ce3198ccb8e2a196a664c26f0469331e2e5856d0e5e1cc437c4cc58b7210ce26487130e2a1b52214c429019210ca661c1cf039a0b82660c2dd05c2023c0e68271046911de18b8476997f02441fd8317077532f606280c90979279e1be89e6997701cc2d8837280030024002800107d20df41b0813719731a3428ac6f70c3d143e1b9850f0a2a164a65bc0cf01aa00da27cc59709f232d62e486df19671c5439341d1839e07442c94cb187fa0eea657c5ad0b8132b620280dc9957161c2c684728d931c743644ca980da0e8403f4ca780da03ec03f4ca580da0e7c03f4ca384da15a223bc09107f60eca238c4770b1211c264fc0910622327a64ec3f51939328603680fd073a01fa64fc3d107e60eca64ec3970861326e1d78551091a32662e486bd192f1cc43904c958aa20ebc2a44c938b2a16ec27a87110dbb1c9436e4c91875e124a647c421084e0372646c5bb0b9a322e3878c898e621cba643c11902f532162c685890a56149413b82088b7b165424085be888316542d185bc887f10fc22080369907074c13782109903155c1e54c7f8402086a2dcc5950b7131f620a841b12ad) (q (ReplayFast.packedGroup 6 0x1b5c2644d2f82a62bd2692c69f0e4533ee21b832b08a932060c180a493cf16d416242c3820e18aa15dc2bb0b160b0a398c1991b911cb60d48cfa8e57098c6d2472981c634ba287c0730a1d17861f685e08c57098c3154227810e089a393c0ed1b711c961f78d248e3f020c6c4471d8336378238ac0731b9d04de0cd81368e1b0fa46d6470b810636ba384c05d03e11c061c489e680ef019403b44f78b2e13da0b3c08502cd026e041809a8453021c1144169810a05a20b6c08502d90d8e0358362812f020c04b436180d60d821b3c06b06cd0d96035836482d702140b5420580d2081209cc067027104ee033813a826b019c09a43b181120ec204cc08301310276041809c8def105c64042a18b360a8214fc59b053d0a8e2cd82a288b7166422d44598b32116222bc59908ad0a762cd829c845b021c11645bb8b2a16ea2dfc5950b7d11562cc84548457021c11544f38b2e13ca27ac59709e91bd638a87088dd71c5437546658e2a1992323c7150c8d1b7e38a86de8db31c9438546998e4a1a62318c7250c61176638685d88d6f1c3435b46138e1a184a349c71d1b35174e38e85d28cf71c7434946618cf6198231ac67b0c691b5e36c86d68d8b1b6436246af8db21aba34fc6d90d3d0c36380830c8ddf1c0437a46ed8e021bb234ec7010d391a4638086908dc31c0437045dd8e621772373c7310ddd1b4639886e68cf319e436846bb8cf21aea353c6790d4d1a1633c86848d9b1bdc36646b98dee1ae231ec6f70c79175e38f85d68d031c7c34045c98e5a1722391c72b0b911c2e39185c88e0b1ca42e4467d8e4e17222c2c70b0b0917763828584861b19f418640198bba00622ecc5d90031175e2eb80188ba7174c00c4df1859e068c13182e89a2704240338d129adb01c46b64d558b363552664c08f199137b60308ca4993b03f464e43b381220eca056c08b015902a604580a8841301c410443b581220ed21dcc091077108460388210841b01c4106420b80e2082a107c071041d08de0478236846b023c11a437380e60dca053c08b014d029604580a48157022c055407f80da01fa643c08d190d05ee046817a82f302340bc417f811a05fa691c053194d320e07e8d2297ff01c46414bdb84f2352a313c06d07ca037413c8bda817f02fc3138bc917fe37b46f1c15318251b3e11c81f08ca7021c52d8ab5047a041c0c4822b1af2059a313c0bf0c4e2cec5d98be5010a068c1678265039208b432986cf0c5a2fec5b48de302a22afa6f1c085020e06140b346278c4e378c6f7cdf1175d379e32e86558e0219526f1c627017e379c6f18de5842e26c26f1cde51bde05446f14def842e26aa6f3c25f137e2cd45b080eb03460b3c6e48ab502a22ef26f2c25f0392041c3158185042e26ca6e4c1851abf18240dc4627817e189c0a98bfa8c4f02fc3138d5f02a62fa26d8cdb1030e061450a4db1949606245544da5810e0b3c11686530d9e17fc3158005012d357e6af8d9982a62cfa6afc1c904be357c31581071ac3054c0a78ac29abf054c0a78d2b96da0614561462b810e068c1678de702cd189e0a98bbc8c13021c31e86390dee1c7c32886271b6102fe31580bf17922ffc5a38bed1602097404281c916e203bc3048a71047a061c11486530d9e17fc04b80431a3b2b1c0aa8c128c132d1c08481a1010a1824326c04f01ea186604582391a5612b40544609839209740348d60817f02fc59d8bb317ca2be404281a3059e0424034826503920a9c6af40bf817e182430c8b3715ea29740728b67030e068c6c28d7b0371186612f8087039218645728a2503460b3c072823d045a194c36785ff0c5a2bac0c38097000a059a30cc1c9010e097c0d382a70c3228d411e82291b32193a30fc64f0c3b1c3430e8d848c330a9c0d381c9010e01a412f82cf1be5182612f8baf166a2bc452d808703460b3c084823d0456194c367862d1bd6059a208c3f117a60e5c5e640bf9a3a193459b8af503460214034804f01ea097c0368d850c32187c38e86f70c6e18245b380ef017e06fc208807f17ee0e845f8464d8c9a2b946d280ef1645369615381a70392097c5918da51b331c346cc8b3e9b4b021c07a863b0c9e06e41148183047234aa6ccc0690c3a3784338c155153119360e4808704be068c167822d0c9e1934386871f0c3a18e43388da501de2bac1538d989b4b068c6c28afd15d606e40c28155151136160d180691b91347659a8d1d01de2d826c0c1091a67019c67d4d1d95e2042403381a3175e0b3c07a825f1a66060c68e4d3395e204240d182cf010e059c313871f0c7206e45b0462b9bde36046c28bb3175e26fc59a8af1010e0b3c0d181090c56059c5b08185156a369402b808704be08b411581c3038e08e40f88b889a3b33ec043808b045a08ac0e382391a662e22315c2cf010e097c31586f70ca208b411581c3038e08e468e8b889b0b37946c24de9820e2a226c2cd851bd136066f78d811bca2ecc5d789bf166a296c12f8087059e03ac01d823d0456194c36785ff012e37ae0c38b609b0337ac6f78085034636145d98baf137e2bc452d825f059e0194084823d1b0136160d1808500d209946c28be515f20b3c0e48df38212357e6af822c9b0b099403481a3010a37c416781c9045a193c386861d042e36144d64df1842e271a339cd1f0ce537be5e48bff1bdb) (ReplayFast.packedGroup 6 0x10c11486511a62363431e86050bfe06ec04e840b02aa2b3c5698a5381fa32a2313c25d0392084c602800503322f54529823d0c4d294e53e8a5302aa320c53c8039033228540258a73073e13fc53d800114ea0c3c5e584a906a9301607789ef134a29f45298bf5190629e40cc810914f6131c5bd81551b6206ea601c9a5135a010c0a889aa97eb054c5124bd581de269411e818717aa08a24f7c0ef030e185611e8dc88bab2c8c5ba8b6687bf17b468d8bd8801b2cd40068bae844702fc045861504462ecc59d8be5139601a40e48261010a2da40cc80e907be301407c8215172a302c4f785d515f201bc0d98151157e06146828bf50d2527be02c804118020f7427f839b06aa00d40fb45d5821203a40cc85d5010a066408489ef172a300c6034d058c6e06e2601c3870702300460180591bf10f7e07481991a0a2be40a88abf007a06141ef80770be618f46038d33898e06ea682c2610392042410a8b9518160f7c2ea8041180213fc0f982390c4d30260e881f68c873504321820493df0e541cd8c0318020c146a089e18a2a00624dbc3f508550f7e1c48c06844718546f78615181207241118213042e26dc4d8805916ea27840cac0f9032a0f7a4f0c25b136226ac0c280ef17aa381a192cb7b0371088e60481c900d2185411180c70192037c1098217136e26c44f489b313de066468289ab02a226b40848151135a016412d8d33045208e438489e10062060c1924d05833206144f0c25b010e06e431b869307d227844f88c4b8a2215a2568c6690e4127ae18783528c9b00d41aa422398120724034825b0c2a02fc1098217136e26c44f4805916ea0664079822313d5185607a804f15a219345d98b3b17ca01a40e4808516d2055455f8c07030a041c650807f18020e5c02584530c2a300a326cad1009e03d43268b3716ce06640aa815315722fcc57a8185020e2ddc03f4bef898606ec5bdcd7b1a812dde1ce8b7b17dd193612d8c0903922ddc591815502a62a643268ae5020a08a40cd8d3296ef30240e48069010e2b4402780f516ea328403f815507420e5c5698c6d1896315c0c28b76981b114c02586149813003459a4ad181ea01b404580bf15a22ecc59d8be5180a01a41308085181205545b48abf180e06640788d0498130fac5fa81b718112fd61f280dd04f23032568c0f500da022c05f8ad1175e2cdc5f8806904ba02140798bf502aa2d9c55c8bf3033234160c284c717f31a4c6824bf587d62fe40db8bf497f30f9406e827917f12b4602780f515a22cd45a88069039201fc0a98b2315ca066c32680f304b6021c1148d310c0a2d541f4839916992b4612d8087009e03d4036808b017e00345ba8069039203bc0aa815315a208a411c80a51b7312b40544ad18332193c3288d311a3e345c31e8ad10c093206229812898df330c0f84c6b8392096c31342238116021c11184c70c161a4c6c68637045206ec11c8c8098cb09e42b4422387ca0fac1f489ed13c227c40db807304452f560cc8b7d8ca619425bdc04b08a604a46dc860e95a306645688185020e06ec0b484b116f606dc63284c718d52dee1f280dd04f22dec2638c6e96f735045844ad187ca2b3c1f58ad115aa06dc1114b778096114c0838615860a04a430a801896eb00340e4825b042e2dd452589b316da08f407282291b1a17fc0aa8bd496eb085c10981c900d2096c04389b316ba2db45be80f5009e01fc0aa8153190637b41cc8aa915d62dec5ba8b77020e0684079804b1a11381e13e82289af3059c6bc822c9c0b031417a4e0383a207e26fbc403061e0dca6cbc30506c52f565258db117aa2aa25ecc1a117af04246a04bd58086025a5e6c5550db12f2e187839106ad1cc6350841c882332d427b422384f20372006c0bf16c210444df8bbd01de088c52d800d047a061c01d8151012e2bc42fd81091c09088e20889bf17b208645c480ef04b601645e6823904462ad43848031032a0c9609884a90159088e0328199010e0614083803d0e6206e4111863b0c6e174c2f88613060601dc0948375064a11345e58bd389fe0d5a5e6cbbd1712380c5e68ab502a22bc45ea81991bee17b431b81bb097e131c2618bd317ae03e41fb8e0700ee01045e5839b1b2d381e07c8375070e10ac1ee8bca979b2e247018bd5020e01640cc8e070c9608a40e18e0906ea0e1c1c08389179a2f2a704c03d020e01dc2f78cb103ee04a427f84531795381e01e85ed0c1e18dc03b812908f606ea701cbbd0306061455a815115e204245ea8df70bda380c00382290c9e381668f81369c07380c03b838917a5380e02c80f907bf0f7c053441188222ef2700c097000e08a2208c41102aa00326ffc1990bfa194e31e81b8801b096c0778a5b047a061c6e78199010e2ad432981070086025c2fd85f70bfa184c312864b0c7a04a40938169045206ec21b8d55001a195c3498dfd8d7a12c42464411811603d42084dfb89fe07ca5e6cbd3179a37e627f83dd061e0d526fbc1091a3604da6fac0f907ba02a26f9c30f06ad378620781ba9b9f01140e38dc9812e35d4114441181de066412d808702a62bc403381091b922e246ea841119f9372612d823b038e189e69982288823189c0db8bd707d6104218acd1f1a810c4e18a83130b2536e668d8d409b5f0aa46d6c6630cad36962f585ca9b3706241614d898e46))) (q (ReplayFast.packedGroup 6 0x8ac002810700ee28545548375013206ec1de8413097e10ac567410b82162e7c186cd73049a01646dc410b84c20724167822d0c9e194468f8d170c7a3614085830d0456041c1af82cf157e05445b6435f83722aa2186c1831ae62e6c5ae818502a22aba085caed1ae6060c186404984460034024810b06530bdc59f410b821603ec0b5410b821605ae17b89d0821709ac085816b02a60ca41af819916d90d7e13081c916da3414325835e8653054c120416b82d60bdc1208329036e2bf40848b6d184a2fbc613432984c205ac17b82410c4e01b4194801d005a09840e48b9b16da07c411c8b7d04510ca60b5826b06510c360dc8aea8483061c5b6410b84820c340d9806d04d609840e4808700d2022c0a980dd07ca2db40cc810b1ba2060c329424184820c3617b8a6a848305ac17b830d15fa022c036826b04c207240348329036e309c120835f9b4608a2194c261010e01a46818b6c861b0bdc0b582610392296c11c82290c9e347c5eb8afc84830424396416b83320684575410b80da021c0458d4901ba08e41f28d448093088c13081c9010e01a4006804901f603dc07f89b113ae26cc4d28af113d20b3c0c386091af208b436781bb000a34c42fb860508160262024c223001a042c5a389b10c3e012451a8b23033a266413081c9010e01a4153816b1532010c0c5871d020a186c3108515003217e46588d310bbe37447008099025208141208329087213641af830d0e090c963278d1f0275012630f8b2309620124598804f049a36e2024c2a70962060c1928261039201a438e8049020a186c6588d31024e078c11444b184c207246a482390452193c68f84b10c3f366457244b180d20a9c38e8325953205ae0aa8b3e8217088c13081c9010e01a42588af10c320c944ca89d713660b3c315872b0c1208b40858241037619446988d170c0a1c846fe816a864b187c6f18b0102122dc457883248c3f07246cd8d911669186604982610392061c6d889b316e20b3c116864f1a3e36140a78aea8963088c13081c9010e01a4006861f15e218644eb89a513660b3c6c8808b0c1208b44d681bb0ca234c40378d170c0a05ac1f284b113da06d406e826d13e1186611181c9161a088c5b08de316c22c0413081c915e2013c6c0861904512dd66dc8d4896c307243158d91020e2cd66b08a8902aa2bf2586ca710c5636440838a25029e285255acc13039218ac0838ac28c3f088c13081c9010e01a455a8af10c3e275c167822d1a6218141f2856713e1187e13081c90c3e2bc40c182610392021c0348d49047208a46988605039209840c18d49047208a43278d1f161a2dc40c28d1c961b0f946c28567161a054c6154ab584462ad4006461f8c3e29c2578c1a303322dc255ac261039209fc52d8a71134a187e6d882cf029e08b430f8a2494b7060c6a480a51366015c0c289aa844700345788222937f03fc2164223844626fc55a8a5b01c22ebc59a8bc904c60b3c5ba8abf16c12dd659a8ab51bd6296a55ac00d156a2bc617b8bbc956b2cd45d78b611792098c55a8223137e03a41678abe956b00345de82f7001a03dc0c18b3516c2061455a8057014a08e411189bf1ae62e245de8baf038e2f2413182270c9e347c5ba810915e12dd609b8af182a22bc2367c2cf04c61894325822b002a08b2115c2cf0346059a111cb35001a088c5de8a5b175e2dd41158155156908ae0c4810704c60b3c0d18d9b02ce070c0e3862d1712363402986cf0455088e0068b35175e2d845de822316eb0bdc5e44b6985de037259dc26b036e373257cc1b70ba92b4e263841c957f06646af4a7d860a0d82111c2cf04c606640278155156a041c0c28d790386071c5c4824d03e10036111800d17f529ee030835294f306cc0378bda94c706ec04c89ef8bf218e2006c223001a2fa2338c40518c9175613c8cac817f184c2fd400d84462cfc00681c904ba02fc11e82291b1a17fc328863d01ca021c034822316ea06640c389ef0376182c30a809d008e12fc1f283bd0816305c4e88c2301fa0e7421540bf84462cfc1118a6b001a088c69f86710baa00145ba800d044602fc4e5819901de021c12e8069184a31ac11c8d49030629e22eac04f01ea088c2ea804b00fe30a41cf8c168ce3088c53189cb044600345ba825d0ce2066408480bf01de021c0348c2514f32fbc6138cfd036e03d4036808b07ca037413c8c2a94c7013c07a8b75033203bc00681c9010e097403482230baa084c083807f173630a41d08ded0732308c60b8d09183d19c65ba800d0446060c0c28d490472175433889cb829e2bf2338c19904ba07246c082288bab2b0c111c2230baa2ecc59d8be514c609840e48b690332061c0718627172a19c44e5803b0c2a08e40f98c0b09fe3004603838700ee038c32985f28ce305545318b3b16d2061c0718abf0332041c6828d1b1a82054c57c4627847e373a30ac03b01c237222eac223017e00342ea86271bca097459b8a35039219c4077818b00861852313c2170c4d29d614482d08c4f189c4e38d2f0c4e29744e38a750086055455c4a758212189c52e8187138e0664077806905c6084c5c78bf719062fc40aa8ab917e6131c0dd863b0c72184c68f8d0d024e1c740b382871aaa33441684a73878e0262313c1c903320214077825d00d2084c60280390c4e300c5fa823d030e) (q (ReplayFast.packedGroup 6 0xa723e9c6af0e451f3e3e78ccf0fa5271e2ca86d88a9315342a449bf8b6a0afa4d9c345136310f422f49ad895e172a4d5c34b0a0d19b63368ccb1ab126662da8147057d1f3e4cc85950112021c39086e70f9d269639484568f9f15243e749998a9a1f3a4cac2e305b91cb62da814708e51cae1a28500892312cc24847298d5e1c642dc4725886e1b0435584568dab1c442dc46d38da61b54354871d8e26115c2bd85b88e13139427180368d9f048c0c746538dde1c1216ac721051219a416a46518d3a1b0a327cd690b7118ae36087130b71124e21b84928c4f09c416c8d528c3f007c0f845858a1a1bb42c2461d837227bc04b461980b6029a30ac05d03ed182630a81a10c11185630a8ae303522d2230ac1a7034606ac5734609834a068c58144b18bf21a22207c0670e4a32e409a440b8316025a204c25f05d10ca612f860b0cee0ba218dcdc700ed0c6602780a6858709b41fc8564848b06b408a8178845b032406385668457025c4f781ba845303ec111c055194905ae07f8282815f13ac2c9404986360c642c9400d8092003405789c701d22d9a057c00d009202c406f8b6701c603c452e8bf1015e05545f440af96ce2cdc55c8107030a2fa4027815300fe2bd45bb8bf2801b012405780e101d2292c02480af01d2088c0068215048a2d72085c31306a502be02480af1362042c02780df164603c45a88ca916a9042e51a80e3164502be0248223001a02bc085816b0452269407189b284530554114416b821605ac0aa8b6d01e2308c0cac0570329042e08582f7045329ac0718b6c821705ac04581c9016202cc06f806d009e0bdc5b6807f04562cec08583a1184e2b0c11c81850452194431e81bd098631b2115cb6d01e2308a085c04f16e902be11580af04460124059822d02162742116c155182636444e5422b84460124057822b13a202cc30c8183029e1022115c0b302aa042e0a8840a815f088c0e480490166042c115822d015e2ad2116c22d020e18ac53880e316e108b655480e3142902be0e480af01be01a40a9804f00fe08b45638b71187e041c0788c3d19420e5c61c8c0d187508b60e48d911bd218aa115c9d7058626aa085c1c902160b3c116864f1a3e3614115832902a634aa204c1c90812102e0e489d7135a0b3c6c28d5d045910265358d49047208a43278c130c3a2bf2194c9ab030a26ca115caeb030a2a22085cac7030a2dc2024c00d009208ac085430d886e1232093ccc303ed042e0248be900922cdc5f681a304460994085808500d2003410a8b8f048a2974093830d065236140a88af4865300ec30d85150bf217cc6e8809900ee0f941de8375081226fc5f8430d830e2d9a093cb8f048a297459b81a304ca02140348ab903120c3407f8b6717e20ca409381bb098e2fca194c03b0e3e025c2078d2c861b2cdc5c7824514ba2ae40c4808516ce0c340dc81278312041c01d80850c7618e431b85f10c2617e4686869300ee049c094809902ce103c6aa855f06560f2c34f865e861b00ec38f809706ea17dc2fe86930c7a0f9420781bb17e212fc218424581ee0c32085c049001a042c115c2f717d1042e0068049138e088c5f68be9166e068c13d815502162ae452e81070086062419485f91962343411580970132049c0b3855f1aaa379c12243298c363614697422b808617e4658809703c6049a085c1551572041c0d180fb009e054c03f8af516ce36145f981851a362ddc31b8d3317e10126111800d0092042c194822b03320bdc5b6422b84c2072404380690456085417b8a6b173630a401d84b1019203fc5b68c23030e102c30a8c170472018427f81f5006a182469487290be20ef403b837506a918261f48c2b183e14442ffc39106e512c61358b6d030e368c30a440f881e1024531432587d61a4a115c0f704d6085417b8d6f1735042e0858b4704560674591422b8092042c0068223045628d401d8b4704c2021c0348b55064a031c06480ff16a212c403b85ed0d260fa45ab8c4b169912c65a8838916a50c965918b55042a2cc451a803b04c2072419280770bda17bc2f9864b0d0218f411482390372060c0c580951532017438481f3006213b427f81311696113419c4325967e2d5410a8b31096209840e4815115ca0a9c1928229047207cc27f8b4b070e2d4a258cb23146a00ec130808700d22a640c581b906ea18e431b85f90d2602641f283bd081210b45a8422b81ee08541868b3082170124111800d021603dc07f822b14e22dc461e8187081630e40e482610c2a08e43138b9f1bf63102205c03b070a0f1c1afc0770483361c04c422b95e209840e4808700d20b3c116864f0ca234c42f88d1f1a2e18f43028d85048208ac002810700ee0d7c205815116da3784611440b95d63784584435f9552378456742419b620904512818715d5042e57880490446085413081c9010e01a4006810b06be2e7c6208a7100762dc40c38615047207cc27f8c39037218ec31c86370be217e4349807701320f941ba8385077a10b461e435f801a088c0248215021609840e4808700d20b3c116864f0ca234c46c685f11a3e345c31e86050bfe36141f2835f08160904115800500ee0dd40a88a6b16da02640dd83bd082612fc2158c22848305441208a6a88170f945128aeb0076061c0dd8077013212fc2078375077a10ac584435f9b62) (ReplayFast.packedGroup 6 0x3340168209001a0f1414685a30e3a1d44254874f05562a3a38ec73d003a00b4046844d0ed21c7423e89a503e21d240b281230f322a4c1098a8c8e3b1d24091829f0cc21c6c2dc43c58e96168c25384ab0eaa1d4423e85b90e221aa4045808d032e128408e87bf0ea50036066802d04121d143a582f70e3a003439e84ad0e9e0aae2a88756801b0244045808f011a060c1558769093a12a43a9874f02ca154451083c500191c763a280cd05ee00b4104874b051a1c7439e82ab023a165433e8ccb053e1d2238ec08b011a129c25581970eaa1d4408e871c8e8b1d143c887858a9a1e0e2cf8a8e8e8b168c3b080cd005a082417b808b011a1e0c0cb82ab0e891e0e2d187850ed212a43c147458e8a1e1e2a68a8e8f0b168c25687838f5e2a3a155c7850f060b3c15547618116023c129474d8dc219723a0ca850e9a1d8411282cb09321dec56f87410b460334045808f005a023410485bb0e2e192451681df04a609ec17b821b0f060aac1538787030a06245114761859612643bd811d15761c4432c876115c30a1c14f4adf945a077c5b0811d0ec20a1c15086610e362aee2d185ba954f16c46eb4aa3850e34e2518caa1030e2812510ca2114560a9c51842ab8116023415587828f1f168c2d0878e952f196c6aa4a918b462a3e2ca8d6a950f1c4c2dd4a858472290e06680cb01820a0c17a82fc8f0b023c3c28a43030e06245514a438f0a022c0478a09030a290a38ec59508fa1c8c33e86af0e3928f61d785448f7f10dc22b4787950a27fc0c38a86893308943d187950f0e2a3c3a381650f7e12743de8779051a02440468123053e195c644844309320b9451e4a8f8f2a0a34045808d095612b43de8599032e1ebc08e8cb30ef1291e22b829f0d63198435847878f0e291c69e87788f0f291c3ca80cd005a023454782090f0e078c3bc4a8f8472299e00e8a5f805a07c2523c795051a1d643bc859b145a077c14e8661148d28b6045808f04a91e1e59682a715c10aae3cc82a7150a2b7c0c58a20844b0334065822505561e1c17a8a2c948f1f642a685c8945b28b45208747011602345338b3c945b0b2c5168746947b12bc66c4a2d82a21e0a3ccc08b011a2c64547818b14551e1e3cc82ab0f0d1e6e38285e70ad91bfe37f87048f0f333c17287948f0b022c047808d145a2c6c0c58a908e7f1bbc2a342ab8f320894155873f019e03342b38785011a1e1c54f815116891e1e046808b147a062c59547858f320894155873f05c605946b287870f361e123c3c2e50f0d1e6e24d849d05ca1e6a51dc4e10b25274600e878b805a07da39fc2e50e7d1db63298546855708943cc81330f161cfc2d1828d05561db42dd478b8196033417a878a8f5f15342ab87ae934b1d4c24d87548f1735943c147858116023c1678a5f03122aea3c1c08b0f062d4c5538189148d1e0e045808d0f0517962f287348f072a5c58f476d8bd21c6a3b4c02b003a04c23b3c71908811d8e1448cb28e1712cc2474333807601dc6c3870a844b0ccc17d82250b2a12ac3cc81330116023417184ad094e065c08e84a10ec61e143c587830f0e10dc23e84570d5e27443c847638b2a26943b387630eda1da421b847d08ae1abc3b989d18aa21c8a4d2c5a3051a0a7c6d682aa8f371e1423e878a8667022c0468151032d08963cc84ab0306022c0468197023a05440a784ad094229043d887bf0f7a1de421b80910116023c6ac865f0d5e116419583330fb20ebc53589d117d2089438f479996ce05443cc8a410f451e6651d874116ce047425587990ef6168c25084a70f361e7421b847d13492d9e51d874116c3022c0468196946f062c0c28a3694a31bd439a4a3b8ef628ec52087a30b4604cc52882e30b761c3c33182ab050e1d825aec0cd01820a0a5abc5e70e091f4e3e98454955f16543274a5194760bea520c5ad0b8528ee51d82cb0f4528ee3bd85a30ec20a1c0a88153019a0074016808d041228ec5208b55024606243cc89af163226c410a8b17155e2ca2520c761011600740168a031346290409182150f3228fc5288aaf136128ee3b08a3b030a2d5251dc76101160074016808d16aa048c0c58799145626844d8821514522abc51d4b55853e198438d85ba952f2a5c0c58a3096a706140c38a0e949f06245274a6794ce061c5b54b5184de074c1054b4d99f204d25a5c269168d02a602d80a89693154c67341d983b2076c2c9460b810e096c3054b478396082a59fc0ff085d17fe18785fe967702241f78692966f09940d58d28966b16942e64b3198360e146164b2384ce0a0a586c55514492c2621b848e95d701bc5754b0389aa13da580c3c1077e284257ecd6908812bd62b78af18bce1c5a576c30b07da0e0418dc31b06c12bae039847095cf00ec1e0809895cb08f404b8d751b052b8e1f38ab4958f012c6404ac3811e09c406e4abf84ea0822308c38708a6184403b4ab9820a042450046118c2204a255ac06719f92abe27f81f6862b068418a862902cd2aa603080369533036c064820b004201fa4f4c3fb13d1176e0cd85db02752a262a38a7185c6088416d4a5d8d8a1ce436186ef0a8a296e2bc85ca94970bac14782da946b09ac17a4a2589a613d24f8c50d0da21b6a4f7c537195d27b62cc870493d30c5c1b9435b8b361c121a8c35100460d6a4ebc7050bce15ca4e5c2870cc2)))) (q (q (ReplayFast.packedGroup 6 0x9246604029805227d438089f8805300a45be47498e9215ba2eac06d01ea17525fbc04f07421e8a18cc0f5063107d612484ff039a07d25fac59306262fce27480369767167c5d94bf188fa2aba5f6c307077e0ec25f4c2e105e92a562888a9497cb074c66447bb87fa1eea2b1c5b10a4915862b080db0ac52f6e2e687350cca1bac15485810a1927c626989f116192f5e6c7816c97ab0a1c64b4b7596ea16ea5e9c0d501a6159a5e7c43708a92f2621a84549767322c2e54acb80862b2a5d7c49702f52e7e0cd8b9e8c17360c6c6860a974b062c30ec0e30c3928e60c5818514712e8e037807308e203540688ba1893a12f25cfc0ef1569080e0218083020a066c5a280e30bf617dc68f85d90d26080c09a4b9b83362e560828d40972706a46a04b8987a2327c5bbc49d06a52d9e0d48134967b17e404b4027967a009a5a2c18b1689175e04381c90bad2d160718098967b01b40378d7e959b184c3144a478096291a565c18b14c52ac61e18098817f010c07180be88f316c423c4a498486026a3b5c4e10a010f6e33082a2804f009c2578aea80530e041bf8c72804f0dd43c880270ed60f6c1bf837b070200a462884cd18990f6e3c880270ed60dd403983db14920e1c1c4802918852926039837518b20e140148c4487b71dac0138791099a0dd40398c5f070e0e2462383db18b51dae013879106ea01cc036876b149227944f1838300522762524c06d06ea29244f9837700522772524c06d06ea0df41bc802913b526f66708d62805300a400d845d094a0d4a3d9c4a3026112de25b817a8ed7009c2668aea8c2b066c0df43db8052006c1ed845d06a514b60f4876a804f2d9c013852d168a1f241ba80d5018601b43d9847f0c2a26f44ee8377167926f62968b450f921ecc23f832316ee16fa30ac52d168a1f243d9847f004e0dd406a80c306fe185455880d5018601c4524843115962f7230ac37b06fe0dd406a80c308623132013c52d168a1f241ba80d5018601cc036802716ce1ecc23f89e5188a0e1456640278a5a1e4430a8b67080e2d143e4807300da009c3d9847f171226f230ac79101aa030c1ba84310c292e3e2be829e96cf14b45a287c916ce1dac2da8d630f121c4432c8ae08c2b01cc038806d004e2f3c30a89e29713279430acb7d0c2a08545c449bd80e601c45e889bd179d2e265d1838917412df662e838918c12dde38886a908b52dd62ee870e96e31a3469385151a52003c6a0452d897e14b259ec43113e527de26a854f09e914b6296837501aa030c21889f69633138428149cd8b1a161c23a49c3939a270a4fbc41b168a0354069806d13e62c642b489f6964314f429d8ab789c2141a3ddc497097914b63dd838106f62adc296841b06ea03540618071004e10c45ee8c4d0c2a2b2e10a8ba48c2b13fc30a47bb968a2b2c240847b0f762d9c3ba859d0b6a1e4c5708b3d0cad2b2e20d837515952c66240847b0f7616c45b34acb81aa030c0398acc956f106c55b8aca959b10c462c4acb86ea035406180730862317255bc38108360dd406a80c3156310c4639452d88360dd406a80c3156210c456b45298a5a161c2944ab188360dd406a80c300e62ac42188acc9563106c1ba837b16322b2c5588b450a792ac60388ab709fe08545584433886616fa524c02900362f4a05fc18b017d28ce5198b2103122922519c18b030a28ca5b6c59f0b95176e15382650bb526be18583b09353068467f49a78e22268e32c829c934326844d4899f030e269a4d0c9a1134606244d749a1831606144d040bf813202fc0944b6b808201dc19b86810bdd1dfe100877e8b8b17b43438360896312c404c45af8b5e0b242e249bd80e601c4036837d071226f25b0c0d501a201cc0378b6096cf01cc037843d08e92d8623a844309792d4e3c482010f852d1657580d501a201cc03784bd0b5a110c23a4b3d9912172a4e6c21313992cb60828ab496571ac46ac4b1f842e08545c94b1b89c214aa58cc0d5018610c2345c5f30d1a0dfc3454409833a1022572c5b500912b7e14782dc948f039c0d28189091629cc6838a46954b0c141bc8360952f32dc1b94a9588060dca549c517168d2a161ec8a5d86220eca523c107031205a2510c1d7041118b6167823d0c5a059c0028015144118b63168d171b1a17f41138007012d288e245816c9443096c57249a5892e11da3eac26104091e8e07a807e8f431c1437785448f331bbc361479180de01b40ac477b80e2082c01680dc8edf157c1e54769887a1d762da859289e7135427947578b6a11ca3aac57b0afa291a378c54d09661d542bf857b0de215123aac4b30a9a297424644518afe114427b471d89c21c723a9c55f012a1d46382869d079d1236259848c8def349437b474f89ae15123a5c33d069200da37fc05b0159192613d859b0dfd170e2cd8a968acb26ec5dc837b17750f1600683c50b8616b41e2c0cd078a290c00680cf0116023c2b2825304aa09ec0ef80cd005a082432487d50f2a08045e346498f1e16ec38887170cb219246aa875d18fe1dba3a4c6df0df91d16270836d0a550f163bd87a10a9a0f1454887a28e8319f4665829c8e7b2fac537823d17f91c7629985008b0b08042c24499882a15b21e2c00d14810b2e64485cc85571b6438885be844b2a9454a81871419003611282cb09322a143a087450e96) (q (ReplayFast.packedGroup 6 0x398a422c8450abe154442a48459296154c422488f8b3625bc72e8ca8905732645844233895608cc62d84ad111e340c656882a910f0ebc695482b90420a3c39186d90d8a1c44443882b1159221e410870b1bd6058c1918e4b1982141a415c891110e0cac67187d31cca22a2410c8211c7220aa681c8931112229473089e7865637aa447c4ab111e226c45083af1a7108ce2568e5f04651dbe4ab8e4912fe32444c64435858e39aa119c4ab1cda0a3c3b7843517ca279c6fe8021006a08cc1a98d0293cf0a3c16c814713cd10d6712859b0e461b1414782e105b6058c171870b12a624dc727832b08f628ec21a87d28edf38944ab893d131a0cac3b74e6d9c4a166c4b4896f1c5b25e4716894c9cd7292c5f28e1f85d6387a734c4371921399e010803506a5399621a8a3a9cc70aac2408923125638b44984e5f895a397a385c4370e15398673085510aa62122730c9550abe218a72fc59b109632a272ec9470aa225b272dc53b0a0139662b08c369caf078c3a04a4f8a9a293a72ac5b1097a1184202852e9ca70a5416d4bdb8b4e2f6a728c8f308f6233a727c59b130a217c5a489829c9b169c2e64e4b8b1e13946fe4e4992fe10dc4b74e4788b225ba62dcc5b111a22d423d88a298b7391c62d84811109391e444847f1139391646f847f119131e66398b81098a31e2721ce3305b5390620b841b110538fe26b85469c7b105c2b64e3b8b2a0aaa71cc55f112d38de16e82df011e38ca71ac08d011e0b7a3b7c76f12fd38ce14a8297006d32ce2cd8cb29c63099c11a4e2f825233dc0dd4e2d875e1232715c29509ca164a3b7c59b12ae21943b7893c9c530ebc3784e2789ae2a2459a4e259c4a15442a9884c9c4b21b42af89609c4715ec1718547091e37961108de4909715344254e218bd62db270fc5b50579387670e848e8edf1c141d7869d082a1dba70ec16305b9386e0f1829c99bf0ebc64a85790a8a0884171857f05be058c648454b95ea358a246c7210d7a1c1437784b3092212340b1857f0af6152c69b822119bd15e62a285790b99386609183da9c2f12041554e1591f6384e0f18db08c9f168c3274e118b3632a2707c86710c6261c0f589a38b3e268a706c3110771212e2ab85591095219e2ac855510cd268e6b18c930e2216044d14e0b8d8a156c3914e09896634da703c1eb139538065f282da9bfb0b8416e82710469337e17182de8e9f1d3c4c5499599be058c4ca49cb8b36272a6fdc74f19ea2cd2681cd03046937e62cd86d89bdf1d3c67a8d3c840701a41014bd589aa16645ea88309a0713946814de78cc2379a5f8c59f17e137ae21b87d28dab0a1c38386d49bd30794649445188a2325a6ebc47d1bad379e2be829c9bcb058c16f4de3804235b26f0c6d10e1d20a62a7855310511d363a682a29baf167c3274a3b8b6a28ea3e9c5990fa5269e4d384409b9f29c42e64dc98b62371e1b6846e9b7316842dd4db1850e0a721edc3db0b9120862a985511041272e4e585c89b5b0a3c17582dc9b3311f4372c12308ad016602c80a68dc71b8c37286610d5e36641504da384f6093a3aac47d08af1d5422b4d9b8e46196c14f86af1b33160c22c4d918aa2153c4ad4d8f83be0a726a3c59f1a8d31ae0918c6b08b1193e2cd864e9b1b0c5c1fd83b4996b13542a78cb509e9269e14389a68f4313542a787a09b0f13846c2c5b10b2513ce37986df09e536062ca8597117135fe59085089af703f403f4d798aaa0aaa543ca870de535d62d8846e9adf16c42974b7589ae16845ba47638b361d8a6b5c6af0dc533566ac8cd51ac534e644d8d39114118ae2cf847d0c5634aa6b2c447006d358623e847f1275357e2c6858708dd35761a1871c9aa706b408a817a9a8f11f432744578b721c4432c86a908ad2e3e36c867d0e22332c5c785ba9a8b2b8447d476b8a621daa69fc16305c61bd414282dc9a7b16942e54d398de22272697cb0d0ade084c2864d2d8b5a11ba695c4370919349601b82971a3b111c2c94b31931a12cc4c249d39662274a684c02303ed341e140825699c333842dc4d03839a141a67fc0d3006d33f61a1850699cf1bbc39b85cc99a30d34664c1ef0a0d32b62ca8599114532a636c87111ac5329616382ba991b11ec23e8940991711ec23e89428ca715242a686529903074c137823698ff043c0984c6d839a07da22bc45718d7160c14f4c5f8aaa264262dc47b08fa2232316c25f0c5908ae071822a97df067c5f74acb81c62b2a345c0ed0d152cde0348b3698a303a40dd440f8352103a2f0c0ed0bc1175604585d49493011452445d780d2175a511c1a5144529ce0738a72862b042418a440b8086102a113c263044d1c7e01d871e9897165464641f580c207d25f6c3e717d91eee0d887ba988f06c45d74b4580862d12581c54f160531062a6874e8e2b03ec38a47a3809e1e8a61fc59105c130f6202827301b930ee20b84c898730b6417e4c2d83960822615c089010e152215ec28f0579309e34f8702984b07942ae8a24983f09a41074c1b8062007c0fb46078c0e000c009831a9827072c1064c0d8ae62bc42df4c0b8b220b02603c5ed00ed30160298d46980703e4055456b87fe15aa600c405036e12f23eac1c90fa92fee02e8130964f15342ab855512b1293e2ac8854947328e45278b2696fb03fc26745258b661384292470185c2) (ReplayFast.packedGroup 6 0x208e26a854f1bd11d3e3a0859710d611f4411855d198212ac3a748238956208a660c54f19ae2092435c7410b2e35e242ec59f19c1209625584a10e82167c412885d08fa345c435485d8e8212842cb8cc110ba15741554cc18e8232d62cb854f0555209625088ab09aa20942ae859f1bd121ae43589669397165c155486b89aa37723a0c4ab057911460308e02857b0af46678167131225cc4c888690aa6128465a8980857b333c15e88b5131a13546bb859709423924390867d0dce1bd447982338466292a15ecccf1aee272c2cb8451105a21b426a82bd051e20d4250885f086e1bd466042bd999e21b4250885f086e12cc3a081630e161b0436186c50dde1ce4713886b0dea20d417582c70b660af237ac2870b4e1bd23a0cdad05ba20d417182870b4e294466c4451939611441478285199e35dc2cb8741199e35dc2cb88bf10fa13542d384a1115a10dc37a8cc18d821bcc39a8cc088a3272c6678d770b2e1284228898509661b6439087330d7a1c2c0b18dad05ba23ec1718cd888a3333c6bb84511496088439f445189aa333c6bb85971bae07ac2e487210e0a198435e86e10e7e088466f88eb050e169c22882a08e7f165c39f4dd7999e35dc43e88ad0966375c0b1870b0d8a1ce44264dd789661354170822119e935de2ae854f10d9178e25985e30e1533d64268cf50a8d272e66789791a2e25bc4e58cd712d1272e66788a302e6215c0f589791a2e165c39089cb0dce239414782e10442326a6b8cd77083935a62c785629a8f1af45844d398cf617da279c4f31935182e12d860a8dab168c36a4b039606114c1514d178aba153c42a4d038d62116236dc6db16051ab62cd86ac85970b2c37c4cfb83ca30fa15ec28f1c020af2674c535195d338e64d8cf50ba1296e52d854699bf12cc16d82e105c6058c69b857b8af6123a65ac4b30b321b6465a873314b5335e2cb86d90e421ccc35e86e7198312cc26a85d11c46172a65ac4b30db21c8439986bd0dce1744385854719530b8c6f248678a9a219a64dc4d50a8d1cfe38284d50e7d326626b87998b520804286449389261e642a2474183d61d0264bc4ab10a90f2e1d783ca8db71af436d4c3f8b2e32d25f2cd7108e52db620a83ca969309dc5104b218a0201840f84167999e059a543c5a1150e310257ec44506d20c82544c3fd076d279e13e856e935b0c8c5904965888a164a495c3f3076d239e658868891bb07ec6448e2691531af4247488f8656104c23d8cd7179d221e3a5850090e72f9415882da82cf12840b3484d8b4e172a422c5a71b491f1e36c87330ba10bce1fe83b4846708842a34167895a12ac0b3823310420bcc448889b114a22b423e8417091a22a427085330b620db4295856317ca09dc2b3853309c20db42b184050b621f1c1718ce8891b15b45788ce285e708cc17988bf095a22641d788b509562084656848c8fa7138444742f3895a08cc2558cad05e6208426e474f9a8e2282179c8b31126208439187210d8a32243738cde846712b40b382331c4a0bcc4a9874f12fd1f1e42282da8edf158c3b3c27704111d3e42f859b0e0a179c20b827d0ae11ca61b683a889bf0a1c65942f389be1f1c21b859b1c4a1c8464487230d8a1d3c3948e250e461b143858163110e213414782dd05e60b845f28e4b1c4a1c8437387670b6a257c2c98e5510e51d3e2558e250e421b9c39186c512ae1dbc1d78c9b02c61d3c25788728f8f38942cd867d19961c8464487230d8a2634436870b0966058c70a886d051e0b7417185cf0afa386a394c8870f8d137e2558e6c846712b40b3823310961ca426f87d2909f073471847d38956212c2cd867d19961c843738c89109e259c3e98e1311b91f4e2cf859b051e1d9c4b2814706da26b423847298b36216433e8ccb0e421b9c644897d0e52384c47347298b360a3c3b3897b028e1f4a119c4ad0466137c394450589c2141244ec2c71331223e1b6856290e7392c299836d0b6214ac2378be5187d21162c8846e8fa70db423884af16d91d9e5a484d715111ca67308e108d5b0a1c72b4233846612ac2cd884509bb1c8464484418b3e1ca2119c4ab108a166c4a387230e421b1464486e70956337c4b64167895a059c41084ab18b608cc26e84411132223445188ad117e10dc1d786ac8883059c25684ab046613744108c5b195a11043b38afd10e91d9e4108cad0fa61d9c57e886e8ecf10dc19586ad179e0ebc357876710f51f4e4108afd10e11f2e13382fc8883059c25684ab0466208462d8cad1ad2110443944dd98b6224c4448877116a227426e88a482cf08cc25681668d3b1a7422a46ad8656104c22a83cb0d3b1a7435644dd8656168c26e41678956223c0b3859b09be38942e487210cc21b9c3e5893711d6261442f895308f60cac20982870fa61d442bf829d047e151a3e5c59b0e42322439186c50f8e1f2c23d89e68f97221c4a147c791b6169c394c4b30b95137e4258dd682cf12ac44781831cc2059a26ec729179d059e2cd82cd0e461a7c35786c5125623cc4ab893d0f961f1c724897f131a1dbc143832b0b4e326c64b83af079a391c0d284df09ba010c09081671a2e0062495c59b0e421b9c64487230d8a24ac23f8d61124a337c49a492b8b361c8c357864f11aa232467d88e6911f166c4478845193224ac70b8968993321142cd8e2d0b36))) (q (q (ReplayFast.packedGroup 6 0x9bc10447b586fa2b4a3d3c31105e51e7e156879f00ce27821acc14702bd07e6030835903f11e7e15482ad034e35022e7ca510b9d1e5e1fe83b28f2716442c584728f2312d40b48d0d0d950be62e682e305f11e3617882fe8f131bb439b477f888e11d2294c4d50dc21bbc29484f48cdf018465a448f8cde123a2f2c5a70bca3362026cd911322156c4b04019860e013400c477583ae08323b2c5170bfd1d7e01e8107030a03a40b48d5b00ed1d6e0d48b948e770fc4552473587d22a9237bc3ed06160d82369c107033205a21afc38707860d7a308c4c3033e3142305c115188d17a605380230769132e01e861089930c141bc80d588a60cd2069c417099503462ab86f680e3048c57040639a8601da013cba30b6a16b403180d501a22bac25784bd004e1d6c3ba876508fa162c037806d004a006c42e82e305ca0564069875e804f03540688aeb097a12bc2d885b50b16018c037806d004a006c03880270f1a1ed423e885d05c60b940ac879f01a7325c0984027804e2bac25785b50b3a162c039806f00da009400d8159023a04c40c180d308fa1b4c2dc873509921c4420386a908b60c8c1d1877e81a726f466a82e3192e1e5a038c7910b5a16d43c982870b621f4457584af0b3a009400d813103060804038860b055a17a439d8d3c80e30354069807100da15a44e2460b804e035406980710c1615a45b2473580e201bc0368af313822d8c305c0e9033606e431d85f11a3e01dc0028d408a6b2bc42dd452d8b1e161c16045299492077c110824e80c72f4c03142f984f60be2031c0630f92009c3d3852913de1f02294c0270f4e14a43e185a50a6a2cd4171860b16a614b44f8460b80e201bc16482ba8a6b134c2aa87330e6a1cdc36e86eb0bce34ba294c07300e214d4294406399261f0c2d085bb0e1e322438b85e70dda1c440fd807100de34f459a81ab05c635bc03182e5194a1e22031c0630f8a16842a68c4109ae151c2b6854b07de14340e4860a9adf09f42ac854a992701cc0388c931add182e079860a9927167c01387a700e201cc29485330f82155403684d11926152c10c82131389381e1a2871c9937148445449f18b4a27c2345c3e90d1529262a78c9a8bab06dc2ea40e581ca2922205c0e3081536062cd8d808bb701a42ed4329833a0ca25b8c06716e1380e1c2804100ed0c6e345837f0a2a04dc00b8005063509fe140827f01b938060918d589beb017c1a946338c6635626b0cd61126212044b64deb8a9a155c4b04de984ae095413f82369bcb12cc66c4ddf84920bdc16f4d0794960bac12482fc813f027c68349a391c2268a6eec13f0581375e2c889be9af316242c5811a8c5b03943164cff819a33fa6bbc58f0b0e0afa6adcd0d0bdd34de21b8458960716cc29548539606214a68ec4e503da140a0b8c03702e238da68bc141023525962da896499f72e74537823f17d533962d88d1c99c3023404782e0996b024465a4cdf836e0b723aec4430eb93306030850094e7011c5394b218b1e073c590461f8062187a65ac311006d23f647e88ff08fe242247ec47d11f932b66a0800f0d252fce1388236863b0c741d94b039c8a120458144258b22163c2124bd58b3632b25b0cb6115d52dd60a38861137e2da613a820a963f10041b94b03918e232423e88ce936b066c55a4833906626d458f8b868437078c10d48fd890223f24e5c1e31aa927260db8470934716d468e483d907e11f441e48e1852223824cac05b1be923a6421886508f6215a453c59516e920ce453883291c30a4c01b442b87ee10aa454c2770415229e10c82131375227e4ea8bfd042e2f12435c74b10c716d422382930b2521862da8ce485ab166c16a48539ca22392419cbb1163e2722303c06b0c0d20a63328734822704440898592904711141904741882a1b6a36fc4b3111d1b6e2ab89d68dab051c23a462b8aae2a3a2a1c5571c7514fe1768b688a4f16c429344dd8db63242212c3211c65107e1758d5a857b2bd42df42ab91521c820f5c425083e03720b3c1eb02ce0aac4c388610aa6333c3c18988855707ac6678167057a2644155847d086b12ac4b842ab82ce07ac15e8ccf1322165443382aa857b12ac0b382bd10ce0a3c14287410b2a07ac250843508fa13744b144358a7e1b5425984370b3e16542dc862b0e221c3c0fd87071912150c52d42bd895610d425087410b2a07ac0b382bd08fa258c42984b30aa6388215ec5950a7e1b7c2a9882910a60af441946df8966167c36a843713291b5644f864f11c114fe42d855311d2193c45342bd886e18ac29f86d483d7218c0f588b3199e26340b38e0e83d712ac411886b057a218c0f5828f0942153c36f8851106221642d1843717a91b7e2a786df1c0e237a411c2bd10c607ac147882710ee168c411486b996a0af2431c4ab198207ac14782bd10c611f44508d1711c6381c42a4863857a059c43389ca908f12a442341eb895607aa3a7c5b10b26139e2738bf28abb0b8c70e41eb90d61d3c581886303d615744d182bc960713542a782bd1bbe21aa36fc54f0b2e07ac33e8ccb0dbe2c0a435c74f10d622ca64bc17305b921ae3a78cfb104d209666788b48e9f1d04412874f10d611f466084b3192e167c2cb855d03d634dc33e872305c6332c36282dd053a058c66bc583091d26562dc87110e1e1afc6448995091d) (ReplayFast.packedGroup 6 0x99450780b9016e040c019801f00560b3471982d91402122c51186290c5e1a5c5f68a110e0228140e285d9007e267c1148a1c8e1b287c06c83f91551192e1fd864b142217fc50e464b933e01941f58ead1c06192c2f88a0f1d12355c7478a1e8c970fec6328a1e8baf069c2eb8cf90c873ab475880768baf069c0048005007e04d4502862316961a3c285870d1d42284a113ce77141d07262f782f7072a0e6c5078a13142209941828643141207242eb810316e2190c50482f7141e17cc31e85ed0c9603640b582391406360c113819d059a280472281b88c87099c753460d8cf21a3c50881010e6a284a080c375098e3ab40808a1b07d6067c20e83bd1d7a11da080ca1d143e0dd42638ead080e100c039827b073214442ff899f1422380c2f985f50c7a1a9c3018091020206fa301cead080e285456783e70839176e20180d904da3a0c00e8715143901a604483eb1d5a280c03680d90bb6283c0348a0b01f6190c50e406980d202240cf83eb098e3ab406c825d0c0618344d48ab5030619e45698a009d7b122425a4ebb940603fc06c806d1d0a3ae650f8d4b84da352a641c213140a320c50e4eb79ab6280a759ce7b141d39b628583648f4b286450e80fd07ee280c03680d90f4a282c74280dd16e309b450f47a59942320c07e83f700da03643d28a15012203745028a1f04ee084c5034a5396e20d823d2c6a1142628441bc8aeb140603bc04483ed141a054c4ff819b1c9d1a867598023143a294c1f1c0230e2a282c5758a0301de0c5c50a8089061e284450b83e3159e0f9c50c84c7070610743d286a11cda1a4a75acea1140d3ace58f8a1d0a22287a758c38914313abe7018a109d5b03c45014eab86ee29f2754c217140d3a9e124816a9d4b076411b4ea381de280a750c521143d27260d989c89d3f144c50f4e9d802628241b3850b16a1036606c8a1e9d37267c6168e6a9d3309241414e97854a082274ac25f1416287c07f83f91b753a4e0d38d569d230b1c5064e8f8ad628221b1c30b06c5190e13c8a95080600bc06e4011801e00443214e8d8a262872737c0ff142e0fa41f58e6f142533e667c8d929d1718f430a4e89833e280a656c6a30d42347c6564e878732145c54c83729d0b007404880c1142a287403f83a1142e0e645808a129d0701b407d80dc9d030b34722c18302f137060ce825f0d25355e04382631a512aa612e826114163704504431386262aa2580ce7901e201ac1f3808900da2c045058aeb1c8a34a40ce819f0332283c50d8a01011a355a580c0f107ce08a45808a190f6a39143514aeb84b2096c12e8a09140e2bac50f4e7f8432282a73ec219133d39ee17b8a0c9cf30df450c4e77833a280a6f1cde300fd39d61588a0c9ce70e4c6c24e71892e32fa736c19b1cd939be2348a1a8203280c080819d15f2283a736c46913fd39ae10c8a049ccb280c0cc819f033a280450d8a0f011a01bc6abca1f045a2be2626ca03033a0bdc50749f382a62832336c66d1aad27761c88a9486f70dec4ee837f18990dee1bb837b13e50896517822488cf118423381d69cc703a40dc475791c226fa0a6c14d0ead2b3e7318acf0786285a731c3c7077e285272fc02306e539760cd813a866703841994e5780ae04c272ac05f026139465a88b4b04a9393e55a8b711c97005c1b04e49973a2f1410a89d49c8f0b840d782da9bbf03ec6c2c05500fd0f5e1eb87a6962f10f46c24aa1811a0b1c6ef800c948b048c6594a39947229123d0c5970f412a362a687d8946328c45464a3f947e2c5c0c48aa09c8b349c37b4e39811e023414782e09c63033406785689c5f061c0dd4e2d825605040ae4e238aa21b62710ce210462390a710c03702ee38da61ccc3904a533261a78cc89c3b0954557c0f7014d0a2e2a68aae823f0a2c08f829e9c37228c19888989c2b11a41d14e1187d20d92551c5a31545383e2aa8a8e9b8704cc25785e49b23160414e4d5b81d201da69ac6870d6505ce0b98dac9a671a1c33f4d2f87ba186266fc123113112c607386f7078212c25cac1a7172933560768e02991b204c091896e92d725cc6468988927311fc4b5492f92723234497496b890225aa264c04b099127de2d382e50e5d17362e68d3513ed086e6b3821a8da31b4432b4ca58442368a294c27b0a5107960f289f6992f044c01b4bb5875e0ee46244b8d84620b82326c0210c9902b602b80ac9347268c01b49c38362337a18ec443063926e65c689c313712e365c68217042a2e625c6cb8d04322ed2649c43d0dab16d436a4b39820a066c7174b1d8936129c0bd472d887a1cb2168c2e5051a0b42517cb39163a28ba59cc18b145d28ae0c5818514552ab60438085167115e613982368aeb15342ba86ef0a8a15e42bb85ea8aeb1cdc38285750b9915ee2598c890d7a15ec2e54a9d8b321b62522ca19153a061c5564a2f948a06145174b1d83122c72594c18b03122ca25e9c1e303ca22e229ac5350ae52e8e2ac89d696cb00fc03b4b63841e082c15a81d696a700bc1aa4af38076025a52ec3fd092e2972578c38115b12bae0e9851304152b4e25a8103154b12240bd4a5190961e0a4f8c30b07da0d8a4f0c03b00ed018e03181be937b007c4de49c5851a0b4a4dec03306a921760cd8dc302691f4634286008f93014c28081f68f8b03c469947c389c214c428147c183a6)) (q (ReplayFast.packedGroup 6 0x89e50b810101b202446dd8a071426103c50f826d01ba01bc4ff81771b4e28220bbc3e900d2267c7568065141a0bdc5078227054e355c32087d48203284c1f2840f00d2267c2898a07140603a450f840507fe040450d8a151a4e022459b8eb2820301a44cf817707fe040450b45139b6a287474f8e5088f31f046768254881f142c2b08a1e8813075c105406980d228721f1c07f1532397a159ca0b140a099c74c4179856605e2034c423142e27cc4ff8a1f0812284c1cc8511152a27a401a83e3142a326c50d8a0700d22862204c40f14162bac4f989ff0846285c5018ead1432004e1f4819b06fa10240098e4e88130df4204440f94063a1450f8423142e280c06c85db081e284c5808a14884705dc50f440f87fe09b474144098336294a1e9c3e906ee365a1b3ca1f07fe28542028a1b1cf20c2c044806b1d5a0f940e98a0904b63a2468542c385860c762018a1e85870ac406c877a85670b3420442b1983e03fc50b8279941a0a9415982b113fe175c507426f807e3ada0bbca1d04de03f44cf817714160fe475480c71b2909be50e817714160fe406c81eb140e085c641899e83d709dc289877a83930c3c4ee4177943a0fe407f82c302da144c5038ebb133e0dd41cd8a110082283450180e91ab6072410a8a0482db10b42528430826f067c59d40b781fe352a008c01100e6284c1f68a1501860f9426683d3085d004605b80d9002209b46e640b7800e00b400e802f0122285450e83ed142614441ca8a968023280c4cf8a0b002202d405d83e5042e281c05b8a0f026e0a940b684bf10ba06fc2b480050c76148428985f114262bc46ad416d854a267c00880bb07ca036425e81770b6a12242218ab91402364c0eb861b0c42343433b816d1be20b3411b8a08826f267c0088e9a816f280c4cf8217140e004409b80b702ef1eec50a83ed14261484233820a816f03640088ab9140202dc1668e7505e904de09983e501b207ac33885210a3e284c1f68a15063a11d205bc0bb180212245eb8136802309dc754400781b200ac0128033000e284c2078a0100220f941f883ed07d2287c50d8a15142e125c1d987bb03d6108c13b826d140e282c3d2850e8023280c1378a1f02ee004450d8367028227fc05b8103136909be13c826f143d09e67518b71141509be1378a07028227fc05b810304f209cc5078a09034e0a9c6e5426f88f209bc5048087016e09a45058ea3028227fc13a8a0f034e177a23cc03107773a441044367804a00ac06c80df1d5a03741fb8a16802300c41dd8a0706ce09d474b83bb140e0d9c13a814113fe06a42078a01016e040c008813d010e282416c8c80802300c400843678776281c018847906ce3a8c505826900230044285820a86cf283c2ec80071426040c0a089ff08f22d9c311868f1a3e0eec50381a9081e280408b8067016e00c409e8d57002628241b3826f0a1626fc10845d9800e284c081814113fe11e45b386230d1e347c1dd8a070352019c05b85d9027a355c74e45d9881e280408c8ea3141609a45b1850b002111e61dd8a07054a050400384af081e280408c803108f208321ddc3bb143d15e673d8a0a87770eec505814113fe06a405b810304da176455a8177881e28040198031010e0224504817714290eee0a089ff035202dc0818ea31406287c55a8031010e28242bc840f140205044ff8103059a0b6450782a716ce19cc204417787fe08dc0bb83ba8bbf040c55a440f8282058c6bc80070efd04066d58a148023001c509814113fe040c012802b01b2037c75680dd142e0fdc1f98a1b081e2852003c14113fe001c0088a07141a0a9c507810105ee282a080c1010a1f085c4cf40119d420042080c01106da0504019801f0d4201fc0648cbb088e11ca008c03300220dcc080862f142d04060a089ff020204e60cd8a02820300cc0a08101133e3ab44ff81031a8214542f98a1f1c0628444ee8a1c820300cc0088a1906e60dd40a089ff02060e4c5018a110336131c6a08a1f0c46176c3538679141604043014011828227fc05b810307ca10041fd83f51436285450b81a901123ab455a4007828227fc05b8103000e0f9420083fb07ea286c50a8a1703520224756813c800f007c2878007142e00446bd899e8023004450580330a1e0dcc10b8eb48023001c50b80250056036407f8eb8800f00cc28783730a1602dc756801114362864350899f0c1a04e41c48a0b0c42145431485df0be6281c03b80070409183609c85150be61a5c75440119d5a00cc28783730a16111c0a089ff016e040c0d483eb027a02140088a01140e045c114450f827214542f9860d133e143c5038629141618bc50b86979d46380c5088765143918be1ca8a1c8c5300c413486288a1f18344cf81390a2a17cc10b862f141602d4287460d8272188c3538375072e0e4c5018a171422286426386030c1a282c2ed8a1e8c5f28741ca83911d5e285a09cc14113fe040c09c450f96e205044ff80b7020600cc012802b01b2037474180df133e280c0cd8135027a145404280030be6280403b811702320dd42878a1c8c53287c290820a8bb3009401580d901be3ab406e83f9142d08a628e85230b2502de50f80b704b200c4746820a816f096450f8567140e09845048259006208dc50f83ff142a100c509830b080a286c012870d142e0984504825d1416) (ReplayFast.packedGroup 6 0x22cc23e84088867103c4598ccf117e1654287856b112e155c20b8433091a12cc45d88ab0b62110c70b8dc7111515ae2cf840f116616e43878c890882127c455451384162d2c27285028a23103c45984810811091e32a82468a1f12bc2cf850e8867103c459841708650d1e097834708bd143e20788b30a1e22dc66788bf0a2615ac45d85330a2115ae20788b31a7a1cdc5d985e708fa228425488970a3f155c71e4513999e22fc20788b30ee21dcc5d9848108fa222c45089b3068a04ac09787090a011446333888a83bb081c0ee450f8aaa165c6d244f58aaa165c2f58d3c857f0afc6a982dc8557059415544cb95ea16ea24ac4e11355108e1b685b1087a11ba207c4a5112e07ac204cccf117d0f962ac867c8203040462c43d38a6216ba15ec54d057908461088bff05b50636091818c87770fe421843678b6211d2194c4d70a1907d613e81f485970b2c2b64325966a1e24286431d8e9a289218dc74d16190b4e15f82c104ea1022108c27504210b0e20b86da854f07a415342b78dfa0ace37587988563011c19a87d101310a9e2cd87050b921b843308d9109e909e60cd81ba84df0d0c28440bb8e6619ac35f8cd705a502d624186b30d6e1a1c31d8361017602d40dd426187e2130c1b08d35090509761f784c3096908ee1c386111a86356a113c7c519ee2b1a107c107099508161b485b5087a0d1c1c988e11c5a21840eb803683ff043c0bd41fd80ae029a0fac5590e9230920f5c5570f05069e2a7873e82f32f8c5d5821513f905de222836f08e904de1f983d5076d00460088a6514ae08ec530410186f60e144f240d982462cac22d40738a9a38fa034c5870e5500fe2cc882a804f009c5b0401587b23832008c01117ce08fc5cc4011848608f45c8400781e20c92001c003000e281c12e82651d66282a003c003017a01cc0608069133e03640038a0f04be3a545058a1704f200fa003c003017a0052001c003141601a44cf8217140e000c5058069133e001c73540038006004450980730192287c50e85111945004608089ff00d20fa41f88a17143e004450d4007839601cc06383ba8007000c0038a07002b39d408089ff00e6037c0638069133e083c6778a050432282c50e80ff0a2e285c501831b1425001e0018069133e085c2bc4003820227fc03980df019201a44cf8065141e069c0038a0b01fe285c0018a07054e085450e80151409000e0038a0b0006283c01fc069133e33b4502803f00e604044ff80ff142e069c06f80650f8228246ab85f10c85001e0018069133e086410b8007140a072c50340c3818e0822003c073018e01a44cf82170412281a001ca0f00e6030c034899f000e04dc50381eb010e02245048a1503a6000c508866f140a05dc50b80ff1cfd05de00380871412074c0448a1500e6030c3378a0502ee282c0348e7c800707ac0078003054a04044ff81a700e6037c034899f02f2282c07f8a17070a2d3403b417983d60214500800f054a04044ff81a700d2267c00380d9140604d46be8621030619dc0bc41eb854a04044ff81a700e6037c0638069133e01943498d290c6e349c68f81f502ee07ac5058a11043228745028a93168e284c28583d283eb04044ff81a700e6037c034899f00ca001c06c8a1701fe280c5058d13065228047408e6283d701a44cf80730186030400381771416283415782b51cd6072c189417780d209e44cf4137854a04044ff8a0f034e01cc06f80c900d2267c0328215042e281450e8a0b01fe285c00ac1370d2634a409e85ed0c82001400a8e0300ee0814508837f0a1617fc509413780e603fc50b810113fe037c034899f010e003c504813503ea145450885f31c0504060a3810100e601a44cf8137140e0ac42d88226826f01cc0808a0302ee284c2348a1b033e03fc50b83eb1432131c034899f07122df40f580df00ca04dc0ff836d11921ea40fe41ff91de1f3c0fec1fd0d2504de0398101140603fc50b8177142611a450d81eb01be01a44cf80650a16192c50a81ff026d05de0f5868700e6040407f8a1701be01a44cf837f07d21bdc1b28a1f142a142c2b58a0904c205da113c1eb0d0e01cc08080ff142e031c034899f0562142c5108465142639bc6d441eb943201cc034899f020207ac50382b10b6217b407f8a1701be030c0608007071209bc7018a05142233b40e582b7062507ae35985ed00e6040450180ff142e037c034899f042a28745028a190712131c6ad8e03090600e4508844d03ea13fc5048bcb04c2284c1f481779cca181a080ca0b02ee051c5058073018e01a474d407380e604040bbca0700d2143a09cc49502f504060808277143d04060808423142d040650e8e9f0202284c03980d904160d9c3bd4101943e145c06c84030ef501ce034899f141628740808073140e09a428b82c280e7108c50b8a0b020201cc06c817702720f9c50f8a1504da024406e413983d605dc09c8a0904c2021c034899f141a108c50b8ead14160404039840f00ca036469486410faa0a9450f826d01ba003417b8e3483d728346268a0a82ef282c18e8100827301a44cf82150565040621181011426103c06c8a17044e28540bb8a09011e36f46dd8a0700de27fc034899f027217841328eb282ef284c2078069133e285c1138a1503d6281c13081770bc239944ff41eb8202287406c81eb143d))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2061c52106aa0f8c0aa81530f46030c010801f00f2346409c8591058e1f0410480d701b6110c2308cbf05b606040b680f284532604259898883a72e0c2638c74827304e43e082af045104e63d1808104aa030c0108d19003e054c0aa852304520abc10480d708e604e425384a106ad04e6157820901ae074c09c82de83a70abc14c40c380da01fc06081d30062111c06188e10451074e1aa815500fe03f41f180fb018a031c06087a302a60204036803703aa08a40e98251040e0754290844308c232fc2678357190e13f45f485de89fb0bd4079c60901e62b7463d8c5518ee2e145418b29020a089a1abc19702ce06021aac3e3010201541c9830f00fe03241b9813d827a12a458c8354827b2c641ab408180da014c0e5808100fe030c06080c7168e13f41f1851d027a0c3c4d144fd8396014c04080c300fe0304036844b00a602040e581470185112e2da8475139a164411ec965134502f64c489910de22602040c081039602f411e813d0396014c0368c13041604fc0fb80cd0e121f2211ec0bd047a304c0e58b6901020b1c6bb87c8847b02f411e4449939a1f221b2c45304c104d6321845e817b02f46098147017a304c09a81cb017a082c60983e3029e055437040bd80a602f215ac44b05690d8e55384451ac90ad62248036847b02040e5813d80a607dc27087c881e72c145878a2715d22a2c5898a47161502f60e58d0e813b010c0c584b081030e7c650809d01022c3c65081531861020602981cb03ee0d9413b8c2d039622a428d806d0102023c435408183960d94454850b027a0ad41ba83930102027405e83e909fa0234045850f15162c2c57d8af715d2289c1b180f3008608f40c48b3d0d11143e13b8147185913f61b28277185a072c036874b1152146c431436580a6072c03683650a4a082c06681f709fa21aa1b2c1cb18260e4c02981f709fa158a15ac1cb00a636cc1b2820901b607dc18882b486cb0c440e580530a4a082c06d81f7056b0d0c1da413d99da02045a5852519da014c0e581f7067a09a4163815b027e32dc2b340bd960e054c610409d81020e4c65083750396027409e87c119da08246778c1304ee2de4285806718ee0fa405e83651a4e143c55e8ac1056a2b22287cb9516e50ad60798e92817b188c3478e10813b0e4c04e80bd027b04cc0408135858e056a05ec1cb0412096413b8c7b0026318a04ecca103960274104827718ed02766508375072631740408ad71736188c34786f718ce04cc029806d039632d414981f702b613f41a182b50b26112c7064081994202040aa8c308103020408781030fe620fc0cd882b054a0e4c1ba81cb00a604d468f863b013a31845a784c70f8a14440c18a7701ea07f41a181f6813b040c0cd82a5026a188c34780f1021e072c1f48e6d16a22ab4287408180da072c337883f10560a943f9839319420dd402987d5019a2d1c285808118ba319c1f6885c81030274040808d02aa20fc41582a50fe60e4c078813d184102760668b470a16022c046883f10560a943f9839319420dd405e885d18ba027411c8c0490bb0d9434685151cb902760598a7718ae2d3c1e081871bfe027209ec19b07d2004c09e810916b520fe0a7815515fd20ae1c981cb00da304c0a78c85154d1fce0aa8b6e8fab1d2c0fb45258a4a014c6ed45258a4a0e4c38e43e187c2186228bc59b1c310f8e1cc8e870a2e00d41f180c704151f3e0478c3c8e2b1c5465547a588fe11f441f45278f4a2dfc2608c7883af149c2d881d68187030c03f47a980da014464b47a5898631e23c6ccb917b10eee1dd8dbf0ded087e6b3821e8c6705943198e010986351c32b46b18d621efa3bdc59717991dd62988cae8ee715540f485c28e6b051c0ad87350062111c0888aa716e91dc62ca8b8e822f045c0be81af13311d9600e8b528ebf14cc58c47578a9a38ea3a6ccd31a791d262a6879a8e7f00cc01181308dc316d43704735828e056c1ac805102611cae2cf8b548e2b2c7c4e6470d8a9a32ca380c30f192518ce0b281230c651bd668e8886891f059421b848e8da71b4c31d448f891e2712370c4751bae09d41bd46a1819a238435046d39a3e2f62350c5b51a221d5a34bc44308e5026e071809a8cef2b446a842d38b1e0b4a339c1230ec519c62a6894a8c6718cc0c642658a9a099420446678282273232ac54d081109963f981231215098e13282631759192e2c585911d49045e08b817e8c8704ac09780368a23066428843298b4a0ca2320c1990ebd08ee020823a802703c4009462f8a9a151a316c1a30c590eee1f689ae81ff03fc1dd4629884e133a310c3e91d55186e07d8de28c1b03844f04607830a1b4a301c2c70f1917fe07c8d2e8bd7153c67145e18a9a33d22efc1d31ca5176e2cd86f489e7153c27945d983e607dc0e682528baf16542cd88ac871f0e3c4db4579895612740bd456b80ba336a288c0e31c5d143e106820b054a096409e44f5847a2bca219c4970c890dee2c48c0a820304041bd838106fa0de44ed4101820210cc1c3838313c510ce621838913b104060808c44881f0c3c68a44098812228420788b3086622fc2ca84a9112e105c246c5570f3510ce20788b3086614444458409114212a444b8417087a16b42e08cdd13de33a443d88b7117608043ba88bb0ac213d45f084af072a34b2204c433081e) (q (ReplayFast.packedGroup 6 0x16dc6bf834f065e1f042518235048e0a2c327437f883614d41c6428b85161534493428b8b7e1c4432c8db10e2e1a442db8d7f064610a420d838b071a0d7403a821506fd091e2d1854309460a2c4aa42358156128c11a887110ee21bc2de848108261c4434c85b70aae091c6064235894602ac2d185bb0e221a6411a883b0b6e28142ab83ce848f09ec1234235815616dc6bf834f065e1f0419184a3085208d42d185bb0e2e1a442a188831c820e3432a8535981a085c10c8b8a879f14d4123c257049e024c3d187c1079e26b44dc42358b4616ec25187110b2a280c36c40b1848e1972055c4a31056207c13d85950156120405888c5138a1b6a058c235152102ae25184291056207c055827b0162208441888d50fd223240f18415012a2952410c5a30b761c4432c8e131cc220ba058c83b140621dc50280b0903f128c425881f1c762084417c9ff09022a4441749ff952220c2410c4a3085209f40f18b971042120454889c49043208454888c8904310544ff481f8b2a208441d8a0513ae09f440f8481104d281620a8e41111120864108e3a9407155c4494a018a9a155c493848112a927fe54888d49077224c2408882846b155c2ac8235107527e60d880dc8c1316c43044237865e07f4063823693e719c42a3879991c61e644ba49e5929a025442b49e3811e0cba275c02d005e13aa4f0c95b13020ebc4c8496b9c8e05ea057c1d1015d251649c89188b0b10dc383428d851a1612287cc410a1e326249ccabb1bc2326245fc54d18bd10462cb84109093215c4a680951009137619884dc8b13251c3d48944846b120442441db917e076c6fe81ff01af035c11a8e46864316242c38320925f24bc49c896a865f3874127432d865a25cc195832f12b50cb6196832f1299273663e89cc93bf01446534049809211d24e0c9c111f527164e288c486ab0dbc1aa49dd8ac205e24edc30f1975276629f8bf28e9733943a58036870b0e144ec8387070627d24ecc9df0712313a1c2cc5318e60e144fc49cd9252105c49e49c5882e23224e0c991103a24844c285970ced26fe6b68abf05f908fe5c38a59047e2eb21bfc9c117a20dfc5ee484f8492213a4dbc0e9037d26d606d8d3a856f0adc28f47d58c361f524d7cde10b7526a62ab88d89347231424088d48a9f153c2a888d6933f0d14283858d08bd26662bf845892cb155c548495d8f4626ea49fc1df15451d9e299876691df212c54848e98b6e14ea096c12d19c2190c470c295046222fe1708e4703fd22ee2928506916f153454848b38b2a22ae2a686d88edf14cc3b7435f81c20d7a44bc02b112d1c56270871489eb038427a47b581e21ed23e9c5330fa51d162998744897712ec26740698a6e01a216ac2d705a921462448bb48f23019c656435f808e0d7a289c1a50f2109a6134851284bb067c12e483d81de3702003c19f000d1ed61f487b48033022400c47a58f4a23a2325ce350c95180e71a86028f4b20f43d2848110a10be637d873305f215ba3b3c7450ece1f4a454c1b7146909de3e9874504ee353a40ac971130e366440a48a1829e11c23b7c36d1a3a13843b78744912f00cc00f86030a5608bc0ba80dc911716c41b68dd88e8b16c43a2488782821c52129c253049d03e607c8058908315342ac884090bb2d4442e43a7874e2c6a43dc27f05f919c62ab867090d715342ab895c90bb082c134824e907f163c4cc482b909638ea3f9c0c701b610ba178c2f102860aea129c05904a51f562b387688f9f163c59085028e2b138c38a43a781020e9a3d4c59f0966331215fc28f05d60afa225c14b08951e861498ddc8e9f081c581474b888a1b82233c467124514d613d85348e1b1c343c140bb85ca37942598165017519de0b286768e1b15542a6893e8e131c2438683c1077e29a2386cc17078e29aa384ca6d18460f0c60c40f7850e1c32055c0f70155006e00d87ce8897006c22542b580360ad211ec01b047904d600d813486c7006c1b14251803609422b5c01b0ad5190e00d86428d43006c35046f580361bd2102c01b0409139e00d84e68dc3006c3a7466f80363482189c01b062502de00d80b68c97006c710461b80361c22304c01b1a49180e00d8e4284ff006c13f4171803605c2212c01b0849177e00d8cb48a7f006c29f4567803623822b1c01b1c6514ae00d8e368a53006c5fa452580361d2a291c01b1b79148600d8ac28a3b006c57c40dd8036037228dc01b191d00de00d8036887f006c21f450f83f61ba227ec3af0f410a0e06b80c50506180a153c555054d12662f385550a5215ba233c4171259080e1e0820288c30c1419a41c18b3e383a013c5511479006e00d8026837b08045ed40b18b4614d2037c1c1016206f200dc4a70946006a036c3e906c100962448168803701bc0368025003604c40ac43e3833e06ea1abc54d0ad90d562c7858b0b2214ac5a48d6885ab09c432542af8a6e170213ac557093109467158d2483af13940e5850283ab014403f4139827228c2001c0030312061c555400380060614526418182ca0b5209cca3f0316061451440f3828e056a061c5230a3a030c0798207028e04e40ad416d94de062c5b7413980a21ea4060807e81e7030c30d82ff0186186c29080810f461f04128851d07c609d410480210062075403f8b17018a03f40eb846708ca0bd4267815b02ce) (ReplayFast.packedGroup 6 0x11a457748f9966629745de48bd8d0e188240dc0091ab51dce1c3838117722f140e48bba830f060c0c38b33021e2eba378c4c317851abe3dd8b3281d718dc07584c7037d17064158d1d0a6e399a2d5c5ab0b8115d61d785748cbf16646cd42bf917a1abc40d82bf11f20a1c378865f12091bc645e859b12be155c378865b0d5e206c45e82bf11f2128c03889768de3257c2ab88bd0b361c142f38e3d13151abe4c986af094e262c37884a113051abe250899313060ebc35746e38a9a169c2598cc68d5f12b44af465f8a9a264a2b8c5a705ca3822058c55904fa384c0f180b08a6b0a84371865f09ee1abc4cc42bf857e0b1c18088bd0a6a262c13d84ad12be155c20b8df90ae114d625382bf9212257c2ab841f123e22f41448cb30b86047415f81df0ee626cc29a4773917a263c20f8773123d242645e89930a9a107c48f881b0512241652284a912ed23be0748bf891bf15342ab892691b31fbc09188e491a3125c3cb489581c606e2443cd39013116362c6858f0235220e30d85008a27122c289487b830e29ba43ccd3d12bd21d6208882c90d30d545e981e910590d565e98868805f00bc1aa874a9053165441448718ab2279a414c5c91bce2a3a154c5a7055220a466c421b84fa080410d8e1290df07bc325486b83de07b401b485580c2016c6f446d1887a0d041a7825087b7166c1ed446b99321b44570446388c611ac0e8485187ce0efc39343f19a361a1c1f88e4b1725035e06b817b1bf920ee21f845e9063019403589ce905f0d2c2844405880a374a05ec9e10179077611881dc82970d2419e814b0a49000e0018b25000628dc54d40c7818e094a27dcb5116d20b6a1a6c33f069a13ec2b3823c8d4303ac5b540a3804207bc0518de88297052c3b686a1041520ae27281ed0a0d20862c68cc9087d1e8664983690c851db62da87a0864b169419245718df615c2265c4a7099502b66a480ac8e4b135c3b6470b82461c94385481f8952027a2d7c5370b5d1ff62ac8b5713cd1fae19f834d0acd1fa62b7827b0ec11f9e2b08c10815b02b40b044cb8946132a269c81d024625e215fc9770246206a15dc2eb057616cc15f441190ae048c3ee437b89a610421b1c147154e0d8c103837a88c334cc2304359828e0d640ea815a8fcb08c472947db83a200da3eacd0105f51ea62b58735806a34220f9c1f30b711c2e0b2870a8e631f6c37288548cf719ec3984237846e37a222cc33108b1155624484768a9730ec4ac42af8aaa0aba265c54b09960c0232ec3190c320e8a157c5571129077627481dc80d301a41574205840a324a13bc53304ed193e060887a874f14cc1d3462d877a2142315c4e1110d149e25785268b7b157c2e145b9813e168e2cf8589964e2a3a268c0c71c0a0bf211bc057046d04d621e8134813f13443af809f09a20b1c2da8147046a1614169c58d05a50aee5258dad16a20aea2c2c507073e140a2a5c2c70e6915261a783410fa914d63968c93028e2c7c38a83410a0d134604f84d10a69119e24e84668a6b0af404f44d1858e132e0a380f313be057a15dcd530575077614881dc88cf10f42da814717c90f360a38714857b0b1c1804235858e0d6204fc09f03d71d5c3c1417186920cf40b841db8a9a16f2055c41b0f51027e0f58535050e168c055865d03b616ec38884a7013e141c26884e10c9e168c2ca847d0b0a08d204fc5a30c9e076c23e847f0646197405585a30b76129c38881fb0d7e1a640c1809f0ebe35845008935124a0ebc625854b079a39a43168548813f02ac47785350cba027c2d185bb0e1e198c25381db08fa0c8c38886a9050e165411a84370e0e1164268811d0a06088c0ac8133055a08044358a8e83b723bc0ed850709c213442d185b90e2e1bb438881fb057a19c44f982211b46132a15ec5a30b721c442ca8535050e076c28384d10e0e138432e843712ca254449c894e846b25f449c897a83b70c8c32e80ab11de168c25381db163234742b0820d046a19c42658bab04262f8a11ac5a30b721c5c37687110d522f3c4b2894f193225420edc5b90e221a64055809f04460af4338862b0ebe076c4918947083616220edc23503b6119a315c561099627ec10c8ba8857b0c8c2dc871103f61aa422a8bcf0afe18ac4a882bd194a18ba36dc90f179e242234ec19704960bf232ec4a1015516f62ab890483d712ac055c0ab0b7a19740f587570fca1b6c43884090db6126c43a8437075e1a7454388788d3b13843af85070d3a21ba3f2c7570fda1f9424d87e7086e0ebc3f48a870fd51fa6270875f0a0e1f8c34ec32308fe1a745b6465d8b7a1d5c05585950cba237c4688787882e1e6a3abc54d1351197632e85bd0db62fc443b46db82461dc232ec5bd0fda1f943f4847d082e16fc38b85e706ad16f62d180ab0b7a193e3388a8e8b7b168c2dd87110cb214d40388a910a8715342ab87fc83d707ac468438b8246340c03841db882a08d2055c0ab068a0e2c055849d068a141c4cf858f09c613940ed8a430c8514d62d184138f0e10221c5c5070b1a138c272838a879f1d5c204438b868e278c09a437f8a661412145c84b151d02ae25180ab051607ac4d1428b8156128c5008a90848f271c38842358b6e0f3a055c0ab0b6e35fc1a7832f0f820c8c25184290b7e1c5c3488543046a2354462837f0a9a236211ac5430156))) (q (q (ReplayFast.packedGroup 6 0x1a32087c013045a0f8452c8923178103ae5e381c91789011e0868aef021e2ccc0d08103000212fc6a08d1f0c76011a072cca11375017e1de83d91212107201dc0e10c1a00ec2f98bc30c7a0f8a02bcbbf13760e245e040478a222d7a009c4a70003017c1ba800101d62ee402b8013030603941de83d514b2011c08489bb072e053c5dd8aef027602642fd85f71a3e0fc45ec86af178504ee00080e500ae0f5452c80e316bd042630680e104810396000893500ad004e02b8001045a004c1ea81fc8027000402f801313760e845e2401394b2004c0878b3300be0dd430685ed1a36043449240138002015c1f9805f00262fec1ba8a590c1a17bc2fc822d170e10bc1de833301ca08e411f8bb11b3e148a02bcbc1178a04ec0a789bb177a000402f8375072a2eec0848bbd00be00041ca8bbb07da03ac5dc822d0276053c4dd804100ca02241ba808b00ae060c0c88b5f166603a46ad823b033217b45e1869307ee06d40afc25901b9015e02b80131b4204ee5de80eb1772000402f837502760e541d08bbb1376010437b868f0bea356c5af413b978204ec028805d1c9104ee5778bbd01d62ee4000805f06ea04ec1cb8bbb0dee1a2434685f90a2a2f64599815f030606445af8a59008e038c558415f80be0dd4000839717761bdc346851517b22ccc0758bb916be066c6a0800502be0ef41e1831914b1057e02f83750dee1a3435c86890d0203ac5dc830707760cdc24481c103fe12140d886f082772bbc5de805f06ea004c4dd813b02be17b468d8bd90551057e4dd860d113e39246b98a58827703ac5dc804100be0dd40c1835f14b206445af8b3307be356a084c5c514b103ae02f800107362f12000cbbf1782249c0848bb9177e017c1ba8b5f01e200041c9814f17762bbc1f480638336018c31b861480c71a1c68d8361002e3502000cbbf16be03c40008bc302122ee45e0805f06ea26ec03180eb14b2183401d815f0bea06d43538187177a0f9c48f40eb81e208b404581fd077a0f645de808907ce107435185f116ca2e1c6b98bc7176214740758bb680c726ec5df8b5f00022f0c0848bb91782017c1ba8183007629640c88b3303321f1431d8d1f00c6249201dc0f1007618342f785f30bf218f404c8ae70a220ef447c4063830626ec0008bc317822efc0c88b3303321f1431e84690d162eea000c10917722f045df805f00c6060c0008aef029e26ec5af86110c7a1a2c0764001977e2f040848bb900be04ec00089ba827704cc2578109177204ec02f406380c62d7a000c375000203b65dd83911789000607681a900020fc4603406382122ee402f8063095e057c09dc39308e1018e0cf8bbf01e20fac5e084c102122ee402f8375045a053c4dd813b083a0ef430c8a590076018a09dc19f0d4a18f44db410997822efc02f8375049a2f0c26083eb16be0424577814f1376335411d85f503061a9c0ea87268213067c07883eb09820d7425a848902762ccc0848bd917de188c0c186a703aa107209dc10f07ba07540bd841d035e1a8c3c88bb71a3e0b9c09d43dd830606444878a5886bb03c436686790d4a18fc20e835d04f109365af832300be0934577814f1c2909365df8bc1098e03c402f8375085607541268b33021e06c4623867b02f509365df805f07ba26ec1268bbb07322f12215c19b177e2f040c187c50c7217e45398a5903221b4c59943dd82660f1e03a815e86bb060c0ea424d8f1a18820eac22d077a0f1c0fe8a5880bf290402f853d1789017e0098a411782316c08e801314822f041ee805f0ab21e9202fc23900be29040ea84ed17722f044dd83871afe155c1998a5906ba022c126886b17620c0c350435d80be29041ae862b1cb50f7665984df050a218442942a998fe2cca02fc2a917762f0402f89bb08560ef41ee8bbf16be0fa41c087b50d46349c2f8881b06c10f761ee83d114b2248c5de442b85522eec1c08013045a37d41888bbd12461bdc52c868d0c32064431e8b5f03062ccc308819917861f142158bbe80bf017c116807e86bb044423042a980be004c6f982a91caa04441ae846189c233921aecdf7178d0aa6009805f061e12b41a940138026057c23081d5845a0752009c14f13762f0433f8bbf0712004c5dd844d08d22f0c26084830d6e2d7c31d819f136d004e5e0867f177e1a1421e8bc10cfe2efc1be835d08c22bbc2388475095e16d45af84c70026222446482e7050e0aa2342c927178219fc5df837d089a120c0a786b90d1626ea230c4ab0cfe2f143428bbb09520dd45e08bbf089a08b40fe8a5908c22ee41cf89bb0d161ae42418927898e2d7a492cbd915dd11863108047078e1182342c4a906ea2efc226822d07320e444dd8bb9093a12ac0208cd508ee07f42f78bbd0e121a04492467f895210a44938939177a0dd45dc8307089a065452c804707860cd433f86850d0e17d437b860d17760e5c4dd4939895224d61168934924f12a41168927126b0fcc2174927924e0dd4254822d071e2eec5e0844d177a24d45e183f7085d24d6185826116bd249e2548428924b0c1c19a49238702171618583ed0b8a18323d4c9d10f5122f645e867e85630f1c158491f878210723e8c7d1066d243e1e38d7114e508b61168bc6907b18ec0df4063898e018a075c065033a20f4075490987ce2ef233dcbbd09120f9c33d8bec920b) (ReplayFast.packedGroup 6 0x2f040038bbd01120004559822d1a521a4c3418637012e296402780990306029c1de81bf097e131c03f8bbf193a0e745dd84c9177102660ce8007177a02243498637012e29643e28bbf17ee2f1204bc19d00022acc0c581b8812701946798d5a80bf060c02f861880830dd43d1403b80ca0e1c0748cf300810096000816100022acc5e080251772114c5e18007177a08b45e385d50a3a296404683c3017e041c5994025807603945e080250ee62f1a012c0e900022acc01e8bc3036e08b401d83f70a422eb46ad85ef0bf2009452c818b012e13d411c8bb104d605aa012c22d004900ee5e1822d001e2964012c08b0a3a2f1a00acbc100020df41268bba801f0004559818b0075002e5c986230d1e29f2003c02514b20184027800b000e2ee41ec839301cd001e00a818300160c5c1fd80071666003c5e181a500022acc083802514b22f04563860f0c4a05a424483b307aa2efc1138b5e802b009452c8061009e003c5e1800716662f040008ab3045a029c1ea83d9177e2ee41c184c108a6120c0008ab3020e1ad46588ac7030a2d7a005c02514b201840278bc100022acc1168bbb002a029c1de83d507b22efc0058bb8802b003c5e18bc11776000455980071666041c0128a59030603ac00a8bb8801f0004559802514b22f0400783bd07aa0f645df8bb9012626ec66a85ef0d0213245dd846902b9024e007802514b20f645dc83d5177e0ef45e080011566024c0058bba81270c5c5e28399152a2f1a007c00f00460bca007c00f1772009452c822d014e060c5af800115662f040038b33020e2b1c3098199044e2efc08781b50275003e012801514b1002e45e84c8800f001c5e1800b03060422005c02514b2001c5e18b5f092e0ff45428bb901322efc5e0800b077a10cc1c180011566114c0258303062e0cd45dd86830d461ed2005c02514b22f0404c8bbf000e2f0c5af84c7092e0ff45428bb90706000455984530f2e269418180b51775001e04c8bbf004a29645e083ad00022acc260813716be067c09480f1037618ec68f875b15de06b40038bb907b2024c1da400781e213040cf81bb0c76184c31b8091075a0004559822d158e002c007809302be001a09bc02514b202645df8061178213041f580011566060c18c83bd07b22ee40258453070604dc20e86a30d061adc19c81c1090d04de04c8bbf01e22d7a04cc02514b208b41f983d50132060c2f44099804a296404c8bc307aa0fcc5e08b5f076a04a6261800115660c0c188831717722eec22983790169026624b8136804b2f040008ab3045a010c5af80e30316026401d8bc3004a2ccc24b81b1193e19bc5dc845302522bbc59c84bf0f7504a624b860b03aa129c3f9402596be02645e180011566062c01d8bc1020e066409d81b5021e184c5638187177218e464f8d0d0049043e31d810e82330c5c1fd8cbb0232311c34b817a82330c5c1fd8cbb023239c42394109892e311c0198644813301840008ab300862f0411680e3033e062c2618a63007606ec1de81910c762ee4693873b17760e5c1fd842c81272ef41ff8bc680c300040b0405780022acc01e83f307ea2ef45768bba8077024c02b8093137609b40008ab300c2041c5998bbf008604241de83c1177a0c444688bc300762d7a049c26d012608b46f68bc481272f14049826d045a088a049c0931376015c38f406184da2efc0008ab300862f041548311047602644dd81090c1a1c7c1de85ef047232c4094844d047e024c03081f906a613fc1d4423f80022acc0218bbf04da2f04154823b013226ec08483bd1b19024e11c8093045a20cc591823e813309b41168e730131039e1888b7708ed02665df826d17820aa411d80011566010c04c83bd01ce04a430b86bb0f4e2f0c260848281cf0aa4136831101320ef402a844d06a60e7c5e24099977e2eec5e080e700022acc02180990c021a9c3da8b5e84770df411d8bba85532f041368bbf00022acc021822d177a0f0415489bb05620dd46c242b184da00045598043177e2f045de83c1055226ec11684b11ce62eea154c389021109b65df8bb904da0e0c5e0426d977e2ee40008ab31782005e53985fb0c26039c2298ac7002e0ac2126c46902b5005611683d90c32128400a403b80022acc0c584c5007509061be8bc084770dd41168d8506ea08ec1e88056847727a4188822d08ee126c24e838f06a60d445df80610f86027c4e641d5895a354a0d4caef0343066c0008ab303162e6c68f863b1129061e0008ab3030a041c5e08187158e26ec0c88bb8821f0664116866f178e09b40878bb083230c4402a839d1711061e0008ab303321f145df813b01d218441078bc3177211a464f8bbb09120e04320413b8002056a087c0ef037103ae39d88e7158d011e0008ab3036a06c45778b5f1666061413c401399aa367442840018002004c251804715de04340758bb91782053c4dd8387021d004e0238aef01d62ee45e08001097e17cc35c814f13760e1c2428013008e2bbc00084a3021a2fec25285b8808f04ec11680010026011c52c84a503f904ee099801300020f1c4dd80510f65043e009860d1cae2962020c0411ab503ae000849b01d62eec09d810f177a327c1eb84ce827703ac5dd8bc106fa0e040728bbe821f004c11683e114b2000425f83ed0616043c4dd814f15de2d7c1b080e31d16)) (q (ReplayFast.packedGroup 6 0x1e2419440478a7e0b6a020c2c7099500f61718ade8077080400040338b4226bc286402b999e25b43c2896e804b078c2e14011828e0094003801100561db42da852d05821bd414881f100ba055a015cc37019e033401287450ad10096008800706ea072c012850b06da1d9c152883100560234047808b012229bc4ea8beb185230845a180e113e20fb43468d270a2a344c57f82b9182a068c6ab402b804a138400881cb0ece001c431836d0a4a09dc1d240258022304c5a380cd0396052c2808011182633ac41f401b8dde27b2008c011000e09dc3944011800e00442b08012802300440038db7194609a40bc4013982227f410c8baa8023001c68e850309c221744ee4007995e001c137809f0026023c04582550116023c5ae80110eb1004e003807b0a12140c1c986670c35003e29381d318f1001e040874500a6001c06680cf14be15a43b08aa1186d001e007833d068a0d0c00380810e8a32bc435801b06ea01f41ce839314a202a40098155186d004e15f884b17aa004c63887a7076a11c46db85a502a60bfc171872e803702043a28560801f02043a2800f00a602040168a5f0ec21f24550858f10c233841e2400f800e014c4414007800e0d0c0408745001d005601580310895004e5c28c7718c62b7404e8a82801f003c0aa8e58801f0e4c0a0847100fa0e740408033088e1dfc2c5811b11a2003c0c9865c801f15846388561170a318c5f18add162a31dc54183ed0616080a003c081000e1d1472c400b97c631545418c7104020f0c46d40078282111c007847300160e5c1b58103006600ac01880810e8a014c30f87c900fa05542c6800701ba10cc13f82590ac21f9c6388b15170a31dc077808903362b8a007c0310b0e1f22005c03102821122003c0cb0362163401b400196be002c0078a5900360004032895c800300540058bbf098a03c40038bbd07de067c044800115660094694860517f234c40c1818516660104005801317722efc0788007177a00541f7819f01120004559830f00762cb4577403b845a002c0078a5900262ee402d80a50472022c08a8d53048a00dc32582cd05b2070c6c18bac804b002c0078a5900262ee402d801b01160054257822d04b20094577803b008200f45e3404180162efc5dd8241000e2ef41858d27001601b45df403d861e37dc0e484030b62146406e84650b2605340a4813d0ac6073c14c403b801600545df84c501e2067c41e402580022acc082801500162efc26280f1033e06fc31d8d1f1725004e00d800b001e296400a8bbf098a001c5de801312b9006e00a800b177e13140788007177a0fbc0008ab306ea006c5dc804b060e0efc20e86a30d0603545e0401b81da0dd4005800f14b200545df84c501e2067c0038bbd045a0c2c00d8bb9178201b43468d270c7a1a8c02f87c48037001c5de830b002a002c5df84c501e20fbc1df841d0d46349c036401987862b2a005c00b000e2ef400d8bb9002a0fbc0cf808900022acc5e08453007626ec00c8b33004a122401e813b1aa612ac0208379177632745e0801b1772001c5de80011566005400c8b330276009424484a71aa5010600a8bc10986129c496403d800e2ef4044801b177200541f7819f001600ec4dd80011566114c1838375072e09845dd402580362ee400a8bc100022acc22984c3004a1acc01e8375090500f65e080250d6600045598007177a005400d8bb907de114c2618307045a097424186cb06f21a545dd83b107ea3712012c007177a0054364825c8033041c0c2848b158e2b34303400b80c2001c5de801b17720c1c00a80011566002c1ba839717760d945e0400b80162bbc0008ab30032041c59981ad008d00660058aef004a2ec46918b87017202cc00d8bb9002a067c0038bbd00022acc116803d175a098c0e38bb7178e006453c80ff0c7a023404584bf145606ea01ec00b15de00945d8808f178e001c5de801507de000455980b701fe06b425f8b33030a144a012c22d04be096c5db8bad178e023c53c400b80362ee40008ab3002a2e6c01289bb034229643d18001156604140038bbd07de0dd41cb800b1775009628a85f31a3e18ec05980011566006c5dc804b002a067c116807500ee15941ba83f5086212fc0df401b802a067c0008ab3003600f45778b9b1a3e18ec01280b30371009600a803d15de00045598105004a0dd40038bbd07de067c0448ab5173e03a45d88ddf137500f600d8ca1137600f4599808d035a01045e04047811a08b412c80dd07f22f1a020c0e900ca001c5de801507de067c044822d0986015c0af88ee807b26ec07480011566006c0038bbd002a067c24586070c4a3412012cbc1003600540cf80011566130c072803d1ab6350c628401b80022acc0c1818b0bfe296200acbc3000e2ef400a83ed177611a409d40159786006c0128015177d00965e38bc100361dcc4dd802519422ee2012cbc71782006c3b989bb17860de45dd804114b211a40d4401b978e00945db819d17822f0c0038bbd01120004559822d009e26ec01e80e91ab6024c2f9825f04c618f45d8801b012e011c0d88a59098e2ccc1258bbf030a083c4ca8bb8809f2f1c0128bb71786000411680a700d6013c1318099003501ae5e1806b1776019c48240a79786000407880e301de2efc52c8bb1011602dc04cc1b502b5013e0128bb7033a) (ReplayFast.packedGroup 6 0x5146a98151167e033c1fb87d508de0c8400940af895201a4251847107ee2cfa034c43d0952003c4d8849d00ca01241d18155029e11c423a858b064204b445482fa80cb24ac23b8a8911420e8a007c345087a0d1c25584a9009201a42dc8ccf009a3604007849d09460cbc1108037034e0392007cccf095612a403485b9001e0cec1a28323087a0d1c0248e350a56180c2b1864b1aa608841188aa70422128c15f80bd0ac214e4279806517c501a6007833b068a10f41a3806918da180a034c345087a0d1c60485ad0b3a12a424e81df068a36042c4804d0b6216b415f834506460124251837b006f23dc4c489810ae22472009c0370ac62e32007c33b001e2724009845d087a0d1c25584a9009228b4197862705aa09c417a82311a2e00da009c00f13920d1421e8347095612a4024849d002611c46a981f7024e07346788a3504a5004e24e84a3139210f41a384ab009212f44da81f71836052a007c345087a0d1c2548049081e0e441c98013097606dc0d98159164e003a009c01307260d14254843d068e0cec25580490f1602bc01881cf039a15e41708cf1146a18642ec400f823a003c03484df00e502be21e83470c8600dc0a0815880270dac1b68c6507260e4400980498092057406080af02be324c1b785b5087a07444e88c1b062604d20afc72d192610045728372815f324c0a3804902ba03042da843d154e0da40574049809210f40a38169154e16d4060815d02be0b1c1024049895212ac0a380c10b6a10f44d8812f145a0cbc02481d90c8505a62548c93028e057432689bd0eca0c3c321803700aa05620afc4eb0b2505760608769079a0574060876909ca10f42da89b3094612740a88be501961e820aec0c10ed2139421e815c818333740b4858f02be05ac2808cc9192614ec1b7856701820b1c1ac416982d6128c14889b302d21e820b5c4ab02be0a4c148828f0b6a10f425489b10f5208da0afc04102be0a4414981690e0200da0b4c0cb08cd057e14782910046007442a813482bb361c5ba415789c6208a07ac5c91966198414482a303c620e2073c0f5074502de3f28166802b0d2419e856706da14cc27080e70e95001e2da836d016e14cc6ae8015067a0d240738007196e149439480c1085d05362568dea8297073c0e6896b1985052629f82dc802705e460f8012827b07a418e413b83d2156c1988534826f367c027400d9c6a0032094c8290811046e6ac80988223033c2738404821f355404c4069821e23cc03488ed054e01ca087c1c111da207c0ef80731052155c25488d482130a1c6d78ae0820718cc38540ff8ab21ab2078c4b30f8d03be1728e4c81db1ac4570404799c2011a00ac01f002903ae2c382d281d304445fd40e789d21d3a072c8bf138103862a682f88093111402440d58aae2db2066c551079502e6062864e816f0e9c1bf406189c2347403086090e960a3c01740b584f60b0a059c0a5016602d446285570b3602dc3c388c8816f02dc25387e2816f155c3c0877d0b361e0c36c867d119e1bec3998ccb0a62232c3cd8b351a7a15bc28f8419081a097c0d588c91ba2128c33a88c71c020ba205ac0a5199e12b43f188cf0a76358c27087110cb21aa405a81df1afe024c1918c6b118d02d63f182a3024612a446340b3816a12a446384ad0fc602cc09185170cbe077c1918508816b23142ab8caf0f06233a059c54d119902963868ccf1281009e26b802680e710240598073115e126403988af0b2e1534382407380e602941e9807711690296039854d1162029445a82c90ac216944cd86d905f1029645885a1082501ce03988b5116e21da039c0a50b5622c405280b5115e02dc05980730b8202e443b40a5816a22bc05b80b300e6170444988770a6214dc458820d140a10a4100856117c101ce05b802b0b3202d44578877093e229421b80cd0a62029445886e909ae16a4100828d03f61c1c04c8073050a088416d82e30649033605980b5115e347443b8775116202e610682010ac22f8a05bc0b70952224a05bc0b5115e127445280691112153420a83af016e0c8c1e5869b0dd632bc052c0b5115e21dc29880a4816f02d445788770ed6143c45840b583822092059c0b5016622d4413827d0812154c2b786fb0dba2a740f2802b115e01a425485311112224c2148415133a1d0205ac8b1016622d4204882719ba21dc64c86eb0dfa21c2059cd6f104d02a632a89c6814b3264458409d843e355204cc099013a025c4f7891a812f029404b887e814b029448d809d0b5e0262052c0a5014f0b1c07940a5823a21fc48c854d0ee10276052809d0056166447f84ad1206105424640a58fe2029404e802b11fa1b9443f409d813a0296667891a813b027446080990952027c0ef8aa310fd027604c84a9013e077c21e879d0b6a051c64987150ed20744431887f050a152414e81350cc20dbc38d8db9122d026648a82a710fd025e2db8097122e230455d87110d52196470988370ede138404c893f0125026647f802b11fa01c43f884ad12060cac25086da812f246c4a288c0812726ac04f4091877a16e2040c56d0f361bf42bb82b280ef1e14204406d93ca025466f402d805a00743b081f080d7048c32f4065840223ea030ccc10a05017e5a1887b16dd017646c887c80b70b6c16f82971639015e2718506809f0bbc17e404b9a7a)))) (q (q (ReplayFast.packedGroup 6 0x333c00484a701ee0024256810f0f0a2542087c0f7021e1e144be410f81ee358c38b85e70a3d03de456800901ee254c02884a712fd03de256800881cb10540334009999e175c07b8d630e260024072810f07ca216206bc1cd0c3e035a08cc5430db103960728ccf01ee00246b187110cb201240878073100e00ac700841f0131043e02080e480330b1c5ba400981ca107c08784bf199e03dc0728d630e22175c3c188ab0ef615642ab80091222216c024828900310026072800902ba211a004cccf001203da087cccf00ee03de456810f12260a2407b880d01ca01244b48a450a9a2612087c41f01c903de42f85590bae19f466588ad01ca272c20f891281cb039466780f713020a9c45640f7999e039408789530aae22b4475880d0bae19f438286eb0bce03dc0918969130a326415f8e0704ea019a087cccf01ca203445680f7024612a44b440f7999e039447588ad01ee2612072c1190b3e046c3ef889b021e129407280728237167c0878119094a167c547854d001104662cf84a9021f16e40ef8a8f0aae224455188d2806713640194107877a2d12033cccf00cd04162cc84b3086e173a07ec59b0ff90296720807280cf019c3c180a5094a237a052c067014a21043c140a580ce16543c2893b01fa23346b187110db2237c25687f901ca029207eca9111be12b425487f901ca24c2052c0491261019e44680a51202019c08340a580ce0414421406780ce03f40524067821e046449e811b12021fec25284a300cd046e08c893d128615344468289021e1fec52284a3126504664a1810f0ff622342cd854d0b92198408c89011c0224cc4fb8049119d046608787fb111a166c2a685c90cc222ac399841f119e213403884b31266127449b410f894e24f444684ad00a224a2083c0251085041620f88cf01fe223207ec2a71119026e3e8809a81f7204403888f081cf205420440e588fa36641e7409188fe024206fc1df0db2034e32a8d5503b5033e2ab80d2818b010c0cd8ba4815f16dc04f80af0a05030e087807281670abc4d3855711ad021e05984e1051e38e4043823c804b156401240bf904202ce0f681dc81231204015408783de334404f4015802a1c7203cc445062e1b52037c1d108a2333422f406789da24cc44689290246155c26f841f01650196032879e802314cc008406399fe082a02fc33103d2156c09d85810b0613dc6b5845880a3155c2cd8786809708040254039902e262405d891c803f166c20d827d174500664b1880902461caa00bc1df0ebd00264be880b1b32259a002c317063e14ba000c7a314de000406280df01fa03ec6188bfd003e01e400c814f002e2dbc57f8c33098e29bc002818300be07fc08c848918520f9c1e080090c721852004c6950bf20ec4004809a800b066c1158279000a2dea00cc00100f2007c5b780fb01fa1e8c5378ac5003205b420585fb1a3e00e45cd8afe807329bc562840b0bfa18f46188c330f8a067c2348c34803f308400080fd18620fa45b780fb01be1e8c03c8c33098e0df400f814f00c62bfa00fcb6f098e29bc562801902da102c2fe863d00dd00665fe8a6f002f08e4121873d1b162e72000c07f1b0a014460e8ac5003e30d40008c2118660c14229837904c22dba000c01f186a01fc02880391b0a37543d180170306000200bcc1d158a30cc2298a6f16de05b40cf84c3159608ac00c83bd012208e461484770b8e12744244001803e01fc0288dd50072008c3d1801706e6030c6198b9d14de00041098bfd186a2dbc0ad819f09860514115852319f5007e03f8051003e0934610401f9baa1e8c6c2807f00a2019c00f8ac5183a2e74619845306f212ac44281e90a120292033c16d1589007e032807f00a22b146c28c1d1baa2e7401c8023003a008400f8c2108d22c7c09a8aff186614140618067020a114c563880100021fdc30781c5064e174a00fc07f1b0a307401c801f0f4629bc1828b6f01c6021c5a181b102f6311c2448c2907da0f0c44383b0810f1e8c537807f1b0a30740288ac516de37540838c3308a60de42e380bf01221fea00bc07f00a21e8c0cb818301b601fc0288ac51b0a307400e87a314de033c61080171862021c1f98c3518520f0c07285fb168a2dba072cd270e7630ca00bcd85183a01fc0288ac50f4629bc1bb80171865033e2018c368183140c45d853a815f14e467e853a812b1fbc10d87dc811333f404f408787ee27e2042cc990dd21bb40fd87371c4d020e44c87e1012a20b2032c065010616ec2cf806481071c4404484090e22021c31880850106155c05787430d9e1edc25487ac815f12b43d6408983f630aa043c24700c901a6255802a80cb333c3bb859b0112021c32987d680b3046c039403b88e2276c239400f86de14ea006c2a30ca9002e2548049087a12ac1a3800f13621274032800b0ec2003409a882b11c200ec2ec84d100b100ee12b84d103f900361b481570e6a095c0ca80e70cb9002e034836d06d60da421e8347095212ac557800f13621274032812b009211e46678ca3001a002c01d87af0f1e2a3a01dc5b910d6168a005c049057e00ec09a882b0a72002a01dc03b0f29003666780af00d20db41b4800f136201240aa82f70756003429c882b026902be034836b094612a459f406980d212a400789b1093a0194095843d09460d1c2558049015e) (q (ReplayFast.packedGroup 6 0x1c2558001093a001a000c00d000e0004024800e8003358c3888659000e00043c184a901a5003e006800700020a3c5258dad05d60aec4398d53058a161c06b8092801b001c007800b0b3e001c254828a800f01dc0008007001a00cc00881df0a9a20a2019c01103be167c20485bb0e2219644148aa30546238c3ab8123095a1fb2008c75f01650036003859f00020034256809f03be2a3c3ab8aa30ca900360068d630e22196400880070b2a22ac20480fb1ac61c3c331859f08fa1d546cc812502421fb440c89a704020a1c0f0803300c900460068d630e2e179c376802b000e016400884ad0a3e252464c894a8023001c00880598f0a238a008cd630e2e1bb438786630e221964003859f11661e64204880312ea160426c84db1b62079c08f820100c9001e20f8011001a358c3888659000202a403c8063012211f403380c301320164003829b1c02113c40788a7102101e60008d630e2202a432c859501c61b6433880a31156242c3dc8d5503be0b1c03c85b3156e2c640a387eb069a081c1604079810e0002031c0011ac61c4400880a90dca19642ca806308ae1b641328d551396077c06380a3145a01e4043c0af0c360b1c09f80ea80f3358c38886a909c216cc55b886306461fac5e4852880c7165408c4011858e1284000800d010e024403380110156358c38886590b2a018c256809f03be07bc04b406380020034043809100ce0044055808900c6138c19e807915f9022604880671ac61c4432c859509ca02240ef81ed012f030c23e80e280c7021c000800d0122019c008809700c632dc17884bd028e16d43c982c0812f00c404b4087801a000406a8009010e02ac06f81df01b1037e6b187110e1e322432c8441018502ae0068167051e00ec27d8e1e810f003400080110156021c0b340ab80ce00240068d630e22196406f81df0156030a06fc00101b312b404f40d5800205cc6b187110cb2165425680df013d034e04f81df01a5031e2ca88ab0e6102961d78c910afe1512006c4a71ac61c4432c8001094a027c0ef84a3014a00343c140a58ce21e0a006c00d0caa048c2a140018f06219c05281c10f0a000407384a50b722c9c0ef8128800301240058000817f380420440bd8eba0022052c4a70382358c38c86d70f0a261c2508009096610d40e0847d095a152a04ec471072a133a04bc29316e9022e0f487e080ff0cac033406f91f638a446d40298052161201cc90d0ec6228a01bc037094e00e2029c49d001100e601b84a3006e22e440b8097123a25cc045800902ca014c172804111ed00de03788f7012e00dc01c8009102e01fc24e80671172025c48e8973125e036424f832c80df022c16385b5131222e404b891d0012027440b8117020605944b9843d009201bc1aa8b2e813b01fc0338989095625cc36f84ad12b501fe3e6807f058e02741b1807b0469027615f807f058e025c48e88b9013a08a4079811d0e9a356204ec147057e16d404b891d1172128434b8817095e12744b9874d1c0101fe04b891d117223dc2d382e5006e205c01c8009013a0afc100807f0211027604b891d11ee0b9445c8289013900de04b891d11ee0b942d3898911720a242cd84a10956002401b8973020a3794399866b14ea15044c8409d888637246e18aa6812f025c045c49f0115025e45c8097102e027420f88f7050e12946f58a45094625ca04ec41f11ee36042d38229117e369204bc4a7095a02f2045c49b1b02256c4c489911c461bec28f407f824612744b94053824619b201dc231149500b671c828f017e28ea014c58d0c35008e08083a300cd007619580d4801f007425180b3001e348c029849d03e201fc3b080c9197a10fc011815502a600ec41d40239a460c0200ec0b3000207b42548a50801f12a425580b303be0004033801d001e0d0427f84a30852008c0458481005201cc0528097071200b413d884f05ee02743018098805b10f422e802d02b2050423687da812f13fc4fa809717bd029667680a4812f01cc27f834103be117456b8217181e213c55782f70c0629fc5bf80970316150c2e1408b800202cc00784ff094610a40458c72814b075c3e08209018e07c2045c0b303be02944d381ea80470004059800f09fe128c214806713aa30c41c48c32801f128c01185b70852019c1c2800f0201008e214801d016600042db8067087a26c409583850046299c0f8853b039e1b82011c49d020211dc435808b005a2a844e9870909021eaa00ec00100420074011834f026902ce000809f095a02ca071ca4f0db102ce000809f01661254474882e8167019c00085b71afe0c8c3c2809f081202cc2528091005602ac02a40b38b3e16ec38786630e2e1a4438886a9013e11fc37287ed050e1294408845508b6106c551843b087204941c681e1042a019202ac49f0011000603b81c100ce015400085b903be02cc2408aa311d902ce2dc81df038216542df871101661b62000c06700aa00042548091038216fc38885950db2153407340018956015425683510b6e019c214853d00020e1202ac077094a07042dc81df154623d42a788288087128c03940018f46165403381c10002054c0aa8055008611fc4b88d6311561c42021ca8116222b645c080430316038c0cd861d037208e431c81f30bf2041a02ac00102aa1e8c25489b10b7201546ef85d88013) (ReplayFast.packedGroup 6 0x27e00084a5019e02b466784a3094e0b1c02e8123013e166417280e3095e123c05c40ad894e04740ad80ad048a0892067c4a3094e333c252800101ee00cc057805703c616f2000cccf003a333c25384a30246000413d82bd05fa0174171811b0b4e033c01b810f0b9a003208dcccf037a03ca000c001199e129c2528123015e155c072c5990cf900060918000819f129c0168ccf019e0052000cccb005a333c25184a7023a03940ef8001053600dc3af80f300ea010402e40758cca191c10085a9043a0ab403a813302b103966aa8db100ae107c02e402d894e333c251802d00221294057807f01ca02e408ac00d019a309c1ab402d823a00b40ad81610f460454112402d8946129c6678bd5058e0174252802d003a048c05f80e501631d24006402d8946129c6678bd501ee035c13e802d0162046c4eb4115835a045458e411b81ca02da08cc3fd020d045e617848b1681043e01b81e9003a03b2044c7530111038e252801d099e020c05b84070caa1c843a88c89166a03cc2518323016e025c071807f0e3a00da061c3750185019e20d80668213122425e410789120eda06cc48907710326244817c817b12240bf40098942002205cc49b001102962218008811f023c4ec406d80422152030c5b102ed010e06480b8807f03643f4402d847201b200ec01d006e003432a8d8109321c1200ec107016e010c05284e1001a00fc04d828f005a025c05e80d3075e00540338275184e007201fc0d300c2169c00684e1016e1954069853300ce105413a82cb198e1bec2f382e3095e1a640848073007e00242d8810f156e1b445ea8704821f07bc0f6886f056a0dbc6ba41098936128c004809706560332052c0f30086041c05b8655001a0294039849b094600245ea8027012d029607984d70caa0adc28f809b0df61be414788dc804f135c2d28027075e10dc37984931a7e37ea00ac0150edd010e021849b020e02dc0528bd50caa1e1c03940a5893a010e00480a5007e010a052c09717aa041c05b8009013e19544f687230dde1b1432a800d0aea02941678c94820f1294039803f00a904165ea87fc8207105c05b403f801a040c04b84b3086e38a405b8bd50a9a00fc04f82ab095a00ca01fc03f020738a425480b6807f025c5ea84b30a9a00fc6d280f102c6169c1718adf013504062cd8083132d03f66e7862e80cb0a241438064811710dc26e40018002022a07dc001191901be000806e8073000401c4037800200da041c00101050256000809480bb000402e40f5800203d2036c00100d903de000887481e7000415f40ed800221a2075c00110f1039e000841081c7000470d40df80022732026c001009903660008a8c81af000471240d580021ec2069c0010ef1033e0008746818f00043de40c38002121205fc001129902ee00088da816f000444c40b38002255a057c0010ffd02ae0008812815300043ee409f8002220204dc00110f9025e00088a28127000447240918002215a044c00110c9021e00088f280f300044834077800220e2032c0011185018e000890c80bf000441a405780021fd2028c001105900ce00087e0802700043f7401180022012006c001002200344bc40118066002c008400d8002004c4c68035001a2484028881d0b3219f466580be8027000402b800900a22074008800d124200cc005897902061022008c001001a248420482890b36004c008898d006a19f466584a309a60a7a01ac4a5008900460008013001a248402b84bf0021004e00084090b36019c02b84a7029a2634598841b1b12322c031400d8002015c004800d094e2634598806512c2004c033888f00c5004e01a8031002500d60008033001a129c032896100f212ac4bc80571662060c2048077050e0b3400487d9006a021c17182dd052e017a043c3150bc9017e00082fd05ba0b7c2c7884f0d3a22ec08e805f006d01e60008057001a129c59880770012058c03c803512f101e6255800c806b169c58486c50e72172a009c00100ae0024019800d094e263403b87d9004200d405b801305c6058c2f1806280cb12b40064063895625e2006c00100ae002403c8979086e0194019800d008a1294598898d0812207403b82870b4e166c3ec8ae1071603b432b832319161af403185dd1a5616442c5858f09de0eb401b8afd19a2094203cc089001b0004204800d131a021c25184d2801b0004204881d0b36015c0068009096601e426981850952033c4b0400d881201dc143806519660004019823900ae00242048077103a0194043898d166200344bc8089895201160008dea801b0a1c21b8b09007e1b043638ccb0d56176c31a82a10f7e34dc2788309031a063c022847b0019021e00084a51bd601e620484df00ed0196000840909a6128c204806500ae01dc00085a70b362cc46d24065800237ac032840880ef000420f88fa80c71af4644855d19b1015e000849b131a015c4b0841700c615b42f3835b0811015e000840900ca018c2cd867d1996015c6a24065800212b425484d280c700040314057883e000402b8063893e37aa02cc5671139015e000849d00a210242698763124101462568001094e26344b08051081100ce000886d01fa102200fc00102990046000898d0012019c40e80bb11f6102408189790092007c436400f867e015a006c3c90135001e259802a8003))) (q (q (ReplayFast.packedGroup 6 0x12a406f84290022007412b859b016900460808010806b333c00580530956128c25480df015e35fc19181148047333c0058d7f199e12ac254802f087a0d3c37f8619155e0cbc00e82fd0442166c67882d71b0e008a008c01101a100c62318cb70211008e0228026804300c42558151021a117425480530946002c667814f085205140118aa50aaa11a40104031999e002c38a845d0a02141c251843d0a7616c41b3806108e6044c2b5837101962e8200ac031052a330c0e68e471549002e251843d005e002c2d8803b025e04ac2118035001610f44458ba10845002e66780f30076047400584a9005e00542cd803d05462b84020c1e300bd005606b80150102026a01ecccf001612a406b865a8077333c4d88323136600dc00584a901ae03b427c403581b62884088402f8e5a324c20080490082014c1418108805b14f45d3402781e61c94006401f811202ca00dc0570246018a00ac10300e5001e2538167000b129c00484ad000e001401b800d002a13f40594015801a001401b84d50b2e12cc71484ab017e10dc00a82210bc217ac01e80ba802b12cc16f82e105c60a1414785cf0b4e01ba003c4ad000a058c003810f006e12ac059802b01160032003c163000e12b400684b300de38a442687330d7e12ac58480be800f001401b8015000e165c7054007802a058c003800c802b12ac0b18005006e12b414784b3017e2c2436186c50dde1ce40068a4914e21742003c3af092239a403440058012129c00e800d095a007c00284af0956001c06f801b075e37bc079876f1c72005200dc0d5002a03cc07584d70b4a1ccc01a81fb0465001e2538005095612b4006801d003e001c1d7841f0176169c00d80f309ae00d2003c4a7000a12ac2568119095e007c0038a4b1b5a08bc0b78d4d02120fdc6344007801a001c6f780f2800f1dbc00380271c5200aa013c07f061a1944066400589560012003c0df0065001625384ad003a007c002859d005a00bc013876f0b36003407984d7000e00d2013c03b004d00d62cd80b3017602fc143843709661c1c39980ea805f12b4253858b005a00742cd800d003e1c7407985b5000e00d2016c5b101e61584016402785d638e40b84005894e12b4002850b0ac2009c016c42901be142c29d8c76804f00140138dad05d638e401d816f032630e40b8827f1a0e0dac6af8506804f129c00e859b001a12b400f8007016602ec259804a800f0ebc01380071bdd001625384ad01e6107c01680050ede037a002c76f03de07b4253800d095a10a44df802f008600cc03f8004808700ac3718092805f138427f802f14f500161d7862d1892041c1ff8004805b03cc253800d095a007c55b875f0646037c019802d04f6093c12b82fd01420b5c085403381661b8c05d402d819a1a7c3818572804310a406f81171845006e25780d5002a037c6634017805a01d400b80b9094a041c253801b004203e40f7804f084e000427f839509461334021804701d210940468e310065011e67080470292092461c404380361334251804f004202e403a84a7009a2fec086809c8043013c00d8427002e01d425284a7099a00842848507072a357a01ac08501750086516834907360cf430c832f1a3a095c6f48525011e09fc0ba852a803701d403d84a30086016c1278221017212942538001006a03cc00684d70ac200842a3801b017d016e021807b094602e403a84a7094a000413d80351946008405f856f0b322d5a010c00d020e0ebc56a8237004200c4098404380f603cc006803509ae016c1408043049e0b8c11085a519ce151a02dc075002e01ec51684a5094e14fc02d889700fa0cbc72380210b1e030203ec01700f628b403a805b0a7e225c11880c10b1e270c267407b803a077c0798001099e12bc3a682a280eb12e40278421099d013e29d802c809b12940008561009a003401a810700662b540d783af05fa192405b404d894e12942b08001019200ce0838a9f15b6122c56a402d894a129c0798001006a158425180b9003a2b74006873f01b231c41d780bf153a11ac2d280e1058e02ea00bc4a5006e013400b80f3000204f400e4017800200dc07980ed063607d40284011875e0032001c065053d000625384a3005a333c00b805d00062f5400084a5017e004406380b9006618a426784210aae016c33b80628067129c00b84a3199e01745ea84af006a2112014c2a7006d005e25284a3199e00042538011023a0b1c20f815b02c2091418c8a2e8007047400182c70286056a001c4a3199e129c02e80010946333c0018063094e00445ea84a5017e155c33b80b88007129c0168ccf0946000408e809717aa129405f841f009e017413d82870aae0a9c33e8037199601d414e801701e5000625184a7199e027c20f805d000203dc00180331c26332c25280af0abe0392001c02d199e129c04f80010b32048c06980c3005206d400184b900fa016a014c4a7005a16640008ccf013e048c06180d3015a04740ac807d00f612e402d81b118de00a4076813880b70374176805a8187333c06980e3099e04dc171851b00b71f2c02d4003805a333c09180d30002129c04f80ad019e06d408e84bf08d2050458e8a391342000c51980c30d721a2a067c1b50842109c28d853f05fa099c02382df052e12da056c4a5094e04746a48c030dfe056426784690045) (ReplayFast.packedGroup 5 0x1c142e487330dde198400a8002801f003c00b800100120014010841f00ae018c03582a7064600dc1ed81df156d003e000859b004200c2004c59b00420a2400485c90cc20a7c002800101f500260078009004a0242007c009000a00bc0144009800a166c01085c90cc20b3401681df0012004c087859b001e02d41274013800a004c057400f8b36008411087050dde003c0068c950149003e11082cd0b360084013800f0b6209cc75240138512008452280be801f0884166859b0042320401385b10fa62adc270806d13d614ba004c2cd000a166c01085c90cc200b43908669001e088453a82e30012060402a400983be28b41668008801f0b34002859b00421724330802d03be1b6437d824f04f615ba004c0090146043a004c1df05a2043c009800f00b100160048035000a129c25680330b3602c2004c039023a029c25384ad001200846fc8733007603bc043403b8b3600842b8806e807300d40028019804200e41ed8cb30cbe077c087828500ca0c8c55b882b003100d600380350b3600ec3fe80768077166c01086d90e6604742e180ef014e010201ac59b004203d2019c099082e01e2018c00701e900be0108672805b355400d82a2805300940544023817200740118055008a00a401b800d09320d6a014c58f0052003c6688562805300342c78295052e22ec06f801d0b361d22011c01d001a00142a680230052166c55b875f0f360c8c03380df01560d2c035802a8047003407984d70b4a008c006854d0b3615bc13d824f0442009a011c6fb0df207ec64480fc8043153400640159966007c0064007800e107c010801500190086008800b01ce03fc02e40158022166c45587330a9a1c843738015003f1604142857d01f90056659801180a20414005cccf0016077c0088037187e0032005c0150016333c25184a901bd005625480150016128c2144015999e004408780110016333c01640118016333c01084a3095210a406f80111362014c1a78341002a140c00680d90c56319c30d83af01a9005600f802113620d041a7805309560044667800b094612a406f8429002a08e40f68023028a050455280310bbe2d6463a848b18cd008e587802306320562011ca7f018a2dfa00ac01f004226c41a7805309560044667800b094612a406f8429005e10f437f8a7f0c3e1f3c0f880831b0e005407980bd012a06245ac401f8042333c008800b094612a406f842915ad0046010801109fe26c2008cccf0016007c0088d7e803f128c2548ccf00a6002c06f802f00660032008c03500460c8c667800b094612a406f8557002201cc2cd801f13ae09ec12b4011999e002c02984ab0946)) (q (ReplayFast.packedGroup 2 0x62000c41f000200142cd80210b921984003802b015601c404340078b3600842e486610e0a1bbc36c87330df6003c003800d003e00fc6c78022801f166c01086d90e661c1437787210966003401080f10af632a452d400384720024002859b0042000c00d80f4800708e40034001801e00042cd80210db2) (ReplayFast.packedGroup 0 0xccf0016000c000801080070074000c0030012000403b80050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25273 : (runProg 6 (evenMask 217) (s25273,get4 s25273 0) p25273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h55 h56 h63 h64 h76 h80 h84 h90 h96 h107 h108 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5015,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z926 20),Z6885,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2021 71),Z7706,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3380⟩,⟨⟨Z194,(R Z5338 u90 90),Z194,Z194⟩,⟨(R u96 Z1222 96),(R (R Z7032 u52 52) u108 108),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2259,Z3633⟩,⟨⟨(R Z386 u80 80),Z5530,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z7259,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,(R (R Z2607 u118 118) u122 122),Z3830⟩,⟨⟨Z651,Z5826,Z651,Z651⟩,⟨Z1827,(R (R (R Z7484 u52 52) u80 80) u108 108),Z1827,Z1827⟩,(R u57 Z2946 57),Z4323⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z5197 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z6901,Z1023,Z1023⟩,⟨Z2061,(R (R Z7752 u28 28) u52 52),Z2061,Z2061⟩,Z3428⟩,⟨⟨Z290,(R (R Z5378 u90 90) u117 117),Z290,Z290⟩,⟨(R Z1312 u28 28),(R Z7068 u80 80),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u126 (R u110 Z2384 110) 126),Z3689⟩,⟨⟨Z450,(R Z5582 u117 117),Z450,Z450⟩,⟨Z1706,(R Z7300 u80 80),Z1706,Z1706⟩,Z2658,Z3873⟩,⟨⟨(R u7 Z716 7),Z6715,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1863,Z7547,Z1863,Z1863⟩,(R u57 Z3020 57),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5254 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,(R Z6933 u80 80),Z1086,Z1086⟩,⟨(R u121 Z2119 121),(R Z7785 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨(R u71 Z318 71),Z5424,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1391,(R Z7126 u52 52),Z1391,Z1391⟩,Z2459,Z3737⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5696,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1746,(R Z7357 u28 28),Z1746,Z1746⟩,Z2726,Z4068⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z6814 u108 108),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1928,(R (R Z7593 u28 28) u108 108),Z1928,Z1928⟩,(R (R (R Z3118 u108 108) u122 122) u128 128),Z4650⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z6980 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2226 107),(R (R Z7828 u52 52) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3570⟩,⟨⟨(R u7 Z335 7),Z5467,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7174,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2535 121),Z3780⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z5748 u117 117),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R Z1787 u43 43),(R Z7417 u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4260 u90 90)⟩,⟨⟨(R u20 Z866 20),Z6863,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u110 Z1968 110),(R Z7626 u55 55),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3328,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5030,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z6889,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2031,Z7720,Z2031,Z2031⟩,Z3386⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5356 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),Z7047,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2295,Z3644⟩,⟨⟨(R u1 Z398 1),Z5544,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1669 1),Z7278,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R Z2612 u118 118) u122 122),Z3837⟩,⟨⟨Z657,Z5841,Z657,Z657⟩,⟨Z1836,Z7495,Z1836,Z1836⟩,(R u121 Z2956 121),Z4342⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5202 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z6918,Z1046,Z1046⟩,⟨(R Z2077 u120 120),(R (R Z7757 u28 28) u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3445⟩,⟨⟨Z296,(R Z5392 u90 90),Z296,Z296⟩,⟨(R Z1363 u28 28),(R Z7076 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 (R u110 Z2391 110) 126),Z3708⟩,⟨⟨(R Z462 u12 12),Z5661,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1717,(R (R Z7305 u52 52) u80 80),Z1717,Z1717⟩,Z2662,Z3877⟩,⟨⟨(R u7 Z723 7),(R Z6733 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1869 u108 108),(R (R Z7563 u55 55) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z3033 57),Z4487⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5261,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z6939 u80 80),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z7803,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3512⟩,⟨⟨(R u71 Z322 71),Z5447,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1427 96),(R Z7143 u52 52),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R (R Z2475 u46 46) u64 64),Z3750⟩,⟨⟨(R u107 Z532 107),Z5712,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1754,Z7367,Z1754,Z1754⟩,(R (R Z2743 u55 55) u61 61),(R Z4192 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z6829 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1943,Z7599,Z1943,Z1943⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5301,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6993 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2233 107),(R Z7836 u55 55),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3589⟩,⟨⟨(R u7 Z339 7),Z5482,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1574 u32 32),(R Z7186 u52 52),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2548 121),Z3786⟩,⟨⟨Z621,Z5766,Z621,Z621⟩,⟨(R u107 Z1793 107),(R Z7438 u80 80),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z2876 u120 120) u127 127),(R Z4284 u90 90)⟩,⟨⟨(R u20 Z879 20),Z6869,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1984 7),(R Z7646 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5038 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z6893,Z969,Z969⟩,⟨(R u56 Z2038 56),(R (R Z7732 u52 52) u55 55),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5365 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),Z7056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2319 u46 46) u61 61),Z3656⟩,⟨⟨(R u65 Z421 65),Z5560,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R (R Z7288 u52 52) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645,Z3859⟩,⟨⟨Z683,(R Z5858 u117 117),Z683,Z683⟩,⟨Z1847,(R Z7510 u52 52),Z1847,Z1847⟩,(R u121 Z2963 121),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5215,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z6923,Z1054,Z1054⟩,⟨(R Z2081 u120 120),(R (R Z7761 u28 28) u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3452⟩,⟨⟨(R u7 Z304 7),(R Z5398 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,Z7090,Z1372,Z1372⟩,Z2403,Z3715⟩,⟨⟨(R Z491 u90 90),(R Z5668 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1729,Z7314,Z1729,Z1729⟩,Z2694,Z3881⟩,⟨⟨(R u71 Z746 71),Z6773,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,(R Z7578 u28 28),Z1893,Z1893⟩,(R u121 (R u107 Z3058 107) 121),Z4548⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5270,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1125 u118 118),(R (R Z6944 u52 52) u80 80),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2145,(R Z7812 u108 108),Z2145,Z2145⟩,Z3522⟩,⟨⟨(R u71 Z327 71),Z5454,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7160,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2507,Z3757⟩,⟨⟨(R u76 Z575 76),(R Z5728 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1759,Z7383,Z1759,Z1759⟩,(R u62 Z2780 62),Z4216⟩,⟨⟨(R u65 Z847 65),(R Z6842 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R Z7614 u108 108),Z1951,Z1951⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5316 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z7003,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z7842 u52 52) u55 55),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3608⟩,⟨⟨(R u7 Z343 7),(R Z5490 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1585 96),Z7221,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2567,Z3803⟩,⟨⟨Z631,(R Z5775 u117 117),Z631,Z631⟩,⟨(R u107 Z1808 107),(R Z7455 u80 80),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6873 u55 55),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z7673,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353,Z4972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5047 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R Z6897 u108 108),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u56 Z2046 56),(R Z7743 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3422⟩,⟨⟨Z269,(R Z5371 u90 90),Z269,Z269⟩,⟨(R Z1282 u90 90),Z7062,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2347 u125 125),Z3672⟩,⟨⟨(R u65 Z431 65),(R Z5568 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),(R Z7294 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,Z3863⟩,⟨⟨(R u7 Z707 7),Z6269,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1854,(R Z7520 u52 52),Z1854,Z1854⟩,(R u62 (R u57 Z2971 57) 62),Z4384⟩⟩,⟨⟨⟨Z35,Z5233,Z35,Z35⟩,⟨Z1076,(R Z6928 u108 108),Z1076,Z1076⟩,⟨(R u57 Z2091 57),Z7770,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3470⟩,⟨⟨(R u7 Z312 7),(R Z5406 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1384,Z7112,Z1384,Z1384⟩,(R u107 Z2432 107),Z3729⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5687,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1738,(R Z7341 u52 52),Z1738,Z1738⟩,(R (R Z2714 u84 84) u120 120),Z3885⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z6804 u52 52),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1922 u117 117),(R Z7589 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3092 u52 52) u64 64),(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5285,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z6961 u28 28),Z1129,Z1129⟩,⟨(R Z2161 u46 46),(R Z7823 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3564⟩,⟨⟨(R u71 Z331 71),(R Z5460 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1487,(R (R Z7168 u52 52) u108 108),Z1487,Z1487⟩,(R u57 Z2521 57),Z3763⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z5739 u117 117),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1763,(R Z7390 u52 52),Z1763,Z1763⟩,(R u62 (R u56 Z2787 56) 62),Z4248⟩,⟨⟨(R u65 Z854 65),Z6856,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z7621 u52 52),Z1957,Z1957⟩,Z3321,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5322 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1175 71),Z7022,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2241 107),(R (R Z7849 u52 52) u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3613⟩,⟨⟨(R u71 Z364 71),Z5501,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z7242,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R Z2586 u52 52),Z3826⟩,⟨⟨Z646,(R Z5784 u117 117),Z646,Z646⟩,⟨Z1820,(R (R Z7472 u52 52) u80 80),Z1820,Z1820⟩,(R u57 Z2939 57),(R Z4308 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z6879 u52 52) u108 108),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2013 71),(R Z7677 u55 55),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373,(R Z4998 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5017 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,(R Z6886 u80 80),Z928,Z928⟩,⟨(R u71 Z2022 71),Z7712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5352 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z7036 u52 52) u55 55),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R Z2264 u12 12) u43 43),Z3635⟩,⟨⟨Z387,Z5535,Z387,Z387⟩,⟨Z1659,Z7262,Z1659,Z1659⟩,(R (R Z2608 u118 118) u122 122),Z3831⟩,⟨⟨Z652,Z5830,Z652,Z652⟩,⟨Z1829,(R (R Z7486 u52 52) u80 80),Z1829,Z1829⟩,(R u57 Z2947 57),Z4328⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5198 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R Z6902 u80 80),Z1028,Z1028⟩,⟨Z2067,(R Z7754 u28 28),Z2067,Z2067⟩,Z3430⟩,⟨⟨Z292,(R Z5380 u90 90),Z292,Z292⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7070 u80 80),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u126 (R u110 Z2386 110) 126),Z3691⟩,⟨⟨Z459,Z5653,Z459,Z459⟩,⟨Z1712,(R Z7301 u80 80),Z1712,Z1712⟩,Z2659,Z3874⟩,⟨⟨(R u7 Z719 7),(R Z6716 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1866 u108 108),(R Z7548 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3022 57),Z4416⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5256,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R Z6934 u80 80),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7798,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3503⟩,⟨⟨(R u71 Z319 71),Z5429,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1392,(R Z7131 u28 28),Z1392,Z1392⟩,Z2461,Z3738⟩,⟨⟨(R u76 Z525 76),(R Z5703 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1750,(R (R Z7360 u28 28) u52 52),Z1750,Z1750⟩,Z2738,(R Z4107 u117 117)⟩,⟨⟨Z811,(R Z6816 u52 52),Z811,Z811⟩,⟨Z1931,(R Z7594 u28 28),Z1931,Z1931⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),Z4654⟩⟩,⟨⟨⟨Z88,(R Z5294 u117 117),Z88,Z88⟩,⟨(R u7 Z1143 7),Z6986,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2228 107),(R (R Z7832 u52 52) u55 55),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3572⟩,⟨⟨(R u7 Z336 7),(R Z5469 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,Z7179,Z1553,Z1553⟩,(R u121 Z2541 121),Z3782⟩,⟨⟨Z599,Z5762,Z599,Z599⟩,⟨Z1788,(R (R Z7419 u80 80) u108 108),Z1788,Z1788⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4272 u90 90)⟩,⟨⟨(R u20 Z875 20),Z6864,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1973 u118 118),(R (R Z7632 u52 52) u55 55),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3331,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5032 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),Z6890,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2032,(R Z7721 u52 52),Z2032,Z2032⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5359 u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1245 57),(R Z7051 u52 52),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2310,Z3645⟩,⟨⟨(R u1 Z405 1),(R Z5547 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1672 1),(R Z7281 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613,Z3839⟩,⟨⟨Z663,Z5845,Z663,Z663⟩,⟨(R Z1839 u52 52),Z7496,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z2957 121),Z4344⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5204 u90 90) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z6919,Z1047,Z1047⟩,⟨Z2078,(R (R Z7758 u28 28) u55 55),Z2078,Z2078⟩,Z3446⟩,⟨⟨Z297,(R (R Z5393 u90 90) u117 117),Z297,Z297⟩,⟨(R Z1364 u28 28),(R Z7077 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 (R u110 Z2393 110) 126),Z3710⟩,⟨⟨(R u76 Z470 76),Z5664,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1723,(R (R Z7306 u55 55) u80 80),Z1723,Z1723⟩,Z2663,Z3878⟩,⟨⟨(R u7 Z725 7),Z6742,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1870 u108 108),(R (R Z7566 u52 52) u55 55),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z3046 121),Z4528⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5264 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z6940 u80 80),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z7806 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517⟩,⟨⟨(R u71 Z324 71),Z5449,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z7147,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,(R (R Z2478 u46 46) u64 64),Z3752⟩,⟨⟨(R u107 Z535 107),(R Z5713 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1755,Z7371,Z1755,Z1755⟩,(R Z2744 u61 61),Z4196⟩,⟨⟨(R u65 Z840 65),Z6833,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1945 u46 46),Z7606,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5305,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6995 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2234 107),(R Z7837 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3591⟩,⟨⟨(R u7 Z340 7),Z5486,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1580 96),(R Z7196 u80 80),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R Z2556 u117 117),Z3787⟩,⟨⟨Z623,Z5768,Z623,Z623⟩,⟨(R u107 Z1796 107),(R (R Z7444 u28 28) u80 80),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2877 u117 117) u127 127),(R Z4286 u90 90)⟩,⟨⟨Z882,(R Z6870 u108 108),Z882,Z882⟩,⟨(R u7 Z1986 7),(R (R Z7650 u28 28) u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3341,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5040,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z971 20),Z6894,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2041,(R Z7735 u28 28),Z2041,Z2041⟩,Z3415⟩,⟨⟨Z247,(R Z5366 u90 90),Z247,Z247⟩,⟨(R u121 Z1277 121),Z7057,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2320 u46 46) u61 61),Z3661⟩,⟨⟨(R u65 Z422 65),Z5564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R Z7290 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,Z3860⟩,⟨⟨(R u110 Z687 110),(R Z5864 u117 117),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1848,(R Z7512 u28 28),Z1848,Z1848⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4362⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z6925,Z1060,Z1060⟩,⟨(R Z2082 u120 120),(R (R (R Z7764 u28 28) u52 52) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3454⟩,⟨⟨(R u7 Z305 7),(R (R Z5399 u90 90) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1375,(R Z7097 u28 28),Z1375,Z1375⟩,(R u63 Z2404 63),Z3725⟩,⟨⟨Z493,Z5670,Z493,Z493⟩,⟨Z1730,(R Z7322 u28 28),Z1730,Z1730⟩,Z2695,Z3882⟩,⟨⟨(R u71 Z748 71),(R Z6787 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1919,Z7582,Z1919,Z1919⟩,(R u121 Z3059 121),Z4562⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5271,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6953,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2151,(R (R Z7813 u52 52) u108 108),Z2151,Z2151⟩,Z3524⟩,⟨⟨(R u71 Z328 71),Z5456,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7161 u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2509 57),Z3759⟩,⟨⟨(R u76 Z580 76),Z5730,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1760,(R Z7384 u108 108),Z1760,Z1760⟩,(R u62 Z2781 62),Z4224⟩,⟨⟨(R u65 Z849 65),(R (R Z6844 u28 28) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u110 Z1952 110),Z7618,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z3317,Z4703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5317 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z7010,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7844 u52 52) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3609⟩,⟨⟨(R u7 Z344 7),Z5492,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1591,(R Z7223 u108 108),Z1591,Z1591⟩,(R Z2581 u52 52),Z3805⟩,⟨⟨Z635,Z5777,Z635,Z635⟩,⟨Z1814,(R (R Z7459 u52 52) u80 80),Z1814,Z1814⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6874 u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z7674 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355,(R Z4975 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5049,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6898,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u56 Z2047 56),(R (R Z7744 u28 28) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3424⟩,⟨⟨Z270,(R Z5374 u90 90),Z270,Z270⟩,⟨Z1296,Z7063,Z1296,Z1296⟩,(R u126 (R u110 Z2377 110) 126),Z3674⟩,⟨⟨Z436,Z5570,Z436,Z436⟩,⟨(R u65 Z1701 65),(R Z7295 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652,Z3864⟩,⟨⟨(R u7 Z710 7),(R (R Z6565 u28 28) u55 55),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1856,(R Z7525 u28 28),Z1856,Z1856⟩,(R u62 (R u57 Z2972 57) 62),Z4392⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z6930 u52 52),Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z7776,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3471⟩,⟨⟨(R u7 Z315 7),(R (R Z5408 u90 90) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1388,(R Z7114 u108 108),Z1388,Z1388⟩,(R u107 Z2434 107),Z3732⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5689 u117 117),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1740,Z7347,Z1740,Z1740⟩,(R (R Z2717 u84 84) u120 120),Z3886⟩,⟨⟨(R Z780 u12 12),(R Z6808 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1923 u117 117),(R Z7590 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5286,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z6965,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),Z7824,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3566⟩,⟨⟨(R u71 Z332 71),Z5462,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7171 u55 55),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2522 57),Z3775⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5741,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1764,(R (R Z7393 u52 52) u108 108),Z1764,Z1764⟩,(R u62 Z2789 62),(R Z4254 u90 90)⟩,⟨⟨(R u65 Z856 65),Z6858,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u110 Z1961 110),(R Z7622 u55 55),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z3322,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5323 u90 90) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1182,(R Z7023 u108 108),Z1182,Z1182⟩,⟨Z2253,(R (R (R Z7851 u52 52) u55 55) u108 108),Z2253,Z2253⟩,Z3620⟩,⟨⟨(R u71 Z366 71),(R Z5504 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z7246 u52 52),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,Z2589,Z3827⟩,⟨⟨Z647,Z5818,Z647,Z647⟩,⟨Z1822,(R Z7474 u80 80),Z1822,Z1822⟩,(R u57 Z2940 57),Z4316⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6880 u55 55) u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z7691 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5019,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z6887,Z943,Z943⟩,⟨(R u71 Z2023 71),Z7718,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5353 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z7037,Z1235,Z1235⟩,(R (R Z2267 u12 12) u43 43),Z3641⟩,⟨⟨(R u1 Z389 1),(R Z5538 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R Z7270 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2610 u122 122),Z3833⟩,⟨⟨Z653,(R Z5833 u117 117),Z653,Z653⟩,⟨Z1831,(R (R (R Z7488 u52 52) u55 55) u80 80),Z1831,Z1831⟩,(R (R u57 Z2948 57) u61 61),Z4332⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5200 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z6911,Z1032,Z1032⟩,⟨Z2071,(R (R Z7755 u28 28) u108 108),Z2071,Z2071⟩,Z3441⟩,⟨⟨Z294,(R Z5390 u90 90),Z294,Z294⟩,⟨Z1341,(R (R Z7072 u28 28) u80 80),Z1341,Z1341⟩,(R u126 (R u110 Z2388 110) 126),Z3692⟩,⟨⟨Z460,Z5656,Z460,Z460⟩,⟨Z1714,(R Z7302 u80 80),Z1714,Z1714⟩,Z2660,Z3875⟩,⟨⟨(R u7 Z720 7),Z6725,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1867,(R Z7557 u108 108),Z1867,Z1867⟩,(R u63 (R u57 Z3029 57) 63),Z4469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5258,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R Z6936 u28 28) u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7799 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3505⟩,⟨⟨(R u71 Z320 71),Z5443,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,(R (R Z7135 u28 28) u52 52),Z1393,Z1393⟩,Z2463,Z3739⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5709,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1752,(R (R Z7361 u28 28) u55 55),Z1752,Z1752⟩,(R (R Z2740 u55 55) u61 61),(R Z4108 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z6817 u55 55),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1934,(R (R Z7595 u28 28) u52 52),Z1934,Z1934⟩,(R (R Z3121 u108 108) u122 122),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5296,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6990 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2230 107),Z7834,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3575⟩,⟨⟨(R u7 Z337 7),Z5471,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1566 63),Z7182,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2542 121),Z3783⟩,⟨⟨Z609,Z5763,Z609,Z609⟩,⟨(R Z1790 u43 43),(R (R Z7422 u55 55) u80 80),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2874 u117 117) u120 120),(R Z4274 u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z6865 u108 108),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,Z7637,Z1977,Z1977⟩,Z3333,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5034,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z967 u84 84),(R Z6891 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u56 Z2033 56),(R Z7722 u55 55),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5361 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),Z7054,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2316 u46 46) u61 61),Z3647⟩,⟨⟨(R u65 Z415 65),Z5549,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1680,(R Z7282 u55 55),Z1680,Z1680⟩,(R (R Z2635 u52 52) u55 55),Z3854⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5848 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1844 u52 52),(R Z7499 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2961 121),Z4350⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5206 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z6920,Z1049,Z1049⟩,⟨(R Z2079 u120 120),(R (R Z7759 u28 28) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3447⟩,⟨⟨Z298,(R Z5395 u90 90),Z298,Z298⟩,⟨(R Z1365 u28 28),(R (R Z7078 u80 80) u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 (R u110 Z2394 110) 126),Z3712⟩,⟨⟨(R u76 Z479 76),Z5665,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1724,Z7307,Z1724,Z1724⟩,Z2664,Z3879⟩,⟨⟨(R u71 Z742 71),Z6758,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z7568 u28 28),Z1871,Z1871⟩,(R u121 (R u107 Z3047 107) 121),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5266,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z6941 u80 80),Z1114,Z1114⟩,⟨Z2136,(R Z7808 u108 108),Z2136,Z2136⟩,Z3519⟩,⟨⟨(R u71 Z325 71),(R Z5450 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,Z7153,Z1447,Z1447⟩,(R u110 Z2482 110),Z3754⟩,⟨⟨(R u107 Z538 107),Z5715,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1757,Z7377,Z1757,Z1757⟩,(R u62 (R u56 Z2774 56) 62),Z4200⟩,⟨⟨(R u65 Z843 65),(R Z6837 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1949 u46 46),Z7612,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6996 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2235 107),(R (R Z7838 u52 52) u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3593⟩,⟨⟨(R u7 Z341 7),Z5488,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1581 96),Z7209,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2560,Z3789⟩,⟨⟨Z625,(R Z5770 u117 117),Z625,Z625⟩,⟨(R u107 Z1799 107),(R (R Z7447 u28 28) u80 80),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R Z4288 u90 90)⟩,⟨⟨Z897,Z6871,Z897,Z897⟩,⟨(R u7 Z1990 7),Z7654,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351,(R Z4962 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5043 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),Z6895,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u56 Z2042 56),(R (R Z7739 u28 28) u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3417⟩,⟨⟨Z267,(R Z5367 u90 90),Z267,Z267⟩,⟨(R u121 Z1279 121),(R Z7058 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u110 Z2325 110),Z3663⟩,⟨⟨(R u65 Z424 65),Z5566,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),(R (R Z7292 u52 52) u55 55),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2647,Z3861⟩,⟨⟨(R u110 Z696 110),Z6005,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1850,Z7516,Z1850,Z1850⟩,(R u62 (R u57 Z2966 57) 62),Z4364⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),Z6926,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R (R Z7766 u28 28) u52 52),Z2083,Z2083⟩,Z3458⟩,⟨⟨(R u7 Z306 7),(R Z5401 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,Z7101,Z1376,Z1376⟩,(R Z2423 u43 43),Z3726⟩,⟨⟨(R Z514 u12 12),Z5680,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1734,Z7326,Z1734,Z1734⟩,Z2700,Z3883⟩,⟨⟨(R u71 Z749 71),(R Z6796 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u117 117),(R Z7586 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 (R u107 Z3060 107) 121),Z4570⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5273 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6954,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2157 u46 46),(R (R Z7817 u52 52) u55 55),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3531⟩,⟨⟨(R u71 Z329 71),Z5457,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7162 u55 55),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2512 57),Z3760⟩,⟨⟨(R u76 Z586 76),(R Z5734 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1761,(R Z7386 u52 52),Z1761,Z1761⟩,(R u62 (R u56 Z2783 56) 62),Z4228⟩,⟨⟨(R u65 Z851 65),(R (R Z6846 u28 28) u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z7619 u108 108),Z1954,Z1954⟩,Z3318,Z4704⟩⟩,⟨⟨⟨Z141,(R Z5319 u90 90),Z141,Z141⟩,⟨(R u71 Z1172 71),Z7016,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7846 u52 52),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3610⟩,⟨⟨(R u71 Z361 71),(R Z5495 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1605 u127 127),Z7232,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2582 u52 52),Z3806⟩,⟨⟨Z637,(R Z5779 u117 117),Z637,Z637⟩,⟨Z1818,(R Z7462 u80 80),Z1818,Z1818⟩,(R u57 Z2933 57),(R Z4306 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z6876 u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),Z7675,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3359,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5052 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z6899 u52 52),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2052,(R (R Z7746 u28 28) u52 52),Z2052,Z2052⟩,Z3425⟩,⟨⟨Z271,(R Z5375 u90 90),Z271,Z271⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7064 u108 108),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 (R u110 Z2380 110) 126),Z3675⟩,⟨⟨Z440,Z5575,Z440,Z440⟩,⟨(R u65 Z1703 65),(R (R Z7297 u28 28) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,Z3866⟩,⟨⟨(R u7 Z713 7),(R Z6681 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1857,(R (R Z7529 u28 28) u52 52),Z1857,Z1857⟩,Z3018,Z4396⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z6931 u55 55),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7782,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3472⟩,⟨⟨(R u7 Z316 7),(R Z5410 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1389,(R Z7116 u52 52),Z1389,Z1389⟩,(R Z2451 u127 127),Z3733⟩,⟨⟨(R Z519 u43 43),Z5691,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1741,(R Z7353 u28 28),Z1741,Z1741⟩,(R (R Z2718 u84 84) u120 120),Z4056⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z6811,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1924,(R Z7591 u28 28),Z1924,Z1924⟩,(R (R Z3094 u28 28) u64 64),Z4584⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5288 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z6976,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z2180 110),(R Z7825 u52 52),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3568⟩,⟨⟨(R u71 Z333 71),Z5465,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7172 u52 52) u55 55),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2524 57),Z3776⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5743 u117 117),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1765,(R Z7405 u80 80),Z1765,Z1765⟩,(R u62 Z2790 62),(R Z4256 u90 90)⟩,⟨⟨Z859,(R Z6859 u108 108),Z859,Z859⟩,⟨Z1963,(R Z7623 u108 108),Z1963,Z1963⟩,Z3323,Z4935⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5325 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z7025 u52 52),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2254,Z3627⟩,⟨⟨(R u71 Z367 71),Z5522,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z7251 u28 28),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,Z2596,Z3828⟩,⟨⟨Z649,(R Z5819 u117 117),Z649,Z649⟩,⟨Z1823,(R (R Z7477 u52 52) u80 80),Z1823,Z1823⟩,(R u57 Z2941 57),Z4321⟩,⟨⟨(R u20 Z922 20),(R (R Z6883 u52 52) u55 55),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2018 71),(R (R Z7695 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3376,(R Z5008 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5029,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,Z6888,Z958,Z958⟩,⟨Z2030,(R Z7719 u108 108),Z2030,Z2030⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5355 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R Z7038 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2268 u12 12),Z3642⟩,⟨⟨(R u1 Z392 1),Z5540,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),(R Z7276 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2611 u118 118) u122 122),Z3835⟩,⟨⟨Z654,(R Z5839 u117 117),Z654,Z654⟩,⟨Z1833,(R Z7491 u28 28),Z1833,Z1833⟩,(R u121 Z2955 121),Z4340⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5201 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z6915 u52 52),Z1044,Z1044⟩,⟨Z2074,(R Z7756 u28 28),Z2074,Z2074⟩,Z3443⟩,⟨⟨Z295,(R Z5391 u90 90),Z295,Z295⟩,⟨Z1358,(R Z7073 u80 80),Z1358,Z1358⟩,(R u126 (R u110 Z2390 110) 126),Z3696⟩,⟨⟨(R Z461 u12 12),(R Z5659 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1715,(R (R Z7303 u80 80) u108 108),Z1715,Z1715⟩,Z2661,Z3876⟩,⟨⟨(R u7 Z722 7),Z6732,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1868 u108 108),(R Z7559 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u63 (R u57 Z3031 57) 63),Z4486⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5260,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R Z6937 u80 80),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7800,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3510⟩,⟨⟨(R u71 Z321 71),Z5444,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z7139,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,Z2472,Z3741⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5710,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1753,Z7364,Z1753,Z1753⟩,(R (R Z2741 u55 55) u61 61),Z4116⟩,⟨⟨(R u1 Z817 1),Z6823,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R (R Z7596 u28 28) u55 55),Z1937,Z1937⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),Z4665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6992 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2232 107),(R Z7835 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3579⟩,⟨⟨(R u7 Z338 7),Z5481,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1571 63),Z7185,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u121 Z2547 121),Z3784⟩,⟨⟨Z620,(R Z5764 u117 117),Z620,Z620⟩,⟨(R Z1791 u43 43),(R Z7428 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4276 u90 90)⟩,⟨⟨(R u20 Z878 20),(R Z6867 u52 52),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u7 Z1981 7),(R Z7641 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3335,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5037,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z6892,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2035,(R Z7725 u52 52),Z2035,Z2035⟩,Z3412⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5363 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),Z7055,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2318 u46 46) u61 61),Z3651⟩,⟨⟨(R u65 Z418 65),Z5559,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z7285 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2642,Z3858⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5855,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1845,Z7506,Z1845,Z1845⟩,(R u121 Z2962 121),Z4352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5210,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z6922 u28 28),Z1051,Z1051⟩,⟨(R Z2080 u120 120),(R Z7760 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3449⟩,⟨⟨(R u7 Z302 7),(R Z5397 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1369,Z7089,Z1369,Z1369⟩,Z2401,Z3713⟩,⟨⟨(R u76 Z481 76),Z5666,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1726,(R Z7310 u28 28),Z1726,Z1726⟩,Z2665,Z3880⟩,⟨⟨(R u71 Z745 71),(R Z6764 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z7572,Z1879,Z1879⟩,(R u121 Z3048 121),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5269,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z6942 u80 80) u108 108),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2140,(R Z7810 u52 52),Z2140,Z2140⟩,Z3521⟩,⟨⟨(R u71 Z326 71),Z5452,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z7158,Z1461,Z1461⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),Z3756⟩,⟨⟨(R u76 Z574 76),Z5727,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1758,(R Z7381 u52 52),Z1758,Z1758⟩,(R u62 Z2777 62),Z4212⟩,⟨⟨(R u65 Z845 65),(R Z6841 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1950 u46 46),Z7613,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5315 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z6999 u28 28) u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z7839 u55 55) u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3595⟩,⟨⟨(R u7 Z342 7),Z5489,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1582 96),(R Z7217 u28 28),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2566,Z3801⟩,⟨⟨Z628,Z5772,Z628,Z628⟩,⟨(R u107 Z1805 107),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R Z4296 u90 90)⟩,⟨⟨Z909,(R Z6872 u52 52),Z909,Z909⟩,⟨(R u7 Z1992 7),Z7661,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5045,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z976 20),Z6896,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u56 Z2044 56),(R Z7742 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3420⟩,⟨⟨Z268,(R (R Z5369 u90 90) u117 117),Z268,Z268⟩,⟨(R u121 Z1280 121),Z7059,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2336,Z3670⟩,⟨⟨(R u65 Z430 65),Z5567,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),(R Z7293 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,Z3862⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6081,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1851,Z7517,Z1851,Z1851⟩,(R u62 (R u57 Z2970 57) 62),Z4382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5228,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u117 117),Z6927,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2089 57),(R (R (R Z7768 u28 28) u52 52) u55 55),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨(R u7 Z309 7),(R (R Z5404 u90 90) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1381,Z7102,Z1381,Z1381⟩,(R u107 Z2428 107),Z3727⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5685,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1735,Z7337,Z1735,Z1735⟩,Z2706,Z3884⟩,⟨⟨(R u71 Z751 71),Z6800,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1921 u117 117),(R Z7588 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3071,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5275,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6957 u52 52),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2159 u46 46),(R Z7821 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3563⟩,⟨⟨(R u71 Z330 71),Z5458,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1484,(R Z7165 u52 52),Z1484,Z1484⟩,(R u57 Z2518 57),Z3762⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5736,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1762,(R Z7387 u55 55),Z1762,Z1762⟩,(R u62 (R u56 Z2786 56) 62),(R Z4240 u117 117)⟩,⟨⟨(R u65 Z853 65),Z6850,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u110 Z1955 110),Z7620,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3319,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5320 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),(R Z7020 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z7848 u52 52) u55 55),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3611⟩,⟨⟨(R u71 Z363 71),Z5497,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1637 96),(R Z7236 u52 52),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2585,Z3823⟩,⟨⟨Z644,Z5781,Z644,Z644⟩,⟨Z1819,(R Z7468 u80 80),Z1819,Z1819⟩,(R u57 Z2935 57),(R Z4307 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6877 u55 55),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R Z7676 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5196 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z6900 u55 55),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2058,(R Z7748 u28 28),Z2058,Z2058⟩,Z3427⟩,⟨⟨Z287,(R Z5376 u90 90),Z287,Z287⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7067 u55 55),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 (R u110 Z2382 110) 126),Z3677⟩,⟨⟨Z446,Z5579,Z446,Z446⟩,⟨(R u65 Z1704 65),(R Z7298 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2657,Z3868⟩,⟨⟨(R u7 Z714 7),Z6713,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1860,Z7533,Z1860,Z1860⟩,(R u63 (R u57 Z3019 57) 63),Z4402⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5251,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z6932 u80 80),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z7783 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3475⟩,⟨⟨(R u7 Z317 7),(R (R Z5413 u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1390,Z7122,Z1390,Z1390⟩,Z2454,Z3735⟩,⟨⟨(R u76 Z522 76),(R Z5694 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1744,(R Z7356 u28 28),Z1744,Z1744⟩,Z2725,Z4064⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z6812,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1925,(R Z7592 u28 28),Z1925,Z1925⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5290,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z6978 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7827 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3569⟩,⟨⟨Z334,Z5466,Z334,Z334⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7173 u80 80),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2525 57),Z3778⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z5745,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1777,(R (R Z7413 u28 28) u80 80),Z1777,Z1777⟩,(R u62 Z2792 62),(R Z4258 u90 90)⟩,⟨⟨Z864,(R Z6861 u52 52),Z864,Z864⟩,⟨(R u110 Z1965 110),(R Z7625 u52 52),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3326,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5333 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 Z1210 96),(R Z7029 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2256,Z3632⟩,⟨⟨(R u71 Z370 71),Z5525,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z7255 u28 28) u52 52),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,Z2602,Z3829⟩,⟨⟨Z650,Z5821,Z650,Z650⟩,⟨Z1825,(R (R Z7481 u52 52) u80 80),Z1825,Z1825⟩,(R u57 Z2945 57),Z4322⟩,⟨⟨(R u20 Z924 20),Z6884,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2019 71),Z7699,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3378,Z5010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25273 ok25273)
