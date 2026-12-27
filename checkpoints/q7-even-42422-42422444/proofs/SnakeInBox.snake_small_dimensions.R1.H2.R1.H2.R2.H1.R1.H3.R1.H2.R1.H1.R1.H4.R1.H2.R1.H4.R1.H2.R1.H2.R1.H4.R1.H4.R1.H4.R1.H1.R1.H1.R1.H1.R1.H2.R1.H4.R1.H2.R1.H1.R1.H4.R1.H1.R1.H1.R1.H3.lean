import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s28739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035951068658057312) (lf 90117) (lf 90117)) (node (lf 450611) (lf 1117015860944044084) (lf 450611) (lf 450611)) (node (lf 122610379350219) (lf 1130496974353940492) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326251) (lf 8191048000041778364428) (lf 3326251) (lf 3326251))) (node (node (lf 81000834017446539126980612) (lf 9371846792941266337816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9371810785588483047582) (lf 8043699256020504772672) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181475939) (lf 138000118136864) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 765702106941571098) (lf 3440993) (lf 3440993))) (node (node (lf 18143619768329) (lf 139646433312808) (lf 18143619768329) (lf 18143619768329)) (node (lf 44535120453701) (lf 1117002666804592712) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 16845832272) (lf 974931) (lf 974931)) (node (lf 1008889888475185176) (lf 7305793463174249873470) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 1026915284114751620) (lf 1008900881645305900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750363153) (lf 9371972933313251541088) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438225983) (lf 108856349032456) (lf 69826438225983) (lf 69826438225983)) (lf 1008906381418037302))) (node (node (node (lf 1138823) (lf 136347495776267) (lf 1138823) (lf 1138823)) (node (lf 105015777091763) (lf 864791191127326774) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305051) (lf 134700106776596) (lf 15101305051) (lf 15101305051)) (node (lf 3473723) (lf 7453376395475658784780) (lf 3473723) (lf 3473723))) (node (node (lf 1433745) (lf 9150593950447406153752) (lf 1433745) (lf 1433745)) (node (lf 6644359235) (lf 8486484164185122619456) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 138000119136298) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 108857020432416) (lf 3285391) (lf 3285391))) (node (node (lf 14832328845) (lf 7527091331768779194412) (lf 14832328845) (lf 14832328845)) (node (lf 113813212455107) (lf 8412724216084984234060) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 134703328641092) (lf 2056371) (lf 2056371)) (lf 125353386082344)) (node (node (lf 19864559654) (lf 1008906378532012084) (lf 19864559654) (lf 19864559654)) (node (lf 1744981) (lf 16845668469) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 999890383049900040) (lf 3350935) (lf 3350935)) (lf 954873081494143048))) (node (node (node (lf 4630618117) (lf 7379472332187444281368) (lf 4630618117) (lf 4630618117)) (node (lf 136351858475160) (lf 9150503894947532996662) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424664121374) (lf 16845668374) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260743) (lf 7305658332095684329492) (lf 3260743) (lf 3260743))) (node (node (lf 2214731785) (lf 126450682724392) (lf 2214731785) (lf 2214731785)) (node (lf 55530505183301) (lf 7822338331533634011208) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040039) (lf 16845668462) (lf 2040039) (lf 2040039)) (node (lf 3539321) (lf 108862657658950) (lf 3539321) (lf 3539321))) (node (node (lf 6375596059) (lf 9150449846254446313516) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 8412724220483030745172) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 101164465094664) (lf 8523800679) (lf 8523800679)) (lf 1116987274916986924)) (node (node (lf 12684992683) (lf 954873077803057204) (lf 12684992683) (lf 12684992683)) (node (lf 9003002017000365523092) (lf 16845668360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 107759522054152) (lf 3244303) (lf 3244303)) (lf 1008918476045942860))) (node (node (node (lf 40134926016521) (lf 8043600154838469885976) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362592303) (lf 9371954895824997842998) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 134701181517850) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424597) (lf 108856349032470) (lf 3424597) (lf 3424597))) (node (node (lf 46732801155093) (lf 1035937872303685672) (lf 46732801155093) (lf 46732801155093)) (node (lf 7822338331541218279556) (lf 8486484168583169130568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355938164155175485482) (lf 1103489672254357546) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 83571943604235) (lf 891806190077001770) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 11208532131) (lf 9371864818334892130348) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 25233924212) (lf 2147663880) (lf 25233924212) (lf 25233924212)) (lf 125353654517812)) (node (node (lf 1564847) (lf 981901273039798324) (lf 1564847) (lf 1564847)) (node (lf 2039961) (lf 16844980232) (lf 2039961) (lf 2039961)) (node (lf 3244315) (lf 7231790286609372577804) (lf 3244315) (lf 3244315)) (lf 1117009265149542484)))) (node (node (node (node (lf 155659) (lf 1117015860944044043) (lf 155659) (lf 155659)) (node (lf 100067571941522) (lf 1144039658134208564) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675210) (lf 1103490769752735756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 891802895568650252) (lf 3375413) (lf 3375413))) (node (node (lf 13758472325) (lf 918817893981454360) (lf 13758472325) (lf 13758472325)) (node (lf 175926223028256) (lf 918839884214009920) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 138001460477984) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 7453250302382673575962) (lf 3391845) (lf 3391845))) (node (node (lf 12349284500) (lf 900814488306352172) (lf 12349284500) (lf 12349284500)) (node (lf 1477224663142137864) (lf 8265096220299510841420) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 679987) (lf 1130511271360757822) (lf 679987) (lf 679987)) (node (lf 1035911484024225803) (lf 909834882237677636) (lf 1035911484024225803) (lf 1035911484024225803))) (node (node (lf 30239724216359) (lf 9150611975841031946284) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396644407632502259728) (lf 1144037459111002208) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884026638398) (lf 91270471270408) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 100064618692662))) (node (node (node (lf 1204363) (lf 139647305891946) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 8043681236124437119030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1130496974890811412) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 693635708220522516) (lf 3309887) (lf 3309887))) (node (node (lf 1695883) (lf 9372062965723380514840) (lf 1695883) (lf 1695883)) (node (lf 13624713411) (lf 1008911876761583680) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 138001461313598) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 855777398695116842) (lf 3359091) (lf 3359091))) (node (node (lf 120956615032972) (lf 8486322023603420708908) (lf 120956615032972) (lf 120956615032972)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 1130525565549002822) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94567328546860)) (node (node (lf 7181017131) (lf 1144014369366392884) (lf 7181017131) (lf 7181017131)) (node (lf 51132995510293) (lf 134699569741832) (lf 51132995510293) (lf 51132995510293)) (node (lf 3383707) (lf 104465953177608) (lf 3383707) (lf 3383707)) (lf 1008916277022687304))) (node (node (node (lf 13221601413) (lf 864774695634239512) (lf 13221601413) (lf 13221601413)) (node (lf 4228210715) (lf 8412670160794827784246) (lf 4228210715) (lf 4228210715)) (node (lf 123710025195727) (lf 16845832214) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490121) (lf 891813891221798932) (lf 3490121) (lf 3490121))) (node (node (lf 1204243) (lf 100062672109608) (lf 1204243) (lf 1204243)) (node (lf 97926681079912863791333380) (lf 918844282260521032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040009) (lf 1130507971215212582) (lf 2040009) (lf 2040009)) (node (lf 3391869) (lf 882806693175001126) (lf 3391869) (lf 3391869))) (node (node (lf 12819095707) (lf 8265042159511796252716) (lf 12819095707) (lf 12819095707)) (node (lf 100344827939109294114947140) (lf 9371954912317672259668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040055) (lf 81365337014280) (lf 2040055) (lf 2040055)) (lf 105557411659787)) (node (node (lf 11611185293) (lf 1035937872303685684) (lf 11611185293) (lf 11611185293)) (node (lf 2023647) (lf 138000118136840) (lf 2023647) (lf 2023647)) (node (lf 3178773) (lf 108859033698312) (lf 3178773) (lf 3178773)) (lf 1117004866834595916))) (node (node (node (lf 1138699) (lf 8043645190834743672856) (lf 1138699) (lf 1138699)) (node (lf 8523341855) (lf 1116992771199942710) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 134702523695130) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 101166210138134) (lf 3359067) (lf 3359067))) (node (node (lf 10268876933) (lf 954875276826345512) (lf 10268876933) (lf 10268876933)) (node (lf 8412670172896167501956) (lf 8412724213885960978504) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693645) (lf 134701583564842) (lf 7315693645) (lf 7315693645)) (node (lf 119855827861515) (lf 104465953570878) (lf 119855827861515) (lf 119855827861515))) (node (node (lf 11476983971) (lf 8486457131592242069548) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 8486529214475047567450) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 108856348950536) (lf 2056411) (lf 2056411)) (lf 9060565044)) (node (node (lf 12953444525) (lf 116555346772020) (lf 12953444525) (lf 12953444525)) (node (lf 16711852185) (lf 16845225992) (lf 16711852185) (lf 16711852185)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321)) (lf 1026940568519524363)))) (node (node (node (node (lf 548883) (lf 1117018060974129252) (lf 548883) (lf 548883)) (node (lf 34638307680295) (lf 139646433312820) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956382669815962) (lf 134699570298892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506485) (lf 7453250294686092181516) (lf 3506485) (lf 3506485))) (node (node (lf 253963) (lf 9150539907251877609496) (lf 253963) (lf 253963)) (node (lf 12953575609) (lf 8265096213702441074752) (lf 12953575609) (lf 12953575609)) (node (lf 13134604257418382426180) (lf 138002265882656) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3539301) (lf 11006509088) (lf 3539301) (lf 3539301))) (node (node (lf 10404368998033136959498) (lf 1008900880973856812) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1646789) (lf 9150539935839179931724) (lf 1646789) (lf 1646789)) (node (lf 2007251) (lf 1130525565012131902) (lf 2007251) (lf 2007251)) (lf 1143997877296545816)) (node (node (lf 56628003266595) (lf 1116987273641803820) (lf 56628003266595) (lf 56628003266595)) (node (lf 1745107) (lf 9372063007504822370404) (lf 1745107) (lf 1745107)) (node (lf 140204511576254) (lf 107763145932808) (lf 140204511576254) (lf 140204511576254)) (lf 918839886160166976))) (node (node (node (lf 1597587) (lf 954846689523728408) (lf 1597587) (lf 1597587)) (node (lf 1107989974220161190) (lf 9150485880549023481910) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810645) (lf 1130512368053829652) (lf 1810645) (lf 1810645)) (node (lf 3440961) (lf 999880487445118996) (lf 3440961) (lf 3440961))) (node (node (lf 1433759) (lf 918828887084204072) (lf 1433759) (lf 1433759)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 16577781927) (lf 138001998184518) (lf 16577781927) (lf 16577781927)) (node (lf 3506547) (lf 107764488896580) (lf 3506547) (lf 3506547))) (node (node (lf 120958896734348) (lf 7379562415175108132908) (lf 120958896734348) (lf 120958896734348)) (node (lf 981897982089117834) (lf 1144026463994724428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958517) (lf 1130525565817438282) (lf 958517) (lf 958517)) (lf 918828891312324652)) (node (node (lf 94569476931722) (lf 981890277923356724) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726246480931749908) (lf 137998641561608) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260681) (lf 12348686344) (lf 3260681) (lf 3260681)) (lf 109960491778120))) (node (node (node (lf 1105927) (lf 981868287690702872) (lf 1105927) (lf 1105927)) (node (lf 172627486654490) (lf 8412697182392592056374) (lf 172627486654490) (lf 172627486654490)) (node (lf 17114603743) (lf 134703462531094) (lf 17114603743) (lf 17114603743)) (node (lf 3457357) (lf 882786896194338836) (lf 3457357) (lf 3457357))) (node (node (lf 5570256915) (lf 105560230330408) (lf 5570256915) (lf 5570256915)) (node (lf 125908377182403) (lf 8265096218100487585864) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930565173291) (lf 1130512369261789222) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506557) (lf 999900283486847014) (lf 3506557) (lf 3506557))) (node (node (lf 53330676293663) (lf 9150485875051465343020) (lf 53330676293663) (lf 53330676293663)) (node (lf 121509793849485) (lf 9371972926716181774420) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114783927) (lf 101165002031112) (lf 17114783927) (lf 17114783927)) (lf 112159514787892)) (node (node (lf 3154468903) (lf 954875276826345524) (lf 3154468903) (lf 3154468903)) (node (lf 1745097) (lf 134702925594632) (lf 1745097) (lf 1745097)) (node (lf 3211543) (lf 666609712141336588) (lf 3211543) (lf 3211543)) (lf 981901273039798283))) (node (node (node (lf 614411) (lf 9150449835259330035736) (lf 614411) (lf 614411)) (node (lf 140200686117039) (lf 8043681241621995257920) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457348688) (lf 1130512368456482842) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490139) (lf 111063023042582) (lf 3490139) (lf 3490139))) (node (node (lf 84022336846697872777953286) (lf 1026937269984591912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736546106405347334) (lf 9371954905720602493000) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076833871) (lf 138000118693930) (lf 61030076833871) (lf 61030076833871)) (node (lf 83571943833624) (lf 999906881764573252) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1035947768177016922) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 765696601867108360) (lf 2056381) (lf 2056381)) (lf 136347495333899)) (node (node (lf 1581229) (lf 1026940568519524404) (lf 1581229) (lf 1581229)) (node (lf 52233044189259) (lf 1130488178260787212) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260711) (lf 909804095509020684) (lf 3260711) (lf 3260711)) (lf 1035947770391609434)))) (node (node (node (node (lf 1138821) (lf 126450951569419) (lf 1138821) (lf 1138821)) (node (lf 65425170161687) (lf 7822284278442500816950) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241869901) (lf 134699570544652) (lf 6241869901) (lf 6241869901)) (node (lf 3522871) (lf 101164465651724) (lf 3522871) (lf 3522871))) (node (node (lf 81605370723245044590002182) (lf 9150566928849641881624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4765294659) (lf 9150539929242110165056) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 16442572832) (lf 15369789637) (lf 15369789637)) (node (lf 3441003) (lf 12348686368) (lf 3441003) (lf 3441003))) (node (node (lf 981871590588432522) (lf 1116987273641361452) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99739700883462732043010058) (lf 8486484170782192386124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 1103492972534120516) (lf 2023635) (lf 2023635)) (lf 109960223064104)) (node (node (lf 819750800901554310) (lf 900819985864507444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1794259) (lf 1144050653250650218) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 101166210138120) (lf 3227907) (lf 3227907)) (lf 1144019866924613643))) (node (node (node (lf 872488965) (lf 83569997578264) (lf 872488965) (lf 872488965)) (node (lf 136902151184537) (lf 8265060179407863906358) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701915) (lf 137999044263958) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 101166076821524) (lf 3195205) (lf 3195205))) (node (node (lf 1187857) (lf 109955995041832) (lf 1187857) (lf 1187857)) (node (lf 8338874188302428700867) (lf 9371981922920320254016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 16845668432) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424633) (lf 891817190830424126) (lf 3424633) (lf 3424633))) (node (node (lf 4228128799) (lf 8265006130714777223212) (lf 4228128799) (lf 4228128799)) (node (lf 59928820162635) (lf 8486484175180238897236) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023543) (lf 16845226064) (lf 2023543) (lf 2023543)) (lf 1026915282369413164)) (node (node (lf 164933992292394) (lf 105560230330420) (lf 164933992292394) (lf 164933992292394)) (node (lf 117112149942421) (lf 137999044263944) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 999903577189629960) (lf 3244301) (lf 3244301)) (lf 954875276826345483))) (node (node (node (lf 581639) (lf 83569997676568) (lf 581639) (lf 581639)) (node (lf 1581245) (lf 9371927874227233570870) (lf 1581245) (lf 1581245)) (node (lf 14967070927) (lf 138003608223766) (lf 14967070927) (lf 14967070927)) (node (lf 3293521) (lf 891794097462362132) (lf 3293521) (lf 3293521))) (node (node (lf 12013756563) (lf 954873077803057192) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355938164705535475786) (lf 137999850258470) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408255) (lf 891803991053746214) (lf 3408255) (lf 3408255))) (node (node (lf 10625756950164884619280) (lf 8265060173910305767468) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120960038027404) (lf 1117009263874359380) (lf 120960038027404) (lf 120960038027404)) (node (lf 2039929) (lf 909808493555515400) (lf 2039929) (lf 2039929)) (lf 119856096297012)) (node (node (lf 7449468967) (lf 1035940071326974004) (lf 7449468967) (lf 7449468967)) (node (lf 2040033) (lf 134703462531080) (lf 2040033) (lf 2040033)) (node (lf 3326231) (lf 6124985642184786214924) (lf 3326231) (lf 3326231)) (lf 1035944471588290644))) (node (node (node (lf 1663115) (lf 8412616101106624823320) (lf 1663115) (lf 1663115)) (node (lf 864796144030826654) (lf 900825485704495168) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321437) (lf 137999044952090) (lf 15101321437) (lf 15101321437)) (node (lf 3277151) (lf 107757508788246) (lf 3277151) (lf 3277151))) (node (node (lf 10256632915856606773254) (lf 1035951066443415592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15503777987) (lf 9371972920119112007752) (lf 15503777987) (lf 15503777987)) (node (lf 13503584176538181550126) (lf 134703731900490) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 918817895927611416) (lf 999910180299456586) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 94569074278532) (lf 9150566939844758159404) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 1144034160576118874) (lf 14966972615) (lf 14966972615)) (node (lf 137455329837244) (lf 11006115848) (lf 137455329837244) (lf 137455329837244)) (lf 900819990360948790)) (node (node (lf 1466419) (lf 1144034160575987764) (lf 1466419) (lf 1466419)) (node (lf 12765570287955625001034) (lf 137999716286476) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3457321) (lf 7010456379322219577356) (lf 3457321) (lf 3457321)) (lf 1144034161180262490))))) (node (node (node (node (node (lf 155653) (lf 1035951066443415563) (lf 155653) (lf 155653)) (node (lf 417827) (lf 1144037459110920244) (lf 417827) (lf 417827)) (node (lf 122610245066907) (lf 134702523580428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 693631315811188748) (lf 3391789) (lf 3391789))) (node (node (lf 11611021453) (lf 7822338305145354944536) (lf 11611021453) (lf 11611021453)) (node (lf 1144019320927797406) (lf 8265060184905422045248) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181492323) (lf 16443179040) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 828753601236353050) (lf 3490145) (lf 3490145))) (node (node (lf 18143619751945) (lf 1144050653250650152) (lf 18143619751945) (lf 18143619751945)) (node (lf 40136939708425) (lf 1144024264971468872) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 134705074077790) (lf 974899) (lf 974899)) (node (lf 1008889885857349643) (lf 891817185193279550) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 125355869642884) (lf 9150593961442522431532) (lf 125355869642884) (lf 125355869642884)) (node (lf 101553310987325458780586000) (lf 1035951066711900256) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563640414) (lf 5368971272) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026920777309929483))) (node (node (node (lf 1204359) (lf 136348770959466) (lf 1204359) (lf 1204359)) (node (lf 101717107957927) (lf 9150449851752004452406) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 137998641659924) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 891789697402585100) (lf 3506491) (lf 3506491))) (node (node (lf 1695889) (lf 9150611964845915668504) (lf 1695889) (lf 1695889)) (node (lf 5570650179) (lf 9150566950839874437184) (lf 5570650179) (lf 5570650179)) (node (lf 56631493189671) (lf 16443179172) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309935) (lf 765703207124287526) (lf 3309935) (lf 3309935))) (node (node (lf 12684796045) (lf 7822239236948668891180) (lf 12684796045) (lf 12684796045)) (node (lf 120410416455883) (lf 1008918473831350348) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 1130514570432561222) (lf 1859795) (lf 1859795)) (lf 126452897726504)) (node (node (lf 162730472685576) (lf 1026920777309929524) (lf 162730472685576) (lf 162730472685576)) (node (lf 51132995625029) (lf 138000118751274) (lf 51132995625029) (lf 51132995625029)) (node (lf 3449251) (lf 101166478606344) (lf 3449251) (lf 3449251)) (lf 981894678989979720))) (node (node (node (lf 4630683653) (lf 9150359763266782461976) (lf 4630683653) (lf 4630683653)) (node (lf 1116998273120780440) (lf 9371864823832450269238) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913288357932668928030) (lf 137999849668630) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293511) (lf 747678907372978196) (lf 3293511) (lf 3293511))) (node (node (lf 5435957257) (lf 7113965608) (lf 5435957257) (lf 5435957257)) (node (lf 55531042054213) (lf 8043699260418551283784) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892553) (lf 1130496976098770982) (lf 1892553) (lf 1892553)) (node (lf 3187075) (lf 999907979934023750) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 7527172396562072010796) (lf 4228112407) (lf 4228112407)) (node (lf 51132727140421) (lf 8486511196778003169364) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523800631) (lf 882782497342062600) (lf 8523800631) (lf 8523800631)) (lf 1144008871808172043)) (node (node (lf 11611234445) (lf 981894675969933364) (lf 11611234445) (lf 11611234445)) (node (lf 1827027) (lf 134701314785288) (lf 1827027) (lf 1827027)) (node (lf 3260687) (lf 909835981346619400) (lf 3260687) (lf 3260687)) (lf 1035940071326973963))) (node (node (node (lf 40134926082057) (lf 819738702179123224) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523358271) (lf 1026920777712959542) (lf 8523358271) (lf 8523358271)) (node (lf 17114587343) (lf 137999716401178) (lf 17114587343) (lf 17114587343)) (node (lf 3473749) (lf 93469494558742) (lf 3473749) (lf 3473749))) (node (node (lf 10182981044251920580612) (lf 109958276907048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8412634141899923931268) (lf 981894677043822664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742821) (lf 1130511270018580522) (lf 7315742821) (lf 7315742821)) (node (lf 100064618266635) (lf 882809992917844030) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 11476967587) (lf 8043735273822407524396) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1008926170412744794) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 11006033928) (lf 2040055) (lf 2040055)) (lf 126450682724363)) (node (node (lf 11745452199) (lf 1008922871206674484) (lf 11745452199) (lf 11745452199)) (node (lf 15101239497) (lf 134705073340424) (lf 15101239497) (lf 15101239497)) (node (lf 3277083) (lf 7305577262904345001996) (lf 3277083) (lf 3277083)) (lf 1144030862041055243)))) (node (node (node (node (lf 286731) (lf 1117015862219309152) (lf 286731) (lf 286731)) (node (lf 169332575739954) (lf 126450951569460) (lf 169332575739954) (lf 169332575739954)) (node (lf 9224371956933029675162) (lf 909804098395127820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 90169349373964) (lf 3391797) (lf 3391797))) (node (node (lf 13758734477) (lf 9150503878454858579992) (lf 13758734477) (lf 13758734477)) (node (lf 21475368992) (lf 9150503900445091135552) (lf 21475368992) (lf 21475368992)) (node (lf 15504007331) (lf 134703328296992) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 891797393983979546) (lf 3424613) (lf 3424613))) (node (node (lf 1269787) (lf 918828887084269612) (lf 1269787) (lf 1269787)) (node (lf 13490512069) (lf 8412670172889455689804) (lf 13490512069) (lf 13490512069)) (node (lf 13651122103079349665842) (lf 1130512370872401982) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 83571944275992) (lf 999906875724660804) (lf 83571944275992) (lf 83571944275992))) (node (node (lf 56628003282983) (lf 9371972904725949218860) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 140204511772894) (lf 93469494558728) (lf 140204511772894) (lf 140204511772894)) (lf 100064887128118))) (node (node (node (lf 1335435) (lf 1144050653250650123) (lf 1335435) (lf 1335435)) (node (lf 1107989974287311026) (lf 8265042165009354391606) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101305037) (lf 134702523645972) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 101165002047508) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 94561490010152) (lf 1302663) (lf 1302663)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 134703329083460) (lf 15504007367) (lf 15504007367)) (node (lf 3391859) (lf 882798996459388970) (lf 3391859) (lf 3391859))) (node (node (lf 120958896783508) (lf 819749697295401004) (lf 120958896783508) (lf 120958896783508)) (node (lf 927853687049044106) (lf 9371972922318135263308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991349) (lf 138001997742150) (lf 991349) (lf 991349)) (lf 819749699509993516)) (node (node (lf 7181033515) (lf 900825483422728244) (lf 7181033515) (lf 7181033515)) (node (lf 12544308438262509879364) (lf 137998104625160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3178761) (lf 107764488110088) (lf 3178761) (lf 3178761)) (lf 1026930675263766600))) (node (node (node (lf 11074183301) (lf 900803493190074392) (lf 11074183301) (lf 11074183301)) (node (lf 3422904347) (lf 954863183674900534) (lf 3422904347) (lf 3422904347)) (node (lf 140202833862875) (lf 134702925594646) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195211) (lf 101165002522644) (lf 3195211) (lf 3195211))) (node (node (lf 1543675923) (lf 1144014369366392872) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115943860034904068) (lf 9150503904843137646664) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136354878750920) (lf 1103489671985922086) (lf 136354878750920) (lf 136354878750920)) (node (lf 3416479) (lf 891813892429758502) (lf 3416479) (lf 3416479))) (node (node (lf 14966579355) (lf 8412616112101741101100) (lf 14966579355) (lf 14966579355)) (node (lf 100344827939109294114897932) (lf 8486529211176512684116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712130743) (lf 693635708220506120) (lf 16712130743) (lf 16712130743)) (lf 109960223064116)) (node (node (lf 12684992653) (lf 109958276907060) (lf 12684992653) (lf 12684992653)) (node (lf 2023623) (lf 12348989448) (lf 2023623) (lf 2023623)) (node (lf 3195157) (lf 111056043720712) (lf 3195157) (lf 3195157)) (lf 1117004867103031372))) (node (node (node (lf 106507) (lf 8265006119719660945432) (lf 106507) (lf 106507)) (node (lf 96114251527134608588390430) (lf 1144014369366818870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690051105) (lf 138001058578458) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391835) (lf 104465953177622) (lf 3391835) (lf 3391835))) (node (node (lf 14295441557) (lf 1026932871938015272) (lf 14295441557) (lf 14295441557)) (node (lf 1630279) (lf 8486511190180933402696) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 138000118448170) (lf 7315693613) (lf 7315693613)) (node (lf 123154362793995) (lf 891820490707484740) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 12013854883) (lf 954857686116761644) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1026940568922259546) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 5368889352) (lf 893021) (lf 893021)) (lf 7113965579)) (node (node (lf 1433773) (lf 1117009263874179124) (lf 1433773) (lf 1433773)) (node (lf 16711950489) (lf 1103463281961631756) (lf 16711950489) (lf 16711950489)) (node (lf 3277089) (lf 666609718046916620) (lf 3277089) (lf 3277089)) (lf 1026940571136852058)))) (node (node (node (node (lf 548899) (lf 1117018059967332363) (lf 548899) (lf 548899)) (node (lf 30239992635415) (lf 1144050653250650164) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 137998105182220) (lf 1810525) (lf 1810525)) (node (lf 3522869) (lf 855785093665898508) (lf 3522869) (lf 3522869))) (node (node (lf 385035) (lf 8412697165899917639704) (lf 385035) (lf 385035)) (node (lf 12953559225) (lf 8412670166292385923136) (lf 12953559225) (lf 12953559225)) (node (lf 1603345246266892386) (lf 16442327072) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3539303) (lf 101166210138144) (lf 3539303) (lf 3539303))) (node (node (lf 10671579283) (lf 1026915279751774252) (lf 10671579283) (lf 10671579283)) (node (lf 1663051) (lf 9371900864724097204300) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 138001460871230) (lf 2007219) (lf 2007219)) (lf 9060122664)) (node (node (lf 56628540203047) (lf 1144008871808679980) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698586323) (lf 1117019159479009382) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 108862657576968) (lf 3162371) (lf 3162371)) (lf 1035933476472012864))) (node (node (node (lf 1597603) (lf 981868287690604568) (lf 1597603) (lf 1597603)) (node (lf 106115288719513) (lf 9371846809433940754486) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810637) (lf 1130514567077117972) (lf 1810637) (lf 1810637)) (node (lf 3522881) (lf 101165002129428) (lf 3522881) (lf 3522881))) (node (node (lf 1695903) (lf 954857684640038952) (lf 1695903) (lf 1695903)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 134703731736650) (lf 15503777959) (lf 15503777959)) (node (lf 3252619) (lf 108864000524358) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 7527136367765052981292) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 138002266177610) (lf 2040053) (lf 2040053)) (lf 954857688331354156)) (node (node (lf 95668988559498) (lf 1008911876090232884) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544308438262509764628) (lf 16441851912) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3326217) (lf 122058139484168) (lf 3326217) (lf 3326217)) (lf 1117002667811340360))) (node (node (node (lf 73735) (lf 1008889885857579032) (lf 73735) (lf 73735)) (node (lf 172626681348122) (lf 8486484158687564480566) (lf 172626681348122) (lf 172626681348122)) (node (lf 15101321375) (lf 138001997414422) (lf 15101321375) (lf 15101321375)) (node (lf 3178833) (lf 7453376399873705295892) (lf 3178833) (lf 3178833))) (node (node (lf 10403094675) (lf 1116998268757737512) (lf 10403094675) (lf 10403094675)) (node (lf 125907840344261) (lf 8412670170690432434248) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930564976683) (lf 1130514568285077542) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539325) (lf 101166210727974) (lf 3539325) (lf 3539325))) (node (node (lf 53330676293657) (lf 9371846803936382615596) (lf 53330676293657) (lf 53330676293657)) (node (lf 121509793800333) (lf 1035944469642133588) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 855765297221763080) (lf 2023655) (lf 2023655)) (lf 116553870114827)) (node (node (lf 4228243499) (lf 981896874993221684) (lf 4228243499) (lf 4228243499)) (node (lf 2040021) (lf 138001460477960) (lf 2040021) (lf 2040021)) (node (lf 3227927) (lf 5682263784414951669772) (lf 3227927) (lf 3227927)) (lf 981901276328181844))) (node (node (node (lf 1155211) (lf 7527172385566955733016) (lf 1155211) (lf 1155211)) (node (lf 140200686117023) (lf 8265042170506912530496) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348640) (lf 1130514567479771162) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3539291) (lf 12348686358) (lf 3539291) (lf 3539291))) (node (node (lf 10256524826167014998022) (lf 1026940568519524392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12027736546106338197510) (lf 8486529204579442917448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291535) (lf 134703329247300) (lf 69826438291535) (lf 69826438291535)) (node (lf 83572212269080) (lf 107764488454212) (lf 83572212269080) (lf 83572212269080))) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 9150621008329054142554) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 101165404733448) (lf 2007261) (lf 2007261)) (lf 136348770959412)) (node (node (lf 1417361) (lf 1035947767908483124) (lf 1417361) (lf 1417361)) (node (lf 51133398212635) (lf 134699569905676) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309863) (lf 76971182833676) (lf 3309863) (lf 3309863)) (lf 119856096428122)))) (node (node (node (node (lf 1204357) (lf 1117019160485757030) (lf 1204357) (lf 1204357)) (node (lf 65424633159703) (lf 8043645207327418089526) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 134700106694676) (lf 6510321749) (lf 6510321749)) (node (lf 3359035) (lf 7453340366678639755276) (lf 3359035) (lf 3359035))) (node (node (lf 1187979) (lf 8412724187497681911832) (lf 1187979) (lf 1187979)) (node (lf 5033730115) (lf 9371900858127027437632) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 16845226016) (lf 15369789605) (lf 15369789605)) (node (lf 3457387) (lf 12348932128) (lf 3457387) (lf 3457387))) (node (node (lf 10403094669) (lf 1144008871808237612) (lf 10403094669) (lf 10403094669)) (node (lf 99740291179273090748661770) (lf 981896876067078220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 107759991914564) (lf 2023603) (lf 2023603)) (lf 112159246352424)) (node (node (lf 1035923583015338118) (lf 918834384642424884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 137998642356244) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 882796790993436680) (lf 3252619) (lf 3252619)) (lf 918844284206678088))) (node (node (node (lf 1409359877) (lf 1116976278524985368) (lf 1409359877) (lf 1409359877)) (node (lf 105565532897432) (lf 8412634131997808754742) (lf 105565532897432) (lf 105565532897432)) (node (lf 69825498701903) (lf 16441933846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162439) (lf 891802896105521172) (lf 3162439) (lf 3162439))) (node (node (lf 1140957193) (lf 112155286732840) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 1116998268758081600) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 134705073913950) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 891820489365307460) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 8412580083304722071596) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921869) (lf 981901274113589332) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 138003608354910) (lf 8523817079) (lf 8523817079)) (lf 1035922479140667403)) (node (node (lf 1351139264859291660) (lf 1116998268757737524) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14832804037) (lf 16441933832) (lf 14832804037) (lf 14832804037)) (node (lf 3260685) (lf 909834881834975240) (lf 3260685) (lf 3260685)) (lf 954875280517398604))) (node (node (node (lf 1368199) (lf 1116976278525083672) (lf 1368199) (lf 1368199)) (node (lf 1548461) (lf 8412724203990356328502) (lf 1548461) (lf 1548461)) (node (lf 17114587355) (lf 16442572822) (lf 17114587355) (lf 17114587355)) (node (lf 3342673) (lf 909808493958610964) (lf 3342673) (lf 3342673))) (node (node (lf 14161240211) (lf 981894675969933352) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 9371900862525073948744) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164705535475754) (lf 134702523826218) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3441023) (lf 909828291207708714) (lf 3441023) (lf 3441023))) (node (node (lf 10625756967207516225552) (lf 8412634126500250615852) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 990904631520952460) (lf 1144030862041235540) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161204) (lf 81369229328392) (lf 206716307161204) (lf 206716307161204)) (lf 123154362794036)) (node (node (lf 7449600047) (lf 112157300195380) (lf 7449600047) (lf 7449600047)) (node (lf 1843353) (lf 138001997414408) (lf 1843353) (lf 1843353)) (node (lf 3408153) (lf 6272559594774731063308) (lf 3408153) (lf 3408153)) (lf 1035944469373550603))) (node (node (node (lf 1155085) (lf 8486403077401597247512) (lf 1155085) (lf 1155085)) (node (lf 1144019871287656622) (lf 9150485886046581620800) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101313244) (lf 16443015200) (lf 15101313244) (lf 15101313244)) (node (lf 3318163) (lf 108857020432406) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 123152416636968) (lf 1253401) (lf 1253401)) (node (lf 15503843527) (lf 1035937872572366920) (lf 15503843527) (lf 15503843527)) (node (lf 974965) (lf 138002266783818) (lf 974965) (lf 974965)) (node (lf 954846692946640920) (lf 122058139484240) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 125355869642914) (lf 9371927868729675431980) (lf 125355869642914) (lf 125355869642914)) (node (lf 122059683872966) (lf 9372063002007264231514) (lf 122059683872966) (lf 122059683872966)) (node (lf 2089087) (lf 91262015504392) (lf 2089087) (lf 2089087)) (lf 918834388870463542)) (node (node (lf 3691421747) (lf 1026943867054456884) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287955625000986) (lf 1103473177566429196) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162411) (lf 7305604284502109274124) (lf 3162411) (lf 3162411)) (lf 1144034160575987723))))) (node (node (node (node (node (lf 548869) (lf 123154631311456) (lf 548869) (lf 548869)) (node (lf 12282388643) (lf 125351439925300) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 1130507969470382092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 891789696731185164) (lf 3457325) (lf 3457325))) (node (node (lf 13758505101) (lf 8043699234030272217112) (lf 13758505101) (lf 13758505101)) (node (lf 1581121) (lf 8412634137495366893632) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 16845832224) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 7231889373497756303386) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527668744) (lf 819749693805723692) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 44535120453641) (lf 9372062992111659581512) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 138003608961118) (lf 811091) (lf 811091)) (node (lf 1026904286984699928) (lf 891820483728162884) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 1368103) (lf 9371954890327439704108) (lf 1368103) (lf 1368103)) (node (lf 12396576851988690042896) (lf 9150621011627589025888) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1720444884563640382) (lf 122052099178504) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1035927976698888203))) (node (node (node (lf 1335431) (lf 139647037456490) (lf 1335431) (lf 1335431)) (node (lf 105015777091751) (lf 7527172402059630149686) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 134701181468692) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 8191264172823892541452) (lf 3522875) (lf 3522875))) (node (node (lf 1302667) (lf 1116976278525526040) (lf 1302667) (lf 1302667)) (node (lf 6644392003) (lf 8412724209487914467392) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 16845832356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342703) (lf 101166211170342) (lf 3342703) (lf 3342703))) (node (node (lf 14832279693) (lf 8043600165833586163756) (lf 14832279693) (lf 14832279693)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 134703462613062) (lf 1859763) (lf 1859763)) (lf 136348502523944)) (node (node (lf 162730472685576) (lf 100062672109620) (lf 162730472685576) (lf 162730472685576)) (node (lf 51132995624981) (lf 138001460928574) (lf 51132995624981) (lf 51132995624981)) (node (lf 3514795) (lf 882798990016725000) (lf 3514795) (lf 3514795)) (lf 981894679258415176))) (node (node (node (lf 10000375941) (lf 9371720692151699734552) (lf 10000375941) (lf 10000375941)) (node (lf 136352328261784) (lf 8043735279319965663286) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357382577569822) (lf 138000118136854) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342663) (lf 855785094202769428) (lf 3342663) (lf 3342663))) (node (node (lf 5436088337) (lf 136347495333928) (lf 5436088337) (lf 5436088337)) (node (lf 55531042086981) (lf 8412634141893413404744) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040037) (lf 134702523793446) (lf 2040037) (lf 2040037)) (node (lf 3219847) (lf 111061680914506) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 7822320301741961707564) (lf 6375596055) (lf 6375596055)) (node (lf 59928820162629) (lf 1008922871877861460) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798647) (lf 909804095508938760) (lf 7986798647) (lf 7986798647)) (lf 100059182432267)) (node (node (lf 95119232770189) (lf 1008916274136809524) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728711) (lf 137999849668616) (lf 1728711) (lf 1728711)) (node (lf 3293455) (lf 108857020432392) (lf 3293455) (lf 3293455)) (lf 1035940073810214988))) (node (node (node (lf 79790579942186610048679940) (lf 9150404799263056248856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 69823350956087) (lf 1035927976967716918) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587295) (lf 1130494776270176282) (lf 17114587295) (lf 17114587295)) (node (lf 3490133) (lf 108862657576982) (lf 3490133) (lf 3490133))) (node (node (lf 10268876947) (lf 1117002666804314152) (lf 10268876947) (lf 10268876947)) (node (lf 8412670170696942895236) (lf 9150566955237920948296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742797) (lf 1130512369530224682) (lf 7315742797) (lf 7315742797)) (node (lf 112159246352395) (lf 909831590682116158) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 12013838499) (lf 8265096202707324796972) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 2039993) (lf 12348211208) (lf 2039993) (lf 2039993)) (lf 126453166161972)) (node (node (lf 12819226795) (lf 1026937269984591924) (lf 12819226795) (lf 12819226795)) (node (lf 16711950549) (lf 138003608223752) (lf 16711950549) (lf 16711950549)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785)) (lf 1008926169741606923)))) (node (node (node (node (lf 548875) (lf 1035953265466703883) (lf 548875) (lf 548875)) (node (lf 1387172460461703188) (lf 1117019159478976564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029609626) (lf 1103492968776024076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 828753600296828940) (lf 3424565) (lf 3424565))) (node (node (lf 7527046280383705464964) (lf 8043735262827291246616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115691421881) (lf 9371864829330008408128) (lf 106115691421881) (lf 106115691421881)) (node (lf 1035953273856082082) (lf 134703462531104) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 93469494558752) (lf 3457381) (lf 3457381))) (node (node (lf 6107160603) (lf 954857684640104492) (lf 6107160603) (lf 6107160603)) (node (lf 13490512069) (lf 8486457149184428113996) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669)) (lf 1116976279532273688)) (node (node (lf 56628540153895) (lf 9150620983040286703660) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107603027) (lf 1117018059967381604) (lf 6107603027) (lf 6107603027)) (node (lf 140204511772862) (lf 12349374472) (lf 140204511772862) (lf 140204511772862)) (lf 1116992772475125814))) (node (node (node (lf 1597579) (lf 83566373699608) (lf 1597579) (lf 1597579)) (node (lf 1107986675685277862) (lf 8412616117599299239990) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843421) (lf 138001058529300) (lf 1843421) (lf 1843421)) (node (lf 3375425) (lf 891794094777614356) (lf 3375425) (lf 3375425))) (node (node (lf 1433735) (lf 864785690750451752) (lf 1433735) (lf 1433735)) (node (lf 15235326147) (lf 9371954901322555981888) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 138001863966788) (lf 15504007335) (lf 15504007335)) (node (lf 3424627) (lf 909820594223661098) (lf 3424627) (lf 3424627))) (node (node (lf 120958896783500) (lf 9150404810258172526636) (lf 120958896783500) (lf 120958896783500)) (node (lf 981897982156300426) (lf 9150621000632472748108) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958565) (lf 134703731048522) (lf 958565) (lf 958565)) (lf 900814492534374444)) (node (node (lf 90068884478223274941366282) (lf 918839882200645684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879316) (lf 81371712356360) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3211529) (lf 108863999754248) (lf 3211529) (lf 3211529)) (lf 1035937874518523976))) (node (node (node (lf 13221666949) (lf 918817891967991832) (lf 13221666949) (lf 13221666949)) (node (lf 172627486720042) (lf 9150539923744552026166) (lf 172627486720042) (lf 172627486720042)) (node (lf 123710025195679) (lf 138001460477974) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260747) (lf 7305793440084505690132) (lf 3260747) (lf 3260747))) (node (node (lf 1812111379) (lf 900825483422728232) (lf 1812111379) (lf 1812111379)) (node (lf 117111747289283) (lf 9371864833728054919240) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030211084363) (lf 1130511269750145062) (lf 61030211084363) (lf 61030211084363)) (node (lf 3441021) (lf 909828290939273254) (lf 3441021) (lf 3441021))) (node (node (lf 14966841503) (lf 8486403088396713525292) (lf 14966841503) (lf 14966841503)) (node (lf 121509793849541) (lf 1026937270387376212) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783975) (lf 81366008102920) (lf 17114783975) (lf 17114783975)) (lf 109955995041803)) (node (node (lf 846771849111306380) (lf 1117002666804314164) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135254830104774) (lf 16443179016) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227925) (lf 122052099571720) (lf 3227925) (lf 3227925)) (lf 1144026463994478603))) (node (node (node (lf 221195) (lf 8412580072309605793816) (lf 221195) (lf 221195)) (node (lf 106115691372703) (lf 9372062982216054931510) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 1130507970409906202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440987) (lf 107764488110102) (lf 3440987) (lf 3440987))) (node (node (lf 14295408773) (lf 112157300195368) (lf 14295408773) (lf 14295408773)) (node (lf 12027628456416746422278) (lf 1008916274808094792) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315497005) (lf 1130525563669954602) (lf 7315497005) (lf 7315497005)) (node (lf 126452897726475) (lf 909834889216999492) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 9150612001129799385178) (lf 7449731147) (lf 7449731147)) (node (lf 208914994790492) (lf 122052099096584) (lf 208914994790492) (lf 208914994790492)) (lf 9329000500)) (node (node (lf 1581231) (lf 1144030862041055284) (lf 1581231) (lf 1581231)) (node (lf 1117015867118911640) (lf 1130484879725854732) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3293473) (lf 693631310174011404) (lf 3293473) (lf 3293473)) (lf 1035947770123173978)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018061242564708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638307581975) (lf 7379562420672666271798) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 1103503963892465676) (lf 6510321755) (lf 6510321755)) (node (lf 3359031) (lf 882806691430170636) (lf 3359031) (lf 3359031))) (node (node (lf 647179) (lf 8486484142194890063896) (lf 647179) (lf 647179)) (node (lf 106115624304824) (lf 8486457142587358347328) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603345245797105732) (lf 16844980256) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3359083) (lf 107764488110112) (lf 3359083) (lf 3359083))) (node (node (lf 14698143899) (lf 1035922479140732972) (lf 14698143899) (lf 14698143899)) (node (lf 58829979623499) (lf 8265123241897275113548) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 1103490773510832196) (lf 2056439) (lf 2056439)) (lf 100064618266664)) (node (node (lf 88859811120685952352403462) (lf 9372062976718496792620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 1144040757645885542) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 11006509064) (lf 3195139) (lf 3195139)) (lf 1116998269764829248))) (node (node (node (lf 7158066364012550996100) (lf 1026904284635398168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136902151184567) (lf 7822338321638029361206) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1130525562193559572) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 891794094777696276) (lf 3547567) (lf 3547567))) (node (node (lf 1695919) (lf 1116987273641295912) (lf 1695919) (lf 1695919)) (node (lf 14161633475) (lf 1035933474525855808) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 138002266619978) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375481) (lf 12349374544) (lf 3375481) (lf 3375481))) (node (node (lf 2214846491) (lf 7822284272944942678060) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 8265123246295321624660) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 138003608223824) (lf 2007269) (lf 2007269)) (lf 981879286095626284)) (node (node (lf 1417261) (lf 1026926274868150324) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 16844505096) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 12348932104) (lf 3178765) (lf 3178765)) (lf 1117002668079775816))) (node (node (node (lf 188423) (lf 1026904284635496472) (lf 188423) (lf 188423)) (node (lf 1414164371210584090) (lf 981884781439172662) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 140202833862863) (lf 138002265882646) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211601) (lf 891794095449096212) (lf 3211601) (lf 3211601))) (node (node (lf 12013707411) (lf 1144019866924613672) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 8486457146985404858440) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076801099) (lf 137999850012710) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359103) (lf 7305793449980110340134) (lf 3359103) (lf 3359103))) (node (node (lf 53330676293649) (lf 7822338316140471222316) (lf 53330676293649) (lf 53330676293649)) (node (lf 120960038027460) (lf 9150621005030519259220) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577781943) (lf 882786895388639240) (lf 16577781943) (lf 16577781943)) (lf 116557561364532)) (node (node (lf 7449468971) (lf 1008918473160097844) (lf 7449468971) (lf 7449468971)) (node (lf 1745049) (lf 134703328296968) (lf 1745049) (lf 1745049)) (node (lf 3277079) (lf 666609712812425228) (lf 3277079) (lf 3277079)) (lf 1008922874092453972))) (node (node (node (lf 1269899) (lf 7822320290746845429784) (lf 1269899) (lf 1269899)) (node (lf 140200551833775) (lf 8412616123096857378880) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457250336) (lf 137999044706330) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162463) (lf 891820483057057814) (lf 3162463) (lf 3162463))) (node (node (lf 10256632912558071889926) (lf 119853881704488) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15503794375) (lf 1026930673317609544) (lf 15503794375) (lf 15503794375)) (node (lf 13503516619794991923246) (lf 134703463465030) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 819738704125280280) (lf 108863999836230) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 125905692565667) (lf 8486484153190006341676) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 9371981937213971415130) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 882790193923571720) (lf 2007229) (lf 2007229)) (lf 139646432870411)) (node (node (lf 1581201) (lf 119853881704500) (lf 1581201) (lf 1581201)) (node (lf 52232909840411) (lf 137998104789004) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 693631310576697356) (lf 3408169) (lf 3408169)) (lf 1117012562409111563)))) (node (node (node (node (lf 1335429) (lf 1117019159478976523) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578662) (lf 8265006136212335362102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321741) (lf 137998641578004) (lf 6510321741) (lf 6510321741)) (node (lf 3391803) (lf 7305793435686459179020) (lf 3391803) (lf 3391803))) (node (node (lf 1187975) (lf 8486511163792654336024) (lf 1187975) (lf 1187975)) (node (lf 5033746499) (lf 8265123235300205346880) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 134701315817510) (lf 15369543845) (lf 15369543845)) (node (lf 3539307) (lf 891820483057057824) (lf 3539307) (lf 3539307))) (node (node (lf 12684845205) (lf 7084369473998944649260) (lf 12684845205) (lf 12684845205)) (node (lf 99740291233317385855918090) (lf 9150566957436944203852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 134703328395332) (lf 2056419) (lf 2056419)) (lf 116557292929064)) (node (node (lf 1035927981061849222) (lf 954863182198259764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728659) (lf 137999045009434) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 891803990382395400) (lf 3260675) (lf 3260675)) (lf 918844284475113544))) (node (node (node (lf 4630585349) (lf 774702702281457688) (lf 4630585349) (lf 4630585349)) (node (lf 136352328261814) (lf 8486421108292781178934) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701855) (lf 16844587030) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211591) (lf 90169886244884) (lf 3211591) (lf 3211591))) (node (node (lf 2214731789) (lf 116553870114856) (lf 2214731789) (lf 2214731789)) (node (lf 46734143692867) (lf 1144019866924957760) (lf 46734143692867) (lf 46734143692867)) (node (lf 16711999717) (lf 138003608797278) (lf 16711999717) (lf 16711999717)) (node (lf 3473785) (lf 107763146031172) (lf 3473785) (lf 3473785))) (node (node (lf 2080595991) (lf 8486367059599694495788) (lf 2080595991) (lf 2080595991)) (node (lf 51132458688581) (lf 9150566961834990714964) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147495) (lf 666609712007053320) (lf 8121147495) (lf 8121147495)) (lf 1035922481624170540)) (node (node (lf 164933992292364) (lf 1144019866924613684) (lf 164933992292364) (lf 164933992292364)) (node (lf 14832803989) (lf 16844587016) (lf 14832803989) (lf 14832803989)) (node (lf 3162383) (lf 107757508788232) (lf 3162383) (lf 3162383)) (lf 981896874993221643))) (node (node (node (lf 1630343) (lf 1143997876691959832) (lf 1630343) (lf 1630343)) (node (lf 1564735) (lf 1008906379203444790) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 16845226006) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 81371243085844) (lf 3375445) (lf 3375445))) (node (node (lf 945853788618653843) (lf 1008916274136809512) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164705535279146) (lf 138001058709546) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506559) (lf 101166478917674) (lf 3506559) (lf 3506559))) (node (node (lf 87046201075363972919787536) (lf 918828889097732140) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120960037978252) (lf 9372062998708729348180) (lf 120960037978252) (lf 120960037978252)) (node (lf 206716307161204) (lf 999880487445102600) (lf 206716307161204) (lf 206716307161204)) (lf 123154631229492)) (node (node (lf 1433771) (lf 1117004865827602484) (lf 1433771) (lf 1433771)) (node (lf 2040009) (lf 138002265882632) (lf 2040009) (lf 2040009)) (node (lf 3162395) (lf 828743704692031500) (lf 3162395) (lf 3162395)) (lf 1035944471856726100))) (node (node (node (lf 9887652990688889487364) (lf 900803495471939608) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1144019871287656606) (lf 9371846814931498893376) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1859683) (lf 16845668384) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 111056043720726) (lf 3342687) (lf 3342687))) (node (node (lf 18143619768341) (lf 1117015860944044072) (lf 18143619768341) (lf 18143619768341)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958547) (lf 12348989520) (lf 958547) (lf 958547)) (node (lf 981868290710913048) (lf 12348932176) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412361) (lf 1026943867457142880) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826975227999) (lf 12348293128) (lf 69826975227999) (lf 69826975227999)) (lf 954863185889493046)) (node (node (lf 434227) (lf 1035951066443415604) (lf 434227) (lf 434227)) (node (lf 12765570287955624935450) (lf 1130494775330652172) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195179) (lf 7453178237092054122508) (lf 3195179) (lf 3195179)) (lf 1144034161448697946))))) (node (node (node (node (node (lf 548871) (lf 1117015861950873696) (lf 548871) (lf 548871)) (node (lf 12282388627) (lf 1117018059967332404) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 1103489670241091596) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 855774098549620748) (lf 3522861) (lf 3522861))) (node (node (lf 11610988677) (lf 8412634115505134338072) (lf 11610988677) (lf 11610988677)) (node (lf 21475369022) (lf 8486421113790339317824) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 134702925594656) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 7305676349792728727578) (lf 3375461) (lf 3375461))) (node (node (lf 12416393365) (lf 864785690750517292) (lf 12416393365) (lf 12416393365)) (node (lf 44535120437257) (lf 8043735291414593568844) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 16845832302) (lf 811059) (lf 811059)) (node (lf 1035911486239457304) (lf 891820485741428804) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 30239321546787) (lf 1026915280154820652) (lf 30239321546787) (lf 30239321546787)) (node (lf 12396644407632502292496) (lf 1117015860944126048) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563509310) (lf 7382237192) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 100062672109575))) (node (node (node (lf 1597575) (lf 139646433312779) (lf 1597575) (lf 1597575)) (node (lf 855785096552530086) (lf 7822320307239519846454) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1810651) (lf 1130494775867523092) (lf 1810651) (lf 1810651)) (node (lf 3277119) (lf 909804097925365772) (lf 3277119) (lf 3277119))) (node (node (lf 1433739) (lf 1143997876692402200) (lf 1433739) (lf 1433739)) (node (lf 13356277955) (lf 8486511185782886891584) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 134702926430270) (lf 65427854647335) (lf 65427854647335)) (node (lf 3482023) (lf 891803996690890790) (lf 3482023) (lf 3482023))) (node (node (lf 103364428988556) (lf 8412535047308448284716) (lf 103364428988556) (lf 103364428988556)) (node (lf 981897982156300482) (lf 1026932872340865100) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1728691) (lf 138001997496390) (lf 1728691) (lf 1728691)) (lf 136348770959400)) (node (node (lf 19864559624) (lf 1116992771199516724) (lf 19864559624) (lf 19864559624)) (node (lf 46734814781461) (lf 138003608412254) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 93463857414152) (lf 3547567) (lf 3547567)) (lf 1008916276754251848))) (node (node (node (lf 11074117765) (lf 819738698689445912) (lf 11074117765) (lf 11074117765)) (node (lf 4228276251) (lf 8265096208204882935862) (lf 4228276251) (lf 4228276251)) (node (lf 15101321435) (lf 16443179030) (lf 15101321435) (lf 15101321435)) (node (lf 3457353) (lf 882806691967041556) (lf 3457353) (lf 3457353))) (node (node (lf 1187981) (lf 864791188308672552) (lf 1187981) (lf 1187981)) (node (lf 97926090784102505085681668) (lf 8486421118188385828936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876169) (lf 138001058676774) (lf 1876169) (lf 1876169)) (node (lf 3375485) (lf 855785095410728998) (lf 3375485) (lf 3375485))) (node (node (lf 6375858207) (lf 8043681230626878980140) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 9150593983432754987092) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 76971182751752) (lf 17114800375) (lf 17114800375)) (lf 105562176487476)) (node (node (lf 12684992677) (lf 1026930672914726964) (lf 12684992677) (lf 12684992677)) (node (lf 1827015) (lf 134701583253512) (lf 1827015) (lf 1827015)) (node (lf 3326223) (lf 999907975236206600) (lf 3326223) (lf 3326223)) (lf 112159515033676))) (node (node (node (lf 79791760533807327459983364) (lf 7379562404179991855128) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8523341879) (lf 9371981917422762115126) (lf 8523341879) (lf 8523341879)) (node (lf 9371954918371161129118) (lf 1130496975293464602) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3539285) (lf 11006509078) (lf 3539285) (lf 3539285))) (node (node (lf 14295408787) (lf 1144024264971190312) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172895966150788) (lf 9371927884122838220872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742765) (lf 1130514568553513002) (lf 7315742765) (lf 7315742765)) (node (lf 116557292929035) (lf 104465953325118) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 15235063971) (lf 8412670155297269645356) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 9371954915616207143002) (lf 7449747535) (lf 7449747535)) (node (lf 2089211) (lf 107756703105032) (lf 2089211) (lf 2089211)) (lf 7113965575)) (node (node (lf 12819226791) (lf 1035944469373550644) (lf 12819226791) (lf 12819226791)) (node (lf 15101239449) (lf 16442572808) (lf 15101239449) (lf 15101239449)) (node (lf 3211553) (lf 666609716033650700) (lf 3211553) (lf 3211553)) (lf 1008926172627337306)))) (node (node (node (node (lf 286739) (lf 125351439925259) (lf 286739) (lf 286739)) (node (lf 1499191) (lf 136347495776308) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1130514566540247052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473717) (lf 7453232280287582666764) (lf 3473717) (lf 3473717))) (node (node (lf 139275) (lf 8412670144302153367576) (lf 139275) (lf 139275)) (node (lf 12953575613) (lf 8043735284817523802176) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 138001997414432) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 108862657576992) (lf 3506533) (lf 3506533))) (node (node (lf 6107127827) (lf 981879282806980652) (lf 6107127827) (lf 6107127827)) (node (lf 1646791) (lf 954875278302806092) (lf 1646791) (lf 1646791)) (node (lf 2007267) (lf 138001460625470) (lf 2007267) (lf 2007267)) (lf 1116976279800709144)) (node (node (lf 30239724199971) (lf 9371981911925203976236) (lf 30239724199971) (lf 30239724199971)) (node (lf 5704933395) (lf 1144039658134257764) (lf 5704933395) (lf 5704933395)) (node (lf 1148555360443547838) (lf 104464611000328) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 900825487650652224))) (node (node (node (lf 1335443) (lf 900803493189976088) (lf 1335443) (lf 1335443)) (node (lf 1107989974287311014) (lf 900819988146356278) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804045) (lf 1130507970007253012) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 81369229344788) (lf 3408193) (lf 3408193))) (node (node (lf 1695879) (lf 900814488306286632) (lf 1695879) (lf 1695879)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 134703463301190) (lf 16577781959) (lf 16577781959)) (node (lf 3473779) (lf 104465954013246) (lf 3473779) (lf 3473779))) (node (node (lf 990895282450497676) (lf 9371765739143089799212) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 981896882577490058) (lf 1117004865827848268) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958549) (lf 138002265931850) (lf 958549) (lf 958549)) (lf 900814492802809900)) (node (node (lf 95669055742090) (lf 954868679756480564) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544308434414017740820) (lf 134700106678280) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 111063023042568) (lf 3227913) (lf 3227913)) (lf 109960223342664))) (node (node (node (lf 13221798021) (lf 954846689523826712) (lf 13221798021) (lf 13221798021)) (node (lf 172627486720026) (lf 8265123229802647207990) (lf 172627486720026) (lf 172627486720026)) (node (lf 15101321423) (lf 138001863180310) (lf 15101321423) (lf 15101321423)) (node (lf 3293515) (lf 7453367392674450538516) (lf 3293515) (lf 3293515))) (node (node (lf 1812127763) (lf 981890277923356712) (lf 1812127763) (lf 1812127763)) (node (lf 125907840311491) (lf 8043735289215570313288) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030211084331) (lf 1103490771497566246) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473789) (lf 101166210482214) (lf 3473789) (lf 3473789))) (node (node (lf 122058542669978) (lf 900814490588217388) (lf 122058542669978) (lf 122058542669978)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089207) (lf 747678904554258440) (lf 2089207) (lf 2089207)) (lf 112155286732811)) (node (node (lf 1433647) (lf 1144024264971190324) (lf 1433647) (lf 1433647)) (node (lf 1843413) (lf 16845832200) (lf 1843413) (lf 1843413)) (node (lf 3162391) (lf 7382630408) (lf 3162391) (lf 3162391)) (lf 1144026464867303500))) (node (node (node (lf 352267) (lf 864774698452910104) (lf 352267) (lf 352267)) (node (lf 140200686117047) (lf 7822320312737077985344) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332555735073) (lf 1130511268944838682) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473755) (lf 108863999754262) (lf 3473755) (lf 3473755))) (node (node (lf 954846693886673028) (lf 1117004865827602472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 134701583810602) (lf 69826438324327) (lf 69826438324327)) (node (lf 83571943735320) (lf 107764488208452) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 12013887651) (lf 9371900847131911159852) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 9371972930014716657754) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 84664543035400) (lf 2056413) (lf 2056413)) (lf 136348502523956)) (node (node (lf 12953428113) (lf 1008926169741606964) (lf 12953428113) (lf 12953428113)) (node (lf 1794139) (lf 137998104707084) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 882782497342144524) (lf 3227943) (lf 3227943)) (lf 1035947767908483083)))) (node (node (node (node (lf 1106053) (lf 1144039658134208523) (lf 1106053) (lf 1106053)) (node (lf 65425170161703) (lf 7527136373262611120182) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869909) (lf 1130525561656688652) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 909828289194442764) (lf 3424567) (lf 3424567))) (node (node (lf 647199) (lf 981868288764755992) (lf 647199) (lf 647199)) (node (lf 1597507) (lf 954868681233039424) (lf 1597507) (lf 1597507)) (node (lf 1603345246266892356) (lf 138003608223776) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3391851) (lf 108863999754272) (lf 3391851) (lf 3391851))) (node (node (lf 14698111123) (lf 94565113954348) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 8412697194487219961932) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 1130512371275055172) (lf 2023651) (lf 2023651)) (lf 105557411561479)) (node (node (lf 127005875298467) (lf 864791188308672564) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 9372063008604333998182) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 122056797306888) (lf 3219847) (lf 3219847)) (lf 1116998270033264704))) (node (node (node (lf 1089541) (lf 1035911484024356888) (lf 1089541) (lf 1089541)) (node (lf 136901614297241) (lf 8043699250522946633782) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034767) (lf 137998642298900) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178821) (lf 765702106538917908) (lf 3178821) (lf 3178821))) (node (node (lf 7600842271574581133446) (lf 1144008871808172072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 16443015248) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 12349374574) (lf 3408249) (lf 3408249))) (node (node (lf 2214846487) (lf 8043645201829859950636) (lf 2214846487) (lf 2214846487)) (node (lf 51132727140427) (lf 8412697198885266473044) (lf 51132727140427) (lf 51132727140427)) (node (lf 2007253) (lf 16442572880) (lf 2007253) (lf 2007253)) (lf 1008900883859898412)) (node (node (lf 59926403964941) (lf 1035933474257109044) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 134700509380616) (lf 14295916693) (lf 14295916693)) (node (lf 3195149) (lf 882809985133166600) (lf 3195149) (lf 3195149)) (lf 1144024265575612488))) (node (node (node (lf 319495) (lf 1035911484024455192) (lf 319495) (lf 319495)) (node (lf 12953559213) (lf 9150566945342316298294) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862815) (lf 16844980246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244369) (lf 8191246162823429537812) (lf 3244369) (lf 3244369))) (node (node (lf 14161191059) (lf 918844280247222312) (lf 14161191059) (lf 14161191059)) (node (lf 125908377247941) (lf 954873079279550536) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 1130525563401519142) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 882796791798988838) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808763408) (lf 8043699245025388494892) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 990904631520952460) (lf 9371981933915436531796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023607) (lf 891794094777597960) (lf 2023607) (lf 2023607)) (lf 119852807651339)) (node (node (lf 4228243495) (lf 1026932871938015284) (lf 4228243495) (lf 4228243495)) (node (lf 1843401) (lf 138001863180296) (lf 1843401) (lf 1843401)) (node (lf 3293463) (lf 738671712144621580) (lf 3293463) (lf 3293463)) (lf 1026937269984591883))) (node (node (node (lf 1400971) (lf 8265042148516679974936) (lf 1400971) (lf 1400971)) (node (lf 140200551833759) (lf 8486403099391829803072) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401323032608) (lf 1130525562596212762) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244383) (lf 909834881834975254) (lf 3244383) (lf 3244383))) (node (node (lf 10256632915856673923078) (lf 1026943867054456872) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13893165251) (lf 9150611991234194735176) (lf 13893165251) (lf 13893165251)) (node (lf 13503584176538449985582) (lf 138001998348358) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 900803497418096664) (lf 111063023091786) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 125905692565637) (lf 981879283881033772) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 1117012562409242714) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 891797393312530440) (lf 1810621) (lf 1810621)) (lf 900819990092513334)) (node (node (lf 105564794618000) (lf 1117012562409111604) (lf 105564794618000) (lf 105564794618000)) (node (lf 50033349713947) (lf 134701181403148) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424553) (lf 6272586616372495335436) (lf 3424553) (lf 3424553)) (lf 1117012563684425818)))) (node (node (node (node (lf 1597573) (lf 1144040757645852683) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 8486367065097252634678) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820749) (lf 1130488178797658132) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 882782498147827724) (lf 3440955) (lf 3440955))) (node (node (lf 1302673) (lf 1008889886529028120) (lf 1302673) (lf 1302673)) (node (lf 5570617411) (lf 8412697187890150195264) (lf 5570617411) (lf 5570617411)) (node (lf 1099004218327990436) (lf 137999850700838) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244399) (lf 107757508788256) (lf 3244399) (lf 3244399))) (node (node (lf 12684845197) (lf 7379517379178834346028) (lf 12684845197) (lf 12684845197)) (node (lf 99740291233317385788735498) (lf 9371927886321861476428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 138001863278660) (lf 2056403) (lf 2056403)) (lf 123154362794024)) (node (node (lf 1035927981531652230) (lf 981884780365135924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569875) (lf 16845283360) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 91264834125832) (lf 3285391) (lf 3285391)) (lf 954873081225707592))) (node (node (node (lf 1409392645) (lf 7084324427007554584600) (lf 1409392645) (lf 1409392645)) (node (lf 1116998273120780440) (lf 918834386655871030) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 16443015190) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 828753600833699860) (lf 3227975) (lf 3227975))) (node (node (lf 5435957261) (lf 119852807651368) (lf 5435957261) (lf 5435957261)) (node (lf 46734412161093) (lf 9372062987713613070400) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023753) (lf 16443015278) (lf 15504023753) (lf 15504023753)) (node (lf 3506553) (lf 909835987386449990) (lf 3506553) (lf 3506553))) (node (node (lf 4228112411) (lf 864785693569187884) (lf 4228112411) (lf 4228112411)) (node (lf 59928551710789) (lf 9371927890719907987540) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147447) (lf 693631310173929480) (lf 8121147447) (lf 8121147447)) (lf 94567328989228)) (node (node (lf 11611234469) (lf 918844280247222324) (lf 11611234469) (lf 11611234469)) (node (lf 14295802005) (lf 16443015176) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 999906875724562440) (lf 3211535) (lf 3211535)) (lf 981896878281670732))) (node (node (node (lf 22541666230281) (lf 7379517368183718068248) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362592311) (lf 9150593966940080570422) (lf 4362592311) (lf 4362592311)) (node (lf 140202699612367) (lf 137999044313114) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391829) (lf 12348293142) (lf 3391829) (lf 3391829))) (node (node (lf 1220629) (lf 1026930672914726952) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 8412697192288196706376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13355929156955920744490) (lf 1130507971483648042) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539327) (lf 999900283755282474) (lf 3539327) (lf 3539327))) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 81371242594312) (lf 206716307161204) (lf 206716307161204)) (lf 125351036878859)) (node (node (lf 1433767) (lf 1144026463994478644) (lf 1433767) (lf 1433767)) (node (lf 1646745) (lf 16442327048) (lf 1646745) (lf 1646745)) (node (lf 3195163) (lf 7010429357724455305228) (lf 3195163) (lf 3195163)) (lf 1117009263874179083))) (node (node (node (lf 9887797105876965343236) (lf 9150485864056349065240) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1144019871287591070) (lf 7822338327135587500096) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913040483) (lf 137999849668640) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 765696601867157530) (lf 3408225) (lf 3408225))) (node (node (lf 13745439023113) (lf 136347495776296) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 16443179088) (lf 974947) (lf 974947)) (node (lf 981868287690473483) (lf 122058139615326) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 125355399856260) (lf 8486511174787770613804) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 9150612004428334268512) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975227967) (lf 107756703186952) (lf 69826975227967) (lf 69826975227967)) (lf 981884783653765174)) (node (node (lf 3557187619) (lf 123152416636980) (lf 3557187619) (lf 3557187619)) (node (lf 12765561280206010400794) (lf 1103475376589717516) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3309867) (lf 693631313797922828) (lf 3309867) (lf 3309867)) (lf 1026943869671735392))))))
set_option maxRecDepth 524288 in
private def p28739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229c44b843907b2227a47acf770c351ae635d86b891a3171404c48c98ace24042b888f504ba098c13388d111920a5411a823311fe230c295853b03fa30b480288fb20c220e2802c23511fe14ac11988391186415c7c3905a985b159c48088f504ce23242b8825d04c6234414a88c303fa08d447f853b0a5608cc61e8c2d11f7401410648f5a0b223ec62f9039187a308c47a8c2d907203fc5de48fb985a23ec82c903d20c3040c5da50558d961874127503d987240e460e50338abe0e3420b86b7075a197e365865e91f7415482c88d1206623ec616c83911eb23d436c86cb0c3a40f247dc0fd18d640e461648f58ad223d42b3890107c223fc7c4843907b623ea82dc53101fa0832819d03d0c36416c36b88ff0c1240cc41c88c301fa417e29881fd0419416e295905b118541662b88ba51912313482a88d1052a416411c88c311fe416c82ec1fd049d416e2b389010c361b5c35a90571192150c7c75059907204045e95057846a3e0447f5055a09a40f2829c285209d41461488c6aa09f159c827825f04ce2af2827c56714d6098c510504d850e3df67be861aa09707f410550499a1a0db4689504580ea4112823c149050541160d881af005e02c47cb5043807200ec602811b185d41061008267049d40fe08080ff184540f612781fd11851b5636b86d51f113e3e29581fd1f1d40ee63384d718e540661b7836b203140e60698fc0a06f041c09541838976060a81ac149025540c62b39030a05b14c481650338ace08e411b827aa0630a0c119827ea05f324409b8c54a05b07f480b5003a00630e409a8c3c9fbf320409b8c4489e73f7c02b85c30be2026427981948b2f06b404c85970bf917ee36185faa05715a46738f5119c940a60af84a50329409e35985eea04b033c2cd5023988a30a45e4902181fe03c22d7c6b30b5d407e2b48bdd1ea22f6a80ec05501e5406e0808156a033334c7a88cd08b3701542cd50118192033c808501784163dbc12750158dae186a809c2a906b940467e08c64a01f02cc141500d8ad2402e7a88d26a01314c4803c20b200b3e1c2ae5003826e04f462f500199a612946914fff8d8a16da7fec56918ca31cc2528f5118e13c8e285856d1e461aa27fdcf990b0d16a62d486d50b0d3ee6249850b1f721a1a7fcc6c50bf93fde2de86c30b693fd61b683711a45168632280990b42171a7f9c5c101313fc604c82ef0b823fbe359863e9fdb00bc0d94feb9ea234a27f4c5d301e13f9e7f180989fc33f8404c4fe58d66174a7f1c5d30d6617027f0c5c31fbf3d24078459b813217042cd85d301f13f76036806f18cd245627789149fb71b0c2e74fc980aa3f227d7cfaf0b5532b66568bc1060632c27ecc16903653f5e14281569fab159c148822504f5178e2f18cc09f9b07842b385210a2a3ede141827f1a0f0a4411645e38bc60724683464d850a083c13d45e38ae215bc2f181490259178e0f085671f6e09fa2cfc6c30c75165e36285be800f04442ef85e30b2e167c2df864d0132001c18c4d079f9a341a7e9c5e502b13f1606780551f893f462b3827f016e0a141af815701323f3e7d785e49f53148428a805b045a3ea27e6c56703c20a4413f8fcb813e07da7e4c0cf1f8f02647e2c5c11f87166c2e980f29f8305247cb4fbf8baa1a842f84fbd8ae215bc0954fbb8b9e1b0c2d545cb8d8a172a7dcc6d70d513ede1488d069f6301dc7d84f3d80f23cf27dacf5107993ece36c86978d961a5a7d8c1e5035d05ee0bd801d03053ebe36185bc9f5b15a41b7836b1f5734ac7a88d329f53159c05580ad05053e9e0b081989f4b0efc0774fa38a763e142c24fa1803e3e7e01981789f3b15047cdc5851f331b542d486c78d8e15b27cbc5691e2f01d408c427d8a763c5a13dc27d016209ea30cc0b304fd169e2d386189f1f093c7c7861a9edf3dbc30d4f9582d605b42944f5b84b210cc7ad45a58b4a1afa7c9cf7b1f0b1b542d48f849f23096429b85789f1f16a435a855e9f1b02141ae4f8b8a7a156a7c4c53b0b0d3d8e7b1861a9f0f1adc305c6cb0c15168e35c85a30c620a1a7c2c6b50ab53e0e10280349f0314ec2af4f7f82ce00d27bec5a90c593dee2a185869ef3054c1444f778b5218b414446158dae18527bac4710cbe1b2c33f460d8c1a0a247b9c5a30c613dc636a8f6f8dae18227b6c4310af13dae1068f418ada3d043064f6985f20ae2356c6ad0a15198635d86609ecf159c2a3858c9ecb1974334c6d70cd13d8e36b86b49ec3142c33686bb0d593d7e35d860c9ebb07d40f680b69eb702140964f2b8a3a143c7954f5984b215e27abc4711eab1ae435d86809ea7150c132821c9e6b0abc79a4f5180f20dd415783309e9f159c7a6c2570af13d2e3208f498d4217527a3c0a9015e00d27a2c52d092e3d0e2b6868b1e831aec366416782ca059c2944f3f80f22f9479ec37706613cee21583588ceb1b0c33a4f3988560d7279bc6c30ca53cd603c837506513cce2b682870d921b2c3174f3188663cbe12d85789e5b147c2888f2b84b23ca621985789e4f106418a84e51e4b0fe42b686691e471b5c3634f218a5615742498f1f8d6e1a2636586889e3b106427681b90ada181435386ce9e3710ac2bc4f1988320c541ff4f178aba161435a8f158dae1b52789c52b0ac13c462958f0f8a7e157a786c20104be09322adc52b0ab5) (q (ReplayFast.packedGroup 6 0x24045f7803900fe0ccc1968c550676315a60ec1b503ed24060a58c591fae052462681d7187a030409980530162416404c85bd0d86179408d8c1d0206240282cc06f00d6311481f8bee9faf15a41b5836f18aa3d4462945b7829202c4029821520863224060810100ca16ac2d686c30d8a16f42e785b71fae024c0e88cdf208a40fc0da807d18093f5e0a48c89020204cc0298fd7185e032c0794fd782923224060814b1a2204cc029811b180a01ac04c836b06ca0dbc8068d0c920304cc6208c3d1fae2402278c1d102be01bc2e185f1013206542789058a0c304dc2b48075023203240e8815f00de03c42e785d50d861a842f285c30be2056404c819508d215a42b3835f09e2119c82ccfad1a75411e2b381e1208d415e7f285e0a0a3040464245ff8cf617fa7dec1631f7919163158644a09f04d463f503f80e6070c0d74ff79fee02620e2c047038a058c0bc4f3781320e2479b85bca07b030463f4fd980ee08627dec077037e06c25d3c0ff174d3e9e0678f818202307a464c053017623225d0c1c90259232603e8067114f16bc2dc45f9819e03c22afc5670abd158602d8fa68abf05240f0827e80bf1e1c02f87890306229c0bf85210a2a157c05580b1029208c425d819a8abf1e1c616805e886f14ac7c0405f97421e1c2b081831192148428a805f0bf210dc29d8fbd046206142af81a183421af27dec14903c240c27b9c5710ade077c0fb809f018e23ee7cb80d30261229e2908515005e05847e082308f1315c42b7804b008e04c22fbcf730bed18a62b881cd0c3707740d945f98f0e060c02f85f9086e08dc50745f98ac2060c02f8787086e08dc1198825157517b613182868ac3159c508853103fa082c0c1878700be10dc2b38a11046e2e6429886130c6a1b042b044378a42145408490390455017e029878700ea060c10788c90ad2148428a85670f120a147de80b1026605240a582311fb2186c02f85f916f2209c4538101189a316462281d304d618a433d85c50bda026421b815a914f014c6448c971902074c13586290cf6171404c836506d60dbc8068c908bf305240a5903d0292052c08085f88c371e1c7de814b0292060c3c4861b046a0a142b388a710b2229481f88fb0bf317e462648fb8ace229c298904f019623ea827c183041e307a81fc567114e40f66449017a0c2325a7dec1830f12186c11a87870ace2ee4453885905ea22927d4c6d90c3b1b2c30e42f583fa14c417a4c1f80a6030409b815701e22fc67f285e897733e5c0698bb88c371e1c0c185210a2a08ac81c861b177340fc60e8ba7820630f230dc5210a2a1e1c0c1822b1f5207841168fc1005e066c12e8567114e21640fe824f0c361b5c35a8ba7098222925d3c5311f011e263c381830a4214542b38897045608b40a481e704fd1e1e5dc878920a21e243c38b9d0306148428a8567187208ac119823518be040445388a511f621625cdc04b02c229560f88178912f15941224789912e1e2461c810118bd225e44b80530306083c2b381e118be09fc52a80c1026630e408080670b561b0c2e780f6912f1e1c60f88c90ace018c3c481e104fe053463b8c6b020e225c12247898f0e307c0c185210a2a31b43c4810704551e262b3878894ab00e45f8889f98c621be06381c903ed218e35c8630904b098c8164789914e098c437478781be3ef210cc16903c606ca0c1c5710ade08640958571113e413c12e8295043223240c187890f0e209480b903f176120965cd856714d608e481e478794aa052c7cb80c91192227c10c88630f12060c3c39053027203f407885cf134a1b0c29885e5104a055c5cac0c517c12956464889f0432218c3c4818314aa30d45d3882520b129562b48a550ace29ac2c0843914ba0f6c61b80fd202d1e262b3818314d63104616814b0bf3415c62c41838f1217e40c18c431f4e31020c1c5f904ce15c42b78567031a2e540988c41008e07240c1506383be06622aec55d20b715b435b86cb0d913f0e0ab8fc30bd117e610a82670402159c50885310416183c0d0c6a70bf20682819c60f200f1a9c2fc4faf89660f32431c89f0f12218c61e821518fe3e9c63e4b9f81323ebc033486384322e7c6118c3d177a20962b8889f209e097414a856714d603fc4318239134a29a40fe82f58a76401a10cc89f0f1223242b3821901a63e5c058814b104a405c819905b0202018c64b82f514d641862c08c9a85eb1e2428a85670a3e099c10a8b0318fe0f3417a819ea0b7416410a8bc51f4e2f0282ccbe50ace29ac2c08be8a06730f462c8bb500c640cc82bc58118b940ce2b38b0307ae2e242368c56904b15c4827825d020e0a5210cc89f209e40cc61c80df18d608e410c47898ace2094133878884332e742b3821914d640f64d28a6911f707f410686130c6a1b047c04219973a227c2b3820104ce086450888fb173140ce63585650481405e2b3886304ce229a802c52b206516962d286649f4f077c7d349018ae215bc058809f120207da7bbc567052209ea44fc89f205a2692616c0750ad204642b8856f005e006c069817912030724098466b8d9619aa44fc201113e14c480b489f913e30b45078f771ef6240436c4f778ad227d421c83d913fd30b62a1852b0aba1adc480c6cb0c3a410244fc2010ace28442988567049e186c36b86090416284244bc5690ace) (ReplayFast.packedGroup 6 0x34ca620c07b025930e62de8098986b12ec0bd4c27984e07640ed8cc8984f33640eb8d128bdf3fac69845b784923222130c261016202942db8c450366058c62045b784c231741308c4303a216dc62c8fd7031230e4036813300a617bc62a83f509ae30f406080990b7e1b142ef864b063e2e8600881108bdf062461c806d026602cc05280530ad23d441988c53052e0aa42528c4f06060bbc31f86b30b8202640608c3c8b6f09840c4814d189a30e46208fbd04923112130c2610b6e06242f78c5e8b6f09846448261183e325c5d085b698470a446424ba18312317c067806d026632148348ba11eed307e0a68c889743083c83281d119360dcc2cd46ab8d961aac285489f849233b22f7c24920d116de63f826184c217bc2db889f041e3ddc663489f84c217bc2db90111f0116de2db820f029a3ddc6828ca5031231ac0368101018204cc0298fbd19ba3f140e8809906ca0dac1b7900d19f516de0a681010182062409980531f4e017c6318fbd0b6e319a2f7c261020206242f78ba1113e31b25d0c5ef183e098408080c103ae2e8444f8189016202940d78fdd0266014c02f8c6702be31d463c836709ae02647fe85c1204e06525d0c5ef04c206242b8856f1f4e2e846314c1f8bde0624130810118ca227e0678c1e8bdf09842f78cc90312319405880a50492327a3c4c1b50bc117be0c48101018204cc029821518da033c7e14261850a09842f785710ade06240968567041e09ec10a8c6d029e10d43c445ef850a159c130820f04f6097c66445e1807201f22e7ccf11f7a3302130c285031215c42b7812d04c217bc03685710ade06240968053020204cc2f785f90ba61acc2f080cf0b9e04441fa8789816240fc4378cbd194205341248ca88bdf0624058889e8b9f040409980530b9e1a842ea80f68b9f040406085b10b9e170c2b8856f031204b40608133016602c405280530ad200f42f78f51065a0d3c0458d171a3e06bc1b18ce303a202622f7c0b10bdd173e2b8856f031204b409580b100a6019c2e785ef90de32d22e7c045016602942b48f51065a0cc41a78cad01163e7a130c5710ade06240968101018204cc05980a500a615a4632806d019e17e42e785d50ba61b0c35086b30b56170c2f0811104c2334c7a8832d069e334466a8ccd060a00f4033426180da04cc290851507ea335c0a682311992414c13083170131062605980b1014a15a40a581890bde32e43c4903d19ae31fc6138faf198641140d981b500660cc4669807120d640fc3508bfd0b7601f23c4c14b1fb230d45d384f10f112e9e2b485150a3e01bc0388fb519cd1e267ec81490266014c3c48cdf190203046118ba70131308e7ec8fac974f17bc7ec8c81020240623c4c5ef029204cc029906520ce2e9c0808c891846074c01c80990b7a1b0c2da807d036a1e2463e5067829204cc02990652032026482cc1d3203707546895019997217bc099805320321702611cbf50236308a3c4c1610f1205e280cc6b30ba603da61acfd9197217bc0a581490266027c05880531a22325c67680c1020201bc0e99019013216f42e086c30d6616d42f285d3203603c41428003019630d40fb811b036a01f460b5019829615a47e78d311ea234a41b18d349f9f0db469d4cb99972052c107818919ae3f64676810b00be02cc05880ab014a15a40cc8033066234ec26b8d309973062405880a519723ebc64fccc30366058c64f4faf83123ebc0a48cc9207a042c02f813300a601bc0e980990b821acc31f8fcf2027334c26b8cd8984f00e401d8bfd0236309a7e7c1891f5e02cc05280530ad23d441988cd1052e0aa4176830319993ebe2b490189f5b076c6784cb9841e052c05880ab0a2a147c7d7819e8bdf052c62c8fd7029231340c48c431fb231140e98c3d018204cc029806f0132171433d86a30216017c05980b1015602942b48c5d09ae315419880330bde2fbe250819a920311b41c445ef8b0213e20c4c10b00be052c0a481330162014c0c48c3d189a316406081d71fae4164480809917de16f401c86c30b6a31047de8c45035201f2278c3731f590626085805f02923f3c0c49067195106260588fcf20ca06240a485210a2a0614118810b00be052c0998053197201bc0af84f10d4241b426b90130bde21bc65e506da0d6326a809c05320ca042c02f80b30266052c0c481490a4214540c28231197213c4350815f00de02942b7856909ae17bc8098d308bdf075c0c4813300a615a41b980990b821acc2f78195094a41ac6488f51191d41ae2ea8133202f014c08080f6997315bc2b3906920da15bc2b38cbd198241ac65c4fcfa0ca06240a485210a2a061411882851f9e405c834906f194207c4822506f829615bc2b3906d9f7a33b46788ceb20d711ec2c0846d14c141a66408fbd18f9419606080c31929405e0eb81890216017c0a5813300a613c435085eb0c4e09ac80b901b8266406a7e7c1890216017c0a581490266014c6448ca9018204047de8cdf0b6f13c435085eb02ad0626085805f02960524099805320ca08542db8c891a220624060810119523ef466f806f20ce0a146898d0f06e611b404c8fcf02b9419e7de8cdf016602c4052856f0ad221bc68984d71a1a404e1969013066141960a58c591fae052462681d7187a030409980b301620294029856920b202642de86c30b6a))) (q (q (ReplayFast.packedGroup 6 0xa4468045e1860a014c5fa410f84c20ddc05a82190312159c08785e11a1a0a0c13f820f050a32447c08c548bc30d7c03682191a2617840ea8053021a02642e086b30c7e0c145fac29d05d9178610c85e11fb23fa466f45e184320d7c05a806d0312159c0868bf917ea17846428cdf04fe0a4466e45e18432344c1af8c010bc22ff25fcc21904c2344c1bb835f19ce334c2f0c1d90bc12fd601c829d067601fc2dc86b30c7e2fe210cc219018202ec1248bf4a01b0de46934ff580b6077c05b4bf5990232145fa4c13982632146754219849208627f5c0790ad20cc41548027065a077c05b80c71e7134c61e38d2a8b6f04fc03685b699c70de46954c17860a34ba5fcc053182d08661308569043201e41bb833100662fe430d831320560d8c6754bf98ad20ddc03c83310066186c2b4856703120ddc233846900f20cc41548297065a0ccc189902b19c634c4181863b0d86194c1c18cea8433098410c83c718bd086610c81db027e0984036805301321704359863f17f23f646738fc51faf0f1c6724fc59fb20a74698c05319d6305e18282ec97f308640ed813f0bc20c5a3c4c3c719a1178603b81dd1f7a32140d781b500da014c04c85bd0d8616d403685e117f10c5e0ed806d027e1e2210cc25d0a4214546788d3300ee086466c8c17062e08c462e9053019e08547c08c9a982f33c403b821919b20974613813f00da16dc62e4789998631142dbc0cf042a166a130c2610b6e092460b8d108b6f09843c48ced00f207742db478984c21e240618d34990b077481f478984c234c43c48d1104c2305e0c4856703c2321413f478984c2227c1308d3b06da01b409f805303b6026403b85bd0d8616d4130806d03ba40fc0d78789182d3f0e04c85bd0d86194c2e086b30c7e01e42b48305070a0ccc1768297065d33de685827f052233da7d6c2a91f1909862b482611ea2147a689c5e31a253eae25285c49a0b0ccc1c24ccd807202022e2c0990b8a313e33d86a309f109861fa826103ba339c12481e11a1909861fa8d2f018634cc278814100da0624029856704c2339c0ea80990b821acc2e982491a1a0a0c1078c4f18fa3242130c07704c132f61b08053053a0c141774c85852234125f7c6c30ca60e12326c053060a0bc22dbc1b302c632f2130c1b302c632d20c4c1890c9a030c63a864d018209842db8fd5190916de32680c104c23f642db8c808c9b06242b48bef0c9a31c47a88fc28c9b19340c482611fb23f7409980530ad233340a68c891f8a3d447d58fad0bbe1b142df8fd701313eb608880cf049231327d5c26117de053464481891fb23f7409980531f563eb404c4ccd84c23f646668c890bc607547f4cfd519b933361308bef199a19340c48fd91fba04cc02980991fd63f542f1818904c23f647ee813300a602642df86c50c9619342b48ff5201a3d447f48011019e0c7c62a4fe9990a06241308fd91fba04cc02980990b821acc2e98fe8a01b2fbc67b4ff584c23f6466e4feb8b7e1b1432585df1fba04cc2b4811100223fac1248d0b1a263d4418f8d0c9fd7170c350867919be32046768cf10b0211042368cea8b8f171c04c4c4f98b20fd462a464d97de09842b4864d029a32246278fcf1f8a3d447ebc24920913f160a68bef04c23f647e24fcf9fb23eaa644d0591fb23e7c66f4c4f831209847ec8fdd0266014c04c864d1f5a170435985d3029a04cc0878249189e32227d6c5c10d66174c2de86c30bca05341308fd91f5a337a7e2cce50492342a7d5d02b06da33c2647cf9f1fd519365f7818904c23f647ee813300a6159c60f8ccd029e178c0ea80990b7a170436186b30bca174c6478c590c9a325a647c2611fb22fbc60f8189029e178c0ea8ccd1fba04cc2b483f5191e3d446488fab18a9323e5f7818904c23f647ee8133191e314c7d5c1011f9133362b484f11a523f3c6544cb98ad23eaa60fd02b07ea33b25f7c18904c23f647ee813300a633345f78c7918ce3f5c0ea809897df3f14666818904c23f647ee813300a62fbc60f80991fea345a60fcfc5031209847ec8fdd026616fc36285df0222033c65c8c4c97df3f14666818904c23f647ee813300a6043c5f78099183e3fd60a68feba036337a60fc2611fb2062409980b3014a014c2b4814f0bc607546408c4519da0fd40798ce70baa0cc4350829705521904176830319c52fbe7e281330b821acc2e98bef029a307c627c0f318992fbe2e086b30ba616f436185e504c2062409980530ace053c7ea8c8517de193608081570c9a17e25f7cccd04c202cc05880ab014a15a462c83f518aa0cc45f782a9189d34261988bef055234227f4c0f3189111162c084449f8b09840c48fd91fba333409980531f3e02647e28fd7999a09840c480b3016202ac05285691f860cc45f782a918dd3f160c482611fb23f74666813300a63e7c04c85c10d66174c2de86c30bca09247d6cfad190103ce029810101e53f0e1308fd903123ed602f8fafa07631e218fc4d7063d3eb60c482611fb2319c0998053188a04042fc825f02ad3e7e0e98fac9e6f10d468bc2eb0a3f145428f83cc97df1704359863f052e00cc029830317de0bba67dc20f033133361308fd903120dc463c8cf10bc609246894cc188da3cda65ccfd5189132b62d082f099533d446984c9f8d663fa263ec1010bf1317e7fa8d2b06d2) (ReplayFast.packedGroup 6 0x31e402f85bd20760ddc2be45bd821e16867de8c628afb043c63c8c65094a0bac28a851d0972076c061835f00a6159c1518c770b02207c222c0990b821acc31f864c888301d408c802301a60e2605b80c702610cde2cf85aa863f043c0c4856918da337c152c07505490c7608781890ad231c41528ce4862f043c0c4856918e6339c152cfed02310a8e0a1814718b1098604c8bef0b79086602980710b4232f2087c219021e03041304219821e02ec0618d0f0492304a09fc5690bdd043e0c48219021e0d7c2f082a31f9e13c41248d1306da04fa151c5e106be0da41b7813f8ad2159c69a8d2f1fd6119a087cd1f021e08640ef8fd900da06240298567027e09fc1418285041e178c1518c811f4e3112151c1d50132170435985d300a6325463e8c56827f043c10c8fd919d60924687410f9a3e043c10c81890ace077c141820f1faa09747ec82a51a25043e10c813f021e0a8c5fa8d1085473f6444f82491fad043e0368053043204fc64480990b7e1b143258fd9021e15a42b3831d174a337c6898d0b1ea20a8c686413f827e08647ec810f00da062402985690ace0c7c64780990b7e1b14325831719be344c688814108ce3fac686431784323f640c485690ace227c2338feb04920c5a18fc13f0432077c7ec805b021e01b40298569191e02642df86c50c960c7466f8d130282343403c8d08863b170c350867904323f640878cad0b021104124846d190104fe10c81df1fb206242b3813f05063f5468f820f0bc60a96036805319ba075404c85c10d66174c62490510bf1050614e831e827f0e24152813f02820de468542a5871208647ec8c8f021e01b402985690ace02642df86c50c9611145d28cdf1a16344c7a883791a1a3444151c4d7180a2de418e82a3054a092c2be833706723c8a222c2191fb2323c03680530132170c35086790712043c6568445049233b41bc8ce487130e2409f813d18990e2610c8fd9191e043c036805301323cdc2df86c50c960e246888d1306ee343414e8c04871308647ec8c8f00da014c04c8f3704923f646768377062f1704359863f1fb23f146734141827e050468842198312148428a856718be0862130c1890ace0784611827e843308646878219021e062413083171a4e0dc469c431786be15a42788d3b06e20db465487f884c304fc10c806d00a6098418b8c2701321704359863f1a722fe43c48219184e16dc62b4317821e15a428e85150ace02a405a837906ee34e48068cd51a5e12e42528b7116ea135c1318317154207c40d74261827e01b40298219184e02642e186a10cf232b469a813f021e111210cc5e10b9e332410c81890ad2159c658846708d22fd4182838904c132c6087806d06f20ddc6858d131a1a129414e8cbd180a18f463fc6c50c95173e2e785e186c60d9c1b08cb88b9f08642e78c27078e17825d0c07703ba02da2f0c06d027e014c04c85c10d6618fc1308cd10b6e314a2efc07906590986029830504c1173e09f821900da014c1bc8377184e02642e086b30c7e173c66885e119a5173e1bc837719620924036813f00a602642e086b30c7e173c18b84a51f7a32f465a4219821e01b402985690432335c63f8d111a1605047a88d0d184e344c04c85bf0d8a177c3258ba11809335e2b4836506c217ba63fc13f021e01b40298c270132170c35086791a52335c66c8581088211b463f4d2980da04fc02980990b861a8433c810f049216dc7db85ce8ff315a42b38d291a5616043fc824919ca40060ee8077035e3f360f980b6980b0c7c18c8cdf067632146024fb7888a31625d0c10f00da2e82658c24919ca3ef46584cad8492173a130c2eb05da0bc414b829d1fd240046994219860a0d8c03680530432344466481411a26309c2528cac84330d8c0368053027e309c04c85c10d6618fc2df86c50bbe04fc1828363021e01b40298ba105d9043e8328219021e0984693c3c71a4d32460c48fcc97fb02dc039812c8433086413085670312043c6488d1306ce3f6403681df17fa0a0c1078d1f078e339462981d5204932460c48fcd17f9317e0f08fb697fb043c130821917eb0f1c6854327813216f42e086c30d6616ac31f8067000a0bb2087c2eb0ad209842b38189021e119c10c806d00a60c9c7f58bf51a26317c5fe81d51a3e026469784d71921347e085900299230a740ef805b00a616fc2e086c50d66192c31f831b05da0bcc19982ff060612840cd801d0066347c1e782e097fb3f646754bf5864e077c0c4856904c2159c08784671fd63f6410c806d06c6344c5fa8d0d19ce0a0c0ea8c91041e04d48128c54864f08640878d1306e201b41938bfd00a62fe431f86b30b82043404c4bf986e20bac0298bf9052e0a747f49001182e0bc27f4c56919ef01e41984bfd83b233525fcc37100a60bcc2528cd4864f08640878d1306e215a413085670312119c234806d00a60c145fa832717f212945fe81d5209e02625fcc053021e09842b485670312119c23482191a260c145fc4bfd85d615a480084a500f20cc466180330c352fe61b8838905e10c9e1b882eb0ad216f42e086c30d66194c31f838305da0bc41998297064e40025fac3050432043c68983710ad209842b3818908ce11a4029829d05da0e2631d86c30ca60e22087c1890ace02d410c826106f233dc0c48567016a08640878d0f04fe)) (q (ReplayFast.packedGroup 6 0x13ce2b3858e881715a4205440d8ad21032207c569081d10262b4840885fb017417e449f8a6a127a1e0c537078110462b4841081330c4c04c44f180be407a26ac05f17d1133602f8be48883017c5f043f780be2f72198c05f17b50cb602f8bd6863f017c5e4431d80be2ed2164c05f17610a5e02f8baa84d706d40bc42178c1e04a63538604824f04a42bb81268423119c1cc840e83073b3410a8e708133004c2908515052e02640098f77062d026604c85150a4208b204cc5710ade085c04c801303c2159c148827f029a027c801821100e2017c5e28be517920dac0e8815f03ee06d40d682c90bf902662b8856f042e026209fc6c30bb9026602f80988233032c07e80f08027091c08c810b0026060c09f8fd900be2f7404ccbc909ae2fa2009c13f0232017c5ee8be900be3f645e484d706da074c5da8055177a04e403881df17c2043c04c85bf0d8a17f4325826b1ee606d40d6801306362f0419d886f175509ae2e186a10c4e074c02f8bbd0272083c142826b0b022f940a58c2d17810c5e02f8bce827f04642908515046204fa175c4c90479084602a8057188504fe085818300be2f745f484d717923ef45e04119827e3f6408c8247027e3f6410842c98d8a16fc08780988547170c04c424780be2f4a10bcc850259084602f8249179104fe09f8fbd0357017c5e041899fee020209fc05f17a604fc1248118827f046429085150462337c6738cc3188a33c410a813f05d60f1c2b4856719da307c2c08a58827f33c45d185690a3a14542b38ce5097216f45298a6714ca091c1fb83f30afe13542668f2282333ebc3c3410f80be2e545de405f8ace062409f81ab042e079c13f8283050a083c02f900302320ddc220405f827e085c7ec85e30356043c02f8fdf09ae40ba08cc56900ea062408c80c9035608447c08145192d084661e813b18b106ae832813f042e079c7ec82110ad20a8c03a81890232032409f85670506083c13f8285021e017c0d585ce8547043c02f81ab18cd084610b82a30ad201d40c48119019200bc09f856703ce0a0c107827f050a3f6402d805308822ee42e780a306be01bc7e88099042230f2151c13f042e06242b381e7050608940878c6a852f157c6839046842f324409f421180a6170435985d319f603c209fc10f00be06240298569027e31b46268d1300ea0464821803101a630bc07f821100de075426b8d0d1ea20cc4685835f06ee41946878d11060a05145cf4211827e0c7c0ee8cde827f06242b78569062e04fc7ec81df08820c7403c832d06623eb47fa413f862e043c0c48569042204fc03c8f51066231c40188118827f08446138317021e017c0c485210a2a085c220823103ba04fc698829709ae0f1c691429799ce31140a182c8827f0774087805f0ace0a8c14b82c9205604fc6698c550b0208540d481eb125d0b262b480750312046406980c9021e017c029807106da135c6618c29188a03fc10a80f10baa1a842e180990182320214bc2a30ad201d40c4811901a603240298cf11a76178403784f10baa1a842e184f30131085e087818918e20c7402e90008423309c18b810f0312014c2b4857d062601e41968331066600cc018829705523e5c6378c7918ca3ff401e830306e20bcc31d863d0c861b0c362867b0c6e16542f982c9058e186c087805f09c612045ce80531fba319c0af9029002a085c108838f1f7115f618b85690ace062468b8467021e017c29085150afa110411881dd07b60f5c8328bb90b4217bc1828c1709ae33aa2f7c56710be099c44045a183122ee4087805f00a631746788cd919360854830457d821e168418e44f38182326a220c5710ade15a4220431d821e3ed218bc31d09e60a8c18b8fd91f3e02bc7ec857d0ad202a40c48119005e03241af9063041e419462b8ceb00de166a2e7cc451f0232022bec10f18e90c5e087831d09e60a8c05a80a9031215a46138d1718ea046401780c901a606cc8059065062d13ce05a80a9021e017c0c485691a720ddc63a8d2f0232135c01781b319d50c761af80b5015e02a40c480530ad2030c279831d0546173c7ec8f9f0afa046401780c901a6066c2f783131ea240ac6298c3100de03fc04c90630b82083c64f45ef89660dea2e7c4f3063a0a8c61385ce863b02d4054810f00be338c1e38377063a135c69145cf81860d7c05a80a90312014c2b4857d023200bc06480d303660c5c1898f51205633446298c3100de085407f8fe0862f0d7c087805f00a60c5c03780990b821acc2e985e109ae334c62a85cf186517860298c5d186e173c66c431786be02d40548053062e330c6228071042a02647f190228afb043c02f856918e231e47a885a1207513ce05a80af0152043c02f81890ad215f408c802f01a606cc7cf84f30336128468b83770bc20c14061835f016a02a40298219062e3154619806f007603fc5cf44f3816a02a42b48189023200bc0d980d30192043c02f85210a2a08c468b837709e617860a18c5d18aa135c62244f39f3e030c1af810f00be014c27985bd00de02642e086b30ba6404c02984a518ba30dc2e7c215204113ce17585150a3a12e4061835f016a02a40298567043234cc669831718aa30cc0af806f042a03fc2798a668b7b33c42528cc28afb030c1af810f00be014c63c81db0afa3f647ee903b06ee0a8c7e1457d821e) (ReplayFast.packedGroup 6 0x334e0ef8cc299a3012404648e991e223a416088d8999b139c2778f9c9993139c0d486c7202a09320b8c16f02e214a2661c16103350c36153830c997301c41b58632996b031c0e1808c996315042c246d58daa1ad2656cf1f0ab532a62408490993f0cec19a8de099370b0418a8f08992f14ac82d8f10866f0cdc1764c95809603ba648c1e103ed323e31385c089ef135c27b4c8980ee079405b4c8581b23c5a332c6650b59320602a8fc698fb013c24e817e98ef12242aa852898df0dd46374c239c620f1c716481d826e03de7f380f6900705240f282788fdf031c04647db9ebe18c23b1c2671f251cee219808b02611c260f082828ca311fc2494429885215e21f2c73b0fde194440e83e51006308c20a8651103a30bc1f087630e110f96328881d0e761fbc1f583e50e121f6c20b8c2f0ec703843b14c2387a61f6a39dc73b084e15a463b473b80da01ac037825b0e761d8c0fe82530c4204a461181ba98ef194440e8c758a6615e2637c2af05f931b631a869885d30834283849085bf0b7c00f82e898d701241a782a905c1318e0fd86130415207e30285c0901b1adc21b4651901a1adc3288437103d2fe62718bf898bf197c34484910a0a0eaa62ec39307813166131825098af0b5c1e04c5589ce1b1c2f184dc98a7155c1e64c4d8b7a17e426f480d8c3a2032624c2d7093d3116223840a9887187c7af905e8457155c1154c3d886a102a61cc11d0af130de33f8470986710e41fe4c3197e21a02617c06d00e20ffc1c6866d185b19841d64c2983ca09fa613c6b70ab5304e07683c0980b121c242803490c70eb406f813090330e64205480d80da01bc60247c383d63f32328c7c310061144328857e87ff105c1ff46518f86200c22886510abd1e1643182888ca3151c40e87630aa21e14036825d0ca11f0e4068c1308661f0c2728818901b304c613880d09c62062613cc130ace14d42bc825b0e76308e27388189827159c036806b00de304c209841b0fb614dc2bc825b0ec61cec0fe82530c4204a40dd4c13982601b40378763183f1b1c0fe901504a5305e22d84f2982714c43b14c058ec62ff60fe825297f301c40378bee97eb19b45f8c6b90ab52fbe24084de87ff0e341ff4be9803605e21fac4331eb609645fe4007826a033c1fa800697cb15dc1aa4be1884a103a5eec5df19ee0aa479c4bdb809605fa5ebc03f00aa02f403e811917a73f6c2da4bcf8a6a05fa5e4c42d02610bbe01e830305de0cde19b8066978b389c2528e2088b311645e0c39908112ef62a7857c9773050c10a80f0976b0e6421084470811020605f8041068e02025d8c1cb0af12eae219808c856715442af42b185660ac42944ba788560d520c1c1831dc92e9615682e0974703bc5cfc43102592e7612d81f6972b0e341fc4b71842e06e2186c30d05f92996149857894b3153c22884f294a700e4183834700ce229c03f4901852209e2464c4150b41227e21785788ff315941f6478985320bb23c3c25b0399179e0ac807f1ffe179a36bc41f0ad91b4e2e580e28da307f412646cf8b163dbc12646cd806605fa00ad01d1e920052365c20f04791b2601982e28d8b2fc480e46c38c663f4a35dd01d20ae0442359c5d309ed19e607186790b911ac601281788d5f092c79146ad82ce0602354c2a705f91a9e2a7855e8d4b04f4067901c8d470a9c18682e48d433d0c248469b893a0b9234ac66907f11a3623483ec8b77033c09a85b90b763f942e780f102ae083c14282788d170a9c17246858b721a0e7f2901c8cfb15b43158288855b0ab415585288cf7153c228855e8cf33f6c80e46718b82189c23846659ffe01f22f8c5f11e9203e2117c5570461089e113851b045d196e06780f8800f01c4003418980d60622328c53f1f1d08661b482188c970d944804649886a2e9a0a0c071028116de0eb85b68c8f0164814464380d6232208cc137023103ce09b80f28c7f01ac666463b809605e231cc5691e7d0196029806480cf014c03344958a5a1252040c06b010106b603781ac822301b408842ef80b20bba03ec06b00f90c6e038831a85db016417642f380b20bca178c05905e1065602b819481f3015407c40f580aa03d207bc05501ed03c602a80f0863301c418c407f80d601fa106c53104190ebe29783ae876714bc1d943b18a5e0ec21d6c52f0759082e298820a875714bc1d544978a5a125a248c52d0921124e29684928c6f1aec35646178d76185a31ac6bb0d1516fe36585be8c071b2c30145958d6616522e6c6b30b9918ce3618c388b231b0c2c8462b8c6a18ca312c6350c49184e31a86128c0f18d430346278d0a1a0a30dc6850ce1181634286648bfb1a1432445f98d4e1a6a2f9c6a70ca117be35386468bd71a9c34645998dae16622f1c6d70d29178631586a48bbb18ac33e45d58c56196a2e9c67b0d45173e35085ea8b271b142c945c38d8a18e22b6c6d30ad91706368856c8b7f1b242b645bd8d9e15b22d0c6cd0ad9142e358850a8b3b1abc28545998d52142a00ac59d002916562cc80148b27165400a45918b2600522c7c1e50365163602d90628b1714c4825432980f20ca2046c0730119066602d8198865701e4195432f80f20cba0cec05b0339066e02d819a833f016c0cf41b380ee06ca0d7c077035d06c603b81b08aff159c2c8457d8ace16322afc5670b15)))) (q (q (q (ReplayFast.packedGroup 6 0x3f762b28e5f87a6397a7e8c33305cd397e72f8023002e0f840774f8f89d6125a72fcfd107c2397c7c783dd00ba009c00b86f7060a0c1c26282e51dd53f461ee8e5f1fa23f5e08486f69fa3397c013801707c21bec26282e51fa21c127eac0ef1c55355602e8d55060a0c1c7264d5580ba355c1808d549fa710547fd4fd1858636aa7e7c305060e3baa7e6c0e107650bbe14c82ee9d4f017402d8ea69f6b3c8c10546ef8dde3ed437a4e5f81f60f4c2b28e339f8e38ae7158e331aa203f46b24e339afa38ae7198101020638aa719ce3301fe397a2f8c5f103293f1e011801701dd3f161328f7b050e3f0e31586de8e77096c39d4fb98f4e1bdc0a9878e9f6f032c6404f8f8aca3e3a7dac18d0e0d3ebe218843305c13eb60df81f69f4f162c3784f9f884e15e27cecd2b20bd3e4e02e8e6f1b5a040474b4f8f802e0094262817f1d693dde02e8eb29ee7005c012817e9a23016c13782268c8315d468840058b62190418282ed000a019a7b5c5230a4e05ca76dcf4705f93aa62598cc29be70d3c6f7c2a90651193e2a8857c8807100c78b44f5863613d42e9864e8cb704f432d4d3180aa05144684d0f87360adc2944cfd83a2065222cc42506461162675c13d019e03f435d4601835a1804671c5e109e930b675484f49747054c414c7851e25205612d812d1792034c78b48058b7a17e426c47fd8216093a3eac05b033600ac05b47d38d6e1a2424847cf8a9a157a3e3c4ed06911eee1c887a98aae14a23bcc4e90ef10ba616182e9075e141428484911e460832174c6630cce17ac30982e88f4b0b0c65447a18a02140c698478b885a11ea3c0c55104de13ca3bdc399081231bc1e64779858212423a8c4d91f66160a399c2c318bd0d2e2de85f306951cbe20a843907f108e627581bc830714c4751412f8b423d7c105402199c6008411c8ba300f201dc09787410306349c3fb872f0f963b6c411472f885e3e420c1c18300f201cc1fa47298a9a15f232ec25d0af90d5e20d852f0402099c6644183804204bc11c8183098e1f2c3f0802d003200ac40a82e702fa0b1475841838f961f84405802d00321d443da412f847201cc0168019025e0f4c3bc83dd06ae0b840c187d50f521f9c3e08417071a0afc1d58e150cba19a41fc833b1ddd060e11c83dd025e0f4c016801906ae0b843bc82590a662e8c399872f0e521cc43e381830f7d1cbe39787a50ef6060e1c681828e671ccc3d087d30f761dec1bf841508e219fc67e85be8ef73ca46914183883614bc03980750b82181409380df075904be3bc8781086610c420982390a9210d43bd812f0982157c05380a500f20a0c0c1878b0f9e1cd43fe8d0f0fa61fc42978ccc8f9f0c543e084390f9d1e2e40287f3087220a23c0c2590a662e8c2bc477f884e10323bec77d1be60cd46f7477d86760d0473c435788660d5a3bdc0a7005606621abc07900e61dec18883568ef701e4039802d00321314172835a825f008411c878d19c604bc3bf8779884e33aa097c3d3025d1cae6478472825f1cac3be82590f0200b400c83dd0ef204bc219877b0ea30b84394c37f057e3bba097c52f082a1e2c0398075025e037c616402197461ca43a880209e1f10ac710402199c61e045cf80209db706a418a8eda8a17142c756c605075534a60398029003201d4077812e8ea31ca45d18751173f10c47c8475180422e7a1fac43306b10086100852b0152029c052802100e601d412c812d024e0fd4209842701be1d4410686130ada348e27687c6973f14ac03980750f1609645cf877d08361704302812d024e109c06f8d28973f096439bc07300ea2e7a394c72b0e521ccc29f825919c63dac39b47298e5610c4295807300ea096409780df1e1e1ca43aac6b70c16417a11cc2391a461d540f8872b0a7e09646718ead0e6e1ccc7b5c41b0ab61adc32f807300ea04b4093842701be34cc39a4f3f89ca1cfa79cc073003201dc015817f03993cde2498f238bd6183a772c1fb04193ab60398075086204bc075824099c709646714ea98ba623423aac2390eaa348a13ec52b04ce09f2751cf410b1539c635b8e318c16162a710c07900e60d6269cc48109252e8e05380a500f2159c14180128f8f139c3e3475584b202a405380a5004201cc03a8241024e04b41fa80df01d6104c213875120be184430986050eaa1eec69987be8eab14ac69c47518a561d443aa875909da30b211cc23904b22e8a69dcea91cc608547514d3989da15b2699c38d075934a61d6838d0efd13760d484dc9a4f01e403a84231a51348e6918d2703e21d02693c073005601d40da863b024d348e69187411a4e10cc21387cb1a661fda69ac0df024d34ce03c8077104606a418a8eac9a630eb4697c20d1a57184c3334ba380e600a400c80751746049a694c393081d349e12c807300ea04b2691c25900e601dc0e64d1f803200ac0bc4d1784ae01cc00c807700563d3c688cbcf0399343e3fe82670efd34360e68019005605fa208c07900ea0e6422d84109a171ca4273876c9a1314fc6844cd78c26335a684c21f0ab6341e2d386c08f17139c3c54cfb83fa3daa678c43907f533ae03c80750732103a453c03900ce229c31f4ce584b20a52671c07300ea10b40964cdf80e6337603a8126985b0e3461685a0903f207c1d54cd98a56157266bc6c10ab533560f181690335) (ReplayFast.packedGroup 6 0x1c7c0318701053f041c6b0428d83260a3414f8fdd05fe01741f681071b5a3f3c1c0429f9aa61ba41ea829e9aa7064c1de85371fba3e4402e8dad020e35da6a7c3bd0a6e35da146c193077e3f7417f828d0d363dda6a5c503041930e635b860b1dc916de10a8f02832716dc0c9805d1aae1ba414f819300ba39541ea805d1aaa0bfc5d645b7832601746ab8e55060e355417f85b707ce2eb634d8e3a8b6f01746ab8e2d1cae38d40808e490aca1c341e786fb08a2111c38886fd086e105c35b865f0765129e17182a1893a38ea0c9c19306060c1461c429f8e02018c38f41939fba1ba46ae805b1a9e35245d78d5105920a7c228844708f235346ad8137018a0d8c10d81930af2352c03680cf0b6e166c6a9820f1fd50a7e4038d5b06c60a8425386eb053d129e0628d4c8543352409b8d4c853f016c6a78d49175a01441098d5e8437016c2538d4e842712940ec8ff31fde0bcc00882a1053e166c10d82131aeb156c2cc86b48dd311a407b86e91ab611a46ba4d8f877a35da6bacd971b1e03dc3748f911fba008c0128bdf1b2a32541de8d749b2f03dc3748db09b1f03dc37481071b61362624084e30925361e789870c9b0b3c4c18485fd0d7d35de2bc8d6d84b20912374cd6d05fe3f74374810707da0ef429b80f71f2200946bb83031aea01747604d779ada0bfc7ee86e9051a03dc75e8d6d05fe3f74374810707da0ef429b8f911fba00946bac63b1e9a09126b7c47f092135b607b8d6d00ba39526b6c0f7060630e67288c391ee638f261cc49d1c791c6e392871b1e2610747ab46e981ee392c17f8fdd0dd203ec7c9830307da0efc73681011d291ba67ee8c390dd1358677a8c5786063bba61cc0f705fe0f541c083031dde1e4675a869b804e005c34d438180ba3bd207bc2ff00ba009c00b80f7070236b47e787911c920efc172849d1d651e461c080df021203dc02e83811b5a39bc07f80df0f211fb624e8f72894710141a781268703128c18380f705fe3f7402e83810fda0a3473a81011d39308e29a85788fdb0e0425180f70e2a040c0808c228e2b017473080ff1c690e06251830701ee0df41bf838105fe01740138017004a1c543c883d50fda0b946aa8e7501963a7407985d11ffe3aec61c817c8fdb1fb4183805d002e00946aa8e7501963a7407985d11ffe3aec0bc8c39836a072431f8e1c8fdb0bfc7c88fdd093a3a9c24e849900ba399429a805d00a21fb40da8ec31d1e38ec1e483c3019614a407985d11ffe18fc61c8e091d7231ac37380711d7d30e6110829104791fb6056809d00ba3a3c0fb823305221b8c75c4791860e0dfc17f8fdd0e1a1be478986b70d121e4438283ed072210bc62b47918fb21e4438347d988fe12523c8c05d00b6154c25c847d0922138c38547159fba037c08386e98e1a3c4c35b860b20be1bc20e5c1cb03ed1b9e10a81d71039128e07b805d1b8e1ba41be8381094603ec0838d571b0201746b481370196016c6ce86e719011ba602e807100da370c6bb84050325128e02e80f71b0203dc02e8d69026e3f7417f83ed00b636741be837f0702128c6ab80cb01fa3f9c373c1d91b91128e02e8bd91f220efc1de84a30df2054c7ac879089473e441ae805d17b2048c2bc431981160d72146c107077e0fb20c5cf130d6a3c541318f8881ef0c04182837d06fe0e047ee80af0156008c07b8dab1b7e062c1468467094615ec6b3805b1b360144036813d1b8207647d5428d97aa36fc6b3805b1b363e4405680ab0726108c1e0845b063235d42db8db7051a15e218ccbd51871062e18083051ace0bfc1f680fb020e35fc6aa8137019640742e88c7f03160fbc6758d75080a36ec14e83188317359c09b805b1b3602ac011818b09473c5c6ba418b80da3f240ec8dc081ef0c141be837f07020bfc7ee805b1b5e0fb407d80f7031636646d98d650dca36d422d81931ae611be09e8fc8831736bc17f8fdd07020dfc1be830501ee153c1f680fb004e005c172849d0976126429a8f9100b6041c6cb83c308b614a40fc819308de062c6a78d491a96128c09b8fc9094f07646af446f80b635ec6b08d6f094604f47e481d91b0d062e013801705fe0b9424e84bb060a0df41c0846f0316358a0c9c0ab00463c5a0c5c05b019604dc80e85d90c8a064c6c480cb03f2128c0c58c8083271f6440d82f31e260a7435a8669172a1fb20c5c1d70326062c38a82211b1d128e038806d0dda1b9c37483ff0946129c297838d1ec103de7ee83ed01f6009c00b82e50a6a0b847c8805d00b603dc6d98da11ada36142198579200236e437185570462149c1e65001815a02ac146c28d04fd03de7ee8027002e0b9429a82e11f2202bc05680ab08ce10942bc80f704b209fa07bc3ed01f6400402d80511b3235943728da91b6a050c10a80f6a00302bc055846707860fb4013801705c2041c7fe840518d6049a7fec42517c2047c1ac4feb815a02ac7f54daf9f2236ba7f5c28d05011b8e028821503ae1b8c40e4f91815e02ac2b3856908ce13326d7c3bb1b5e3e447f54ff78d6e3fb6305820a9fd73f741ea82448eab1d547894daf86020c146d583bf06fa0e04715805b1b3236d46b28d5101963f9c09b8d7c8dcb01ac03886e51a820d3c6d74fe799020f543704db583b236d27f1c5650046005c1f087011c563e4c18283011f4a36aa7efcfcf1b59)) (q (ReplayFast.packedGroup 6 0x17360a2901c8b6f10c40c945958dc2047402e85951d2e16dc2e681c91d1d173602e8c8d0662027400b808d0866129a2dbc05d0076381405d85b70b7201f40da86b11d1d16de02e8e610196037c38a803b05fe17340718e8f07421a6c74e83071d4116562ca805d066216dc67a86e90b7710b42bc45b78b6e03dc37083070b2a047408180c105fe014468d81370b760a440ac85e91fca0464107823b047a0fac7f140f788d203da2ddc5950dc216dc1838cb9023a0bfc68d80cb020600ec06f80ad00ba16ec1428ccf074210c407181310b9221bc7ed8bb91d71333e17f811d0dc216dc18385951972346c06585bb050a04dc08180c100ba0cc406f80ad013a0144013801703ee1cec1708d5d1e023c1c2bc81d7042a0d9c2168fe101ee1baa65cc05d06620bfc02d8027002e333c65c8ed49a3701741988027002e314473a8cb99f5e15e22ddc103018200ec02e81371f02055c10a85e91e02173475c80e307421a6a2dbc5950dc2047402e805b1dea3b6473d80cb0b760a1414885b71f0116ee02e85bb1d16017469283310156008c2bc84271e2d16ee081803b00ba39ec06080ad0156027476081f703923ef40da8e231dc201f412485bb1e052f2e1dd82e08dd31b8408e810301be017477a810901ee1c022cac0ad013a096c12c81f6830f3f940658119030e1652365c6cb17ad1b9606580f2839702b404e81ca8d63005c35846e3815a027453281f68dc3017408e8d810dc23714234805d1ad204dc06580fd203a3f942f480c502b11b8602e8d69023a360409b80cb01fa40747f285e91b8a03140ac80f788da03da28fc03f00ff02f403f42818af60a0211fc5230781086e217819387220f0208ec21b023a0174374811d04361b9437181070aca0bfc3708193086a017428f83ed076e0f3428a823e976301746bf8d83060236025d6c3011b3d1e466a383011a85147e10d811d00ba147c374cdad1b560c046d8451f885a147a329cd67060235aa28fc19304361b8c28f86530af11b966aa8d5a8a3f10d402e851e8dc7008c00b85370dd22eba329c4350aee11ea1c3c4330781086e1c383070436017c08e805d1dea39546ae86528dc30ef433ac42d07d9194e2b281070046005c6c780ee876b154c1e64387843604740c9805d1dd639341da8e9d00ba3bac78283651c9a041c73a8101070d0ed602e8f05020e39d46af846d02021c021d7c5ef0e1a0e3e35e8f12847f3d642ab823e870f051423483d9079e1c3437d8f130d6e197c1d7838f071a407414fc43f0bba176210dc3050606047402e8e51053e064c21a830506060dbc08e82ff00ba016c7778e791a363b5c2b281451b420fb41db83cd0aae153c74f805101820404370870d0dc635b4388411d85fe009c00b821b05c20f5400b82ff004e086c08e856505c20ed40c9843500ba0f342ab82408437047401180171a9e086a164c05b1b3e03146bd42a18c560a1a10dc21b0592064c150836f023a0bfc0e08d5b1c5e05141c38de706a6129e056809d14ca2ec40fb438785920bfc0e08333007202ec2198a6500b6390c056809d00a207dc0da8e5d03b206221c0c25b1845086e150830503260ccc1b78381043635240a280af00a2353406283870ca619d465c8633087e356403583ef1be634f21c0c2a1060a064c2368d4c8543064c02e83811caa0a842368e34854301746ab87911c5a05141b280c305fe01440138017094e1b942e385d505420b8c1998386894f017417f8027002e129c02e8435066610945e58de3069e10241c98bac979701747168d570f2205141b280c300a201ac2e385d5070d1e4602d805d1c82076472c46e5815e017403580711bc637cc7294381870204722d2c1a91e19110e2d28f128427017429185170799047602e811d077e354472483051c95047617f8791032636e417f80171b6a008c1828d511afa0314236811d07b603ba08ec3171afa35940a28027002e0b8419986e51796016c6cc836f038201442bc8fc7023a03ec1f08d730dce201c0678213203a3e8c2ec85dd088536e602e8ef500ba36e46d64db585fe009c00b8fae9b5f149c28dc51b079935b61098fa29abb34941838d1499af3c8c24b46d58daa10da146ccd71dc9070601380170a6e14d417241939b5e064c6e181c11b9a36cc18081071aba36fa0e0c193051a36bc6e180ad013a016c23c8db5060235b407d810707ce0c5c6cc8d65179a35f42bc811d1ae6033c6e481d103ae368c6d481c1051e07da6e4c3011b560bfc013801705c20ccc37280c51aca04dc1b18c809adb35b46ae8daa9adb008c00b8fa51b920cb42bc85651ad9372601180170a6e03ba1fbc0af00b6009c7f4809981320fda6dacdaf03260a346da8db09b8f372c1a08d469b8736bc1468dc3032534ce20b8d329b8701746d68db5820e36826d7c28d032636bc1e783070576017401180170dd235826d7c28d03260bfc02e8daf020e0f9c6da87911b730bfc02e83050d363aca6dacfcf1ddd36be0c9828d1b430f3c7e34d9d99ae417a6cbce99060a3a5a6afce9d060a3a7a6aec3bf1f8d0e061df83809a9f0efc374c10701dd0e060838fc6851b1ba47ee8807051a200429e855b0d6e182c82f875a851b1ba40c9828d0702353c25d8f731b19353e7ee81931f220bfc0838d4f07d90e0617f8027002e0e041df8d5389760b921c0c30500ba) (ReplayFast.packedGroup 6 0xffc7b283aa973b0e746294a5398be1ada481c39d01b9207600f817e903714342bc4815804a02b40d948119eaa3c4a3fccbfd1ede162a3e4c7c909c3120c27784e08fdb30e478847858f0a3c423e9c6b9086d1f2631b86988f7714ac29789ea8f4b0b6c1ae479f80aa20723c8c233044d1d2e028874a8ec73e741d9472180a21e7a38fc54709e51c761d6871b8a120832380c53b0ab91bb682d8f1289eb0db427a46eb885a2052373c5430ec5001606180048433030c10c44f989c613e2372c4e30f491b8e29b87ba8da7105461946cb817e294a325c0c50c9505061b481408c8f075432346438072190a253c04f094d0b260a582c8863310cc18c46c589c632a234fc2651ef51a6e20b8c2e8c7f02ec31f463980be18e233cc06d0ad201c46398f5118e201bc6338fd918ca31e428e85150cf1036e0a580da82bb12b40ae468589da3cfa341c06d00de2ff233cc4a509720f92332c5310b79194e137864e8bbb097432745d989d619422e4c1df033d0c9e017801b02fd00361938001001a0cda2cac5270459164e7dd80668b23057c67e450f88b6206227cc2c51951100e16282c311ad019601c806481b7036c20144a7837e12740b1817c88f322a4031890288eb0e4c2054189817e0d9c0c444078a520ab41d7c48b006903de29d80f680cb02ec332806486a7036c2038f1685e709fc159827885930ddc2028466831f10b4797415d8a2e143c28e85231f2a077c0cd411d89d2124208cc53d08fe1f4c2ad407f813a005c5d5407d886604c2028c0510b2a01f415d83030ca501f6028859500fa359c028807e80fb0c1403e87ed1ccd01fe3f68d6280fb194c18183051cf101462ca805d00fa05741818d5f00fe1a0c2ca815d06060c1403e856505fe2f2c02f8051026e046478584791aed01fe341859502ba0c1403e8565023a03fc01d805101be0bfc1f68d8707221afc1e0862700fe063a08cc469023a057407f859506060144065836f0b9a0f3c2ec83d90df61774386843f02323c4a0aec11d00fa057407e8bb082bb01f40288683023a0bfc0ae87f901be16da0c3c43107810576028815d07b21c320aec0511e261adc3058fa680fb0144341811d057601f42b2818701fa1c346c286830aca014408e818701fa04dc06582ff007605741f683a10cf10576234818701820474341856500a203f409b80cb203a3f942f4815d050a09120c3c2ff004e005c1648d530d061594028811d00fa061c15d82f3075e0c22179c11d00760f3c08e868300a201f40c3856505fe063c7aa8d8685931a0c2b2807d057601442ca811d030e1c34383853d0ab61af42f78cb90611072e20b838d0755063e065870107da11d41d086d30b99061e07f8d8282331adc20b838d0b2503de7c2858280fb047403e80fd01ee031409b819080fb165403e830502320b5c7b98d7882330bfc0138595002e0b8c182849d1af101f6182818e80a3165408e868300fa061c179811900b601441648d7b01ee016c6bd813701f60642028c3db0b2a0474341807d030e0bcc08c836301f6032c02883d507c2063c09b80c501ee407437588071fca1b9c2f4815d0383168c789418f85fe1a6c6bc411981f6032c17f805b00a2009c00b81c100d600fc6e58d9f1b060da414e8137017a072c19982e10742038c7db85c91fb616440c7811886a3323c23b41cb807e032c34241c183960bfc0e08d4706a6129a179c18705fe009c00b82f307aa0b82179c187004e02bc7f4834d05fe061c0e0868314ca02b404e8b9d0af10a4e288850d07990a060bc849e839702b40559031002506460ac813701961b120c3c07d0d06165408e8bb10aca061c1fb85750aee0a4c0e586e30d961e420c3c59500fa0474341869f06e206442528bb1026e0fdc07d80cb002e061c6de8bd5018a03dc2bc828100de01ac3758da51a8610ac65a428183b202b405580511fc2171c10782150bc236dc135c4f905220a020c3c59500fa0474341869f06e20644252856517620fdc07d80cb06020a645ef857904d612ec1a881870b9a3d2c17941878b2a0c0403e8dcd08f2061c38f87210e360b0c217871c86a3005c037806b00e2369c6a38dcb06a232d20c3c11d0b2a01f4028818710220b0421987c88d3f373c1808dc084d7165403e811d0d0606442b28bb1026e03ec065805106e212940ec86ed0e46206c0c38dbd018a32020c3c1d9094a0dc414c8043030e1a7c27c84370d7a401c0d3419180b62eb46cd407d8b2a04743418191197201f417f8303060a2f2c02f84a680fb0c0c1828ccf00fa1fb470f407d818200ec00b80250dca17447ff826b00f9333e66783051c15333e2b282ff06060c145e5805f0af20a4c37186cb836a1b2a65cc303060a01746af87ed1d2106462ca8305060603ec17f805d00fe357c1dd869b1d2101fe2ca8305023a032c17f819107760d4c0798027002e0b84199803b0ba23ffc03f869b1c15064621981908b27197c1d541918b2a0c0c182805b1dae04dc060811d0076032c0578051004e109c1948f0900e20da414e80f3190217442ec85930c8a06441794bcb83823472369c6d30ba11a0e08e80df1c5632e46d8811d1aca032c6be8137018a03dc3418d65026e17a40ac4685826e1a1403f4353804e005c1a98bca99731654182805d1ac21fb475a47159dfe3be426b8ede8dd304dc370c0cb2039))) (q (q (ReplayFast.packedGroup 6 0x138c78f497b92f60e34295891b1aea24ba81dc6030c5d40c627584e3132140be21c8898a05714b4376438f8bd60e3a69ccd391e2535d629f8d74a053138c4bb496b89d6138c4b54f1f8ab634e678f8d388d2b1a543434e059c0a2d22812c08900f9408e20d8415167d1a0631a8680a0430dfc573501f8576124280dc41b1ca93dc634f8f711b594066277893c89b7120426d50138836105459b501188361054567500d883610544f0500b9b5a3c8c69c50059f6a34e2254c18d0951400e1ea88589b433d7c6d6495d9b4225726b6c52d1ad94006095812d008a03ba27cc0e109f13fde12e8f669fd714ac3804fe786ee177a5f8c39b0a510fc61f88bf087f719a41fd472b82a61caa7bac2bf06fe3dd40e5466d8cda19840e54d2f81c234bc699435186fe0d427f1c31507fa3f5e21a8db89f93109c63a4fc7857e207a7dec43318e93ede20e841b13a13ece2df86d90b113ebe1bb832a9f57042c0954fa79df21c027abc66b19e12c5621a84f296132c545844c37871a0afc1bf8f5703960c5432f8f61186d3e961c683151eaf0afc1bf83ab069217cc3314f3f886a1f3a51fca3f09da13944954a3f947e139c4904f199eae156a587cb0f09da13944b54b0f961e139c4aa4c6398c63cfc48b4b35871a3c62584cb09083a10545834b099612106459a4f938a02207a7c8c56d0c26082c281855c9df33be427284e712ad33c61c68cf09303260427284e712b1260659184ed13013e3621c89369f1338ac0288fd68f4b10cc04487a49f0f07ec29f821c9f0b106c20b8b649eef2d941c68b469ee7106c54ec417153936fe4ff8a03140236fc07b46f780a21bda5d5c41717553dbe20a8b3c9ecb14ec29f853d14cd0a06019801f090a0a027b0ca11087227d27aac5df1e9b0ddc6dc4f3f89da276a797c41d082a274a790c41912b13c2e36386691e313c26309841d0ad93c1e16b8f0585520caa781cf0309ca139c4b04f03932613b45984f019e021394273895e9e0326442768b2e9dff03ac0984ef992ee13b458d4d49871614246a443f1886e1c0435a8f1507e238726a4cd4907813bae0b381789677106c20a8b3a9dc30aa41974edf8a7a336276cc4371daf3c8435b85071fd93b562818fb49d8713a42e04ebf9e46194275cceb9083210545924eb996ca107458e4ead94ae2a8c1328b7a9d4f155424585289d3f275420c89ee820b018c0824e9d8a561bb2619c52b18653a461bf84709d1f3a3c541841915393a3e20a841d150139ee27389728aa73d7c31a820d1cf61242203c553080d37362718dcc9cf70aec06f83c09cf33cdc82f4e7587aa228a6aac2651e22355435a846b1e2a3dea737c4230726399e027804b0781261e2988986961b2ce420c8b0c9ccb2d042ec89649cc313bc6d28fb31961397659f84191625396627284e31615395e19781f1056d39564b1841512c9394e2d1855a9c9b14f42ae4e499eae10da654c4e3195a32a2721c4eb0b7d36de1618db69c830b0c3728ead0d1d38f60c68e3e9c7710cc7c64e35882e107c58b4e2f9e8632a2716c417083e274a1d6c0e107592d8e20b841b16c5388e16183aa9c3f105c20f8b1e8c6318d43184bf197e2369270ec4ef0a82160a705c38d103d35d60fd8d7498bf0b1462f4db79b6e198c1d54e09882e106c4f74b15882e107c20d8b149c0b105c20d8b669b9f038438e4dcd89ce24ea6e5cfb50ca118de298812e89f334bc1d944d9883e13e21d2c52f09b21a642fc8f5f0c6e16f41d2820c9b9311fc29e8f209b8b07ec2a285989b87138c27389129af714ec6bd435182a60d4240fc52f103d359e6b38f108753156c35b86890c161b141d4905e9b83284c2778a0c9b07360c4de4915922a246a6dfca0309de27f26dcc5470abd36d615b8db49b6f17ac6544db59b4e0caa6d6c1fb041513e6272852f0b4218d427c4da189c6368215bc033003e0ada6d3c0b5014607da6d2c48309de1362631c4e709ca242a593c5a10c6a04724c3cc630ad925764c384eb09d225724c3c98709da2c9a6d0c4e709ca256a6cfc0df0e39366e40d84b8856f0adc15482809b1f127c26382e09b0f1a3c34886130c0a1c6a38ec7a10e3936161cc8c529b0713bc4db4d8189ca138c5944d7f89d2046238dc71b076135ee298855c979713945e542af855e0dd41954d7989c616fa6bbc38d196935ce02887a69adb12042718d6b9e86124a6b3c1fb1fed201624084e31009358e2b38d62986330c42394d638a9e14a2609c03119ed0b6621782d918251f4e3e9861e9ac3095c63a4d5d8a5614b4503478584be1e126adc0510f6d356602887b29aaf01443c74d5584ca1e126a9c0510f5d1dbe29585310edd35460178031036602d467b4c65816202cc6324d4f829209fa6a6c031003e03ba6a5c5351e61352606f820c9a8f0b4c18c4d1b81c240125f7c4e317dd218e4318f1299fb09146514cfb8a8609942c24ccf89fe156a431c4330d6e197c4314cb98aa612e265ac4830a7a35d2647cf6f0da131e62988cfa8f93120c2a087c898e7098c21b8f630da131c6302868e98cf417c7c3843698cb06cc0198cf68e3b156c35b860b0cbe1c72626cff71e252fc629d8bf10d3130e635b8f12986716fc2d086b71ebe352c2ad4c2f9a1e33da5fac5651af92f2e2418c4c8e5f0e343974bb1871a1cbc29d8bf4975b0e742944bab871a) (ReplayFast.packedGroup 6 0x95423d8435132608f41ed8bb507860f2429481f9069638744698fc504c6269c526886501c239121a5c23d06962c144bd84791b450d2e7b2855b0d6e182c32f820b14310956108840d05760d2c12a8357047a3aba1abc2bb04aa0d5a1a5ce05069613f4280855d16ba0e345bd455d9e26157435b84e70cbe2d6c0e58b7891ab097c0d48a6a9197232c12f88d4943327b40e589f886a310741a8425184c60a1c7be8250918f099c13188c686af28641318e5d14462aac1ab8aba9433387421a85811f5241dc50c502383fa332278ec97b1666284c5bd85311e3940661c9906c9fdb207c1d584e70cce283c7c1c6130b1539761318a988697381472e8b9906962d7272ec52b1e26397435b4e05a046381272ec65f075616fc2738b5a999b028404f827e8f1f1c846ad876f00a21e3c3d687a71aa6106c5d6c26319990d2e273881e84ab004c0248073045e07e412a82cf16aa1d2c6268d5884ab07e429381b500920aec03d853519a20b8472e809f014610d42338427081e042c1a58bad04aa36fc1058609202a06a412782631575095612a86de9b7f06a45074bad886e03dc0c586b71fda19824bdc1a917311d466df8b130b7d146e1e183c902cd009e0138049018e02341a781f703be02640ee80b5016202b416782d708660aec0398535093212742bc811f0a3611ec4c98435176a25ec3a889411f8a24b24c9cb5502e600d42ab8bac8a370bf41a784330422103402482bb00e6146c01a8173040a08f44bd87511322260c4bc871588721c523a8cabd086e264c36087510b020a8228dc51b07d935de2958d76957b2af407b4e1d831638725aac20516a92e765ce8f830dc52af60c587508a3703941ce851b01b911c64c784710ea2062c4c884ef13191d4680c893e88e303dc4c8895f131a2af44c18f01090615042388750931f26144ca898f1e062c4c76f506981963e02830c991131a24644c1896d090615040fe85312036142a4c9d07720f624d24bdc9951326263c241897aa04304241f64cb58a5632d27d4c39920d93e664c1843912f1397617082a718a52d5610380348e33014438c4b1f95b62bc45818b05159a273c297841b09ca3e4255ec5830b1215041318ab68dbb162c4ee44718dba189c78a841d08e20dfc19c8ad90a5e1b1a1a5c2bb086a0f2415681f902ae0d2a221cabd20c22afa1a5d0691405055e83f8b130696397422181570e2f14041d5434b97322c141a58b5c82af156c62686bf139e189c74840278116096c29a802718d60aa4218832f0ad215e2013c157004e096c218853508ef09141bdc3170af109a60a9841d04d10aae1338a2284d30dfc23b4157804e0124045825b0a6a0b840198675010707ac0cd80990af1009e1ea825b03d60124045853505c200cc0cd80990b7615e409084270826012404582e105560a9c013808300e6055c21a837b204202da0abc2bb02ad06960c58fc520e9055e07d8b1f16aa41ac8399065086e1b5435b86bd0d7e076c30e90070c4e2a9c23884730d0609a41b380c502ae1794319805700a6069438b4aa7955213bc5534b55963e062c13182870c5e18b432f8f1516a91b7e36f8f9901ee07f44dd4f9983fa198255ecabf151a2ab455e8efd8a561074272855c9c3b03dc36a82671b0728842778a1e8dbf1b7c55d89bb15562adc54585311c3a10742728f988dbf10dc77e86b68cc3360c4dc425583f209546df8fa918e62e142778b8684ab09547db841b083a31cc58842558316098c12a861f0c4a198436f8b558b0e14042a083ab16a93bf630e82529dcf3bf42c08ee686971394297837f06952c4e20d841d16253e962728fa4a1130dfc1844bfd9e1a2ff44d44ba384c62e8a843c557073a081c294506b961241ac5555067940227dc21c9066a10b16246588b7308722e12841c5570459420683f8c4d1cba0afc4e7507f93be418c5995021829e314c13d4b1f963e3c4c5828b7b16ba2ccc7ba8b8a963f1adc35f865f0c4e2c7c0e58adb16263a445a44b1f96ce2c7c8108470a0fb022c1fa4c1f8a62307a83bc2631f4541ae83b906a9433286483dc4370d6e197c0e5827d143538f610482ac91a708f455b8a231376234c54c887101c238f2006c059001941e602680ee943309f450c4fa984c609347d48588a0ef2a8c21c8aaaa0e72c24839507594ae29045268a311eea297a839c0f720d62aaa838c0d501ae14a2837cf17024d41b6213840885730e6c15c4c8f8b16098c6474f53840206347a9506b95162a8c54c8f7514f541a66268b8aa0cf419c83480f7139a27ac4ee8f7513ed41a64e789f913be3dd44f65067940203dc5015065936626ac4d889ad135e10e47ba506383fa3132830c53d157123f647e818d1709416e738855aa0b30e7c2054e5d989a27b270fce1f1cb90c8679d8bdd06423cf2422c3d51089415e1618e2e87f70e3420b83faa0a7335c105504f93ea413c4ed505193be10644fc472d80a21cb2827c4190ab9412e22887ce9a5734ac0e543fb87f61b1a824d049082e10645885049967a107c58e504785823e3a822c2c505862b0a821c43908e53da61668f6892f725ec4b74f0b8a5a04ba76ac4191e15122676a8492875f12241d74f1f89d63c7a81fc52d1f2140f61ea89e89db314ec2758ed8a03f0aec7dacfb50d893c7e29685a10c6a3d7c82f820b01be141c80f83c09aeb)) (q (ReplayFast.packedGroup 6 0x844206444384c212ec2218c370199324615b832a986f042c0ab8435186e0e6483682af18a530de1cc839e819b2c240664be9886e2d966a986c094ab06a4126491d81623f2a31dcccd192113f62188261085a10cc2138413019b12ec48e84fd04c60332130c02704c210b40f8863a84c3009c13081f1086218ea3c7c2b719ed18ee29a82590af2147431c863b093d098612c80270a6a1e3c130857903e218ea0b1c163036118ee12c812d02621c5431d4981805e2fa23c7c259004e14d413085790a3a127c31cc3f7025a04c403a871501a640e4026801308ef0aa401a42618866109c209825903e212ec130829504ba03363dd8d3b0f7611dc4c08701170e260c0668a0088ef1eec52a8f010f1e11dc31c8c36819b3ddc5928b8516ca06a40fe80cc84c309840f8842708661eec2098d3b9e061bb458f426197ca098261bc9eb13ba27dc61b89cc94ab1b5421c8fa68f9300740198d8e84c3009c0f8842708661eec20984bb14aa104c213843304c21eec3e4870102162c3c6318d9f024d29566bd8d728f931eec13084370e021adc5878f571df109863dd878f04c211dc4fb8639a0462dda130c2610872099c83a426184ce295a066c3150f91009e01382590a6a033421885790356009c29a8259019a10c42bc8317052214d412c84310af2071418f806f0ad2091c00981d30626395c27884410666022c16b805906c60adc19686390602051c087c10f04c111de780878f08723fec281854119922e4a066c02708ee2954213842d0866049409080cd03e2031c66840cd8976127c24381f12042104c0d8829101992f9611983ec819b05741f68285046603323c7c95f12f225b47cc878e819b03345f2897b14323d9461340cd9c6e3a047468e631a76362c0668f8097cb1eec6c18f011d462f926c1c2f518c61c026bdc9810e012f966df891894ab096429a85bb835615e223bc02704b214d40238477085a16ec18b8be5020e32540178a54835b135c0d64477804e096429a8477024a15e418b810707d911de0138be5086611da50cc60b0cbe162c50c89ed139e0afc4ef4d73968e2c945008aef16ca34ae15f8d2b0b152f9602382590a6a15e452a825902561c56019802f0ad23c5c7e080b30abb3fa40094477808e031c0f8808c832727dc5008715141d022629590770aba3a7c4ff89d509ca1c02013c5350112009c21883d508ed009e0448431004e048c0c94a6b93ee25e44c7c3c916ed09968358b091d5a099452f843920e91e3e7ba89508c1b0a1c6ab451b8c1a082a285c20d0427182c317828681131eec044842d0426009c25d85350a36127c23e851d0a4a121424385bb0362047c3c7898f14d62f9478090490a16356e2b68d538c5617b2285d0490f762a2c5518a7b13762adc54c82bf03fa15041c6850a988b25dc277897497cb11ec21a83db1c3a1b54122825d045529ae5f28f3d08f5263e23d8f3d06aa263c5ae8b05166625ec15f8eaa931f3c0c70f86ed0f7714c43dd478f8a4610b4622451b811210b410984bb0a6a011c0bc802f02ca1e3c2b8851b08f51e3e21685bb1ec20c5a140c1e7033502264c784270ad2084c29a8089008e29ac0bc41578cc211c2044c0270976084c396898f050201cc24f84870112055a396c78f0e59055e0ab85170a46109c3bd8427086a3ebc20784710216354c33046df86f20bf2330c6df0cc206a455d4d5383160944589c8251b7d055e28b852300e6356c0ab8089811200d408b85250a460fb407280dc82af109c0ab832b06ee1dea0abcf03084e102420784350216055c7818b8b142625ec5898c1e82af110c03d852b1e261adc0ab81fd0ea129ae2bc811f103215a428d4113822604aa4bdc97b1329263e4c782810426009c535447988f225b2536c55d140129ae042843306aa33dc05a81f69447097c536498f931e011c10987ee89fb2c2427e4a219f1a24e24c7c0270976084c140898f093d26f60a68467016a09fa4c7c5170a46031c7a381f6923b38144c78f031d3a3c723cdc2630511137614387db0b150a06109802705010e7e21384371c3a1adc21a861d20da102c189810b073e41046c1439f886e1adc34b827d147e288426e891c865f365c6be4213804e14d412d82130b7614744de42139446121c5358087011601cc109839f006a356c6a987210e9601446ac879b1ae6139420d8d7a8427022c5358a23065e121c043825b097614d4041812502421494291807320aa084c6ac8fc48427149429182131aae3f12109c5250a46062c21a82131f8941560398d5b1f8b037401a4f47816202d423382fd07990e7e213839f022e3d1c7d7840e9efb062c3304f47884e41b4205832b022e3d1a7b0c245047a145481b8fc11f2e08c40588cc29b4704542054b1f963e2dec83f8b5d17163e945cc4a6b890a288e01389bd8392127a330cf1301ee1adc718866082af31340c58a032102055a4c9cc6f0bbe0ddc62948d391a6098c8168dc1141d234e21b818b0d6e160482a455d9ec210e427789f289fb419417a906a89eb41dc833820b0c123c541319084804f12ec013447995322d644f583c98352323a1abc55516aa14a2155c26305550d2e4e78d67146509562c589bc815b135c27a4027804e06d402482bb00e614d424c849d018e02340fb8433069e0b5c16780ad016202d40ee81df03c202642bc811f0246) (ReplayFast.packedGroup 6 0x5bc1bd823d0bde04b2044c0cd004e096c04483f1010705d412d853501060b24059844287e311e40e680770a6a12643e486290af102262c28261085a109c20980fb019a19840bb817507e213ec669849d0cda420c2ab82270a4e081c4de83cd01123b6a336c261004e09ec83b81a5834a10d477385810ea21e92330c0cd04b6009c1cf860d890e1f222c2c2610826109c21683f10b0a13ec11e8089890a10b4213856f0a6a101c0fc8c4d0112062a2c2c261004e033412d83a508f208f424d85848bdf353c117458584b611e40ba81770ade14d484384fd884e041c09380751e2e02ac01a44fb85ea419223cc1cd093e07ac24381b2880f155c5f843f1943230e21d2c0cd04b6009c1d28033093a0e7a1d2c0cd04b6009c170801d02ee0e7e0e681eb03650c26336872e836f098c0db42b7835206e213ec4471031095671689e108322742066c4bb019904be1c88406819b033427e8261004e04bc79d8da717ba111c23d412f819a04bc78182611b6a09f45da825484fb2654509897b16e2162a12ac52b20c6414437641578a563e42097c261019a36d40978f0104fa2ed40ab826309ba27dc50689dd141e0c547304157957626ec55b8a8b154606a429884ef062a106462a412f84c203346da812f004e055c5da84370d8218ac2f684370d6e182c29586dd0e02162c4d884191359055e21b86b70c3a14ec2958abd086a40640ab852b127a24dc49f893309ca0fc2097c0cd04c204bc6da8bb482af098c7d1815718c62454827412f84c2095413e87bb20923c046ad812e84ab03341308db5176a14ec29582f518c61c048278e2d161a0fc44f0415798ce07f447d863a825f1eec4dd8a99151607f4276841f025d03360ab84fd004e03341ae8f03056e3c0c12a42b79716284c599853107490956295907f1e261bb435b841d0c160e7a066c157019a0aec16b82b706122e2c509825516650e9620e8ea286130adc78986b70c1641fc184839f8b16280a184c52b09da107437642b7932a25844c288b712a63c4c1bf86bd0bde0c24031884482af12ec06684fd004e055c16b835c82af033413084fd02ae0adc1d284fb07260f0406f82630bda18bc316860b1e2a417c5068a0f1b8232c215bcbe90b0a13f40ab80cd04c211e41c983c101da039c6938569086e1b04315860d0cc20adc1578faf006a0e7c2438b9c8cc30e4c80c840f086a042c330458589fa055c066826108f20e4c1e080ed01ce349c21b86c10c56183429a8abd086a406415b8035090e1cb45f4839e88f311e45f4852b1d1e20fa23cc8ad14422af20abc0cd04c2055c1d284fb0932127469382dd05a214d423c44fb9e023ae413185ed0c5e18b42df8f1509f614c42c28a6d0b0d055e06682bb04c21b6c0ab9019086a3df20abcbe902ad22b62958abd04c63e8c62284391e4235ea0abc4370d7a17bc2958e8f02ae20fe38086dd89da139c54446db84c203346d38f0688f3356413183d50e5a09141e4c27b1d5d0e964dd894115562a2c12ac5310b1613b47844157926624c4456893906fe0c2403183d5107d033612a87bb019a2e64509899516ba1b745c540cd819a095413084fd004e12ec0ab835b062609f43dd8479074a0f2420d838b141a2eb4507438b84c6137213ec941123226344c882630a8213bc0dbc5851c621b620abc4bb019a09541308d59004e14d415d8499093a0b6c167815704fa1b6c18987bb08f224bc1e4841b036e3fb41c5850917c2082c0858dbf11a924be55d89bb15561b76273858b08363d0236dc7bb08f20e941e4841b1fda14240db820b141e098c66441b78c26182c2b6862f036e185e12e8286879328041e48b86836f139c5078c8f04c606dc70343a5957626ec55b84e703fa150424184ef074909f63a08941116a26344c882630a8213bc2c286db0c2e1cb47a9892c82af0aec12a826102ae11e47c28fed071a29ac551415792da25e41c69060819b09543dd8f0108e215b430380cd132a25ec0dc40cd925e09541308f010f7611c42d08f5f097613f40668157071611e436e8183103e0afc4e6415784fa3c043dd84710d8e4054836840f086a042c0ab8b1318b111c62388b47083a2c42238c41b083e2c9213ec27d08e124be1308db491f7042c69a48d58ff209444dd47a59dc63bc42c08ef28ea3384c3658da88c1b355c131860c88ef01e423b472d8ad234ea31dc263049d01f678b80d300f9103604d80a703ed0b2629a85790ad23fa42ef82cf06b9095625d840d09fa009c1ac82611b4e0adc7f48cf700f21cb412a840d154e13f401385351e260d743d286b70d82126424e860b0c3a18ac1438be9059234ec2e442c999ee01e431d82c9024e037c3a8803502e607e4102820d04be26a23a8c0e507d918ee61b863b006a042c0b9820504be2ff446a892e8c7730dc2058f6b0069095631d856904aa103231dc8fb081b10341308da7192212ec29580cd1e261adc305863b1e063ea421a858b0ea118ee0c5827d886a3ea212ac8fb04c213f4013853509763c4c1ac835d0f4a1adc15b84990c16095463780791aae18ec13e8d3b96aa1ea261bc11720b12a9e0ee81ae8f530e643d4427d9c3a08f42e48ee7186e11b4553827d143930de1978e971d363a4c2528a7691f709846d384fd004e1e3c1ac44438af223ec096440d84c2369c48e84fd019a15a464884430423))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc32085350a6614dc0f881b5009e0b9c199813f17e62afc453413f8a6a013c0bf8161004a06fc07281f117fa14d429b864105ce0ccc2b985750a6607c40da812d0c862ffc5fd813f0cae409c60186a3047a3064604820f0c8d04fe3258385182a0d7c0a5811282232fdc0888642815b02040e48cab0a6a14dc045831105bd02060f581f1036a0aec01e8bf10102072465b83070222019c2d785b30cae02b41b08cb2815b07c40e48111196e17543258cbb06ee02b418c85de815b0fbc20280ad18c104462998c44815b04d403385ab027e04440678c3e810306d40f881eb17e200f415d80e50ae60d740408c1117ee0c1c0df8bfd0c82019c2d985d50c9602b460a4361866a0d82056cc1906ce3ebc1c283351819020607285350a6607c40da808105fe0c1c18184cb196e34dc69284a1037e33a40ea82af015a34b2040c03d0a6630dc65b80810b7216bc0338c4581f633f261bc64317fb14dc07d8103192a2ff25f8c03d0a6631ec649886f060e2fcc04085b90b5e019c55fc0fb157d02b614d83410159044e29a857503e61f0c5d080731a19039629981f102262fc4072824498570404641411383e214cc089824517e314d41938ca282272fc42ba857302252fc60648535064e2fc401180290f8630ac1af80fb0062006c29b8cb7184a30fc01d8c3705fe019c2d585b31fb617542e6838519760ccc1bb82e719660cd46554c3786be14d428685370a220b946558307066e16cc2ea8385066a32cc1bb8375079930ae06180c119252ff6299824518552fc629a8327177d2f86299823d17992f6e66a8cd303992f26299824517991906019801f0c81287e0248a1e976b15cc29a853705be013c1ac82a905c918fe1ae8c071a2a0abc31f833b1a3113de0ea84f6975b004417648ad81c213ac174440189d2250a1a6c34d080222b20c0c2e5006606025cec4e51da91cfe27184eb0e7d1ffe7888f631e191f0678787bf0ffe10543f547bf885e0b5c0d24211885a2c52054c0a90f8210543df40a9883210743f3407780e601dc3c340a58ad202a4052807900ea08425b9c1d307e12016296880484f303fc72240a7814e0294010827896e300cc0188208966710c412c840e847f10bc16b823f18912c96271900a902b073440a8ba0963f15ac2444b158ace15e2589c45b0d4d2c361828cae95fb13a424446cd809e1b3417246938a0e082a2d3c5a70d252afe1228c82957b3e0c3484ab98a7a416a53bc4eb091129b623f86a094d7030c19b4a2389c638ba510c4630abd287e29a85370d150e262b98575071128660fe81a904a512a62a284a8937b14dc12d8f6c8d93007436449958a9e1194279499384ce14fc10e8d07086d08760c6821c930b014c02a80591ad125ee0b08bda927314dc2b484230af11a5620b838d09020b1408e83150d2924be65686e4922b099c100824c91f72ae41338a1e91ab04e406285c688f315140c6847891a73c3412f904c8f63135c3d848b784b204b2456c3771bdd211601c8066907f0c4c20447a780361e9a403c201049d2006027803505a206023fec06f00da37da3d3c03105c5078e01980311c7905a60b481e303311e960ae8cd3093d1e46211850e89131e4427f84888f233b5c2ad436186c20e120c0c04f0301160e29e84ef0b051d6e2b48fc88ea30ddc194472d88b63ea2376c4e9165d1ba60a286e0853b0da414e82ec8db7051407c467584663442314c6290c5d11d621184748cdb097458a466188361c7231cc69f1f861e6a316c2010ff918a630e905c8bdf016c3c845178352137a10ec2010439142e2188f5889fb153c02e84fb8732116c1e644f580b6149428b822c89b7182c0fe85990b7e104c6a4446f88de201c02884c90f4d11e6100825f043911be23788010a7a156c35b860b0b161d6a237c05109861e9a22ac23f093d00161b1800481fb03f4374442189c6136a207c567184509f6210827c880f14c46ae43f180aa3f82003c36b000d0cde183803d00cd03ce0808005060a3d24079801100060cda1d2c06d08dd0e6e2968e4283d307bc0f480b6872f114423d437b8832168217bc04d05c10b26191840884cb11542af426184e609c405b422b88723dea0d2c07300f20d6a0c9c07500f2103a0bbc527045505d60fe82630a3505be7978e9e829f105c70540cd94ee13bc53c408984b22f22041c393072e3c5a013c02704c2033412d8083011210c477f8244811310c40a740838976033412d8261010609140448433029f14d41bd40898106033412d802701120fc4098c131025a034c64a40898cea020e01380cd01060b240b74083819a096c01383a50112020c23c40898112098433080cd037e334c0ba8177074a07ac0f980270a6a126c2098427085a2c7c83584f5086a15bc6ac80fb04ca0e6c0a781a5080e089c4c981f904ba064c08480df0a15053e1cd802d047a101c62981f904420bdc0a780b689eb098c143862f0c5a182c78a858b09f627aa0a7c14f0216234c27a4265885a109c2098d5901f613f40d29083044e2d54052827e834b2c7c835827b04ca069477444fd8ade08f42f7839d09f917be2ab8529020e33745aa458594462afa27dc5870a822dcc57e8b2d1eea2e120b7c43304b614d423c86390af10226044816f059310cc041c0cd004e020a0b7c433019a096c13080270a6a073466a81eb073e) (ReplayFast.packedGroup 6 0x5745ed81690962130c25d81ed1bca0ddc6f481ad1bb609fc06c852883db34f41828abf197a3fbc32b8361070a3784199843105bd06fe0da835f1a7a375c0df8ddb035a057c0f641cd83e2088a0b4c1690ac20732135c0011ba9088e0408deb1bce369c1358dd90446375a135cd3d060a0d7c0ec8ddd052237546ef8139043237941bb8de90c9616046278658844730d4669416d97da2fac111816d1b4d088e5f68beb0af2071c6eb41ed856a37a426b844482db29946ee40819bce07b404081dd03ee06fc6eb4081957e07b46f5816d1bb212946f184a1061e31bc6f2836d00e2076469e8ddb02be02046f082a7061a1b7c6d38de9036a04cc2ff8d311ba102061b68307010107b60b68dd9094207b40f88deb1bce07642528de3061e2afc05886551a7a014c1118c6f06f237946f480710c02377c2c081470b8e178427b8aa71bb5088e02e80b7005a0bf20b6c4a119a6375a09ec1df027905ae7ca819a827b05ac43740019bba083c11282231ba200046ef40d984463772005c0310016378c06c8dd3027a0d7c1b783691bd237942028cf6827b379c6ea843f0016378c50e8dd081b337ac09e800b1bc603646ec84a51ba2077432d8dda827b10fc6e880d91bb20e746ee82151bbe002c6f18371027a05b4036805511a2174c25a84a5016209aa1cec00b073a378a25ac00b1bc60dc46e8813d00da05b4064820f087e166a06cc02f01b2079c2fd819881b310fc6ef80d90016378c6f5839d86e23744036813d019205b42cd40d9841e05a4401400b9ba2002c06c8dd91bba08546ef820f0162078448040d9896603620e7c6551bd5036601880d9061e0bf206ccdd102da03241af837906ea37a46f28de7028a01c455f8c810fb634f2005cdd102da0324005835f06f20dd46f48de51bce05140388abf0b35002e6f38647157e00c418782fd09420e746e8816d01922fb45f5814506ca166c036800b1ba6376406c81ce840f081c481444586ee379221fcabf1bcd0e9667b832b084a102a0e7c4b5096e14a20b6c16d039e00bc0cc816d1bd6076c453416d9bb207446ed81cf005e06ca000c143020200040b68abf17da2fac03383051bc6057415540018286015455f8001000603c47f28deb06ce076c7f942ef86c62afc32182ee85470fbc21f41ad8c820c1455f837100b2075403782a30b8e3d2432281ad074a12946ec85c9041e37445d686da874b01bc0ea837100b22afc22241ad80b22afc2e386450c9904ce0ea81ac816334f40998de7157e287c6f180b11bb202cc1838de1061a0f1c2508de91bd6374447d879f03b217c41d28ddf0292374a099cde70266164e1b28de9143e0f1c6f14133826634f20ebc1d70be104ce6ea8de7157e02c46ec813300da00040048dd3029237446ef81010b262ee2099cdeb1bce2afc0588dd900ae04cc3cf81d91fe616bc03380031902374255fc0c51ba9287e50f8dd094cf0c043c44a1f9bce37541b180c5143b03cc69e48fb86e637aa453c5fb1bbd21be259819a900709246ed47db82023752058c0b10f931e7c69e40b1816237523cfc6431ba902c66eb8d3d018202c40b08ea91986378c2508deb06e20bbc63e8de08c9b128432645f18286015410a800b1fe6166c813800f0329002e004800b0be1196e0e781df03c237646ef815f042a06547df865a8cab0dc41b98de30c8f0f1c6f4416d9f76405a0b5c16b02da2fb45f582aa8c8704046e846418276375231fc3651981074e03781d31fe518061488ddc8a4f377c0a18dd0856b0754300427f83ba149c7ec8dd90a46146415a80b306ea0ddc6f58de3097237a42af84a504fe377c2c0823107890ad615a839919ed17ee1128ddc8b73083c6ed88031ba516d6621905c8b0b0a1c3ed820a88bb13ac27489608797098c55943c591f6097c53342e784c623ea155c3cb078a14a214dc2ab0b0907ae1338a1c838711740c4c4271b4504fe21983548227327c72841118222396c1a08de682230d1c19a8de481cb00cc0b687c905cd00de01b8bbb019f00dc0f880cf041e2f82067c03703e206d4088805b17922f845ef8bb301f6031409b80cf02122ebc1128bd701962f445d481c3178e0394124835f06ca2edc089814b17c5033e0f88037179203ec5d98bdf022215d40f5813f09662f6c0cd80cf00660d7c1ef82fc827f07c401b8be1179203ec5d98bdf022215d45ec8363019e2f6c0cb813f00962f3a09fc1110aea3f640e640cf826e03140e1811b178e2edc03780cf07e207545f34111806e2f0c08880370a6607c40da813f048a2ecc5d48bd7020e2eba088c111027f00dc286851303e208b45f04111827e070c08880370a6607c412280fb17662f1c5ef806f018a0d9c3cf413f806e2f9a088c1d103b233ba072c06f16e502b62998cfc81030a6c19a836109ae195463f831a806f07ac0f88037018202ec63d886f17e500de29a8533010202b417f84cb006e07246558cb7143e2c3201bc2ff00a614d429b81b501ca32ac65b8cbf05be0c141998caf078e12cc3518cbb193a07645fb8037031204ec63d40e585fe15cc0da81bf176a34741ae8ce11a420c140ea8d150c7e12cc15785b5199634642fd815f035902b604080e50a6a14dc0f581f1036a02b465b8d1d192621bc0df804f17fa30443208fd1114d02b604080e503e206d40568111027e322c61b8c06827f)) (q (ReplayFast.packedGroup 6 0xc2618484c913950c2618489db080627fc20e8476861313dc26489cb098a28142198533080627fc16184b709d6245c12d808b1e621d6c2b389f514220c241898358896f131450284c913960b0c20189ff083614b42de881f0bd61414248446b8a8a08720a0c14103e2245c25b8a0f08d613244e584eb1e8a0b0c27bc3d313d112de0f8891704b2050429584f7096e2814275870119b2284429f8653134912de2ac8027096e12ec76f8a0a89ef07c448b8141096b130c2638a0b140a14f425a44b7922e318c2758433081e281225ac4eb19b112c622f855e88871ccc61c40f7886a284429d80f68433096449c41ed84b631d20dfc259037d068e20189ff083640f20a0c259080627fc20d841513d224e44fa40f7942203dc0a08a0f098a28140d181ed04c626e20f6c4c91396100c4ff83d303e227a448b841b058613ac7a241a3942203dc5058141141e1314502847f0992272c29985870db21a242ec8779122e276c0d182471e61068e299814d04b6022c2198442828305044e584c7140a062c5058f8b0d6e1a242ec81f1122d062e508818b1371050617f8559004e132a07bc40313fe1d9c3b587690eda128426184c10976272c50788c3140a10dc35e86bf200e189c10c89db01ee15ac20d89e907aa216403181a3030a12c415d814081ef10dc35f86270daa03dc0ed8e4903da11cc67188d482e7065c0b944b187220b641c380e7078e0ebc65c44a981be3eaa253c41f18bd125e20f8fc688f720a44dc4477898a1304502844d141511ae2628a04889b14b423f84e91e861de2222c47f0ef109f6085827c8807100c3c544298a6e10a221fc42b08f5100e227845307b2283c20186c10c561da43b68f5d137211442f68a10880710dc2288a1087f739bc356411982320aec7c586b709b61ad21f8c4e309d624fa1cec52d0a5e2b4a1c2c48b03650df6263802686df0efc0e7436980de165a158cb7105610d862b48f9e86bf138c4a7434d921213144a580df20be183c2f58d89129d0cfe7498e690202366219bc5f503450bbe10086aa84ff14c42de856d0bd6184c13f42b589d61a24305827f8d26124a135c2631fd610dc36a86c108d618ac3cd4223858a085210cc41d1d2103ce1b180f2842b07f482941f789c6415a0f6c37d087639220eec53d201102761bb809c83a736f419d8dba839b1df473b41c7838e073447541cf809a353417241cd91d2071c15f88de838f100c47441bf84660a520d6c25f04ce29f20ccc335067e19c20cac12d008a04aa0b6c21d0b4e12a20b4c2571271057e27684e912e505762268188828332b424b413d806606c2099c14d0e5104be27484e3163504764f8890f0bb227ca086c2c50239036607880d90a7a2d8439480f10a7a2d84097810d0a7e03c452780d904ee1f9c237853909d625c451087c2825f03c44f780f10a7a2d84244810d89762d7a078c67b01b314f429d850309fe2d9c5ba80f116de27e4105860f0bd6125406c84c315cd03c629d853d09762dd206cc2c3079e2cfa058c35d06b202761548cf6812f2c4c01340818352245203ad04104ce042c61e86d480a70b340c340499f0a3dbc5a3400f8a5e0fea005c34f1dc1000e02484768003000c0008dd903b237aa000cdd51a7a379c00080b08007073c0078dd100ea02e469e80531bae37741488de71baa040409b80810c6616ac0058003190102066e88dd5026e34f4080806f00da16e4040400b80ea02e4051809d013634f40058bed17d60cdc0338de1060a12740278de30d46159418682a707aa090c5aa812e801f374403a80b9014634f40298ddf0286379c6ea8101012e376410a800f1bad025e04b80b19bae058403a80a10331025e04b8dd91bce09ac69e4097841e37446ef814300ea02e40518d3d00a61f246eb8de7001f02043198ff307e216ac8138003001e0cdc03381951bc20c14250830d1bc5020603a8de71ba202e469e806f0012376c07884a71e9237842d8833680eb01d4040813d1bb102066f385931bd6020406c8ddb03a2379c55f8d3d00a6025c0378ff3204e1644099807500ba02c40868de500f202dc0f08ddf042a3742086c08101b2376c0e88de7157e34f4029810d012f04cc06c8ddb02be377403a805d010202c404b852703c20a4405b81f700f237ac0da8de509ae0ad2099c0d91bb6074469e8de7157e01d4040805306be0de41ba8de91bca37ac320810d89ae01bc61640d99a7a37746eb8de7157e01d402e805301622e840ae84a706f20dd41488de11bd237946f58dd51bbe0c1c03881d9027218fa03acde3010234f46f38abf060a0d8c0b48de5197a3fbc32b80751bb60e1464f84a71bad01d66f180811bce04cc03a8dd902da374203acde3010234f46f381691bca32f431e8c7f01b202c47fa8deb00ea07540a08dd3021a0862099c1691bca378c69e8de7060a036405881331bb2077c3ea8ff509861ec46f54133810234f465e863d1ff2057c0e882191bd6149c09981e1183905b61b18d3d157e014c6ee82911bbe149c10a81d3204e16420b4c0d9016201e46f18dd702d207c43588f5c82d334f46f58de71bae2fb45f5815d1bb606b46f481690af2071c0bd8fa1093a0d747d741699a7a375c0ae8ddb035a37a4040834d1bc20bbc6ea415d83ba3eb206ccde3010234f45f68beb06be05b42bb8223039a37ac6f381bf1bb2) (ReplayFast.packedGroup 6 0x2bea11bcadf071a2bd43008db882830e740a0823715810a660fe89be849716643438d88846f005c5618417158a1e7456584cb0f9e1ca412e814d1592138c66c85031992250c28c87c282830e740a08adf159e411420f8a2315c505061ce8419046e13a40a08ad715b20c542e0861b1c9a2b543e7843507f2140466c414184961f3c21a84e90d2a1f3c21a8419160205048258aec84970e741c682c509d2106414c831509021a5436284350d0e17ac2af86690bc614e459a84df0496167214cca6d15f508de20c839d15a62bdc1c68af509ca0c545ce8f27086a1f3c579853d09061abc5e541d38b1626fa057cfd70d2902ae162841f144501fe225855e80b7116c38f405183a6350a00bcfdd002d008e14c82c6802f005c389801700462ae42d340258c1636b2011c725002f005c6ac8051002e008c01287768047008c00b805b0a6e08dc1fb850a80b7014407d872107da016c52c87b70e9614ec02ec0e11b39016e028823704ba09bc3db853b0daa10d41da87a31a361d2a011c023002e08dc02e805b00a200943bb82330bde19d40cc8c5304ba16443db40259e221adc305858b0e95008e37b801787be005c05783d70ede0094209846f04821c341e884fd0df61bf421986f900461c4421c853b17623fac19c8f1880470e3411b8781086a3c9c3854017804a02ac011801701f60f4407784fd1e2e08dc09381f100fd13f62138024815f008c00b80af01f60f447ea40af87ae00942bb823707a20f7c37886fb0e1a10cc21386f90dfa0a5412e80af0dea3c4435b86b50cbe18540e58f87058a1bbc25f8704815f08dc05780ab1a22119c349402587a20092239cd7d1b6611b46d843b580ba36121d9c81108e5009611b825907ae11bc0558023002e00941ef900101de0904715870d0df61bd41d9871109fa3c5a1d9cf110d6e19ac11b825900ba04ac08583b30dfa0e644c986e70e0e10d41da402587be005c01180ef041e08dc12c828507ee005c0128c2302fe15e46128c7b177e41a461f44f586063a8211bc4f5046e225a34fc42318b919fe08585968b4f1c8c2618718846f0f7c11b42eb89ca336211bc4f505d61d2c11b8d5900a2169c25d87ab163e35b43d745a78e9601446ac8ab90f590bae02882eb0b4e1ecc2b284f485d70bac27a45a78b4e13d2331c4e908fe2c9a27ac6ab09ea198c37d83d10cfd198e1ef867e89eb13d4355867f07be1bc227ac6ab0cfe397c33183d707be11bc02e805b0e1a1ab421a869f0a7e14f437a870709ea32e234fc41b1e32156c35b86b50cbe19ac78a869f0e2213f437e838d0396336415d83450ac21be2356c6931ace1bd234fc05b0daa1a7c12e82270de91aae33f83d101f638ca349c05d00b60664629467f9f12037c72f8d590046005c3a586930e4219fc07746938cc61d2c72f8d5900a20f3c1ea8fb90d26359c3bb469380b6089c12e88288cff1c7420d83db08dd19b61df9078894b3acc2528eb68cc7355c26187930cc61e5455c87468cc713246ab465b8ad61d8a32cc277132919561308bbc843b097c10e8d071f15181e30382b68507157c141464d80d601c46fe4647853201641b88ff0839b1df40e68df1068e39f2322c4e9183d190e08081031c5109e613c8da88c8314dc44f463fa066069a31ec14b06ee3e5c0188fe88c7718ec59484ed131118ee27584e912bd18a6818898909ce2e3230bcebf0b15180621a8f268bff042c14445fb8a5a288a058c577016117c612f88f50b2d1786070859a8ba7153c1538a2105f9171e29e89f28b8b19fc31781531ef219b423942898c520a222d1c25f0b463c422dcc4e30911169e2ac823c8b373e74699459784be201a2cacf15196111ee0fe847a8b272d042718b448b2310d436a4203826a080a253c4e9094d161e20d8e22856f139c15b452786c6299a078c46901e102ee05d88448a33153c51044b780d61ff225ac4191fc511ee271900488ef106c6db444389ce401221dc5690f51102e234901a8807105c7d243b3882e33c21b4c2051d4d0a7e14f86e08613012c7bf4203817a05620d1c1491911066628c8594828f051c2c085c483173f7c77a415581da039c1d7415183ce067a0a0c52b071a03de2e0814f0c3606641fc40cf8612283c07b825d019e050423d40f781ee28442a780cf0612283c20189ff0e5213cc505843508b614f44fa8415186103de0a089b904c605044dc8309141e20a4067c309141e0504067818b019e28441848a0f086e1adc30e80f7080627fc25b89e90836068c5028141137205440aa8767087610e44fa8399084e102c1cd810b04c618ec62c8fa3040607541b440cf819e0ecc4e5840313fe12dc4f4841b034628141848a0f08860aec16289db063212d448b40cf8ace068c50284e909d6276c48b80cf1e61110e20d84768767100c4ff84b713d2106c0d18a050612283c29383b313b613a422145278346281425b89e905860c24507840313fe245c275852687670b0c20d873b01be0ecc33186050bd61afc66784948a4f106c27bcf9319b112de0a089b9080627fc0a99002834713dc335865f028226e420189ff02a6216418481a307aa27a425d8a0b096e1b0431585270a9e131c4e5809713ea0e340e582bb057e276c2b084350c2e13ca2b0c3f9062604fa293c30906f913de35b84b70976282a25bc3091f16283a23bca531e25))) (q (q (ReplayFast.packedGroup 6 0x65404688b683870e640e144498a6e15a41c9852887f709d405b422b8456112c57a43e79ce604046d8434b806e247213ecdc3019d08ae22584e5158906b61c981ac836311243c541ad8a6e15a41fd4169883a106c5854075810e0b8a02ec16900ba2bdc2968a3101562c14133854304b201d457781ad1602138c2f88ae50ad2169c32086ad0d8d06b657b89cd15b2106c0f883f912a104ae274818280eb05a402e80ab00ea06b409583e7048106b658289cd1462099c13e902c8257017456c89cd15ca166c02e80ab160a05a44e6842d04b228c413380df0256042c816416980ba05a457780ab160a29ec5188af7139a06b456c81b115ca17bc0a983d510fd06c621c8f70835b14b420d81ad04ce150c2f886c71ff62b9480a8435084e19fc40c41ad89c62c020b4c05d01562c144e68a7b14621e2c21a8f7080eb3394384814d0f15017602e81b100ea09640d684370d6a3c540b482670b4608ac2d386de82d310dc35b8a2d14560d2c2b481690c82247c512841d07350d2e21b86b70daa18b20d6c0ab069501d60d88639035a10dc35a8f1504ce168c11586df084e10dc35a8f1504ce168c11586df0d6e18741cc80748dbf0bd44e14639836201740558a33145a289c515843708361adc316c39b03e2247a0d8c1b1035a0a6437341b1815606c4519405d8c7201740d6862d0dde29cc21b86e70d6a10e42d38a708c5b0f3c02e45a98b5218220d6c0ab1ace273a02ec6390a7e02ac0d686df00ba1bbc53986e70ab610d421c86b714e21874213862d1031168e17a89c480bb18e429f85a314de26ac02e83db10cd1bbe5b28f108dbf14fc0558af915b61b7c5788f1108361adc66c861d073613a44038953159a042c375c25b025b022c219812c8dbf273c29f805d07b6220231cc0ab146628b450a86390dbe28ac5d183d510bd1b7e51983cf0c73285431c89990a760f6c513805d10bd18e6515826b09c628ba2d3c2671e2a40547bd84350b4e201a2f8c4391fa517be31c85f1086a169e085847483630bd44cc41ad836206b450a41b184be098c519417182e206c21dac52d0d4102ae05583d3076a02ac285c5370ace142a1dac5ef15ee0ed443f80ab0ace169c36f84eb09d2254433a8aca8dbf2bbc4e680eb03fa060c20a8ae50726061c80f8b008d5b1074565411988fe14f429581188cab159c4de45ef8bde0ed4055856710f2212c32a8841091213a4439867584b6190232ac84b14ee21e228dc54f182d0ed62d383b50cea195453d89cd15de07f40a9851b04ba193c35646558ad6122432a46d59456105451446559626195233ac0ab0b4e0ed453a8ae9138e054c20a8adf0dbe28b42a8845b0f2219d427943f387e62fba1dac5a70156159c4de83b50daa1b7c275893112a21b6c4a446df94ea2bdc57486db82a61e1236ac3b5080e15b42df86130d6e3c446d689cc876b159c05589bd0daa09241da894a8dab02ac20386d50ace26f4218854f07221b7c36d8f1f1d3a273236fc9311e3e26aa36dc69312911b5653a8a2d15d2154434946b18d0e178c21046af83522fba356ca7b04be28c2231c463016d0d060fe8442866b0d04356833b066a3852356ceed068e385a028c0511b8e0cd41a38d448683386477b83411ddd029e13780a704c11aae772869581be1cea349c5bf0b8919d6085825d051119564e284151385181e4e2841d137d180669c80ce8bdf0f5405545a7879e02aa2cecdc913910c2628c859c802f005c1844155802e05520d1c01703450ebe00b83ae8b3b005c32a4003802e000a1abc01706ad164600b8c048713005c1c44577802e20020f4c01703d1098600b82608a73005c5aa44fd802e1f0a25ac0171eb902de00b80b6806b005c01a44a784ba2ef2249c2c510e511be55e8492815702ac213854f08b61f3c3bd440189d61002225c4e909c62b221cec39d14310ea622586a6873b042c2874237894e309a0e9c2591f7902ae11b80ab03a62b4c2608ad50a66159c79889c107ee25120e9c2370a6602ac1ce85671e620f6423783a9128e2b744e184eb03a50ea620b84b5075207f469783e1108112d648484c109d627242d086350bb111be56f894b138e105c1da818287ef162c79185d8875313ac20b8182846f08dc5698ad90752251453b89c0846f0ea411b83f715be2b944e1894715ba13ac808815687ef02ac1d4839d07ed0fe6275818287ef0fdc124841707f2060c4e643f9882e0e340a786c70b420aec33486b91f1640fc4e48f3f0ac10fde20b8af712963a741dac4e715e90ea6055835f8ace092e01b8f3083cb06cc0f2857c846f02ac1ce8237049609241af8ae5138603c457183a903050d7e1248417071a207c15d813f06263c9414cc4350f15092e56f8af7138e105c6e783db10f10926275835e846f02ac045878b08ae1baa0e9d011030505061248d8881570e742b381410a66074c0558ac915862b045628237144a08d413782950aee3d6211bc38d046e13045634237853212042a2824a8157074c0558ad315ae194c5138b251381074e1ce823715862b045628ac909c6105c0e943398bb20926303869083a716847af81d2846f05041ce80ab159e2b4c56b823714de0c54274841907c221d46dc845115a2054c3638bcb0cfa19a412484b4846f130456a40ab82820e7411b833901562b8a19cc2c509d2107c0578a6d0982) (ReplayFast.packedGroup 6 0xa2e2d1850f064a045c01a423f8aa213ca04bc79f047e0f6c17782eb0516025c78986b70c160dcc1f9841b07450fce2c5899c86e7025c78986b70c1608fc16b80eb0d3e0dcc20a83a38b1626821b9c58b133d0bbe1758097047e0f542b58d390e310bae3d782ef05d63a7404b855909ce248c48284c7004e07f425d8b13125235dc49242eb84b60bbc145855905d50bbe3d7828b012e14ac78986b70b7e138c37789a314921a5438e428b812e08fc177809705161ebc2ac8e9d09ca1c9451a899b04b6131c20784bb084e28f451b81fd1aed0a2e04b823f05160bbe1ea86e68517025c74e84e309ca28ea068c0d105dd087e2ad86b90a8905a628283b0812f025c14540d188fa127a04bc097047e05a41ea853f06e6156c35a86150d6e187407d855907b6131c1d180271626087c66c861d04be165c3c2813501a10e8e04b823f02d20f541ed853f06e6156c35b861d0ab2131c0138b13043e33646b38638843f16942054097812e0e8c0b440d18c3a14fc100859709a2087c068838d0d750e8e2ac879482d308fc1ea8373074614fc2ad86b50c2a1adc30e860b02d209f436f81fb1dca097c2cb878509a21ecc10f4169847e0dcc1d183db0a7e156c35b861d192e05a43a387690b4a25f20b4c23f07b60f541b983a30a7e156c35b86970c3a05a46aa84150e0e2c4c4b183f3166d0e8e04b8373047e14fc2ad86b70c160f541ed86ab1aea0d7c29f855b0d6a3c544f289fb14121d1c3ff84cf19f50dce11f837307aa1d8c2ac84c707b6009c25d8b13040214fc1d1876b09ce1ab46bb8936874724d45488a8f09ce105464b43738ec60fc429f823f07aa0f6c2ad820119b21adc35a86fd07460dca3b1c5590ef21e5404b42eb88661d9a108c53504220f5c0134097812e0f6c11f41698b4a259204bc23f07aa1eb41758f110d6e1874305855902d21dbc3b181fb1dca1edc1dc84c7012d1ede78886b70c3a2c3c12f85970f0a134468487b3871a33aa3b7c4e5192e359c37b416992ba1dbc0b4457f84ba15fa3d6c2eb0f5a096c78886b50c2a14fc2ac84c7081e104c25d8cd909ca359c45d847913b11eb611f83d502d21eb43b784e31ace275a3b7c7ad0a7e1d1c3b48b2082d3396464b876902d10bae11f83d505d61dbc29f855b0f661edc35b42eb847e0f5412d82eb0a7e15642ad86b704021ecc26387b709ca103c21384bb150235dc54347b78a5616fc3a3841f15051ece5488efd14fd1ec603b84fc85d71ebc29f87690dfa0bac54247af87aa08fa268c53f0a561342388c7112026105c5af44d18ffe134417740a99a4e02a23d6c4e5083e325a3d5c41f12b11ea6486841b12211e8e2958d78847f08fc3cfd063019d0a2e29f855b0d6e182c6d680ce847f08fc1458f130d6e182c2c58846851708fc3cf8f130d8218ac831828b050e17b40a9825d135229644d0479fa0c6265a3cac25b0866351c20746db89c634e211fc5590db608fc3c9c4c70cf6009a316c0ed01ce164211fc6db098e1564013823f0a7e156c301c6c1055f18ac2538286847f1e4c36d853f0ab61adc3058603047e36b448381a909ce06ec74e849d00f6104c1ae862c847f1b6c2ac823f0f29079e0cf81e7177908fe3c986db0ab2131c01382af047e312407680e70f7e1642157c76f1d3a0abc74747938ab21b6c3c98795898e0fb23c9c25b0f0310c43b3c4c7081d1b6e3b487790a7e156c35b861d1ace1d9c42a855904861b6c4fd80370efb0c5c0c7416982d22d023bdc06321111de629f855b0d6e1a243058d891b5a26d2210c1a909de10823bbc0e10ea91dbe273876d89ca24ca157c54f0e5a116c157476b99b21d1c54e43738d2e187449a837303520e6c5f7841307e60c4c2d147698a7e35d23b3c5a512251d8e2d2890a88c7119423144f7883e0afc27b472589ce1394490421d89061c920b0c53d043903960b080e481e70304079464d81562be21cac06d0c99014e1ca80528ac310542b044db8a62136a3a5c41b10c5151629685a082db15140b6474788363362072c01d01c91cce69387c08e4b14c46e2447789c611da225c92f0a023902157c2af08950ee65848e9c85ef0b0c1608882855b14a415683b905ed16660548e9c874714ac2408ca907461662391cb8908362d6a390cb5108362e0238fc0131ea202741e647199492106c52d471392fa106c4b343f3840216940d4825307e62a3a386c40b0e1a06a45b1470d83521c32388d01316811c3659d8b44832b027c0ca470b93fa106c4f3470796b62a6c2d2896e839307243f7437386e62a6a1e2c4650d4d0b9e17383c48e0b1464184809f09691c0671a8b0b08322cda37ecaa508362a4a37dc41d1fd50e660b4839916411be629a8f588def3edc4f1841f13a91bd612f8a8c8dcf1b9c51c841f148d1bc652e841b14951b9e20e841b14690dce3738934828f0dcc0a346ef8dde249c271892a8ddf139c2758a628dcf020454b43f187e2373455846df92d6259c2738b4c8dab2bac20e8ac6881f103c01346ad956a139c49e4359885e0d6233fc10b00f622da31cc0cf09ce2432316c9b3083a26b22f7c41f0832258a205c40b1caa105c4b845a788b6108c3bd427584ea193a2d1c45b1781166e6d28435107d150e29c86e288af156401341778aa209dc22b84f282d705dc0b5444b87220f321ccc41f1681065612c8427022a)) (q (ReplayFast.packedGroup 6 0x6aa04ec4311c420e4416c82c90a6e14a41ab81f900a6016606f8f130d6e1a24305820d0375002e7a883130666128436f8fd9063e110418b84f109aa01bc112805906e20754123831d0286002c196810e80170c4c2788059013a002c2668297017e051a0cbc53706d2065c36e86df9ea212e236ec01320fa3ec40bd81728a2b122428a46b3963e05ba358ca4d0836297a169c2d3004d154e0fe8fb4810707f4240810b010628642a9861e8063231c465401b803600c2194cd0f065105460a88f66840b081475846ad95b2107c565454b8a66159c79840e58f4a03940cd42db872615a429b8e6f1dd50b3e16782db0a710a365ac841b170d095e12d875a844f095c146416b8a9614cc0b582268cff183c3048129202a06f433f905c852b2e2c20d8b5c84db096413682948d572e1420e8b2c8cc714b420f86628d47280420d89ea8c1b2a6420d8aaa8bcf1ab43d589648b2b3aec75e8305007114563ae84150eb10c86042832084233dcc108445f9406106c4f643a5952e106c554433185860b0453f42c9800e025a130c2e50662409205ec0bd0bcd08465478415152107d6704900d13c507461c980e988be0b22053cc131e2d001e00385950ab20f5412c82110c81001e2ca8007014e09642198d1703de146413080e88293117c3e740a7800e05240fa8519014d0526003859508660964074c3750af9001e0f885951e5609642ca8433029202cc2ac83331e5a183400380e9038610cc1ba848f098607442c6803319ee0b941aa41d183a212e21bac515103505262ca8559066610cc796860d000e123c010870904b203a42198295096a11640e881490b1a00bc78b9036829305246cd41d19ea21a8c09f41498a2a004c1ba84b8800f096412082951f6213cc3849035029a05246a683a520020c5c01785790b1a320c66d8d0318d2311c5e68cf9198a074406080068c1b16542198559091e05ec30686a187be132a306c25904820c5c651857881d303a481245a780662072254d05f09524172001c6c90f4e000a2ccc1f109b516560f8848f09b705ec0ca44ab89d6151211bc2370ab5124e32885950d0d08fe12e823e87630b141d8421f8a56087c27f86a089170b0410a445d910e223c15f887885ef0bdc2494457891e1aaa0b9c48b02e5051e0ed81468773153c2d34195832a194c0f8819500421c121c0c1a90d6108de65486b70d6a0aec26d419583e20652111c2bf0ef5065603b81950702088c22e8488844701dc0ca838108ba277c1118a03083a40aa111c38100ee06541e78237044629dc4b0422388ba08dc53b822312dd08de4f6891b13be0b147c7868f0c0a107c1628717046d0e0617a838087470e6c35b4381832a0b7621b82d18d6e1a240ddcd89019d065603b819508ba2cac50482d1086209644c5845d171e162c0d4860f0ff204a40858c4103750b465048b51083e055a0cac077086e1adc305858b086e1adc305838105a20b744eb87611fd610640ca89f0870325744ad83810df625f21c0c4370d7214ac4ae873912b60dec4b98195832a06c60d884b485bb275c37d89fa85a313b4157c58b13ad08166c683031d6504966ba80ce81bb09641b040d184b60e8a043c18b095501de26380d108ae159c36f8559040a26f41c0860d055e127c2918525090a01dc12d839f010e048409280dd00690abe2b389bd07da159c4de860d0702096c2a88535073e021c0928ba50212088432742058dbe0abc168849f040a18b2168c2af05ba0b4422b86df01a2081429c85670d6508162cb8204855f1b7c2cc84570dda3c4c1dc86c1055e1b72376c45701a215442588c910e591b7e06883f30dbd1b7636e876d127d186605a86188c5b148c31681868b33131c2cc46e785ba0b441b9459981a2194c22b42059a4e16620b9c20502e50a3613782948423090418b40d18ab2034404b81cb84b21e02068c09703e2034410886e7147e3a72068c09703e2025c06882590ab21e02068c6ed0dde0844584853f0a56156c74e828d0d6e2c3c32f81cb05760e9c06846ed842214fc63186ec8ddf109c04b85690df11bb637b8cd88dbf15641be46858402094a108c5590422096404b44558862127c316845483971a1458781cb12ae13944bb46b389321b8a2ebc6b30bad0a7e0a2829e837306e481d82868d631ac46c446bb9eb602da356c41d083625520e4c65d1991011e02381c8894f129c235427184e21ca2331c2c50cc51a1658784ed09ce072c58d43cb87962e422d2cfb10af90626230818888bb1174342428b88220a2a0f5c5a504c607aa355cd810dd91a1659584ed131518e60af8b1689eb357c18384f4892721d424988788beb099c1318a168b4b2ab412f8a608803100456284ed1295165e69186850e6115162968d6a895701e403983350f3909e613c8e6a88a70c0c76041d7818a075a227c453089e12d2089c4ab0555044608881131c9d134618384d0806300c41724487890e127a282c5051b31150e02782e286b710bc1ad45059d960c147674331809a0b920c0ceb3060a3ad201dc49d030100e66c98d9506023642000c03b00720002196c441065a0c04198418b8316141462b8db08a0b3f3c1808daa89e702d480741f78a5a07da140c281045913461818e8a88a317d40d343f388a20aca1d1c569084e308a1b9c5910a850bbe426841910a10bae63b83af06ad) (ReplayFast.packedGroup 6 0x3b44050c46d1d25027e188854281373b440638e0d1d26366409d8ecf06ca026c05c80a3013e195c33b838306660cec1a38ecd1d920a8c6f7409f813616bc052409b8a0a3b3c05c80a3198a331c769836701ce3b440988ec9061a0a9c08984af1cd201540a28d99018e3834749833f00d611b40c88e3f009a026c76381db056d026e04f80a1013614e414141319d9e04561838d9881cf0f1c28240a5867e02ea024c0e70092029409881a911a5012602481148263033c024c0e7029204f407382010092029409884430df9052612f84dc827b039c1078049012e0522073c0e7014a1bc40be8162826301241d240e78262039c1be813d00921c8c14681af086e106c3608d53152d06be0248723051a2fa4554413d814a04f40a08720827b012409e81af0a7610dc6ba86c11aa61bf20d7c04904c6183209ec0a5035e06a409e41af809214ec21b8d750d820a8437e413d809202942b581b90c19039e26084c9098a0124052813d071e1bf42c581fd0c1e110c2f585d901cd04f62b5813d0e42117c30b821516ae0b0c57f413d814a0e2c2f6870b081618c42ec4131827a04c40d784c50d4506be0988149898a02940be828c826305240d7856b0c2e04c20d7c1490816029419c80ce829306bc20580cf1b12052434841af814a04c40d781fd0886039a0d7c0a503fa110c260828c826302940be8130829318ac0968114827b418c08a8f130d8218ac096c5dd050d04561c78049822a04b40248569014a104c37c839914ee1bda08ac12d0ab2012412c80a5036a04540a4813d06c205ec65184c317c90526096800702920124052856904b2064c38c872102621f4c04041938a6a3ca20a4c115009202940da812d03aa194c01080070e3204c429f82010352309c0a482710c3a1f3c129846102161aea08ac13d009204b412c841306ea3cb40c981af022a1c8458f845e835f3cb4024812d086e1adc35a860b0d2e3c542c580cf075a1c2a09ec0490ad2104c37c412d825a1a8c096813d0ded058e4d0841b133904b620980490ad21be409684a9073204f6024856903a504c65be841b169904b62098259009215a463a80a506820a3208ac4b1031212d2074c1a90d9d039e5c1841b16a501260fa8b09014a06d4073817b03aa381407482f5009103a605281b501ce09642098c7502c61c3418f40e7814a09640da841301ce012463a870d194204f47d881af016a1572073c1f51612133438881d505ea3812052c3b5014a012410883b706ae133438840a581d2039c32980e901ce08441db8413014a07a4119808b04b207bc0968131022a41f4191881483d309b422c81e881d303a40738211076e0d5c1da8049000e1c42074c211076e039c20982951e9e345c28880e9031207a214ac0e704220edc1ab83b508821c84003829488830ed40738441000e0a3423b83b501ce001c3589041021611c223bc61f0c6a3622238c211076e039c12c812c888308441db83570e320ed410883b706ae12a439d80df0fda102e4fd841b13c90ede2058569076a110407384130f522c7c37c8712876b0ed4073853304b20eda1dac1f101cd08462f38413161215a40f683b481cf084407383b588e20ed435b44719e2611c21dac60b0b161bda073c21101ce11dc24a860c81cf084423b80e7076913362b584cc8387070c27e44cd891207d2073c56b01cd0ed61ab84a9076a27ec25fc6950ea90ed620d835f076912a65a7841b16fd125612d86a3065a0d7c14a448b84ea02da23bc2110882418c3d4446b897e009a220c96d0836260a1dac35704b61bf4390832d13c9084629983b5076e104c0f6856903ea104c0f685670ad23814108826304262c221dbc36108150ed62b5825b0f52130426283b50c2e1c4a1dac97f083625a21d7c56918e90eb6209856b0b36160a1c7c9af083626ca139c27313290e1e04b8abb04be29a21abc4c50f290c766328f9685d70e3423b420d85d60c745cb835f17262cb427282eb141a0834355818284271cec06f821320bd0bae4c682eb14190c76506831d07162ada196c12d02162092192c4e90915083618e820d156e2e5c13185ed0c5e182c30e825b085a12a4506420d806e159c0c74169841a361c30884910c0a05a218eca0d03e22634175c17d17250ba613181b8856f0304361429781c2196c1744247893a0b7a10bc4c50155081e202875083f340bc45441d584b214d42b38f28834b106c07085c5032b182c32f8194832f099c2354195841a14241d6417d856e085c2c541558a5a14c44e34147898a0df2087c55b086e043a08bcb0504c629ea087c53d15fd03ae13189aa80b30004033400b859215541ea800b091e01640758195009e169c26182e281d703ac2ac8245021e14dc3be410f81d6016415d86550016043c2b489bd01d5043e78986b70d121b1435f86270d66087c274812f15122c8c4448b3102a6410a02cc0590b6d03ae005848f01d50166005848f00b2096c075c95d01cf122430040598e6e03b416480eb0ab2123c00583b70b32091418b80e70a6e0bac0fc8058813b07c40bd400b8a6e002c2b483930432349c16c8097013a0d5c1928f68813b002c6938219012e0e4c16c83af02aa045c103400b8016148c23e809d02aa0e1c15d838f092902762188f0f034a1cdc15d825b0e7e14541da400b87220b6424782c9032e0274005907d02fa)))) (q (q (q (ReplayFast.packedGroup 6 0x5644a58163145a2bd432680811b42187a0b1c23502f632940b183d315a5058e20f81d31589056617a8af6829323f452f414589de033a096c12d03e202ba092c235044d02be0678125138a0514500814913aa139405784f7006902be05789fd02b212ec4fd4159828a2804057800b13f905260a28a01024a033c05789fd138a04b41ab89fb001601242258034828b02bc26089fc824b02bc26189fc815f05040578a01140626cc09280ce8283132426289fb019e0f4c4e2804903ee00d2057c12d028a152c0a284c5019e27540a289fb028200d405789ef04ae04b20a2ca010a5614f40a080490ab61adc0a289d5019e13942df4145940214f42ad86b70d1204b41ab81bb13f5050632a812c827b06046c6412d825a04f44fe412d825a280426280cf13f60ce4488412d922204b427380ce825b04f44fe81450292104c0a08567027a27f429e855b0d8218ac37c89b3025a025a0a4c13d1dbe27f20a0c9110ab2050409e89fd06fa05166e489fa828313ac1be89fa827b12ec4fd8911026b05040674131821616d2051c65d14a9028631f820a81370ad4228408d858213a466b8dac809b09141404045807e0134426808d10aa00fc022885b0146214c20e84c90262212a046c84d01aa214c20e84c510b63c4c35c852b019e13942d0403f814204d404d803f008a216c046804507b2216a08acc71088902861e9885b022a026e42d8027008a2152046c4c9019e214c26288550142011442d884b0136214c42782eb011a0ebc42840a190aa04d4050884a82770f4c02441358992216c08ac045098e2152050c84d083a123c0508855008a130442d40458ab20112051c1150146212c26480a31096213442d8d7f058a0f8c42740a38ace213422285eb0d7a04d429980a3031e20f209acf8b10b504c6160811b8bf6033a051c0d5019e050442a40a1889a215a022c0a110ba046c42b82c90aaa30e402287a3019d0116022867b10a5028642d811b10ae14ec05184c310960b0c050412589de41da08dc85b0a7a049208ac4c110ad044e30a84a681cf0dfc75a40d789ae033a06ac4c50f25034e06784ef142502fe0d482e881771fc43b287c50832060a051cca9019d026e026885d013613bc42b84c110b614ec49780a18016213a04dc5750ae23cc41c0883c811b10bc212842b109e21441758852809b0134423808d09823d9c42b882d02a20634001829104750236026884710b60b2442a84bb105a1724120885700ff0634001404d809a194c327885b109209740e0404d809a214c2a886f3098a194c7b3804510aa212412e8277050e18bc1cd883d00cf146427e404d88560e5a022c4690092195402280cf10b600fc0a0883c808b013402281d50ca60b2442a4045882a214423480490a6e159c1c9817105b2104c04b806710aa06b4022853d10ae05cc1454067882a2144379846900920b5c31682db1891013642682ef083a01fc42940458ab61adc34b80cf0902138c41e8517019e32a42ad86b7107a0e6c20982bb06260cf41aa884c807f131442a4035807e00d45a0403f809235b45a24035898a2d1c01a803f148d00d64f1803515222d145a38049008a2d247f58c73099e41da022c03515222d1c02285930976193c5a1825d0a7a394a022cb470092336429e8b43097612245a04035806a07c44b2403f9ace278a01ec4c70af6009a01ac1b5006a278c0fe820b0c1e17ac26084c51cca2d0a01acb4713c629dc5a084bb15722d0a008c4c102a100165c3898302fa2802001ce93004638fc19f800302763b3c062846d02b217a47f2803480073b441e385051da20f1c76580031d9a008c71f829d002239a2001cecf1d26000c76480231c7e00141e38ecb1cd20d8c180878900233d2c07e40059d263b3c062833f1da204ec23681590bca000c764859f1fb6149c0088eca8007000c0028e0c80230f1c76880231c7e0cfc01a400381360d3c668825b062231ac00183d30776103a002c03d1d9e366405f85051d960d8c0118e3f007e0aa419f80670b5616cc2cf85d505da0044734833f000a3d241b186a50b9a3a0c7688d05040d00f61e38ed1007a3cd41f78ecf004638fc19f83651cd2028414f403d86660d3c7068e69004638fc19f81450dc217447ff851f1d2500d63748e688047331c6628023006a383404d8045007a00d47068023024633146638f1a807b063c0464035804600d4764803d1d06034c1ed866c807b3a4c6cc802308d20cfc10185e90b5e02ec073878a806b0cfc6cc86cb1d9d008e7678d99067e008c7648a6b0b62173c74980c50d96383408d8e83026a056423680a31da1008e7498e6900460c2c76580f31b31008e6cc8e9300463b24098803d01820cfc03385b30baa3b3c051864b1da1008e73480231d963a4c6cc80f31d9d008e011804d054e1a2c01a802b005212ec76d4035806a008c026868b0932035c06a804d0d160a9c1708cc5198e41c46b1854905a500d6011804d0d160a9c01a8591198a331c75281650555008e1e88ecf00460f4c1ea811280470f5476783bf1d9204541d0833f10ee366401e8a6b0b5616b47ed85c300460b1c1658ecb0022123c05583c711023b4421e901d1cd1044e1df8ec901be0cfc1a183451b320c1c4258c3310fd02961e984ca81470f1c0518eca81373b3c04d8ecb1b323a4c051c0f31cd1026e1e3809b1d9e) (ReplayFast.packedGroup 6 0x2e6035801300de036c25b8c0104ae096c7de80b8814b036c12b8db901ca30a405280db1b72095c009806d00e201ac7008e031bf216041e980c881cb095c63240db84ae004c036806b01b6052c1ca86eb1bea37b479a8dfb1a7e03cc6ff40db84ae004c0768fe70a9214cc038806b00de303c70883951e2e321406d802f0a5203940f2846681cb01ac038806f1c2202d41bc838501ca0f92076c54b08ce0ddc1fa40e5978a066c7074013802619e4072842703d903960098679011603944de804900da01bc07a80ed0f7a19143ab40ed80da01c407683fe81eb01b403787b90c8a1d4a076c52d0c3603b4761874e81cb004c33c806d00e213143f4875f0d06188c4de861b07fe1f5a064c7fb0fc60ffc33986250d061dd205ccf350a6615246d783cd065202cc1a940138242004c0f640a598ca354478b401380e201ac03785690cf2004c60080a5181d004e33c87150ad2022c05c858f0366004c05a85de817319e4038806f19ce192431e8cec814b35440b2409981320f644108771014a204c5fc80e50d39029606a809980e201b404c80a501721fd406487df07fe19cc31286830ee1032604c80a50172032404c80a501721dc43fa806d00e203b436940c98a1620aa05cc0c901ea02e420a807100da03b41fe86d3086a0f4c35387e281eb01b4038806f07fe19bc2fc80f504b204443a7843318ea033c2b38bf90eea1d7c27084bd07c90446038806d17560afc1ee874c81eb01c403683ff01db19cc072c6250d0503261f087570dfe0f4c3e880e118861a0a052c09910121f941e983e1028200d438180e10d350266052809881770f8402240b987a61d4a052c2590eb502662b484270ee2208434186210bf22fe437c8812810f0b141e8896280b3012402c407594ee0b44789405987463c4a027c2690d021112011c3d5002e07c411d83171379005e1e8804f014a10c401185370aae005c1c88167009e399c0bf4023802e013c2ab83910a3a15bc01184b900b225ec1e040598ad214742ab83170972089438f40238ad20be417d8f510aba0c5c1128098802f0f541e881ab010e005c1c8853718ee016402780230f0e19d403a81868047021c00b86e3095a0e4429b836907a6163c2ab80230451021e02780a480b306ac12d8537077a15e201cc59500720c1c229404f87a210c412d83d3081d01361e7802b801e051a014c1f30381008e0f88244802f14844de400f805614640008f050e5a00ac26380290002127403b804f038212ec32c82750aa2159c29a80c7098a1264106857d210e1b9c072906f055a088425280228003013c2a884fb0a3200ac01482750976021c00085df001e070432c85670a6a019c4c0804d018e41bc64a8017020e0662028c0491d3901361c8818701da0dca007c4850571000601481c104ea12ec043802b009e127c26280bb0a4618b462980c70a32154432c843500ee09bc3d880051e021214195872d0a4a121c05c820f045a013408380fb024e41bc08580c900022c740078b10800301440e68111000203d42e88f490b9616c40718059057e0dfc75e40bb893e149413a84bb045e021e0cd8cc3090d013e01484bb098e146417e8033003e174c242849f02f2196427e402b805207040428029038214642b38535032638ec24c82cf087602c2014c02900561e7c01484110056013c3ac875502fa037c39d8734809f00a401584bb0f7e013c3df80490ace3a746a58d0a809f013c55c87dc809f07f41c68cb502fa0d7c39e402b898a159c3b9882302fa352c3a040298822131c0278029098a12ec015820101761e5c3b9880b0fee1f2c3da853108060d443f083d50e1d00ae262807903e2347c03b880b0fee208c3e587b5062a0dfc76240298b2e096c00c84c700e600ac1cf802d005215442b38535093612ec24e8edb0afa157c0438221078614a2100c183019d02ee0278cd90a7a02ea0b4c41f09d20b140b441f587520c820f7c2c3052d07a623f84aa83a31a5438d41c18a32196424541b988fe3cdc6d641af846a0c5a0c0c18110f906b62628080817f139c05f4197882a10e47d941818302020423d804483031314022887f0302065c0558081110206962718fea832f21fc25d887b0a7a336427384e510820d5c43941818302035401380490caa05f4420418190fe2c7c0404173907201140b9847b106905c60c088310092105c0b8419189c6060a0c0c173106a35b441c4173898a20ec25d8045157220da0b8c3a9106505962b4831c82b3107c1d84157882e2e52054c42503a1013e05480488077013c01d413182ae04c4417415787c2055a098c15707b20564466813111ba059413188e682cb056446681570a9222e40d2817082b322e40ab853304b20f8441783d311b207f469781648263055c09883e1105d04c60ab81711172056446e80e1083605cc46d84270262116c21a88e720be1e842d441738bc222e2098c8b9026220620b8c3d311b105961b088da82b30f640abc8b902b2235c47184e511ca055c57e8081083a035446e416381aa02020acc8b911ca056425d8ab911c105660408a77097e22ba040c9c70a6202040ac8163145a059453a8259046a162c7af81f102f632947de84010b4105961c5864c82c7058c304858a82c7083c30a81590c9a28b446f819709822bca0acc1590c9902063268081071629d2040c1f10c9a)) (q (ReplayFast.packedGroup 6 0xd5c07380d5005503d647784e511fd039e26281f1047a12ec2e48077098e131425d80d5000605240738727004e019e1e2806681cf000c106818d1462039c52040f38caa012a072c0e515261314076c0ed012e2a62076c0f301da03940078a9281e703cc54c8a9b05ea26ba079c4c51526039654b84e30a5a03b402480e5152a03c67a1865081db0f6454c8f130d6e1a2406a8a931b122a5a072c9af0982418c54c40db8a621a4a052c4650799012e06d851919221cb459980d5001e025c06d84c51e023ae4025878d130e1dca025c04b098a02941df8454814b03540078b33047a025c052404b8722153c2b3853502ce26040258577030d036e25d85670c820b5c28c821b07a20ee43c7812306b5012e02585671dd503662c58044802b27ac0be8b58800f001c00a40c9800e1b0a05cc0070c8d02ce0038632814f001c7f940a59c5604240094099813202cc00580a6813302cc052800b013102ce24780ab01660b744e740b385ea123c055877715b5029e24780ab1ce2043a052c0171211026653b84eb0b39024e16284e902d2141c284849118e20562008c48f002205ec2bd8051012602562b2813c81270f1c6dc409182661f3a043c565065d00460f8857b091e0f4c1f083d90022009612d8f39005100460388547009200444f08035111a291454780250b89004602882c30092046c02881ef00e2218426085650022225403f817080a301c402880870156132426189f716ee2db410684e30c2d021e263821715c901660fe81c880a30144043809100b1021e02884c700b10086010830880b31c143f587590b721fca028c05900a2270c0558ac301aa2b7420e818309ca2b8a028c05120c6131c4f84051812a024c53b812f010e19540284095812603c482d409393a613a4247809301e2156c66c86b704aa1a2432a800b0239024e4e984e902de336426185c680b3024c05580591362130c4f986031f1501661e881fd00b2130c0ee8aa080b30d7c2618059059229445b4816111e5016604a80491d3a01644b984e716d5016602c9028812b09d42a884331c4205dc159826503ea02da049c4c70123270c25d8ab915c1021e4bb89570122021c10f4091890210742f780d9046d023e0a8807e80e301c45bd8f130d6e182c2c589f881070634012833680e327e42628b6f0b16183c2f58d8916f101be0a980e100de176c082406f81c20652036cb9107522dfa035c38d092d016e02481828027004c43888a5008a07c40be88428027229403588a30026226402d88a1082a35b202dc05b04b6004c022842d06ea01b4445808b20fa2f74132832d115101b6452806b11461204271805b00262264022853106f618d4011810d112101ae02d806b06ae222a035c01311320354450841500b62294022853109ca0c542e086c70c36096c3c08891071a055c0fc84bb001e083410e886480b72294421817d0089004e02d88a3002622a4022806b00da037c82f8609202a011445287910caa042c50c884280db0ea4450804508461a7c15d82d505ae060444585a30caa0dfc20e831310861f1c27685f30cc901ae02d88a3008a01ac1ab884302fa2292035c42700b6228c44588a500d60344421406b808a004c45483a9009214c4272856d0c4a0e7202dc01311520ea4450804500b6222c20e812a80b7004c4548045084a016c1c9806b1e3e01b2035c045002622a402d8393084a15ac0c4806b08ea2294041806d8caa210a035c01308b622a202dc8a5002622a41d4804903220112009c38b0089003629786d6801317b453d4007800e00240068bf90d321ae4789400d80261adc00640138c3a01aa003c0070026051c40740078026002400386990d7210dc2ad88170a7a0252003c009002601b41f2806f102e203402d800680df00242ac846a80db01c4037848309c2137c40b84e709ca1d0c1ab87cc8027004c0048007050a025c034c0d5001d004e00686b70c3a023a003c00900da024400380990125001e004806d0026001c03484370ca6209a04cc00900da10dc04880130ca6205a048c06d0122002204ac4bb07c9024e3c1853f0ab60022048c4bb1f160f92036c01300da1adc34b861d011e2fe4035408f8d061d7a036c6b7011e14d406a86530d6e1874341812d0cd601b403887750da603743ab408f8c3a01b403786830d0a1d12035c683019d01a66c48c6d17f100367898009801201b403787f90ee1002604c83d900260024036806f04a20032009c06d00de004a02dc06d00de187462c40138ff21d22006c06d00de1fe43ba40099b7201a4035800900260294036806f07a639fc037806d096e3d3402d8df31d0a0f846b8806f00da023c04a809101263d4479e8e8709a23534321800c80d301ac0048013014a12dc7a685470ace14cc034814d08b63d546178f3d010a0fec5b840a58a8e1692035c0131e9a36e4202814b014d004e004854700da01c403780130b4a3a22009c0090026159c299811f024215e2009c54700e201ac03785a51c21002606d8db90166004c052839500d601c40378e110012386c66681a2801301c4052806b0026389c05c82571be2036c7128c0b00120254048809300da16041e987990ff61f343f1825f071a03e45ce85d6817301c4052806b0026303c06440b384ae004c052839500e201ac0378e11016a02cc15240a5814a02e2064c25b1f79) (ReplayFast.packedGroup 6 0xf4010807105ea00f64fb8051163a00f45b684e9030601448248eb9011603161f18008811727dc01e8b6d00a20c9458e403d80020df401e8aa303962cf4297897900a2035475c854f011627da01ec03d00e201a4062405180a215ec06b837d16d9035e06b80d903e225e206ccb77068227da06bc0511546098c06b8979042627da06bc9f700a2263c551405180a201c44fb81fd01e6195406b8b6d12f215ac2c5860f0c1217ac80a8651041a15340518b7680a3002c03889f700a2159c59e80eb00260364798897901aa22b45b640eb87b6036602480d7801601c44fb8433162a0d7c12c897903fa2a8c062806916da03362758f0a818b27dc0fe8a5704be1612061c2c3001103062628a9e81731314528409b80c6026a059c4c9001102b621a823e814f25dc76c8b6a813315ac0d28e7a811701645bb405d898a224a01cc4c513e100de31c815f09d6255a017c0fd17a6147a005c00b006e022c02e400b80ba0a1400584a1096600e407d8985005e0a4404c80a7191a326461d8c8701fe076c0a18c21015a0bfc1888c8b1926030c05c40ad8a6a14dc00481cf09e9029e07d85330a6e03040808c5118b6312c1b881db0272029c0598fef0bca0bc40ad82ff0d19026607d800b0526017425085730aea14cc29b8bb317762f9c5ec8bd1026e076c6948099089e0fb204cc2ff06222f545ef80c5017100be0178c468073017401b81850a6600e411981091736328a01cc01302e60684789403780ba002c2508535006e05ec2618099052200e463d8cb7187e329c65f8c9d06ce075a01cc0090a6a05ec00585370b1a12cc00e803305ca00e204cc535006e026202ec05d006e14cc11e8535013305ec651405d8696144c02e81e103be08ba02ec03700ba0f7c04c840d1b4e041c1c44099801214d42ba853719fe2f34183830519e633d416f82a704c100be6158bcc801700bc005803700bb14d40bd80ac801700dc017805d0016022e286851301160a44118408b8a1a144c116405d8a6614d40bd8241194500be29a85330d41002e66981df0a6e066c00e802f00160f7c0778bbf07ae0f7c02e8f130d6e182c1878293086a14dc02480f901b20ecc0808103183501762998013184a040c07f8c3a801714d429984ca801300241ec800b00b9020613184390ada3c942f881970c4a140c06b824c80bb022c02e818107c2002202ec05d01022b8456a85e11391020600484c50102012402e8009013213044e440998012017429984c106c20fe412d894c811f159418b408b8982002202ec08f01160174250800904b6131404081f1013213bc06680cf04fe0cb41154099811607c400484c50102023c2a0805d013235b40db8a788133002426281550102033c27181f101d63e6a047c009035a023c4e785311606017427180f08117022c0408099121201740f4409980120f4c04c40ab83562e7a04cc009098a002402e808102f607a44a2834d0aca38e407083e10301022e262800880bb022c02e808f0132014420b802315b5026620980090ad207b2047c2170011017602e80ab00d2023a02ec08b12a601744e7408f8116002404782171465023e045856b0012085c00489cf037206b2045c099011e022c20980091212266407a81af1ac103d60478009098a020407581450ad6124a04cc009098a020423f8267011e04c40a2816c811f0024262808103fa15ac6e5408b80ba002426280810bb21a1c2f18009098a020421080ce80bb002426283f70101002e1e980098012002c0b1848f00ba0b22005c00b010203d4004808100d6009a005c0090a563c4c35c800b011e168412484e315da033c78986b70cbe182c045825b020a2b5c33080990e95023e0048075091e023c0248009020b005c164400b80123c4c35b848f0a5608ac2df80490c0e002c08c86d481330e9c0e8408f8156002448482f512a50176040809907b60602004c00900ba00044a840098156273402e8951011e29ec08b800904262b2a004c081139a002457284190255023e02e81f112a101764e6853100122b94047805d01aa2bbc20a80271602153c02c408f811e03d60348026811f27340048ae5010213ac0c18417082a2b641e78aee80132734047895101ea020427580ab160a162c305862f03060414024821900110416047895101ea020427581830b16182c31780ab160a00243da8105072605740d841058d5a111c21f40f5811e254429880d5004e012c580854f00920162047c9cd011e2b2c2b4842704b6103c07a812b010103d656586ad083a10a4577408f8f6a11640e14025804a003c2b28b4e804b003c5a7802509822924478800f169e023c5a54025801e2d3c1f080250ca60392012c88f006a054c478800f169e009405580d180c62fd2012c00f09922d3a007c06b004a01f40074025804a14ac03e80491e261adc71885bf00d209f203ec3f300d501de01b818e80d7025c010c1f10042075401080771a3e1c12010c27303e2136c58981f100d6194c010406b84b23d6c042807c8057012463c4001828e07c4015849d01aa01ac000809680d7051c1ab84c503e200ac24e84c70976083407980d101ea273406789dd13d627dc272806a81eb03d45978b0116b234ac5bb40f581aa012406a858b0306182407a810509ca185423c80011481041654584e5157503e62c5812c81cf269c0c688c48057))) (q (q (ReplayFast.packedGroup 6 0x1601580010cf6001401580010096131c00a80090052100c5898010802b0054054402b801e13a400c81011d7e003c2748019020211fc33d858b025a10742a2401989862c4c28c801909761304203800f00e619ec07587290012097404884fd096a03cc7a282c10055006600480730cf6006401680790822004426084bb01b200a4070800f05c60dfc64d40738ace092c394807300fa0a3c6d38b13016101ce03987290f9e0784063846280db042c3bf403786fe0022015cf33018900a601580b7005200dc131802b016e1374067400f801e01b2073c00f01cd00160078004802b003c00a4013801e004a069c00f01a50406007820c81ef003c22b40f5801e18a2079c00f0c7503c6007829a81df003c72e40eb801e3ae2070c00f0f950376007877281b3003c40540d7801e2902066c00f13b903160078a8a8183003c4dd40b9801e27aa05bc00f157502a6007896c812f003c4a04093801e2d72047c00f14250236007892c8113003c4774083801e246201cc00f116900de0078b98805707c400780cf006e18a40158b870072004420a81828057003c01580cf132200dc314842d0cfe162a015c00f04b2033c4c8803700da18a42c5860f0bd604a40bd802b037a01ec04480df011a2cbc0d58082811b003c0499047018a2d62015c00f019e00dc014808f0b163d7c12e81bf002618a42988b870056232406b8b58806f051c014c00f019e208c0fe8037011a01a403680cd00522642046c00f011a2aec06781fd012d00de007808d1576033c0fe8037012f0e1c2c2408d83e2003c0428f010cf62e1c597841d0401021612c807d8866023201bc00f07e62e1c01b8415012d00de0078b87019e00dc0078823040200a4035c00f00d218a201bc00f0826012420a83d50022004c28781530bfd00861e884ca801f003c0a380371e261adc305800f0182162c5048f130d6e182c060858b17d226d2007cf130d6e182c007807d01f1003e00786551e261adc30580d90172003c06e806b04ea008478986b70d721544060852b119216fc00887330726062405480b305b202dc1668539010a0d64224831308fa0384489875501be193c25182f281c33c4c35b86971ce2145c06740dd9e261adc30580c10a5625742df841d055d0366025800e81af086400840c18db61e7a05dc3130812004205cc58b04f902ce218808d0d3e048c1ae40af841e17d437a40a7857e0022036c0b3140e01b414283cb09b9025e008825d0a3501b605780970026281c0fe806d002234bc053409787aa2d3c0368011071a153c04b8b29080e2e3479384350abd025e5038b8d06be05f44c4406d812e00e45598a07084e02e42bd83a908b6143c036810b0afe060c144804902a639d205ccb9100722acc1c58a06812f025c31440b3956607c4057c989171a05f450340a780462d3a04cc38d083603da04bc25b0115023e53482671731002e00582b0811b002c58a408b80160d82041c00b1e3501d600581e280e3002c838406f8016358a02ec00b0af100f60058528803f007400f848c8073002c06e403780161664219825903e205ec2dd4011807a0f840088039119e004401c886900ea00240318037143600f44d8808309822a8201cc03900ea0024037803d07a6012402e8037098a01c459b80b913e20afc0fd84f880e301d401e83d300720ccc26282df00120b040f8817b0aca3ac202ec05d007a00dc1f0886080bb00f4262805d007201d40048045011a224a028c18b001100e60458039007a023c0e94039960e00f42628b1700ea274c00483e103de221201bc03d098a014401e8075007206bc00481d3006e27c44e988bf088a1a3c2fe808b13c20f6405d8223028100de01e8075007206bc0e9800903fa00dc58b808b166e1c0415f84f907c2224a01bc03d00ea00e40d7805103a600242c5860f0bd6111432887d9006e0b0c4de8b0680a300f401c81af04b23ef401e809700ea00242608b6913e60c9458c4039802201d44d88009007a0174434808b01ca07bc060401180a200f40088038807f01241d54011807a00440388051117e02641f584c9007e002403181a70bee17b204cc051007a004403880cf013202fc487409980a2033c01e84c9004600244f0804903ed0146028805d87c200f2028c051007a130402e8099007a022c55e80af0bb22ce2015c3a101c200aa04cc05d007a01bc053802300a2026401a80af899207bc004409980ba054c0ba8098814f029c4b9805d007a0f741e9800903de258a053c48f00a1026601e807100220142045c3d30079017601e838b00e2004402e405180a201be1ec803c80a301440458097013200f4479897300460f840248b3700de224a04cc0b30079025e262803c811725c40008b5e80eb132401e4051807a13140be8b6a807b00f4028807500e2003c079809914a23c4c35b861d0caa25cc4f88b6b035217743684051807a0144107809680eb00f403a803d1e261adc305858b0132022c06b803d00a227c44d8835701aa274c05784e504d5026606b86db0079022e028893701ae00f42bd907709de25d4045826b08d60262045c03d12e20354053897280eb01d42bd837d007a022c78940d78f3e00f2028c03d00a23c4c35b8689004201c46c482f5019d029e78986b70d12123c6c480a70375014601e802106fa0142045c6b70c16162c4f8405193e2) (ReplayFast.packedGroup 6 0x35f46d58d411aca11cc02081370179005617e805080230004008831703a5004600680110002131400982df03e205ec7588d8d0072071a008c001098a004c00682df001e00947588001098a0272007c3e100010036264800180260004007800c8003001400780490f76005c04780b9025a170430d8001071a10e40a7809905761584066400180020964015802d00b9003e06a800103e205ec12c842d0039000600a8001001e001404787bb002e01246ad400f802e016c000c0050002024c05c801501de1372000c01500021eec0078061019a006420b8011087d0066002808f04c6035414c8020801f000406a800f0aa600a200ac0c10002005c00a80d5042a003a00ac0c1001b1eec00b80491d45000600a800d012e039400d80010189003600a80c101ca0aec3dd80170b16183c30985f9001a15b40628049174e0354189800f0d5e00a200ac005002a024c1c580b8802b001415d87bb002e00640478263002a107c799401580b2033402a835d00f6001400a8083011e098c143903b04710006162800080370aec18c4019802e006400f800f01860f5c00b80490035006620d8182800300040074017804e003c27180288027008c00b817b07a6004c1ea800503562e7c12180f10791005e1e883d30031004e026801280133bbc6d880091de9004e21883d3001e004c06f80290902005c07a803d000a39e40148083018202fc047403d84b2005c0bd801d83560172009c06307a60e441e082bb079e004c00784eb042a04b2009c3d3000a003c03184eb07220f0415d83d107aa004c2ab801700ce0b640298069003a337c78f8539082a00ac01e847d157a124200ec2bb080e003c2ab80dd011e14e40608153003a1e6c015862f007a1a2423e849080d305ec0554067800a003c275840700ce023c066841d006e16f433885f3086a10e405d834880cf003c275821480c70f4c00b808303fa0e441e082bb001e3ed4014406181aa003c26c80288043003c01085bd0bd63fec27f849080ab009c02a4059804e003a02ac433001e03dc219802d0826015402c8315005101662168005001e14b420986c70cd210c402c80b9011e1cbc09640598826060a02ac18301990096012845c80130c0c004404f860a0022025c307001100fe03080088073018c0044035857a0022008c447002100b62138010805715a40084027800a0df2003c055000d009624782f6803b098c01084150be214040404015804a00a40698101002a00840a384070b7a17ac0a3800f004602e426186e50011005600e8569002a0042012c1f10182023c012812d04c6344c03b4025804a00440f880c1028e101c047802104c6065a012c0290ad207c40608147080e003c047802104c600742df86c7100a3e6c36c90150626009200ec1b500ee007402440258b12140c21a806d049d005620b8014804300a427384e509c6020c0668357001d007e0028146803b008c0414019800a009a00ac0230171001600f8021098a00144ae84c9003200542e98c6f027d005601084c90012007c262817b0129001600280210992002426280190cf6159c0158015025a00d44de83e901f207f430785eb003a226c47b806301410076328897f11f2026c44e40158056008426484c5003a006433d8567002a092c0f68655082600941f0800904fe01144e8804f13cd0056010802b0cf6131400a83d300490056010867b002a04ec13f4015802a007401580210992002409a890d07d201140a980d0802b14b400e802b004213240048019002a22f445588c107d201140a98351117600b400884150e5602b433e402d8ace00847de839301663ff415d80cf062635bc63686ae802b14b4010801d0056132400485470032005445983e902e6054c1a880db1162105400880b30ba6021a00ac0210a8e19ec00a83f90092107420a821500220aec05988ec8057008433d801d074201242978ff71e65008600c867b02020014034800f08fe00841d080490a8a001400f806a8043001400f8069001e006401584eb004202a2015c01902020014034867b001e11fc2a280210091007e000825b1e72019a00ec01d003e00640808567005600041258655001e031433180ec8057001400e801f01820064080809700d20fdc007401f8ca6001200ec01d003e0494002401f803a19542b3824b0992002400f833104b6022c00880e5071a07b420980190cf600ac4db89ad022a00fa015c02b0b0e3f341f0886a80573e0c333401f803a1954072825b0116004426289b507c21784436401d8992131433d80050ca600745de825d07e200ac32886910c2603e400f8135120d007e1f886510d22184c3478605003d00ae4da893b156207f4074401f8012082c284858707a6039200ec4c5003226dc557847b1569006e0c1812c800b00142a380190ace132428c800b00360f0c2af400b80160bf200dc519000a151c26280a50036096c79c84fc8037001400d84c9001213142b2817b0409006e00284c90056151c26280190ace01d400d82e5003a082400f806e80570f4c00240158b16182480a81fd0145001600c81e7002a0d7c0024015800a0064080802b01ce0054001402b8032040401484830056012c00780f508dd00ae298867b0092153c0158059007100ae0028019020205f4046807f002b021411e40058032040400280cd0112035c6d681130c11)) (q (ReplayFast.packedGroup 4 0x2c0048013038e3ac2004c01f000a0b7c00483bf02e6008401782788017000c012801f062e05ec2d38327036a26f404f81c71b5639b40238e1500ca03ec07f8c951c8d000e012801f002a000c18b800b02f6169c19389bd003e027c023800700a231bc1e3800f192a38ac00b400b804a007c005801305bd002e00c8025000e008c002831700a2002c27980111d5d00560cf819d016a00cc364801480230044016402588660c5c00f802902f61724012802b000a00840018eaf094a009a015cc6f0d520d52008c037002200ac5214011802202ba018c0110c3100be0088030800305ac000402d802207aa015c0110be900a60f68000804f004417340258022369a011c54900010086008827a803b1594000400987d20002003c001099200041f0800107b2001c0098d010012092c1238eb4801300ec75a40078026012474c80211c9600740228eef008600241e38e731df6032c09b80fd0ba231fc2e580e3014e00d40178007003638640ff8c6f1d6a18dc77b81c506d63b74269831a804300040118d01003a00847778013003631bc262813f0049008e6808051004319b41b780010ac61264038401d87ce3a62008c0010aca004200dc4c1000100661ec8000802f015c19a8017007e012c74a8eed1cda3bcc778836d026e076423680c8802f) (ReplayFast.packedGroup 2 0x3a001400d8003001a007c0038d8d0b4e0c5c00082fc800f001c0068050800f007c001800d00261b346c64003801a004c02f8007009e012c00f800300a21b347594003801a000435482fd0b4e3ac2000c003016a00c4000400380360034012801f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28739 : (runProg 6 (evenMask 217) (s28739,get4 s28739 0) p28739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h18 h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s28739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5401 u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2323,Z6056,Z2323,Z2323⟩,⟨Z3525,Z6929,Z3525,Z3525⟩⟩,⟨⟨Z270,Z4848,Z270,Z270⟩,⟨Z1604,Z5600,Z1604,Z1604⟩,⟨(R u57 Z2512 57),(R Z6304 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,(R Z7308 u18 18),Z3760,Z3760⟩⟩,⟨⟨Z551,(R (R Z5189 u84 84) u117 117),Z551,Z551⟩,⟨Z1819,(R Z5703 u117 117),Z1819,Z1819⟩,⟨(R u57 Z2940 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4022,Z7769,Z4022,Z4022⟩⟩,⟨⟨(R Z915 u90 90),(R Z5294 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨Z3231,(R (R Z6786 u68 68) u80 80),Z3231,Z3231⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4715 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1368,(R Z5439 u117 117),Z1368,Z1368⟩,⟨(R u126 Z2377 126),(R Z6110 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3594,Z7016,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z321 71),Z4887,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1675 1),Z5627,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z6356 u18 18),Z2613,Z2613⟩,⟨Z3823,(R (R Z7469 u80 80) u104 104),Z3823,Z3823⟩⟩,⟨⟨(R u78 Z687 78),Z5211,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1898,Z5732,Z1898,Z1898⟩,⟨(R u121 Z2960 121),(R Z6626 u119 119),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4166 u84 84)⟩,⟨⟨(R (R (R (R Z992 u18 18) u24 24) u28 28) u52 52),(R Z5320 u90 90),(R (R (R (R Z992 u18 18) u24 24) u28 28) u52 52),(R (R (R (R Z992 u18 18) u24 24) u28 28) u52 52)⟩,⟨Z2136,(R Z5898 u18 18),Z2136,Z2136⟩,⟨Z3328,(R Z6815 u68 68),Z3328,Z3328⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4772,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5462,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2425,(R (R Z6180 u18 18) u75 75),Z2425,Z2425⟩,⟨Z3647,Z7100,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5083 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1724,Z5653,Z1724,Z1724⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6400 u18 18) u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3864,(R (R Z7547 u18 18) u104 104),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z720 7),Z5245,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,Z5768,Z1931,Z1931⟩,⟨(R u57 Z3029 57),(R (R Z6721 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4248⟩,⟨⟨(R u88 Z1104 88),(R Z5353 u90 90),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2187,(R (R Z5976 u18 18) u68 68),Z2187,Z2187⟩,⟨Z3385,(R (R Z6862 u68 68) u119 119),Z3385,Z3385⟩,Z4528⟩⟩,⟨⟨⟨Z160,Z4805,Z160,Z160⟩,⟨(R u29 Z1555 29),Z5493,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2443,(R Z6238 u18 18),Z2443,Z2443⟩,⟨Z3710,(R (R Z7195 u75 75) u80 80),Z3710,Z3710⟩⟩,⟨⟨Z456,(R Z5133 u84 84),Z456,Z456⟩,⟨Z1760,Z5682,Z1760,Z1760⟩,⟨(R Z2745 u61 61),Z6462,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3895,(R Z7668 u104 104),Z3895,Z3895⟩⟩,⟨⟨(R u65 Z840 65),Z5267,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R Z6749 u68 68) u75 75) u80 80),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4292 u90 90)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),(R Z5374 u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z6012 u68 68) u104 104),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3445,Z6893,Z3445,Z3445⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4667,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5407 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2342,Z6074,Z2342,Z2342⟩,⟨Z3563,(R Z6952 u18 18),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z291 78),(R Z4855 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5604 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6316 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z7337,Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R Z5196 u90 90),(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5710,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),Z6572,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4031,(R Z7803 u104 104),Z4031,Z4031⟩⟩,⟨⟨Z922,Z5301,Z922,Z922⟩,⟨(R Z2055 u56 56),(R Z5849 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6793 u18 18) u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4720 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6124,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R Z7037 u75 75),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z326 71),Z4903,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1692 65),(R Z5634 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R Z6368 u18 18),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3833,(R Z7503 u18 18),Z3833,Z3833⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5217,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨(R u121 Z2964 121),Z6644,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u29 Z1032 29),(R Z5326 u90 90),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2154,(R Z5954 u68 68),Z2154,Z2154⟩,⟨Z3341,(R (R Z6839 u28 28) u68 68),Z3341,Z3341⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4786 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1461 29),Z5467,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2429,(R (R Z6196 u28 28) u75 75),Z2429,Z2429⟩,⟨Z3658,(R Z7130 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z387,(R (R Z5098 u84 84) u117 117),Z387,Z387⟩,⟨Z1735,(R Z5659 u117 117),Z1735,Z1735⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6416,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3874,(R Z7589 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u71 Z745 71),Z5251,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1945,Z5773,Z1945,Z1945⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6731 u68 68) u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u88 Z1114 88),(R Z5358 u90 90),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5984 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3412,(R (R Z6868 u68 68) u119 119),Z3412,Z3412⟩,Z4546⟩⟩,⟨⟨⟨Z194,Z4830,Z194,Z194⟩,⟨(R u29 Z1569 29),(R Z5504 u117 117),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2454,(R Z6254 u28 28),Z2454,Z2454⟩,⟨Z3733,(R (R Z7217 u28 28) u75 75),Z3733,Z3733⟩⟩,⟨⟨(R u78 Z477 78),(R Z5138 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1764,Z5687,Z1764,Z1764⟩,⟨(R u62 Z2789 62),(R Z6474 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3943,(R (R Z7740 u28 28) u119 119),Z3943,Z3943⟩⟩,⟨⟨(R u65 Z849 65),Z5272,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z5823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6757 u68 68) u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u88 Z1210 88),(R (R Z5378 u90 90) u117 117),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u108 Z2284 108),(R (R Z6028 u68 68) u119 119),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3471,Z6898,Z3471,Z3471⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1352,(R (R Z5414 u90 90) u117 117),Z1352,Z1352⟩,⟨Z2347,(R Z6082 u104 104),Z2347,Z2347⟩,⟨Z3569,Z6976,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z308 7),Z4866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u88 Z1637 88),Z5610,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2581 u52 52),(R Z6328 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3783,(R (R (R Z7406 u18 18) u80 80) u104 104),Z3783,Z3783⟩⟩,⟨⟨(R Z621 u14 14),(R Z5201 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5715,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2952 121),Z6592,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4046⟩,⟨⟨Z930,(R Z5308 u117 117),Z930,Z930⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5862,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3261 u119 119) u128 128),(R (R Z6798 u18 18) u68 68),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4758 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1393 u75 75),Z5452,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6144,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3616,(R Z7050 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z330 71),(R Z5062 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2648 116),(R Z6376 u18 18),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3840,(R (R Z7523 u18 18) u28 28),Z3840,Z3840⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5235,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1923 u117 117),(R Z5749 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6664,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4212⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5344 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2161,(R Z5960 u68 68),Z2161,Z2161⟩,⟨Z3355,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3355,Z3355⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4791 u90 90),Z88,Z88⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5482,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u107 Z2433 107),(R Z6206 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3675,(R Z7147 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5123 u84 84) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1746,Z5665,Z1746,Z1746⟩,⟨Z2726,Z6424,Z2726,Z2726⟩,⟨Z3878,(R Z7594 u28 28),Z3878,Z3878⟩⟩,⟨⟨Z768,Z5256,Z768,Z768⟩,⟨Z1959,Z5778,Z1959,Z1959⟩,⟨(R u121 Z3057 121),(R (R Z6738 u28 28) u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4272 u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z5363 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5994 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3424,(R Z6884 u75 75),Z3424,Z3424⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4836,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1588,Z5590,Z1588,Z1588⟩,⟨(R (R Z2475 u44 44) u64 64),Z6268,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3739,(R (R Z7251 u28 28) u75 75),Z3739,Z3739⟩⟩,⟨⟨Z514,(R Z5151 u84 84),Z514,Z514⟩,⟨(R Z1790 u43 43),Z5692,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2837,(R Z6492 u119 119),Z2837,Z2837⟩,⟨(R Z3986 u90 90),(R Z7745 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R Z5828 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),(R Z6767 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),(R Z5391 u90 90),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2297,Z6040,Z2297,Z2297⟩,⟨Z3503,(R Z6911 u75 75),Z3503,Z3503⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4695 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1360,Z5433,Z1360,Z1360⟩,⟨(R u62 Z2356 62),(R Z6098 u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3579,(R (R Z6996 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z317 7),Z4881,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1663 1),Z5615,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),(R (R Z6346 u80 80) u119 119),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3805,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3805,Z3805⟩⟩,⟨⟨(R Z651 u93 93),(R Z5206 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1893,Z5727,Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6606,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5315 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5871 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,(R (R Z6808 u28 28) u68 68),Z3321,Z3321⟩,Z4467⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4764 u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1439,Z5457,Z1439,Z1439⟩,⟨Z2404,(R Z6172 u75 75),Z2404,Z2404⟩,⟨Z3633,(R (R Z7085 u18 18) u28 28),Z3633,Z3633⟩⟩,⟨⟨Z334,(R (R Z5076 u84 84) u90 90),Z334,Z334⟩,⟨Z1706,Z5646,Z1706,Z1706⟩,⟨(R Z2665 u119 119),(R (R Z6384 u18 18) u104 104),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3860,(R Z7532 u18 18),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z713 7),Z5240,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1927,Z5763,Z1927,Z1927⟩,⟨Z3018,(R (R Z6688 u104 104) u119 119),Z3018,Z3018⟩,Z4232⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5348 u90 90) u117 117),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2171,(R Z5968 u68 68),Z2171,Z2171⟩,⟨Z3375,(R Z6853 u68 68),Z3375,Z3375⟩,Z4515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4795 u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5487,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2438 107),(R Z6224 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3694,(R Z7157 u119 119),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z430 65),(R Z5128 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,Z5670,Z1756,Z1756⟩,⟨(R Z2740 u61 61),(R Z6448 u119 119),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3882,(R Z7613 u104 104),Z3882,Z3882⟩⟩,⟨⟨(R Z780 u14 14),Z5261,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5784 u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3071,(R Z6742 u68 68),Z3071,Z3071⟩,(R Z4284 u90 90)⟩,⟨⟨(R u7 Z1148 7),(R Z5368 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6002 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3430,Z6888,Z3430,Z3430⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4843,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1600 u93 93),(R Z5594 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2481 108),(R Z6292 u119 119),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3754,(R (R Z7267 u75 75) u104 104),Z3754,Z3754⟩⟩,⟨⟨(R Z519 u43 43),(R Z5173 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 Z1805 107),Z5697,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2850 u56 56),(R Z6546 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4006,(R Z7756 u28 28),Z4006,Z4006⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5290,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5834 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R (R Z6779 u18 18) u68 68) u80 80),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4324⟩,⟨⟨Z1235,(R Z5396 u90 90),Z1235,Z1235⟩,⟨(R Z2316 u61 61),(R Z6048 u18 18),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3512,Z6923,Z3512,Z3512⟩,Z4646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4655,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5402 u90 90),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2334,(R Z6062 u28 28),Z2334,Z2334⟩,⟨Z3528,(R Z6931 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z287 78),Z4849,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1605 u93 93),Z5601,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2518 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,(R Z7322 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z557,(R Z5192 u84 84),Z557,Z557⟩,⟨Z1822,(R Z5704 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z6558 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4023,(R Z7777 u104 104),Z4023,Z4023⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5296,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2052,(R Z5843 u117 117),Z2052,Z2052⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z6788 u68 68) u80 80) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4716 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1369,Z5441,Z1369,Z1369⟩,⟨(R u126 Z2380 126),(R Z6112 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,(R Z7017 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z322 71),Z4892,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1677 1),Z5630,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2629,(R (R Z6362 u18 18) u28 28),Z2629,Z2629⟩,⟨Z3824,(R Z7489 u18 18),Z3824,Z3824⟩⟩,⟨⟨(R u78 Z695 78),Z5212,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1899,(R Z5734 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z6632,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4170 u84 84)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5321 u90 90),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2141,Z5906,Z2141,Z2141⟩,⟨Z3333,(R (R Z6819 u28 28) u68 68),Z3333,Z3333⟩,Z4482⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1445 u84 84),Z5463,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2426 u43 43),(R Z6184 u75 75),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3649,(R Z7102 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1726,Z5655,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6404,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3866,(R Z7549 u18 18),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z722 7),Z5247,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1935,Z5769,Z1935,Z1935⟩,⟨(R u57 Z3031 57),(R Z6723 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4251⟩,⟨⟨(R u88 Z1105 88),(R Z5355 u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5978 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3386,(R Z6863 u68 68),Z3386,Z3386⟩,Z4535⟩⟩,⟨⟨⟨Z161,(R Z4809 u117 117),Z161,Z161⟩,⟨(R u29 Z1557 29),(R Z5495 u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u107 Z2444 107),(R Z6240 u18 18),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3712,(R (R Z7203 u18 18) u75 75),Z3712,Z3712⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5134 u84 84) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1761,(R Z5683 u117 117),Z1761,Z1761⟩,⟨(R u62 Z2777 62),Z6464,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3915,(R Z7733 u28 28),Z3915,Z3915⟩⟩,⟨⟨(R u65 Z843 65),Z5269,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z5819 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R (R Z6750 u18 18) u68 68) u75 75),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R Z4295 u90 90)⟩,⟨⟨(R u71 Z1167 71),(R Z5375 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2279 108),(R Z6018 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3446,Z6894,Z3446,Z3446⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4668,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R Z5408 u90 90) u117 117),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2344,Z6077,Z2344,Z2344⟩,⟨Z3564,(R (R Z6954 u18 18) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z293 78),Z4857,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5606,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6318 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R Z7378 u104 104),Z3778,Z3778⟩⟩,⟨⟨Z599,(R Z5197 u90 90),Z599,Z599⟩,⟨(R u108 Z1846 108),Z5711,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6576,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4034 u117 117),(R Z7809 u104 104),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩,⟨⟨Z924,Z5302,Z924,Z924⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R Z6794 u18 18) u68 68),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4731,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1390 u75 75),Z5447,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2388 126),(R Z6130 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R (R Z7043 u28 28) u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5057 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),(R Z6370 u18 18),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3835,(R Z7504 u18 18),Z3835,Z3835⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5218 u117 117),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1920 u117 117),Z5742,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6652 u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4196⟩,⟨⟨(R u29 Z1038 29),(R Z5340 u90 90),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z2157 u44 44),(R Z5956 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3351,(R (R Z6840 u28 28) u68 68),Z3351,Z3351⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4787 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1464 29),(R Z5469 u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2430,(R Z6198 u75 75),Z2430,Z2430⟩,⟨Z3663,(R (R Z7132 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z389 1),(R Z5101 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1738,Z5661,Z1738,Z1738⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6418,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3875,(R Z7590 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z746 71),Z5252,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1950,Z5774,Z1950,Z1950⟩,⟨(R u121 Z3048 121),(R Z6732 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u88 Z1116 88),(R (R Z5359 u90 90) u117 117),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z5989 u28 28) u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3413,(R (R Z6869 u68 68) u104 104),Z3413,Z3413⟩,Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1578,(R Z5505 u117 117),Z1578,Z1578⟩,⟨Z2458,(R Z6256 u28 28),Z2458,Z2458⟩,⟨Z3735,(R (R Z7248 u28 28) u75 75),Z3735,Z3735⟩⟩,⟨⟨(R u78 Z479 78),(R Z5142 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1765,Z5688,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z6476 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3947,(R Z7741 u28 28),Z3947,Z3947⟩⟩,⟨⟨(R u65 Z851 65),(R Z5273 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5824 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),(R (R (R Z6759 u68 68) u75 75) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u120 (R u88 Z1212 88) 120),(R Z5380 u90 90),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R u108 Z2287 108),Z6030,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3472,(R Z6900 u119 119),Z3472,Z3472⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4687,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1355,(R Z5417 u90 90),Z1355,Z1355⟩,⟨Z2348,(R Z6084 u104 104),Z2348,Z2348⟩,⟨Z3570,(R Z6992 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z309 7),Z4877,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u88 Z1643 88),Z5611,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z6330 u80 80) u104 104),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3792,(R (R Z7413 u28 28) u80 80),Z3792,Z3792⟩⟩,⟨⟨(R u78 Z626 78),(R Z5202 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z6600 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z935,(R Z5309 u117 117),Z935,Z935⟩,⟨(R u121 Z2115 121),(R Z5864 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,(R (R Z6799 u18 18) u68 68),Z3317,Z3317⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4760 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1426,Z5453,Z1426,Z1426⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6148,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3619,(R (R Z7072 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z331 71),(R Z5063 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),(R Z6378 u18 18),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3854,(R (R Z7524 u18 18) u28 28),Z3854,Z3854⟩⟩,⟨⟨Z705,Z5236,Z705,Z705⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6672 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4216⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5345 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2162 u44 44),(R (R Z5962 u68 68) u75 75),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3359,(R (R Z6845 u28 28) u68 68),Z3359,Z3359⟩,Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4792 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5483,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u107 Z2434 107),(R Z6208 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3689,Z7152,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z418 65),(R Z5125 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1750,Z5666,Z1750,Z1750⟩,⟨Z2729,Z6428,Z2729,Z2729⟩,⟨Z3879,(R (R Z7596 u28 28) u119 119),Z3879,Z3879⟩⟩,⟨⟨Z777,Z5257,Z777,Z777⟩,⟨Z1968,(R Z5779 u117 117),Z1968,Z1968⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6739 u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4275 u90 90)⟩,⟨⟨(R u7 Z1143 7),(R Z5365 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5996 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3425,Z6885,Z3425,Z3425⟩,Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4838,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1589,Z5591,Z1589,Z1589⟩,⟨(R (R Z2477 u44 44) u64 64),Z6272,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3741,(R (R (R Z7252 u28 28) u75 75) u104 104),Z3741,Z3741⟩⟩,⟨⟨(R Z515 u43 43),(R Z5166 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1791 u43 43),Z5693,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2842,(R Z6538 u28 28),Z2842,Z2842⟩,⟨(R Z3988 u90 90),(R (R Z7747 u28 28) u119 119),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩,⟨⟨Z859,Z5286,Z859,Z859⟩,⟨(R u7 Z1997 7),Z5830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),(R (R Z6769 u28 28) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u120 (R u88 Z1224 88) 120),(R Z5392 u90 90),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2304,(R Z6042 u80 80),Z2304,Z2304⟩,⟨Z3505,(R (R Z6912 u75 75) u104 104),Z3505,Z3505⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4702,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1361,Z5435,Z1361,Z1361⟩,⟨(R u62 Z2360 62),(R Z6102 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3589,Z7003,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z318 71),Z4883,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1666 1),Z5616,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),(R (R Z6348 u80 80) u119 119),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3806,(R (R (R Z7452 u28 28) u80 80) u119 119),Z3806,Z3806⟩⟩,⟨⟨(R u78 Z683 78),(R Z5207 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1894,(R Z5728 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R Z6609 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4146 u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5316 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5882,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,(R Z6810 u68 68),Z3322,Z3322⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4766 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5458,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2409,(R (R Z6174 u75 75) u80 80),Z2409,Z2409⟩,⟨Z3642,(R Z7088 u18 18),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5077 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,(R Z5648 u117 117),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6390 u18 18),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3861,(R Z7539 u18 18),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z714 7),Z5241,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1928,(R Z5764 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z6708 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4235⟩,⟨⟨(R (R Z1101 u18 18) u30 30),(R Z5350 u90 90),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u108 Z2173 108),(R (R Z5970 u68 68) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3376,(R Z6857 u68 68),Z3376,Z3376⟩,Z4516⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4797 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5488,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2439 107),(R (R Z6230 u75 75) u119 119),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3696,(R Z7158 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z431 65),(R Z5130 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,Z5671,Z1757,Z1757⟩,⟨(R Z2741 u61 61),(R Z6454 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3883,(R Z7646 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R Z782 u14 14),Z5262,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1975 u118 118),(R Z5785 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6743 u68 68) u104 104),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6004 u68 68),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3433,Z6889,Z3433,Z3433⟩,Z4571⟩⟩,⟨⟨⟨Z247,Z4844,Z247,Z247⟩,⟨(R Z1601 u93 93),Z5596,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z6294 u18 18) u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3756,(R (R Z7273 u75 75) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z546,(R (R Z5174 u84 84) u117 117),Z546,Z546⟩,⟨(R u107 Z1808 107),(R Z5698 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2933 57),(R Z6548 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4010,(R (R Z7760 u28 28) u104 104),Z4010,Z4010⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5291,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5837,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3211,(R (R Z6780 u68 68) u80 80),Z3211,Z3211⟩,Z4328⟩,⟨⟨(R u57 Z1239 57),(R Z5397 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2318 u61 61),Z6050,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3517,Z6925,Z3517,Z3517⟩,Z4647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4660 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1276 121),(R (R Z5404 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z6068,Z2336,Z2336⟩,⟨Z3531,(R Z6939 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z288 78),Z4851,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1606,Z5602,Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,Z7335,Z3763,Z3763⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5193 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1825,Z5707,Z1825,Z1825⟩,⟨(R u57 Z2945 57),(R Z6560 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4026,(R Z7798 u104 104),Z4026,Z4026⟩⟩,⟨⟨Z917,Z5297,Z917,Z917⟩,⟨(R Z2053 u56 56),Z5845,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6790 u68 68) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4351⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4718 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1372,Z5443,Z1372,Z1372⟩,⟨(R u126 Z2382 126),(R Z6114 u18 18),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,Z7024,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z324 71),(R Z4899 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1678 1),Z5632,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,(R (R Z6364 u18 18) u28 28),Z2632,Z2632⟩,⟨Z3825,(R (R Z7491 u18 18) u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u78 Z696 78),Z5214,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R Z6634 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5323 u90 90) u117 117),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z2143,Z5918,Z2143,Z2143⟩,⟨Z3337,(R Z6821 u68 68),Z3337,Z3337⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5465,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),(R Z6188 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3651,(R Z7128 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5086 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1729,Z5657,Z1729,Z1729⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6410 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3868,(R (R Z7552 u18 18) u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z723 7),Z5248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1936,(R Z5770 u117 117),Z1936,Z1936⟩,⟨(R u57 Z3033 57),(R Z6725 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4255 u90 90)⟩,⟨⟨Z1108,(R Z5356 u90 90),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5980 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3388,(R (R Z6864 u68 68) u104 104),Z3388,Z3388⟩,Z4536⟩⟩,⟨⟨⟨Z162,Z4811,Z162,Z162⟩,⟨Z1560,(R Z5499 u117 117),Z1560,Z1560⟩,⟨(R u107 Z2446 107),Z6244,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3713,(R (R Z7208 u18 18) u75 75),Z3713,Z3713⟩⟩,⟨⟨(R u78 Z467 78),(R Z5136 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1762,Z5685,Z1762,Z1762⟩,⟨(R u62 Z2780 62),Z6468,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3931,(R Z7735 u28 28),Z3931,Z3931⟩⟩,⟨⟨(R u65 Z845 65),Z5270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4296 u90 90)⟩,⟨⟨(R u71 Z1169 71),(R Z5376 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2280 108),(R Z6020 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3469,Z6895,Z3469,Z3469⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5410 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨Z3566,(R Z6961 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z296,Z4860,Z296,Z296⟩,⟨Z1633,Z5607,Z1633,Z1633⟩,⟨(R Z2556 u117 117),(R Z6322 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,(R (R Z7399 u18 18) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u29 Z615 29),(R Z5198 u90 90),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u116 Z1847 116),Z5712,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4042⟩,⟨⟨Z926,Z5305,Z926,Z926⟩,⟨(R u57 Z2089 57),(R Z5858 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R (R Z6796 u18 18) u28 28) u68 68),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4752 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1391 u75 75),Z5448,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6132 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3614,(R Z7046 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z328 71),(R Z5060 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1695 65),Z5637,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),(R Z6372 u18 18),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3837,(R Z7506 u18 18),Z3837,Z3837⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5220,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1921 u117 117),Z5745,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6654 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4206⟩,⟨⟨Z1046,(R Z5341 u90 90),Z1046,Z1046⟩,⟨(R Z2159 u44 44),(R Z5957 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3352,(R (R Z6841 u28 28) u68 68),Z3352,Z3352⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4788 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5471,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2431,(R Z6200 u75 75),Z2431,Z2431⟩,⟨Z3666,Z7145,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z392 1),(R Z5115 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1743,Z5662,Z1743,Z1743⟩,⟨Z2722,Z6420,Z2722,Z2722⟩,⟨Z3876,(R Z7591 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u71 Z751 71),Z5253,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1955,(R Z5775 u117 117),Z1955,Z1955⟩,⟨(R u121 Z3055 121),(R (R Z6733 u68 68) u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4267 u90 90)⟩,⟨⟨(R Z1127 u118 118),(R Z5361 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z5990 u28 28) u68 68),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3415,(R (R Z6875 u68 68) u104 104),Z3415,Z3415⟩,Z4551⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4832,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1585,Z5508,Z1585,Z1585⟩,⟨Z2463,Z6260,Z2463,Z2463⟩,⟨Z3737,(R (R Z7249 u28 28) u75 75),Z3737,Z3737⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5144 u84 84) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1787 u43 43),(R Z5689 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2792 62),Z6484,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3955,(R Z7742 u28 28),Z3955,Z3955⟩⟩,⟨⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z5826,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6761 u68 68) u75 75),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u120 (R u88 Z1217 88) 120),(R Z5381 u90 90),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u108 Z2294 108),Z6032,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3473,(R Z6901 u75 75),Z3473,Z3473⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,Z5431,Z1358,Z1358⟩,⟨(R u62 Z2351 62),Z6090,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3572,(R Z6993 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z310 7),Z4878,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5612,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z6332 u80 80) u104 104),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3801,(R (R Z7445 u28 28) u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u78 Z629 78),(R Z5203 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1879,Z5725,Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6602,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4130 u84 84)⟩,⟨⟨Z943,Z5312,Z943,Z943⟩,⟨(R u121 Z2117 121),(R Z5865 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R (R (R Z6801 u18 18) u68 68) u104 104),Z3319,Z3319⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4762 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1427,Z5454,Z1427,Z1427⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨Z3620,(R Z7075 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z332 71),(R Z5071 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1703 65),(R Z5643 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6380 u18 18),Z2655,Z2655⟩,⟨Z3858,(R (R (R Z7526 u18 18) u28 28) u104 104),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z707 7),Z5237,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,Z5761,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6680 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4224⟩,⟨⟨Z1076,(R Z5346 u90 90),Z1076,Z1076⟩,⟨(R u108 Z2164 108),(R (R Z5964 u68 68) u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3372,(R (R (R Z6847 u28 28) u68 68) u119 119),Z3372,Z3372⟩,Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4793 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5484 u117 117),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2435,(R Z6212 u75 75),Z2435,Z2435⟩,⟨Z3690,(R Z7153 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z421 65),(R Z5126 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1752,Z5667,Z1752,Z1752⟩,⟨Z2731,(R Z6432 u104 104),Z2731,Z2731⟩,⟨Z3880,Z7605,Z3880,Z3880⟩⟩,⟨⟨Z778,Z5258,Z778,Z778⟩,⟨(R (R Z1971 u104 104) u118 118),Z5781,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3059 121),(R Z6740 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4276 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z5366 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5998 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3427,(R Z6886 u80 80),Z3427,Z3427⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4839,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1597,Z5592,Z1597,Z1597⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6276 u104 104),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3750,(R Z7265 u75 75),Z3750,Z3750⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5168 u84 84) u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u107 Z1799 107),(R Z5694 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2848 u56 56),(R Z6542 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3990,(R (R Z7749 u28 28) u104 104),Z3990,Z3990⟩⟩,⟨⟨Z897,Z5287,Z897,Z897⟩,⟨(R u71 Z2016 71),Z5831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z6771 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5393 u90 90) u117 117),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2310,(R Z6044 u80 80),Z2310,Z2310⟩,⟨Z3509,(R Z6917 u80 80),Z3509,Z3509⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1363 u28 28),Z5436,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2362 62),(R Z6104 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3591,Z7009,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z319 71),Z4884,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1672 1),Z5625,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),(R Z6350 u18 18),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3809,(R Z7461 u80 80),Z3809,Z3809⟩⟩,⟨⟨(R u78 Z684 78),Z5209,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1895,Z5730,Z1895,Z1895⟩,⟨(R u121 Z2958 121),(R Z6610 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5317 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5890,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,(R Z6811 u68 68),Z3323,Z3323⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4768 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5459,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2411,(R (R Z6176 u75 75) u80 80),Z2411,Z2411⟩,⟨Z3644,(R (R Z7090 u18 18) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5078 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1714,(R Z5649 u117 117),Z1714,Z1714⟩,⟨(R u116 Z2694 116),(R Z6392 u18 18),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3862,(R (R Z7541 u18 18) u104 104),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z716 7),Z5242,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1929,Z5766,Z1929,Z1929⟩,⟨(R u57 Z3020 57),(R Z6713 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4236⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z5351 u90 90),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R u108 Z2175 108),(R (R Z5972 u68 68) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3382,(R (R Z6858 u68 68) u104 104),Z3382,Z3382⟩,Z4523⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4798 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1553,(R Z5490 u117 117),Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R (R Z6232 u75 75) u119 119),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3707,(R (R Z7166 u104 104) u119 119),Z3707,Z3707⟩⟩,⟨⟨(R Z436 u75 75),(R Z5131 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨(R Z2743 u61 61),(R Z6456 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3885,(R (R Z7647 u28 28) u104 104),Z3885,Z3885⟩⟩,⟨⟨Z783,(R Z5264 u117 117),Z783,Z783⟩,⟨(R (R Z1976 u104 104) u118 118),Z5788,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6745 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),(R Z5371 u90 90),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6008 u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3441,(R Z6891 u28 28),Z3441,Z3441⟩,Z4572⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4845 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1602 u93 93),Z5597,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2507,(R (R Z6296 u18 18) u80 80),Z2507,Z2507⟩,⟨Z3757,(R (R Z7278 u75 75) u104 104),Z3757,Z3757⟩⟩,⟨⟨Z547,(R Z5176 u84 84),Z547,Z547⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R u57 Z2936 57),(R (R Z6549 u28 28) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4018,(R (R (R Z7762 u28 28) u104 104) u119 119),Z4018,Z4018⟩⟩,⟨⟨(R Z913 u84 84),Z5292,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2035,(R Z5839 u117 117),Z2035,Z2035⟩,⟨Z3228,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3228,Z3228⟩,Z4332⟩,⟨⟨(R u57 (R u29 Z1242 29) 57),(R Z5398 u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2319 u61 61),Z6052,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3519,Z6926,Z3519,Z3519⟩,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4666,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 Z1277 121),(R Z5406 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z6070,Z2339,Z2339⟩,⟨Z3534,(R Z6950 u18 18),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z290 78),Z4853,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5603,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6314 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,Z7336,Z3775,Z3775⟩⟩,⟨⟨(R u108 Z588 108),(R Z5195 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1831,Z5709,Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R (R Z6568 u28 28) u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4030,(R Z7802 u119 119),Z4030,Z4030⟩⟩,⟨⟨Z919,(R Z5299 u117 117),Z919,Z919⟩,⟨(R Z2054 u56 56),(R Z5848 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z6792 u68 68) u80 80) u119 119),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4719 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1388 u75 75),Z5444,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6120,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3610,(R Z7026 u119 119),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z325 71),(R Z4900 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1689 65),Z5633,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,(R Z6366 u18 18),Z2633,Z2633⟩,⟨Z3830,(R Z7494 u18 18),Z3830,Z3830⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5216,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1918 u117 117),(R Z5739 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6636 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R (R (R Z996 u18 18) u24 24) u28 28) u52 52),(R Z5325 u90 90),(R (R (R (R Z996 u18 18) u24 24) u28 28) u52 52),(R (R (R (R Z996 u18 18) u24 24) u28 28) u52 52)⟩,⟨Z2145,Z5942,Z2145,Z2145⟩,⟨Z3339,(R (R Z6824 u68 68) u104 104),Z3339,Z3339⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4784 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1459 29),Z5466,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u107 Z2428 107),(R (R Z6194 u28 28) u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3656,(R Z7129 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5089 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1734,Z5658,Z1734,Z1734⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6412 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3873,(R Z7588 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u7 Z725 7),Z5250,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,Z5772,Z1937,Z1937⟩,⟨(R u121 Z3045 121),(R (R Z6726 u68 68) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4262 u90 90)⟩,⟨⟨(R u88 Z1113 88),(R Z5357 u90 90),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5982 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3390,(R Z6866 u68 68),Z3390,Z3390⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨Z163,Z4826,Z163,Z163⟩,⟨(R u29 Z1566 29),Z5502,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2451,Z6248,Z2451,Z2451⟩,⟨Z3715,(R (R (R Z7210 u18 18) u75 75) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u78 Z473 78),(R Z5137 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1763,Z5686,Z1763,Z1763⟩,⟨(R u62 Z2781 62),Z6472,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3935,(R (R Z7736 u28 28) u104 104),Z3935,Z3935⟩⟩,⟨⟨(R u65 Z847 65),Z5271,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),Z5822,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6756 u68 68) u75 75),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨(R u71 Z1172 71),(R Z5377 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2281 108),(R (R Z6026 u68 68) u119 119),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3470,(R Z6896 u104 104),Z3470,Z3470⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4679 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1341,(R (R Z5413 u90 90) u117 117),Z1341,Z1341⟩,⟨Z2346,Z6080,Z2346,Z2346⟩,⟨Z3568,Z6965,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z302 7),Z4862,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u88 Z1634 88),Z5609,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2560,(R Z6324 u80 80),Z2560,Z2560⟩,⟨Z3782,(R (R Z7404 u18 18) u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u29 Z618 29),(R Z5200 u90 90),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5713 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2951 121),(R Z6584 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4044⟩,⟨⟨Z928,Z5306,Z928,Z928⟩,⟨(R u57 Z2093 57),(R Z5859 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3260 u128 128),(R (R Z6797 u18 18) u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4756 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1392 u75 75),(R Z5450 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2391 126),Z6136,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,(R (R Z7048 u75 75) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z329 71),(R Z5061 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),(R Z6374 u18 18),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3839,(R (R Z7522 u18 18) u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u78 Z703 78),Z5221,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1922 u117 117),(R Z5748 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6656 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4208⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5342 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2160 u44 44),(R Z5958 u68 68),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3353,(R (R Z6842 u28 28) u68 68),Z3353,Z3353⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4789 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5481,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u107 Z2432 107),(R Z6204 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3668,Z7146,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z398 1),(R Z5119 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1744,Z5664,Z1744,Z1744⟩,⟨Z2723,Z6422,Z2723,Z2723⟩,⟨Z3877,(R (R Z7592 u28 28) u104 104),Z3877,Z3877⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5254 u117 117),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6735 u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4271 u90 90)⟩,⟨⟨Z1129,(R Z5362 u90 90),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5992 u28 28) u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3422,(R (R (R Z6877 u68 68) u104 104) u119 119),Z3422,Z3422⟩,Z4552⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1586,Z5588,Z1586,Z1586⟩,⟨Z2469,Z6264,Z2469,Z2469⟩,⟨Z3738,(R (R Z7250 u28 28) u75 75),Z3738,Z3738⟩⟩,⟨⟨(R Z490 u90 90),(R Z5146 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨Z2836,(R Z6490 u119 119),Z2836,Z2836⟩,⟨(R Z3978 u84 84),(R (R Z7743 u28 28) u104 104),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R u65 Z854 65),Z5276,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z5827,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),(R (R Z6764 u68 68) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u88 Z1222 88),(R Z5390 u90 90),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2295,(R Z6036 u75 75),Z2295,Z2295⟩,⟨Z3501,(R Z6909 u75 75),Z3501,Z3501⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1359,Z5432,Z1359,Z1359⟩,⟨(R u62 Z2354 62),Z6092,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3575,(R Z6995 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z315 7),(R Z4879 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1659,(R Z5613 u117 117),Z1659,Z1659⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6340 u80 80),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3803,(R (R Z7446 u28 28) u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5204 u90 90) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1885,Z5726,Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z6604,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4137 u84 84)⟩,⟨⟨Z958,(R Z5314 u90 90),Z958,Z958⟩,⟨(R u121 Z2119 121),Z5868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R (R Z6803 u18 18) u68 68),Z3320,Z3320⟩,Z4464⟩⟩,⟨⟨⟨Z35,(R Z4763 u84 84),Z35,Z35⟩,⟨Z1430,Z5456,Z1430,Z1430⟩,⟨Z2403,(R Z6168 u119 119),Z2403,Z2403⟩,⟨Z3632,(R Z7083 u18 18),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z333 71),(R Z5072 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R (R Z6382 u18 18) u104 104),Z2659,Z2659⟩,⟨Z3859,(R (R (R Z7530 u18 18) u28 28) u119 119),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z710 7),Z5239,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1926,Z5762,Z1926,Z1926⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6686 u104 104) u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4228⟩,⟨⟨Z1086,(R Z5347 u90 90),Z1086,Z1086⟩,⟨(R u108 Z2166 108),(R Z5966 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3373,(R Z6848 u68 68),Z3373,Z3373⟩,Z4510⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4794 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1541 126),Z5486,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2437,(R (R Z6216 u75 75) u104 104),Z2437,Z2437⟩,⟨Z3691,Z7155,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z422 65),(R Z5127 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1755,(R Z5668 u117 117),Z1755,Z1755⟩,⟨Z2735,Z6440,Z2735,Z2735⟩,⟨Z3881,(R Z7607 u104 104),Z3881,Z3881⟩⟩,⟨⟨(R Z779 u14 14),Z5260,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1972 u104 104),Z5782,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6741 u68 68),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z1146 7),(R Z5367 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6000 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3428,(R Z6887 u18 18),Z3428,Z3428⟩,Z4567⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4842,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1598,Z5593,Z1598,Z1598⟩,⟨(R (R Z2480 u44 44) u64 64),Z6284,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3753,(R Z7266 u75 75),Z3753,Z3753⟩⟩,⟨⟨(R Z518 u43 43),(R Z5172 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u107 Z1802 107),Z5696,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2849 u56 56),(R Z6544 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4002,(R (R Z7754 u28 28) u104 104),Z4002,Z4002⟩⟩,⟨⟨Z909,(R Z5288 u117 117),Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z5833 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R Z6772 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4322⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),(R Z5395 u90 90),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2313,(R Z6046 u18 18),Z2313,Z2313⟩,⟨Z3510,Z6920,Z3510,Z3510⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1364 u28 28),Z5438,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2365 62),Z6108,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,(R Z7011 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z320 71),(R Z4885 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1674 1),Z5626,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2611 u118 118),(R Z6352 u18 18),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3821,(R (R Z7463 u80 80) u104 104),Z3821,Z3821⟩⟩,⟨⟨(R u78 Z686 78),Z5210,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1897,Z5731,Z1897,Z1897⟩,⟨(R u121 Z2959 121),(R Z6612 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5319 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2128 121),(R Z5894 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,(R (R Z6813 u68 68) u104 104),Z3324,Z3324⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4771,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1443 u90 90),(R Z5460 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2423 u43 43),(R (R Z6178 u18 18) u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3645,(R Z7097 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5080 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1723,Z5652,Z1723,Z1723⟩,⟨(R u116 Z2695 116),(R (R Z6398 u18 18) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3863,(R Z7546 u18 18),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z719 7),(R Z5243 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1930,Z5767,Z1930,Z1930⟩,⟨(R u57 Z3022 57),(R Z6715 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u88 Z1103 88),(R Z5352 u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u108 Z2177 108),(R (R Z5974 u18 18) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3384,(R Z6860 u68 68),Z3384,Z3384⟩,Z4524⟩⟩,⟨⟨⟨Z158,Z4801,Z158,Z158⟩,⟨(R u29 Z1554 29),Z5492,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2441,(R Z6236 u80 80),Z2441,Z2441⟩,⟨Z3708,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3708,Z3708⟩⟩,⟨⟨Z440,(R Z5132 u84 84),Z440,Z440⟩,⟨Z1759,Z5681,Z1759,Z1759⟩,⟨(R Z2744 u61 61),Z6460,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3886,(R Z7649 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6747 u68 68) u119 119),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),(R Z5372 u90 90),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z6010 u68 68) u104 104),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3443,Z6892,Z3443,Z3443⟩,Z4583⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4847,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1603 u93 93),Z5598,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2509 57),(R Z6300 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,(R Z7295 u80 80),Z3759,Z3759⟩⟩,⟨⟨Z548,(R (R Z5188 u84 84) u117 117),Z548,Z548⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4019,(R (R Z7767 u28 28) u119 119),Z4019,Z4019⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5293,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2041,Z5841,Z2041,Z2041⟩,⟨Z3229,(R (R Z6785 u68 68) u80 80),Z3229,Z3229⟩,Z4340⟩,⟨⟨(R u57 Z1244 57),(R (R Z5399 u90 90) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2320 u61 61),Z6054,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3524,(R Z6927 u104 104),Z3524,Z3524⟩,Z4652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28739 ok28739)
