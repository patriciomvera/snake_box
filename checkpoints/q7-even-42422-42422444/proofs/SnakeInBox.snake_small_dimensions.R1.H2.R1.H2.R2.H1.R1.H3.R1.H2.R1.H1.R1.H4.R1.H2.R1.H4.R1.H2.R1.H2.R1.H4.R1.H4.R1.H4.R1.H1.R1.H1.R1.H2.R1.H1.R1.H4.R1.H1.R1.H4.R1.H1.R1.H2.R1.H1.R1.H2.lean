import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s23669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150566931048665137180) (lf 90117) (lf 90117)) (node (lf 35737416605737) (lf 1035937878343729216) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869853) (lf 7969903241739952013320) (lf 6241869853) (lf 6241869853)) (lf 3375389)) (node (node (lf 3422740499) (lf 125351037075496) (lf 3422740499) (lf 3422740499)) (node (lf 1581121) (lf 1117009263874179148) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 8781370837496880168982) (lf 125909316706469) (lf 125909316706469)) (lf 3490133)) (node (node (lf 972878685320429704) (lf 963864884029259820) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 44535388921925) (lf 1117018059967381604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 1071957877793341482) (lf 16175194343) (lf 16175194343)) (lf 123151745089547)) (node (node (lf 11611185315) (lf 8855419040162426601526) (lf 11611185315) (lf 11611185315)) (node (lf 6376071255) (lf 1130500273828397082) (lf 6376071255) (lf 6376071255)) (lf 2056411) (lf 136347495776267))) (node (node (node (lf 1597603) (lf 981879282806915112) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 8855401031261475225664) (lf 1466531) (lf 1466531)) (node (lf 6510338139) (lf 7231799293808627335180) (lf 6510338139) (lf 6510338139)) (lf 3195179)) (node (node (lf 10182981046450943836164) (lf 1008926169741606952) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 1117024657037197388) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 8781532967083465801750) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163)) (node (node (lf 18143888236557) (lf 1080958476085968940) (lf 18143888236557) (lf 18143888236557)) (node (lf 7449731147) (lf 1130491476527284232) (lf 7449731147) (lf 7449731147)) (node (lf 141303419117745) (lf 936856486981271620) (lf 141303419117745) (lf 141303419117745)) (lf 119852807700491)) (node (node (lf 26940786663461) (lf 981890277923356730) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526963769429) (lf 1130496976098770982) (lf 66526963769429) (lf 66526963769429)) (lf 17249018081) (lf 7084324429206577840156))) (node (node (node (lf 13221601413) (lf 105557411708968) (lf 13221601413) (lf 13221601413)) (node (lf 100617327796375) (lf 9150666030031676768320) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600517664) (lf 7453232280287582666764) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309887)) (node (node (lf 152835740327954) (lf 1117019159478976552) (lf 152835740327954) (lf 152835740327954)) (node (lf 125907571875973) (lf 8855419057754612645974) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621357445350457384) (lf 7674611234566125731872) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3285391)) (node (node (lf 720662262378037388) (lf 7822284278442500816950) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5839167571) (lf 1130491476795719692) (lf 5839167571) (lf 5839167571)) (lf 2023651) (lf 125357748158475)) (node (node (lf 11544125602) (lf 123151745384506) (lf 11544125602) (lf 11544125602)) (node (lf 15101272277) (lf 1130517867491098672) (lf 15101272277) (lf 15101272277)) (lf 3260681) (lf 85769020981276))) (node (node (node (lf 1155085) (lf 1035933474257109032) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 1080987069293920352) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191840) (lf 6493929535256949604372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342663)) (node (node (lf 12416376969) (lf 1026915279751823404) (lf 12416376969) (lf 12416376969)) (node (lf 118761216090308) (lf 8855464095949909688410) (lf 118761216090308) (lf 118761216090308)) (node (lf 7584194661) (lf 1071957877390688292) (lf 7584194661) (lf 7584194661)) (lf 3391869)) (node (node (lf 1335331) (lf 1117002670965456950) (lf 1335331) (lf 1335331)) (node (lf 48933972254741) (lf 1130514567077117972) (lf 48933972254741) (lf 48933972254741)) (lf 974951) (lf 1026940568519524363)) (node (node (lf 130303739125925) (lf 1080987063388209210) (lf 130303739125925) (lf 130303739125925)) (node (lf 12765561280206010400794) (lf 1130534362313244752) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178773) (lf 1026906483658948636)))) (node (node (node (node (lf 155659) (lf 8855464061865049227292) (lf 155659) (lf 155659)) (node (lf 1369129474381414440) (lf 981890277923455040) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241820749) (lf 6051198665889813790732) (lf 6241820749) (lf 6241820749)) (lf 3178785)) (node (node (lf 82814444134824463330082835) (lf 136347495530536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288670369) (lf 1117012562409111628) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062975421309026468) (lf 8781415873493153955862) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277145)) (node (node (lf 10404224881745549475850) (lf 1035922479140929580) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 44535388872717) (lf 9150666050922397696102) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 936849889374634032) (lf 62129856946257) (lf 62129856946257)) (lf 864785690750451723)) (node (node (lf 15369347237) (lf 1026920777712959542) (lf 15369347237) (lf 15369347237)) (node (lf 103367511432038939215151126) (lf 1130534358689366042) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105595) (lf 85765799608348))) (node (node (node (lf 2483101701) (lf 864791188308672552) (lf 2483101701) (lf 2483101701)) (node (lf 12416606373) (lf 8486484164185122619456) (lf 12416606373) (lf 12416606373)) (node (lf 123710025195735) (lf 6125012663782550487052) (lf 123710025195735) (lf 123710025195735)) (lf 3506477)) (node (node (lf 14295408787) (lf 1117012562409111592) (lf 14295408787) (lf 14295408787)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 828753601236353050) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795)) (node (node (lf 33537319477261) (lf 100060658876470) (lf 33537319477261) (lf 33537319477261)) (node (lf 62128917192783) (lf 1130500272620437512) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107209818288) (lf 999913478834339920) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 136347495383051)) (node (node (lf 3288670247) (lf 105560230330426) (lf 3288670247) (lf 3288670247)) (node (lf 123709622509781) (lf 1130514568285077542) (lf 123709622509781) (lf 123709622509781)) (lf 17248821441) (lf 8855211860285916020764))) (node (node (node (lf 1122313) (lf 119852807700520) (lf 1122313) (lf 1122313)) (node (lf 1107986675685277846) (lf 13422641228) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025212113) (lf 8191120057635816423436) (lf 123710025212113) (lf 123710025212113)) (lf 3506497)) (node (node (lf 12282159251) (lf 819749694074175532) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276495052932) (lf 9150593984532266614870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076801099) (lf 972878685319921696) (lf 61030076801099) (lf 61030076801099)) (lf 3457393)) (node (node (lf 990879889489035404) (lf 8412580088802280210486) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5839151123) (lf 792710508083281932) (lf 5839151123) (lf 5839151123)) (lf 2056403) (lf 126450682920971)) (node (node (lf 24741897609229) (lf 1080980466318344250) (lf 24741897609229) (lf 24741897609229)) (node (lf 136904298930377) (lf 138002266783818) (lf 136904298930377) (lf 136904298930377)) (lf 3195149) (lf 864776897476165660))) (node (node (node (lf 9887797112474035109892) (lf 116561655005224) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11584825526706189451290) (lf 1117018065336205412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 14563942549) (lf 864785691555921964) (lf 14563942549) (lf 14563942549)) (node (lf 118761216090248) (lf 1080983764853407834) (lf 118761216090248) (lf 118761216090248)) (node (lf 7315693613) (lf 8781442903887011250214) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 3422904355) (lf 1026920777310109750) (lf 3422904355) (lf 3422904355)) (node (lf 102762974726248130400518164) (lf 1130494776001740822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130775) (lf 1117012562409111563)) (node (node (lf 130303739076749) (lf 1117018059967332410) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610245066955) (lf 6125057697579801018376) (lf 122610245066955) (lf 122610245066955)) (lf 3326229) (lf 7896161312436369653788)))) (node (node (node (node (lf 548883) (lf 1116978477548781596) (lf 548883) (lf 548883)) (node (lf 16174686381) (lf 1116998268757835840) (lf 16174686381) (lf 16174686381)) (node (lf 14832853205) (lf 828743704692031500) (lf 14832853205) (lf 14832853205)) (lf 3227941)) (node (node (lf 10403111059) (lf 1035944469373550632) (lf 10403111059) (lf 10403111059)) (node (lf 140750441808032) (lf 125351439925324) (lf 140750441808032) (lf 140750441808032)) (node (lf 7449927719) (lf 7969786155846221561878) (lf 7449927719) (lf 7449927719)) (lf 3440987)) (node (node (lf 120407060603027) (lf 954857686116761644) (lf 120407060603027) (lf 120407060603027)) (node (lf 100344827939107644646129676) (lf 138000118751274) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194641) (lf 7969903263730184568880) (lf 7584194641) (lf 7584194641)) (lf 864791188308672523)) (node (node (lf 56628540153895) (lf 9150620988537844842550) (lf 56628540153895) (lf 56628540153895)) (node (lf 9076798002144061571222) (lf 138001058627616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105565) (lf 981870486713860124))) (node (node (node (lf 4630683653) (lf 963870381587218472) (lf 4630683653) (lf 4630683653)) (node (lf 101167016476820) (lf 8486529200181396406336) (lf 101167016476820) (lf 101167016476820)) (node (lf 15034212566) (lf 7231817308207136849932) (lf 15034212566) (lf 15034212566)) (lf 3260721)) (node (node (lf 1286293) (lf 1080987063388209192) (lf 1286293) (lf 1286293)) (node (lf 11953868503918561476612) (lf 9150593983432754987092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8121098343) (lf 828759098794573850) (lf 8121098343) (lf 8121098343)) (lf 3309929)) (node (node (lf 85837127663781805736230924) (lf 1008906378532044854) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1513271053890756686) (lf 1130522262853320712) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 958547) (lf 7969930299621600002122) (lf 958547) (lf 958547)) (lf 981890277923356683)) (node (node (lf 2751766537) (lf 117661166649402) (lf 2751766537) (lf 2751766537)) (node (lf 123709622509769) (lf 1130500274902138922) (lf 123709622509769) (lf 123709622509769)) (lf 3252619) (lf 819740899189112860))) (node (node (node (lf 145138219294724) (lf 131948912001064) (lf 145138219294724) (lf 145138219294724)) (node (lf 1515703) (lf 1035944475950366804) (lf 1515703) (lf 1515703)) (node (lf 123710025113761) (lf 972878683977744396) (lf 123710025113761) (lf 123710025113761)) (lf 3227973)) (node (node (lf 117659959222418) (lf 8043600165833586163756) (lf 117659959222418) (lf 117659959222418)) (node (lf 179227241070658) (lf 8855473100950141190230) (lf 179227241070658) (lf 179227241070658)) (node (lf 13355938164705535279146) (lf 8781587015776552484896) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375481)) (node (node (lf 158336117121052) (lf 9150449851752004452406) (lf 158336117121052) (lf 158336117121052)) (node (lf 14295916691) (lf 1130517865075179532) (lf 14295916691) (lf 14295916691)) (lf 1728691) (lf 1026937269984591883)) (node (node (lf 90673421238059478307651620) (lf 1008926169741606970) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9150593986187843240136) (lf 1130514570298343492) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3326221) (lf 954873082634993692))) (node (node (node (lf 11543879812) (lf 125357748158504) (lf 11543879812) (lf 11543879812)) (node (lf 4362575917) (lf 131954818023530) (lf 4362575917) (lf 4362575917)) (node (lf 15369789635) (lf 7969930269934786052116) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 12416458889) (lf 8855301941074556616748) (lf 12416458889) (lf 12416458889)) (node (lf 58829979607107) (lf 8855464099248444571744) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 972878685722574886) (lf 15906676909) (lf 15906676909)) (lf 3408255)) (node (node (lf 12013838499) (lf 8265096208204882935862) (lf 12013838499) (lf 12013838499)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871) (lf 1035953265466703883)) (node (node (lf 1062946280693858444) (lf 131948912394298) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9224371956933029675210) (lf 6494001586253917896712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335429) (lf 864785690750451752) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 8855392024062220468288) (lf 3959873587) (lf 3959873587)) (node (lf 14832803997) (lf 7969660049559096819724) (lf 14832803997) (lf 14832803997)) (lf 3260711)) (node (node (lf 14161240211) (lf 1026938369496236072) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 1080990361923141708) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 972878684648833046) (lf 65428391780391) (lf 65428391780391)) (lf 3162463)) (node (node (lf 119857237680274) (lf 9150566939844758159404) (lf 119857237680274) (lf 119857237680274)) (node (lf 6376005711) (lf 1130480481410842632) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363537) (lf 8781587024572645507120) (lf 141303419363537) (lf 141303419363537)) (lf 105557411708939)) (node (node (lf 1324114369164140578) (lf 109964048203834) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1777753) (lf 1130534359092019232) (lf 1777753) (lf 1777753)) (lf 974943) (lf 85769020833820))) (node (node (node (lf 11074084997) (lf 1035927976698888232) (lf 11074084997) (lf 11074084997)) (node (lf 3691405351) (lf 8855473088855513284672) (lf 3691405351) (lf 3691405351)) (node (lf 53332690018337) (lf 7453205258689818394636) (lf 53332690018337) (lf 53332690018337)) (lf 3473723)) (node (node (lf 1745045) (lf 1080989262411497512) (lf 1745045) (lf 1745045)) (node (lf 125907571876035) (lf 8855473099850629562452) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584129065) (lf 1071957876719599642) (lf 7584129065) (lf 7584129065)) (lf 3441003)) (node (node (lf 121506572230797) (lf 1080963973643714614) (lf 121506572230797) (lf 121506572230797)) (node (lf 16107839688) (lf 1130484879725854732) (lf 16107839688) (lf 16107839688)) (node (lf 811091) (lf 8781623070961850581072) (lf 811091) (lf 811091)) (lf 105560230330379)) (node (node (lf 10994520700901422022666) (lf 131954818023482) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14564384969) (lf 1130525563669954602) (lf 14564384969) (lf 14564384969)) (lf 3482023) (lf 864776894657544220))) (node (node (node (lf 106507) (lf 954868679756480552) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 1035945575461994582) (lf 16711622839) (lf 16711622839)) (node (lf 141302345441489) (lf 8191264172823892541452) (lf 141302345441489) (lf 141302345441489)) (lf 3211591)) (node (node (lf 14563860629) (lf 9150404810258172526636) (lf 14563860629) (lf 14563860629)) (node (lf 119311039013061) (lf 8412724223781565628506) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584194667) (lf 828753601907441700) (lf 7584194667) (lf 7584194667)) (lf 3506553)) (node (node (lf 15100813469) (lf 1026930678417883190) (lf 15100813469) (lf 15100813469)) (node (lf 14698569923) (lf 1130488178797658132) (lf 14698569923) (lf 14698569923)) (lf 958549) (lf 1117009263874179083)) (node (node (lf 97318390292645) (lf 1080983764853276730) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033349713947) (lf 1130525565817438282) (lf 50033349713947) (lf 50033349713947)) (lf 3260687) (lf 1117002669220626460))) (node (node (node (lf 1204243) (lf 136352864600104) (lf 1204243) (lf 1204243)) (node (lf 532539) (lf 1008922871206674508) (lf 532539) (lf 532539)) (node (lf 1876069) (lf 828750302432985110) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 828750302433935496) (lf 109962706370604) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14631395522) (lf 9150666047623862812768) (lf 14631395522) (lf 14631395522)) (node (lf 7584211047) (lf 8781559997477323096102) (lf 7584211047) (lf 7584211047)) (lf 1035913683047514123)) (node (node (lf 15235113123) (lf 8855401025763917086774) (lf 15235113123) (lf 15235113123)) (node (lf 990909030104334484) (lf 1130491477735243802) (lf 990909030104334484) (lf 990909030104334484)) (lf 140754200477880) (lf 126450951569419)) (node (node (lf 1400999) (lf 954873085050912832) (lf 1400999) (lf 1400999)) (node (lf 1810525) (lf 828759097586614280) (lf 1810525) (lf 1810525)) (lf 3195163) (lf 8265123215508996046876))))) (node (node (node (node (node (lf 155653) (lf 8412724189696705167388) (lf 155653) (lf 155653)) (node (lf 62125695672361) (lf 1080973874617516096) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510321749) (lf 5534689831825006821388) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 5570224147) (lf 126450682921000) (lf 5570224147) (lf 5570224147)) (node (lf 4362575921) (lf 1008926169741606988) (lf 4362575921) (lf 4362575921)) (node (lf 129757741859012) (lf 828753600967917590) (lf 129757741859012) (lf 129757741859012)) (lf 3490135)) (node (node (lf 972878685320413320) (lf 981879282807177260) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 44535388921869) (lf 9150666049822886068324) (lf 44535388921869) (lf 44535388921869)) (node (lf 16108085478) (lf 7969903260431649685546) (lf 16108085478) (lf 16108085478)) (lf 126450682626059)) (node (node (lf 125905692565667) (lf 9150566945342316298294) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232775720983) (lf 138001058578458) (lf 52232775720983) (lf 52232775720983)) (lf 893021) (lf 1117024657037197323))) (node (node (node (lf 106663500726404) (lf 94565113888808) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466515) (lf 9150548936441364922432) (lf 1466515) (lf 1466515)) (node (lf 6510338135) (lf 7453160222693544607756) (lf 6510338135) (lf 6510338135)) (lf 3309867)) (node (node (lf 1243039678052057092) (lf 1026940568519524392) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 14161584323) (lf 8855401042256591503444) (lf 14161584323) (lf 14161584323)) (node (lf 130857387704486) (lf 8781587010278994346006) (lf 130857387704486) (lf 130857387704486)) (lf 3408225)) (node (node (lf 15944730714125) (lf 1116987273641803820) (lf 15944730714125) (lf 15944730714125)) (node (lf 778319) (lf 1130493675550572552) (lf 778319) (lf 778319)) (node (lf 1153054011731837136) (lf 936859785516154954) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 126450682773515)) (node (node (lf 22542605918217) (lf 1008911876090232890) (lf 22542605918217) (lf 22542605918217)) (node (lf 1549291054346977364) (lf 1130500274633703462) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 17249018049) (lf 8043555121041219354652))) (node (node (node (lf 11074183301) (lf 13422247976) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 116561655005260) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738600452128) (lf 8191102043237306908684) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3350935)) (node (node (lf 152837887811602) (lf 131948912394280) (lf 152837887811602) (lf 152837887811602)) (node (lf 125908377182341) (lf 9150566962934502342742) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361844068057128) (lf 7674638256163890004000) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3309935)) (node (node (lf 990879889489084564) (lf 7896071254737473241142) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6107603027) (lf 1130493675819008012) (lf 6107603027) (lf 6107603027)) (lf 2023635) (lf 126457259802635)) (node (node (lf 1417261) (lf 126450682921018) (lf 1417261) (lf 1417261)) (node (lf 136903762026697) (lf 1130522265537675312) (lf 136903762026697) (lf 136903762026697)) (lf 3293449) (lf 1080949679992553500))) (node (node (node (lf 42333143932933) (lf 1080969471201902632) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094124059) (lf 1117015866312949856) (lf 4094124059) (lf 4094124059)) (node (lf 9445746397716005126304) (lf 7231799298206673846292) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162443)) (node (node (lf 14563860617) (lf 94565114003500) (lf 14563860617) (lf 14563860617)) (node (lf 972891882211803272) (lf 9150612001129799385178) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584194637) (lf 828755801064947750) (lf 7584194637) (lf 7584194637)) (lf 3416479)) (node (node (lf 2617548835) (lf 954863182198439990) (lf 2617548835) (lf 2617548835)) (node (lf 102762974726248130400632900) (lf 1130525562193559572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974935) (lf 1035947767908483083)) (node (node (lf 130303739125901) (lf 1117015860944044090) (lf 130303739125901) (lf 130303739125901)) (node (lf 12765570287405265141786) (lf 1130534363252768862) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195157) (lf 1035913683047907356)))) (node (node (node (node (lf 286731) (lf 9150611967044938924060) (lf 286731) (lf 286731)) (node (lf 1369155862660481064) (lf 1008911876090331200) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 6241820701) (lf 6124985642184786214924) (lf 6241820701) (lf 6241820701)) (lf 3211553)) (node (node (lf 10134659219) (lf 963886874261880872) (lf 10134659219) (lf 10134659219)) (node (lf 106115221553312) (lf 1026943867054456908) (lf 106115221553312) (lf 106115221553312)) (node (lf 129757741613220) (lf 828759098526138390) (lf 129757741613220) (lf 129757741613220)) (lf 3342681)) (node (node (lf 10404368996933625331722) (lf 94565114150956) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 59928551661581) (lf 1117024657037197418) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211025) (lf 972878686393663536) (lf 7584211025) (lf 7584211025)) (lf 1035922479140667403)) (node (node (lf 125905692565637) (lf 8855464076158700388406) (lf 125905692565637) (lf 125905692565637)) (node (lf 122610110881943) (lf 1130494776672829472) (lf 122610110881943) (lf 122610110881943)) (lf 2056429) (lf 109961632088092))) (node (node (node (lf 4630585349) (lf 109963377033256) (lf 4630585349) (lf 4630585349)) (node (lf 12013838485) (lf 8855419045659984740416) (lf 12013838485) (lf 12013838485)) (node (lf 123160269373654) (lf 6272586616372495335436) (lf 123160269373654) (lf 123160269373654)) (lf 3522861)) (node (node (lf 10537312403) (lf 1026943867054456872) (lf 10537312403) (lf 10537312403)) (node (lf 1017928978064244931) (lf 8412724220483030745172) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7584145509) (lf 7453250302382673575962) (lf 7584145509) (lf 7584145509)) (lf 3424613)) (node (node (lf 85837127663781805736280084) (lf 954863182198292534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 62128917192781) (lf 138001058430984) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731607728) (lf 1071971072872398928) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 105558217064459)) (node (node (lf 2751782921) (lf 1080969471201902650) (lf 2751782921) (lf 2751782921)) (node (lf 119311441764553) (lf 1130517866820010022) (lf 119311441764553) (lf 119311441764553)) (lf 3162371) (lf 9150359765465805717532))) (node (node (node (lf 145138219294724) (lf 123151745237032) (lf 145138219294724) (lf 145138219294724)) (node (lf 1107986675685179542) (lf 136352864600140) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025179345) (lf 7453277316283856453644) (lf 123710025179345) (lf 123710025179345)) (lf 3522881)) (node (node (lf 14429642899) (lf 7084369473998944649260) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276696404100) (lf 8486529212276024311894) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030076604459) (lf 1071957877122252832) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)) (node (node (lf 1318945) (lf 8486367065097252634678) (lf 1318945) (lf 1318945)) (node (lf 14430150867) (lf 1130500272888872972) (lf 14430150867) (lf 14430150867)) (lf 2056371) (lf 7114162187)) (node (node (lf 26941055082509) (lf 1117009263874179130) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272265) (lf 138002669437008) (lf 15101272265) (lf 15101272265)) (lf 3244301) (lf 8855301932278463594524))) (node (node (node (lf 9887797121270128132100) (lf 117661166649384) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575931) (lf 126457259835494) (lf 4362575931) (lf 4362575931)) (node (lf 7181475939) (lf 7674611227969055965204) (lf 7181475939) (lf 7181475939)) (lf 3391821)) (node (node (lf 12416360585) (lf 8043645201829859950636) (lf 12416360585) (lf 12416360585)) (node (lf 1663051) (lf 1117012562409242714) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 882806693175001126) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 6644129827) (lf 1035927976699068470) (lf 6644129827) (lf 6644129827)) (node (lf 117112149942421) (lf 1130496975025029142) (lf 117112149942421) (lf 117112149942421)) (lf 16712130743) (lf 1035951066443415563)) (node (node (lf 1062946280693907620) (lf 126450951569466) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (lf 3162391) (lf 8265096193911231774748)))) (node (node (node (node (lf 548899) (lf 9150666010240467468316) (lf 548899) (lf 548899)) (node (lf 16174817457) (lf 8265096213702441074752) (lf 16174817457) (lf 16174817457)) (node (lf 14832853149) (lf 7231790286609372577804) (lf 14832853149) (lf 14832853149)) (lf 3162407)) (node (node (lf 12013723795) (lf 1080980466318344232) (lf 12013723795) (lf 12013723795)) (node (lf 1153027619828400288) (lf 1080989262411497548) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 843815) (lf 8781442895090918227990) (lf 843815) (lf 843815)) (lf 3473755)) (node (node (lf 10470252690) (lf 9150539918246993887276) (lf 10470252690) (lf 10470252690)) (node (lf 100344827939109294114897932) (lf 138002266234954) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7583965233) (lf 8781560002974881234992) (lf 7583965233) (lf 7583965233)) (lf 1008906378532012043)) (node (node (lf 1324087979945549858) (lf 1080963973644107830) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1108004270019068054) (lf 1130514567882424352) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1941725) (lf 1008892084880736284))) (node (node (node (lf 4630814725) (lf 981884780365135912) (lf 4630814725) (lf 4630814725)) (node (lf 11946721428) (lf 8855464081656258527296) (lf 11946721428) (lf 11946721428)) (node (lf 14967062742) (lf 7453178237092054122508) (lf 14967062742) (lf 14967062742)) (lf 3309873)) (node (node (lf 14295474325) (lf 1117015860944044072) (lf 14295474325) (lf 14295474325)) (node (lf 11953940561512599404548) (lf 8486529211176512684116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584145449) (lf 7674638252865355120666) (lf 7584145449) (lf 7584145449)) (lf 3342697)) (node (node (lf 88521223397525) (lf 1026920777309962294) (lf 88521223397525) (lf 88521223397525)) (node (lf 132506252353737) (lf 1130525561388253192) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 8781587038866296668234) (lf 958515) (lf 958515)) (lf 1008911876090232843)) (node (node (lf 3288670217) (lf 123158724870202) (lf 3288670217) (lf 3288670217)) (node (lf 136904298930391) (lf 138001058709546) (lf 136904298930391) (lf 136904298930391)) (lf 3285391) (lf 8043600157037493141532))) (node (node (node (lf 17717067785) (lf 136347495383080) (lf 17717067785) (lf 17717067785)) (node (lf 16711622839) (lf 1080980472224153684) (lf 16711622839) (lf 16711622839)) (node (lf 123709890961617) (lf 1071957875780075532) (lf 123709890961617) (lf 123709890961617)) (lf 3260741)) (node (node (lf 10805764245) (lf 8264961094718503436332) (lf 10805764245) (lf 10805764245)) (node (lf 179227241136194) (lf 9150621006130030886998) (lf 179227241136194) (lf 179227241136194)) (node (lf 13355929156955920744490) (lf 8191327234213792120864) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408249)) (node (node (lf 1297089473536073756) (lf 954873084379824182) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 14698602707) (lf 1130525561656688652) (lf 14698602707) (lf 14698602707)) (lf 1126035161941164210) (lf 1035944469373550603)) (node (node (lf 90673421238059478307651596) (lf 1026940568519524410) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794139) (lf 1130534361507938372) (lf 1794139) (lf 1794139)) (lf 3162383) (lf 1008916278163537948))) (node (node (node (lf 11544002701) (lf 126457259802664) (lf 11544002701) (lf 11544002701)) (node (lf 4362575901) (lf 136352864600170) (lf 4362575901) (lf 4362575901)) (node (lf 15369789603) (lf 8781587009179482718228) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 14563942537) (lf 9150449846254446313516) (lf 14563942537) (lf 14563942537)) (node (lf 99739700883462732043010058) (lf 9150612004428334268512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 999900283486847014) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 15235063971) (lf 8855392018564662329398) (lf 15235063971) (lf 15235063971)) (node (lf 990910679573217476) (lf 1130517865746268182) (lf 990910679573217476) (lf 990910679573217476)) (lf 2039929) (lf 125351439925259)) (node (node (lf 1450155) (lf 136347495776314) (lf 1450155) (lf 1450155)) (node (lf 9224371956933029609626) (lf 828753600028393480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293463) (lf 8043744272225569259548)))) (node (node (node (node (lf 1597573) (lf 109962705862696) (lf 1597573) (lf 1597573)) (node (lf 3959840803) (lf 9150539929242110165056) (lf 3959840803) (lf 3959840803)) (node (lf 1008927827197329564) (lf 8191020978444014092300) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 1035945568885194792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 1117019159478976588) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1071957876451164182) (lf 7449927719) (lf 7449927719)) (lf 3211615)) (node (node (lf 14631002258) (lf 1026915280154820652) (lf 14631002258) (lf 14631002258)) (node (lf 7449747535) (lf 1130484879457419272) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 8191327243009885143088) (lf 141303419363505) (lf 141303419363505)) (lf 13422247947)) (node (node (lf 127005875298467) (lf 105558217064506) (lf 127005875298467) (lf 127005875298467)) (node (lf 53332287348821) (lf 1130496975964553252) (lf 53332287348821) (lf 53332287348821)) (lf 909407) (lf 1080949679992406044))) (node (node (node (lf 13221568645) (lf 100062672109608) (lf 13221568645) (lf 13221568645)) (node (lf 3691307031) (lf 9150620994035402981440) (lf 3691307031) (lf 3691307031)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (lf 3506491)) (node (node (lf 10537312389) (lf 1117018059967332392) (lf 10537312389) (lf 10537312389)) (node (lf 125908377182403) (lf 1117009263874359380) (lf 125908377182403) (lf 125908377182403)) (node (lf 8120999977) (lf 7969930273233320935450) (lf 8120999977) (lf 8120999977)) (lf 3457387)) (node (node (lf 88521223348365) (lf 1116992771199549494) (lf 88521223348365) (lf 88521223348365)) (node (lf 16107962577) (lf 1130485979237498892) (lf 16107962577) (lf 16107962577)) (node (lf 679987) (lf 8781650092559614853200) (lf 679987) (lf 679987)) (lf 1080969471201902603)) (node (node (lf 10994736873683535806474) (lf 136352864600122) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16711885015) (lf 1130534359763107882) (lf 16711885015) (lf 16711885015)) (lf 3178761) (lf 85767007715356))) (node (node (node (lf 221195) (lf 963875879145439272) (lf 221195) (lf 221195)) (node (lf 1581241) (lf 1117010368754810966) (lf 1581241) (lf 1581241)) (node (lf 123709622460577) (lf 8781559983183671934988) (lf 123709622460577) (lf 123709622460577)) (lf 3227975)) (node (node (lf 10805764233) (lf 864785690750566444) (lf 10805764233) (lf 10805764233)) (node (lf 114912455598217) (lf 8855446081551400173658) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742821) (lf 8781397866791225835556) (lf 7315742821) (lf 7315742821)) (lf 3187075)) (node (node (lf 123708011454621) (lf 1035937877672640566) (lf 123708011454621) (lf 123708011454621)) (node (lf 14698569875) (lf 1130491477332590612) (lf 14698569875) (lf 14698569875)) (lf 991351) (lf 1035945568885194763)) (node (node (lf 97318390292621) (lf 1117012562409111610) (lf 97318390292621) (lf 97318390292621)) (node (lf 12765570287955625001034) (lf 1130534361910591562) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293455) (lf 954848888547278876))) (node (node (node (lf 1543675923) (lf 116553870311464) (lf 1543675923) (lf 1543675923)) (node (lf 532535) (lf 1026937269984591948) (lf 532535) (lf 532535)) (node (lf 7315693637) (lf 7231844335302459260950) (lf 7315693637) (lf 7315693637)) (lf 3375445)) (node (node (lf 972865490509791368) (lf 1080973873275338796) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1663170) (lf 8855473108646722584676) (lf 1663170) (lf 1663170)) (node (lf 7584211023) (lf 8191327237512327004198) (lf 7584211023) (lf 7584211023)) (lf 1080949679992307723)) (node (node (lf 1351717) (lf 8265123229802647207990) (lf 1351717) (lf 1351717)) (node (lf 990910679573102740) (lf 1130493676758532122) (lf 990910679573102740) (lf 990910679573102740)) (lf 1153058410315055288) (lf 1080990361923141643)) (node (node (lf 1958059) (lf 963880284305670208) (lf 1958059) (lf 1958059)) (node (lf 6510321755) (lf 8191147077034557440008) (lf 6510321755) (lf 6510321755)) (lf 3244315) (lf 8412697168098940895260))))) (node (node (node (node (node (lf 286725) (lf 8855446047466539712540) (lf 286725) (lf 286725)) (node (lf 62126769446957) (lf 1117002671636545600) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510321741) (lf 5682263784414951669772) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 3422773267) (lf 7114162216) (lf 3422773267) (lf 3422773267)) (node (lf 4362477601) (lf 1026940568519524428) (lf 4362477601) (lf 4362477601)) (node (lf 129757741858980) (lf 7674611229068567592982) (lf 129757741858980) (lf 129757741858980)) (lf 3178841)) (node (node (lf 1269787) (lf 1008900880974053420) (lf 1269787) (lf 1269787)) (node (lf 42336231399437) (lf 1080990361923174502) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 8781587021274110623786) (lf 1974385) (lf 1974385)) (lf 136347495235595)) (node (node (lf 15369281699) (lf 8412724203990356328502) (lf 15369281699) (lf 15369281699)) (node (lf 5973401623) (lf 1130514567479771162) (lf 5973401623) (lf 5973401623)) (lf 892989) (lf 774704900767809564))) (node (node (node (lf 872488965) (lf 1116987273641295912) (lf 872488965) (lf 872488965)) (node (lf 12282388643) (lf 8265123235300205346880) (lf 12282388643) (lf 12282388643)) (node (lf 6376087639) (lf 8781325796003048243212) (lf 6376087639) (lf 6376087639)) (lf 3375405)) (node (node (lf 1243039678521843716) (lf 1035947767908483112) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 135255434215590) (lf 8781623039076013375510) (lf 135255434215590) (lf 135255434215590)) (lf 3440993)) (node (node (lf 51129237069837) (lf 9150666019036560490540) (lf 51129237069837) (lf 51129237069837)) (node (lf 909391) (lf 1130494775062216712) (lf 909391) (lf 909391)) (node (lf 1153054011731837104) (lf 972888582535184458) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7114014731)) (node (node (lf 2751782949) (lf 1026926274868150330) (lf 2751782949) (lf 2751782949)) (node (lf 1549304248486510676) (lf 101166210785318) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 17248952545) (lf 8412490002516081475612))) (node (node (node (lf 13221666949) (lf 116553870164008) (lf 13221666949) (lf 13221666949)) (node (lf 828762948696850582) (lf 123158724870220) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12986944727638820388896) (lf 828755799320117260) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408193)) (node (node (lf 152837888065559) (lf 136347495776296) (lf 152837888065559) (lf 152837888065559)) (node (lf 1026937276696404162) (lf 1008923971389489238) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030211084363) (lf 8781442900588476366880) (lf 61030211084363) (lf 61030211084363)) (lf 3342703)) (node (node (lf 990879889489084556) (lf 8043645207327418089526) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6107619411) (lf 1130494775330652172) (lf 6107619411) (lf 6107619411)) (lf 2023603) (lf 119852807847947)) (node (node (lf 26941055131685) (lf 136347495530554) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368585) (lf 1130525564072607792) (lf 14564368585) (lf 14564368585)) (lf 3326217) (lf 1116978477548388380))) (node (node (node (lf 42334217805837) (lf 1116998268757737512) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840795) (lf 1035953272043389028) (lf 3959840795) (lf 3959840795)) (node (lf 9445746397715736690848) (lf 7674521155976508391444) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195211)) (node (node (lf 14564139159) (lf 1080958476085575724) (lf 14564139159) (lf 14564139159)) (node (lf 114362699776136) (lf 1035947768177016922) (lf 114362699776136) (lf 114362699776136)) (node (lf 7584194605) (lf 828759099599880230) (lf 7584194605) (lf 7584194605)) (lf 3441021)) (node (node (lf 2885984291) (lf 981884780365316150) (lf 2885984291) (lf 2885984291)) (node (lf 102762974726248130400632852) (lf 1130534358286712852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798679) (lf 119853881704459)) (node (node (lf 97318390243469) (lf 1035953265466703930) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610379350219) (lf 5460866824533992112136) (lf 122610379350219) (lf 122610379350219)) (lf 3227925) (lf 1080949679992700956)))) (node (node (node (node (lf 548875) (lf 8855473069064303984668) (lf 548875) (lf 548875)) (node (lf 1369155863667154988) (lf 105560230428736) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 10403094675) (lf 1008922871206674472) (lf 10403094675) (lf 10403094675)) (node (lf 140750441873584) (lf 1080987063388209228) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892455) (lf 7231916392896497319958) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 10404369013426366930954) (lf 1080958476085723180) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 100344827939109294114947140) (lf 137998105485324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210993) (lf 1071957878195994672) (lf 7584210993) (lf 7584210993)) (lf 1116987273641295883)) (node (node (lf 15369281669) (lf 9150611981338590085174) (lf 15369281669) (lf 15369281669)) (node (lf 1108007568621101266) (lf 1130496975696117792) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2056413) (lf 85767007567900))) (node (node (node (lf 1409392645) (lf 100060658843688) (lf 1409392645) (lf 1409392645)) (node (lf 12349489316) (lf 9150566950839874437184) (lf 12349489316) (lf 12349489316)) (node (lf 123160269373654) (lf 6493947545257412608012) (lf 123160269373654) (lf 123160269373654)) (lf 3178801)) (node (node (lf 117108525670547) (lf 1035951066443415592) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 7674611231267590848538) (lf 8121016421) (lf 8121016421)) (lf 3457381)) (node (node (lf 85837127663781805736280076) (lf 963870381587251254) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1513262256791076940) (lf 1130514566271811592) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1153054011597390000) (lf 999917876880851032) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 954868679756480523)) (node (node (lf 26940786647049) (lf 1116998268757737530) (lf 26940786647049) (lf 26940786647049)) (node (lf 136903762043093) (lf 1130525563401519142) (lf 136903762043093) (lf 136903762043093)) (lf 3187075) (lf 819740897981153308))) (node (node (node (lf 17716813828) (lf 125351036928040) (lf 17716813828) (lf 17716813828)) (node (lf 1107986125593821334) (lf 963886881912307796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025179297) (lf 909828289194442764) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 14429905047) (lf 900819992575393836) (lf 14429905047) (lf 14429905047)) (node (lf 6912925763) (lf 8855464093750886432854) (lf 6912925763) (lf 6912925763)) (node (lf 13355938164705535475786) (lf 7969903254934091546656) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359091)) (node (node (lf 53330676293661) (lf 864791191127326774) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698586323) (lf 101164465954828) (lf 14698586323) (lf 14698586323)) (lf 1859795) (lf 136347495530507)) (node (node (lf 59926672416805) (lf 1080981565829988410) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711950553) (lf 138003608961118) (lf 16711950553) (lf 16711950553)) (lf 3260685) (lf 9150449837458353291292))) (node (node (node (lf 94568470126724) (lf 119860189937704) (lf 94568470126724) (lf 94568470126724)) (node (lf 4094124077) (lf 1080990367828803686) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 7674638249566820237332) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 14563844233) (lf 8412580083304722071596) (lf 14563844233) (lf 14563844233)) (node (lf 58829979623499) (lf 9150666044325327929434) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 909828290939273254) (lf 16175177957) (lf 16175177957)) (lf 3359103)) (node (node (lf 11208532131) (lf 1080963973643862070) (lf 11208532131) (lf 11208532131)) (node (lf 121510599237829) (lf 1130500273559961622) (lf 121510599237829) (lf 121510599237829)) (lf 16577781975) (lf 1080987063388209163)) (node (node (lf 1062946280693907596) (lf 1080990361923141690) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (lf 3211543) (lf 8412670146501176623132)))) (node (node (node (node (lf 9518817198302440800260) (lf 819749693805658152) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 132504104607917) (lf 8412670166292385923136) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305045) (lf 7453151215494289850380) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 14161207443) (lf 1117009263874179112) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1117018059967332428) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 909828289865531414) (lf 61029808365607) (lf 61029808365607)) (lf 3490139)) (node (node (lf 119857237680274) (lf 8043744281021662281772) (lf 119857237680274) (lf 119857237680274)) (node (lf 5436465227) (lf 138003608412254) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510795824) (lf 7969930285327948841008) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1035927976698888203)) (node (node (lf 1324114368224616482) (lf 1116992771199942710) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1108007568621101206) (lf 1130522264463933472) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 140754267504860) (lf 1026906483658653724))) (node (node (node (lf 9463472261) (lf 1008906378532012072) (lf 9463472261) (lf 9463472261)) (node (lf 12349374612) (lf 9150611986836148224064) (lf 12349374612) (lf 12349374612)) (node (lf 1843297) (lf 8191048000041778364428) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 1220741) (lf 1035953265466703912) (lf 1220741) (lf 1220741)) (node (lf 11953940565910645915652) (lf 8855464092651374805076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121016361) (lf 909828290133966874) (lf 8121016361) (lf 8121016361)) (lf 3359083)) (node (node (lf 88521223397517) (lf 1035927976698921014) (lf 88521223397517) (lf 88521223397517)) (node (lf 131956429430984) (lf 1130534357481406472) (lf 131956429430984) (lf 131956429430984)) (node (lf 974947) (lf 8191327257303536304202) (lf 974947) (lf 974947)) (lf 1026926274868150283)) (node (node (lf 1400875) (lf 125357748158522) (lf 1400875) (lf 1400875)) (node (lf 15101272279) (lf 1130514568553513002) (lf 15101272279) (lf 15101272279)) (lf 3318163) (lf 8412535038512355262492))) (node (node (node (lf 13490004101) (lf 109964048203816) (lf 13490004101) (lf 13490004101)) (node (lf 12953526455) (lf 1117009269243183188) (lf 12953526455) (lf 12953526455)) (node (lf 123709890961569) (lf 7674755338759085572108) (lf 123709890961569) (lf 123709890961569)) (lf 3342661)) (node (node (lf 10134659209) (lf 8412535047308448284716) (lf 10134659209) (lf 10134659209)) (node (lf 179227241136206) (lf 1117010363385987158) (lf 179227241136206) (lf 179227241136206)) (node (lf 13355938164155175485482) (lf 8781623044573571514400) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424633)) (node (node (lf 158336117375009) (lf 963880283634581558) (lf 158336117375009) (lf 158336117375009)) (node (lf 14430134467) (lf 1130534357749841932) (lf 14430134467) (lf 14430134467)) (lf 991349) (lf 116555346771979)) (node (node (lf 90673421238057828838834188) (lf 1035947767908483130) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51133398212635) (lf 1130517869235929162) (lf 51133398212635) (lf 51133398212635)) (lf 3211535) (lf 1035937875927810076))) (node (node (node (lf 647179) (lf 13422641192) (lf 647179) (lf 647179)) (node (lf 4094009373) (lf 1117024662405972080) (lf 4094009373) (lf 4094009373)) (node (lf 15504007363) (lf 6272613643467817746454) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 14564139169) (lf 109962706124844) (lf 14564139169) (lf 14564139169)) (node (lf 99740291179273090748661770) (lf 8855473106447699329120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 1071957877524906022) (lf 62129856929895) (lf 62129856929895)) (lf 85765799510027)) (node (node (lf 12013854883) (lf 8265105215404137693238) (lf 12013854883) (lf 12013854883)) (node (lf 990910679573217428) (lf 1130525562327777302) (lf 990910679573217428) (lf 990910679573217428)) (lf 1693419988264583256) (lf 1080989262411497483)) (node (node (lf 1450151) (lf 1117024657037197370) (lf 1450151) (lf 1450151)) (node (lf 9224362949183415074970) (lf 8191102041038283653128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326231) (lf 8265105201110486532124)))) (node (node (node (node (lf 1335443) (lf 94563100622888) (lf 1335443) (lf 1335443)) (node (lf 3959840787) (lf 8043744292016778559552) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 8781316788803793485836) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1220629) (lf 1080981565829988392) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 131948912394316) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 7969876227838769135638) (lf 7986798631) (lf 7986798631)) (lf 3244383)) (node (node (lf 1286173) (lf 1035922479409578028) (lf 1286173) (lf 1286173)) (node (lf 647243) (lf 1130485978969063432) (lf 647243) (lf 647243)) (node (lf 132507191877809) (lf 8781623053369664536624) (lf 132507191877809) (lf 132507191877809)) (lf 5100748811)) (node (node (lf 15503646887) (lf 954868679756480570) (lf 15503646887) (lf 15503646887)) (node (lf 66526426882133) (lf 1130525563267301412) (lf 66526426882133) (lf 66526426882133)) (lf 210014640652382) (lf 1116978477548240924))) (node (node (node (lf 10000375941) (lf 1080963973643681832) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 1080969471202246720) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287299617) (lf 7453223273088327909388) (lf 53332287299617) (lf 53332287299617)) (lf 3522875)) (node (node (lf 14295474325) (lf 126450951569448) (lf 14295474325) (lf 14295474325)) (node (lf 125908377215173) (lf 9150666041026793046100) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121098281) (lf 8781587012478017601562) (lf 8121098281) (lf 8121098281)) (lf 3506539)) (node (node (lf 121506840682637) (lf 900825490804703286) (lf 121506840682637) (lf 121506840682637)) (node (lf 131956429430984) (lf 1130488178260787212) (lf 131956429430984) (lf 131956429430984)) (lf 13651122103079349665842) (lf 1116998268757737483)) (node (node (lf 10994736881380184383498) (lf 116553870311482) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709622493385) (lf 138001058758704) (lf 123709622493385) (lf 123709622493385)) (lf 3211529) (lf 981870486714007580))) (node (node (node (lf 352267) (lf 981890277923356712) (lf 352267) (lf 352267)) (node (lf 16711688377) (lf 1117012567778066522) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191888) (lf 8781650055176219508748) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260743)) (node (node (lf 12416458903) (lf 94563100737580) (lf 12416458903) (lf 12416458903)) (node (lf 119310502109321) (lf 9150593986731289870426) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742797) (lf 828759099465662500) (lf 7315742797) (lf 7315742797)) (lf 3219847)) (node (node (lf 15101075617) (lf 109963377459254) (lf 15101075617) (lf 15101075617)) (node (lf 8043744303020015894674) (lf 1130496974890811412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147479) (lf 117654858416139)) (node (node (lf 130304007577771) (lf 1026943867054456890) (lf 130304007577771) (lf 130304007577771)) (node (lf 12765570287955625000986) (lf 999913474338046032) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326223) (lf 981870486714155036))) (node (node (node (lf 1812111379) (lf 119852807847976) (lf 1812111379) (lf 1812111379)) (node (lf 483383) (lf 116555346772044) (lf 483383) (lf 483383)) (node (lf 6778560549) (lf 7674566193072293806102) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 972878685320429716) (lf 1117002670294368300) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1786059) (lf 9150621013826612281444) (lf 1786059) (lf 1786059)) (node (lf 7449960551) (lf 8781442906086034505770) (lf 7449960551) (lf 7449960551)) (lf 1116978477548142603)) (node (node (lf 55528357437477) (lf 8412697182392592056374) (lf 55528357437477) (lf 55528357437477)) (node (lf 1761367) (lf 1130494776270176282) (lf 1761367) (lf 1761367)) (lf 136905708208312) (lf 1117019159478976523)) (node (node (lf 1958055) (lf 1008916280579457088) (lf 1958055) (lf 1958055)) (node (lf 6241869909) (lf 8781442887394336833544) (lf 6241869909) (lf 6241869909)) (lf 3277083) (lf 8486484144393913319452))))) (node (node (node (node (node (lf 548869) (lf 9150593952646429409308) (lf 548869) (lf 548869)) (node (lf 62126769446953) (lf 954868679756578880) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321693) (lf 5903624713299868942348) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 5570256915) (lf 131948912148520) (lf 5570256915) (lf 5570256915)) (node (lf 1441187618913386528) (lf 1080983764853276748) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 125909249589412) (lf 8191120063133374562326) (lf 125909249589412) (lf 125909249589412)) (lf 3227993)) (node (node (lf 50031738724379) (lf 1026915279751970860) (lf 50031738724379) (lf 50031738724379)) (node (lf 59928820162629) (lf 1117019159479009382) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211053) (lf 8781623050071129653290) (lf 7584211053) (lf 7584211053)) (lf 94561892663307)) (node (node (lf 11611185285) (lf 8855446061760190873654) (lf 11611185285) (lf 11611185285)) (node (lf 6376054807) (lf 1130525562596212762) (lf 6376054807) (lf 6376054807)) (lf 1711431637323710524) (lf 819740897712603164))) (node (node (node (lf 1409359877) (lf 100059450884136) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756520526) (lf 6051225687487578062860) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3457325)) (node (node (lf 1220755) (lf 1080983764853276712) (lf 1220755) (lf 1220755)) (node (lf 14161633475) (lf 8265123246295321624660) (lf 14161633475) (lf 14161633475)) (node (lf 135255904018598) (lf 8781650060673777647638) (lf 135255904018598) (lf 135255904018598)) (lf 3490145)) (node (node (lf 18143888187405) (lf 109963377066038) (lf 18143888187405) (lf 18143888187405)) (node (lf 1712209) (lf 1130496974085505032) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 972891881070067792) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131948912001035)) (node (node (lf 26940786663433) (lf 1035933474257109050) (lf 26940786663433) (lf 26940786663433)) (node (lf 1549304248956297302) (lf 138001058676774) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 17248952513) (lf 8486276978811053899804))) (node (node (node (lf 13221798021) (lf 117653516009512) (lf 13221798021) (lf 13221798021)) (node (lf 1107986675685277862) (lf 126457259802700) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025212121) (lf 7453250294686092181516) (lf 123710025212121) (lf 123710025212121)) (lf 3473729)) (node (node (lf 1252047979033059346) (lf 1117024657037197352) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 954873085387358340) (lf 8855446079352376918102) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030211084331) (lf 936849888300892192) (lf 61030211084331) (lf 61030211084331)) (lf 3408241)) (node (node (lf 990878240020267148) (lf 8265006136212335362102) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839151171) (lf 1130496974353940492) (lf 5839151171) (lf 5839151171)) (lf 2056419) (lf 125351037075467)) (node (node (lf 26941055131661) (lf 1008922871206674490) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885013) (lf 1130534360165761072) (lf 16711885013) (lf 16711885013)) (lf 3178765) (lf 8043645193033766928412))) (node (node (node (lf 9887652997285959254020) (lf 13422395432) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3959775259) (lf 1080989268317175908) (lf 3959775259) (lf 3959775259)) (node (lf 9445746396616225063072) (lf 8781325800401094754324) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342667)) (node (node (lf 10805747849) (lf 1116987273641410604) (lf 10805747849) (lf 10805747849)) (node (lf 118760746287240) (lf 8855473103149164445786) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315693645) (lf 8191147093527231856678) (lf 7315693645) (lf 7315693645)) (lf 3473789)) (node (node (lf 2886000675) (lf 1008906378532192310) (lf 2886000675) (lf 2886000675)) (node (lf 102762974726246480931749908) (lf 1130491477466808342) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130791) (lf 1080983764853276683)) (node (node (lf 130304007577741) (lf 1080989262411497530) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610379350171) (lf 7969714090555602108424) (lf 122610379350171) (lf 122610379350171)) (lf 3277077) (lf 1116978477548535836)))) (node (node (node (node (lf 286739) (lf 9150620974244193681436) (lf 286739) (lf 286739)) (node (lf 1369155863667154984) (lf 1080969471202000960) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101305051) (lf 6493920523659648335884) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 14161191059) (lf 1026937269984591912) (lf 14161191059) (lf 14161191059)) (node (lf 140750441873568) (lf 1117015860944044108) (lf 140750441873568) (lf 140750441873568)) (node (lf 909415) (lf 7674638250666331865110) (lf 909415) (lf 909415)) (lf 3391835)) (node (node (lf 10404369013426299748362) (lf 1116987273641558060) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 100344827939109294114947084) (lf 137999716098084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856716849) (lf 7674755358550294872112) (lf 62129856716849) (lf 62129856716849)) (lf 100059450884107)) (node (node (lf 1026915284114751620) (lf 8855473083357955145782) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 999917878962176150) (lf 1130500274231050272) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105581) (lf 954848888546983964))) (node (node (node (lf 4630618117) (lf 954863182198259752) (lf 4630618117) (lf 4630618117)) (node (lf 12349489300) (lf 9150593972437638709312) (lf 12349489300) (lf 12349489300)) (node (lf 15034212570) (lf 828747003226963980) (lf 15034212570) (lf 15034212570)) (lf 3244337)) (node (node (lf 14295408787) (lf 123152416636968) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 8855446078252865290324) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040425) (lf 8781415875692177211418) (lf 6913040425) (lf 6913040425)) (lf 3228009)) (node (node (lf 85837127663780156267462668) (lf 981884780365168694) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1513271052884099148) (lf 1130517864806744072) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 958563) (lf 1071975470918910040) (lf 958563) (lf 958563)) (lf 963875879145439243)) (node (node (lf 3288670245) (lf 116561655005242) (lf 3288670245) (lf 3288670245)) (node (lf 14564384981) (lf 1130534359494672422) (lf 14564384981) (lf 14564384981)) (lf 3195139) (lf 900819991501651996))) (node (node (node (lf 145138219294724) (lf 126450682773544) (lf 145138219294724) (lf 145138219294724)) (node (lf 12953526455) (lf 1008922878186094676) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490641) (lf 936849886958714892) (lf 141302345490641) (lf 141302345490641)) (lf 3195205)) (node (node (lf 118209782145171) (lf 819749695282135084) (lf 118209782145171) (lf 118209782145171)) (node (lf 179226167328834) (lf 9150611998930776129622) (lf 179226167328834) (lf 179226167328834)) (node (lf 13355938164705535475754) (lf 7969930276531855818784) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3252619)) (node (node (lf 158333969637404) (lf 8855301946572114755638) (lf 158333969637404) (lf 158333969637404)) (node (lf 14295916739) (lf 1130514566540247052) (lf 14295916739) (lf 14295916739)) (lf 1859763) (lf 981901273039798283)) (node (node (lf 90671650296583557193433100) (lf 1117010363385823290) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16711885001) (lf 138004682702958) (lf 16711885001) (lf 16711885001)) (lf 3293453) (lf 109961632383004))) (node (node (node (lf 10470137988) (lf 123158724870184) (lf 10470137988) (lf 10470137988)) (node (lf 4094124061) (lf 1117019164847833190) (lf 4094124061) (lf 4094124061)) (node (lf 15504023779) (lf 936849887495585812) (lf 15504023779) (lf 15504023779)) (lf 3490125)) (node (node (lf 14564139157) (lf 864785693569187884) (lf 14564139157) (lf 14564139157)) (node (lf 58829979639883) (lf 8486529217773582450784) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 936849888703545382) (lf 16175177901) (lf 16175177901)) (lf 3383707)) (node (node (lf 11476967587) (lf 1116992771199696950) (lf 11476967587) (lf 11476967587)) (node (lf 119311307415701) (lf 138001058545686) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943) (lf 1117015860944044043)) (node (node (lf 1062944631225090188) (lf 1117019159478976570) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120410684874907) (lf 8781388844198808289288) (lf 120410684874907) (lf 120410684874907)) (lf 3227927) (lf 8855392004271011168284)))) (node (node (node (node (lf 1204357) (lf 94561892663336) (lf 1204357) (lf 1204357)) (node (lf 131954281685164) (lf 8486457142587358347328) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101304989) (lf 7674512144379207122956) (lf 15101304989) (lf 15101304989)) (lf 3227943)) (node (node (lf 12013756563) (lf 1008923970718318632) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 126450951569484) (lf 565315) (lf 565315)) (node (lf 6913024039) (lf 936849887629803542) (lf 6913024039) (lf 6913024039)) (lf 3539291)) (node (node (lf 14631010459) (lf 8855419034664868462636) (lf 14631010459) (lf 14631010459)) (node (lf 663631) (lf 138004682154094) (lf 663631) (lf 663631)) (node (lf 132507192107217) (lf 8191291214212866113584) (lf 132507192107217) (lf 132507192107217)) (lf 1116992771199516683)) (node (node (lf 1324114369164148775) (lf 9150666024534118629430) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1108007568553951382) (lf 1130525562998865952) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974959) (lf 1035913683047612444))) (node (node (node (lf 10000343173) (lf 1026920777309929512) (lf 10000343173) (lf 10000343173)) (node (lf 1499191) (lf 1035933474525855808) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 8781343810401557757964) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 14295408773) (lf 125351439925288) (lf 14295408773) (lf 14295408773)) (node (lf 117111478853827) (lf 9150611997831264501844) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121098341) (lf 936849887898239002) (lf 8121098341) (lf 8121098341)) (lf 3391851)) (node (node (lf 86322065875085) (lf 100062672142390) (lf 86322065875085) (lf 86322065875085)) (node (lf 15034097864) (lf 666609718516678668) (lf 15034097864) (lf 15034097864)) (node (lf 974931) (lf 8781623067663315697738) (lf 974931) (lf 974931)) (lf 1035933474257109003)) (node (node (lf 58827831877675) (lf 126457259802682) (lf 58827831877675) (lf 58827831877675)) (node (lf 136903762043081) (lf 1130517867088445482) (lf 136903762043081) (lf 136903762043081)) (lf 3350935) (lf 9150404801462079504412))) (node (node (node (lf 13422895236) (lf 105558217064488) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184567) (lf 1008923977697722454) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890896033) (lf 7969903243938975268876) (lf 123709890896033) (lf 123709890896033)) (lf 3162439)) (node (node (lf 12416376981) (lf 8855256905078282829868) (lf 12416376981) (lf 12416376981)) (node (lf 1468229559387799618) (lf 9150666042126304673878) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 12953329821) (lf 1008916279908368438) (lf 12953329821) (lf 12953329821)) (node (lf 14430134419) (lf 1130485979774369812) (lf 14430134419) (lf 14430134419)) (lf 958565) (lf 1080980466318344203)) (node (node (lf 90673421238059478307602444) (lf 119853881704506) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232909840411) (lf 1130522267282505802) (lf 52232909840411) (lf 52232909840411)) (lf 3244303) (lf 1080973872201596956))) (node (node (node (lf 18120032266) (lf 131954818023464) (lf 18120032266) (lf 18120032266)) (node (lf 4362559543) (lf 981901273039798348) (lf 4362559543) (lf 4362559543)) (node (lf 15504007331) (lf 6493974572352735019030) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 14564139145) (lf 1035937877001551916) (lf 14564139145) (lf 14564139145)) (node (lf 99740291233317385788735498) (lf 1117015860944126048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 7969903258232626429990) (lf 7584211051) (lf 7584211051)) (lf 864776894657298443)) (node (node (lf 12013887651) (lf 8486466144289054965814) (lf 12013887651) (lf 12013887651)) (node (lf 972894631594852500) (lf 1130534358420930582) (lf 972894631594852500) (lf 972894631594852500)) (lf 140754200477912) (lf 1117018059967332363)) (node (node (lf 1958065) (lf 109964048302144) (lf 1958065) (lf 1958065)) (node (lf 9224371956382669815962) (lf 8781397851398063046664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162395) (lf 9150548916650155622428)))) (node (node (node (node (lf 1597587) (lf 954857684640038952) (lf 1597587) (lf 1597587)) (node (lf 1499315) (lf 8265105220901695832128) (lf 1499315) (lf 1499315)) (node (lf 53332690034775) (lf 6272568601973985820684) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 1243008891726479364) (lf 1117010363385823272) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 811075) (lf 136347495776332) (lf 811075) (lf 811075)) (node (lf 135255904018658) (lf 8191237156723686408214) (lf 135255904018658) (lf 135255904018658)) (lf 3277151)) (node (node (lf 18143888236565) (lf 9150620983040286703660) (lf 18143888236565) (lf 18143888236565)) (node (lf 6375989323) (lf 1130488177992351752) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 8781650074967428808752) (lf 132507057660081) (lf 132507057660081)) (lf 117653516009483)) (node (node (lf 126456052375714) (lf 963875879145439290) (lf 126456052375714) (lf 126456052375714)) (node (lf 66526963769431) (lf 1130534359360454692) (lf 66526963769431) (lf 66526963769431)) (lf 17249018097) (lf 774704901707366428))) (node (node (node (lf 11074117765) (lf 1116992771199516712) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 1116998268758081600) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517712) (lf 828753600296828940) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277119)) (node (node (lf 1237015) (lf 1080990361923141672) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 981902373625217110) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361844068073572) (lf 828753601639006240) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3539307)) (node (node (lf 121506572181645) (lf 864791189114060854) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728595) (lf 720652914045222924) (lf 1728595) (lf 1728595)) (lf 2056439) (lf 116561655005195)) (node (node (lf 10994736881380117200906) (lf 119852807847994) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 136904298930389) (lf 1130514568956166192) (lf 136904298930389) (lf 136904298930389)) (lf 3227913) (lf 1026906483658801180))) (node (node (node (lf 614411) (lf 1026926274868150312) (lf 614411) (lf 614411)) (node (lf 2039993) (lf 1035951073020133472) (lf 2039993) (lf 2039993)) (node (lf 8302034753247350751392) (lf 5903633724897170210836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293511)) (node (node (lf 14563942551) (lf 981879282807029804) (lf 14563942551) (lf 14563942551)) (node (lf 119311039013001) (lf 8486529214475047567450) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742765) (lf 8781442902787499622436) (lf 7315742765) (lf 7315742765)) (lf 3375485)) (node (node (lf 123158188531868) (lf 1080973873946427446) (lf 123158188531868) (lf 123158188531868)) (node (lf 1744981) (lf 1130500273425743892) (lf 1744981) (lf 1744981)) (lf 8121147447) (lf 1117010363385823243)) (node (node (lf 95119232770189) (lf 1035951066443415610) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765570287955624935450) (lf 1130525566220091472) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3424531) (lf 1008892084881031196))) (node (node (node (lf 1812127763) (lf 123151745384488) (lf 1812127763) (lf 1812127763)) (node (lf 174826644258870) (lf 1080980466318344268) (lf 174826644258870) (lf 174826644258870)) (node (lf 107598678076771388835266596) (lf 7969714098252183502870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597)) (node (node (lf 972878684649324680) (lf 954857684640301100) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14631395522) (lf 1080989262411546724) (lf 14631395522) (lf 14631395522)) (node (lf 13503521126143666995278) (lf 936849888971980842) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 100059182333963)) (node (node (lf 88255274378863047984037892) (lf 8486484158687564480566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973401683) (lf 1130496975293464602) (lf 5973401683) (lf 5973401683)) (lf 140754200232120) (lf 131948912394251)) (node (node (lf 1450033) (lf 1026930679088971840) (lf 1450033) (lf 1450033)) (node (lf 6241869901) (lf 936849886690279432) (lf 6241869901) (lf 6241869901)) (lf 3293467) (lf 8855419025868775440412))))))
set_option maxRecDepth 524288 in
private def p23669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ed2753c37d01853a5e5f1838716ed39fe5dc83d71cfd39de2cd8e769b4b2e646d282670386043c00781b88bbb177403b4e618802099c26583d707b20bc40de81bf05ea2c542cb82751d4d2dd65ba83d716e138d66f08e61021e01fc71a4e619cc2099c74b4ea99d2e2eea753c16b02d213ac6a84b5b9c822d6c5c44ea589960bda751c277029d3a8603f80c29d3f10ec6af4e9d8b7e19d2178c2670022004c08782f1037d3a6e2cd8bc49d3306cc2d84e978b362ee274ac5d5064a01da749c325063a2f6a748c5d300ed3a3e142826711b53a366f08b7f02ce36d66da81949d1709ec0c94e8984f2209a496c27b125939ce13d8e729d0f1604742c94504fa2682741c59b175900a60d18029009509fe133827e9bdb00a46f64e81977639445cf4e7f9be22ed273ece2d0be139ee2ec80769cf309441244e7789962f6273ac02b009937b60d8804a9bcf0a141074dc788760cc22f9c5f30d42186c0c9800f000a371a2f9c5c30be637b20cbcde7032d39ce2c08e7184f224ba737c11d02a139b613e87189cd70c7c03b4e6984762db2733c94d1351399635086229cc339845c44e5182de3942731c65b059d39861338bba8ca31b3c32846618c86198272fc6dd1cbb175403b4d5f80ee0cc46af85d29cb707dc2914e59804e047c72bc04d1cab178c04f4e5384ce2ec2728c1d90381393e033804d1c9b16fc2e54e4b80fe0302724c2670371391e1fd8345083e0f72722c05d037138b671680769c8709c410082869c83386c71c82511b66152c29f82488c6f1b8c31b4e3f9bd6183271ec58108652b162c6853f0b1215245624e3b8cf2190c2e845cf8c461a842e74e399c3609445c14e3783ca380271acb750b362dda719c5870da61b8c3704da780ee369c0264e3186fa383208cc017006a052408c4e2f811a3672716c6c10bb1389e069828e9c37253470d825b0b0216245c18e27051d2b1621c8383083a0e442308ac49c57096c1164e298de21a3e371868e9c4f055c08b46d58dae1b52712c5db00ed388e34186a90de519f6371867c9c4302c41174e1f876a11826e7c25b051d2536140894d1b9d387628789f09c3726a44a6c27d04f225326e7c27b126d356e0e0801d1b39178e2f186dd0b792d6e5bf84cb17092d666ad8b1e967b0a6c00a4b3996b62d6459c811f16792d66093812116b12d6e5ad8b7902462d025cdc0771b9e188230fc6db0c3d2d0e5cd8b43168d386622583929c2f059c24d81989c2b126c0cb4e138d9e185a708c1a1034e2c8a5cdc1cb038e2e6a707c60d0b7f1b3c2df4e07834e381a706c0771bd2031a705c0f1164938262c0837d070e10cc5d646358dde18d25a1c1c51685381e013804a9c0b126c5d44e038dba17226d4cda90415354629e85871aa21b32376c5871aa21bb2700c03f00d9184e3098dfc9bff1b743104de79bce185a6fec03500d9378e27b89ea8c27163406d80d5028516de2c68035006e051a2dac66100ee16dc2ee45ad8c26186c2d685b50b76197c6f14dfb8bae01da2d8c0770ba6175c2d685b10b76196c6f1cde3009d37e603b82d10bae37de367865a9beb186c350865e9be7059c0ca4df18b020bf26f7c29b070e0b5a6f6c04b000603026f2cde506362cba2d9c5b300ed37ae36785ee9bd317bc6f3c6cf0bad16ce2d985d89bcb2cbc03b850f0bb60834319c5b50c65378e00382d09bc3016c02e8b7e9bbf04ec6d14ddd8db617aa6edc0771b4f369c2dd45fd8d8217f26ecc6570c1116ce2d985f10181370e6e186129baf04d46e44dd581ce08ba6e9c6db0c25374636e85f88caf1b6c32b4dcf8dba17526e6c60902a1372e0a780771b4e18226e4c581022d18662f886c10c31371e060804b1b8b17ac6e1c6db0b7537060a7809f1b7f182c6dec6dd0bc536ee2da861a9b7303c459a4db78dc61ada6dac61b00ee16d42ed4db38b0236b26d8c5cb0b62179404f4daf82ce064a6d6c091023536ae1048da980ee18b46d3c6db0ba5369608e811f02422d945aa8da3807a01b2364c2530af116e62dc86c89b4300ec6ac4d9f8b1a152415e83729b3b160408d4d9b875a15ea6ccc14b0525362610f822e8887161c2218d890dc1365e2b582530af536562b585a304ae15ea6c9c59f0aed364606683929b1f05cc0114d8d82de00fc0c74d8b84be08ba6c4c6e30d45361e1a583af083202cc1ba4d8584b602e411745758aaa15d26c1c569077636062d1825d0af519fe36b867e8d1b1bbc3464d7f877e16842bb4d7d8906164c1b94d7b802e007c1634a7b90f62a0425d8a7a9af316842bf4d778c261b6c3164d75800e000c18b8385059e35ce0618d718cba35be36085f09adb161c35586d70dc905ce0b881730aa535ae29181f70a5935a6047835c9acf168c2bf4d658ace15f26b1c2a3054a08ac2a946998db61a626b0c3c90afd357e36d86709abb029c227c18100450e561ca8543071d112622784490b29356e59683d716650be615082f89ab30b6c02b4d5788a210ba6aac18d030a008a6a9c3db0b0e1a346a8c6ef0dbd07460e88d4f8b0e189c36586e69a9b0ffc17683e09a970fec1ee4d498da2351e37786ec9a8b168412c83cd0af5350e2a68543094a2b1e0fe849e95472a8c557839d158d2a8e1cf83a1154535062aa855f0ae934fe139827511e11f2e3e582710f5134f61a7835100450c3627184050619) (q (ReplayFast.packedGroup 6 0x9c6d34b9f89962daa5c3c23b01812d965dd849b17412d560148ae997122b962cd8b8693b3013416786658cae16ea2ccc0dd04990a7614289a0805300a4191831d0b3237c414e45999be22f62263ce731d0d05ae1428e86810b0c945e3402980523ab402d8de9010a07e403b85d70d9e196c2ea86dd0cca18842fc816b0b02099c4eb810f021a0044007807d023a06e40e181c7038a131c2cd84fd1d021662263cb6516aa2e7c021806c805302140fc8bb3010a07e44ec8bb71d5a016c01480770baa1b742fc816b020a16042c484c71ce63a1c1488d5701ba38d2263c1f900b6160411b823f1d522dac219807f1c61021602d8e6100ee175436e86210bf2174c36d85bb1bd20214133853f0a8e12a4014816b00b616044eb810f021a2754007807d023a13f40dc8b6517a6070c0e3804500da2d52042ce6100b601dc2eb86cf0cb602145d784c71d0502160b58e610a7e151c254805b00ee175c36786170ba61b6c3168de9034e385404285051b52083c0e18e73038208dc0b08192810b14fc2a384a902d61604042849b15ca2ba2042c05b00ee175c367865b1bd2021474c8be29c2b16045dd8e15093609f44ea4de98052016c75280770bae1b3c32d8de9178e131c74d4de983f237a2752c02903f637a67528bb093b30c5c4ec4da584ce08ec4974ae589ee2b924eccead1bd207e402d80770baa1b7431085f90ba61b6c33885bb02d600a419385890b1614a46d289d90b022eec28783310b3610d42178bb89bd300a4756816b00b601dc29f854709520c9c2c4858b0a5216042e985d70db61b3c2dd865b1bd20df42198e9b1d8a143c5744ec59d8a2eba74dce9b178d3ab60fe8e6180b6398403b85d30baa1b6c36e85bb0bf2099c7564ec5834e014a756c16b00b63ab2752c05b005201dc2ea86dd0bf2174c36d85bb036a05ac7298eac9cc339840fd805b00ee175c36786170baa1b742fc85d30db618b42dd816b1742069c75a804f091a000c0028503021e064c2828277041d398601481fb17612766133816b00b6160408789d90006003c0278203037136962c08e53178e275c27b89d8962f2f141c38b6c95d3160457484fd15cd16660b5805b17c62ee46f8849717b100a60fa8028892f0a6c7524197870e030a092c19700ed021e367865b05a100a601481f70b020bf4749402980b600a40fb80770bae1b3c32d80858b0210cc1be8de8805307dc730805b03ee01dc0b585810a8e14fc254802909362754133859b03e62ee2014c5d50dba18842fc816b00b616045f18b170052099c0b389d7021a043c0dc89d50b32369403e8087010a070c13a84df092e35445b281251bbe2d5275fc6591d771b743324ead9d5a043a75ac0770ba61b6c2dd804f000a36d2730cbad0b362eba6f4c2cf05aa0a5414d89ed1c0a2f6a6a9c60902a92c4e03b8de901852c3e03b85d30bae1b6c36785bb0cb62c360268007059d131e192858108660df42638295053627b470282d493db160417f44c7864a3ad224ec50509f20bc224cc8bf09fa230a17ac2f109f227c2178cde313d9073624782d082d317e4310866502d105ae2c082fd039a05ac14ec581085e10d418e83171d262f546ab8b9303ee07f45df8ba9034e0a140298e0f02a906f602d849882d7398402d80770bae1b3c32d85d50dba199431085f904ce073420e8581093a05a4589843306fa0b3c31085f900b60044009829d021206fc0dc840104ea131c6a9416984ce016c1ec83d505e2132c17a81bf037a13ac007816502d605a40e185970212047413a80651aa22c347008b0e893b127475d81fd17b5127675f8e6100b601dc2eb86cf0c2e175436e862104ce073420e8ebb17522efc0b381a7037e06e46f984df08da133424e86b78d6e1b8c760c6f10b393afe75d81f717b53aee730805b00ee175c367865b0baa1b7431085f9039a0bc475a4e618b020bf40e68e611d26073402d80770bae1b3c32d8ebf03f23aec5da4ebf9d82073476281f300b601dc2eb86cf0c2e174c36d85bb1d7e2ea47028bbf034e0654002804a9d870a6c03b85d70d9e196c2c08ec29d8b016c03b85d70d9e196c5da8ba10b020a6c761c49b1d033a0416b4ec1839a39845ed8e931d7f016c03b85d70d9e196c75dc29b1d6b16041678e8186fa10ca014c5d30db616ec5dd81f9175e00a47404e619d5639822f9c1a7047617ca755c31d1d55398602d80770bae1b3c32d858108660df47558b9d85360b3a24cc07f092b08ec70641cd9be20732141c48f13d508e62a3853f0952126c4f541cd9d762f6475a8ebb17c60c8402d80770baa1b742fc86210cca07340fc8bb90996099c73081bf001e04220e6ceb51d762f8c190805b00ee175436e8621175a07345dc84cb04ce059c0df41cd9d762eb475a8be30642016c1ea83d903e62f140d3850d00ee175c36786170ba61b6c3168b15041e36a414181c3038205840b78db503262e7424c8495047207346a84ebb9be23aea75ec479031d2f4e5d78bc717a6069c015804e80d700940354ebb9d6a0f5c75cc59b17b53ad62c082fd1d6a016c5ec81f703fa07ec5e28bad1772059c0d3831d092636d275bc29b05a13ad61eb805b0b020bf40fe81f7177e2ea474cc32309263a62759c671065d3ac60d38db4969f2d3c0f68eaf838e3a3a756c00300992cf603b85d50dba16bc59e4eab83f6) (ReplayFast.packedGroup 6 0x16045d88b47171a048414281530f921f1c30782ef1c5904362c482390522016c086862304ce25942ed83d7172e0a144d482ef00ee1764360863f04fe2da414145db8b120a442a5853f0bb525962a5853f178a1ec61eb85db937e176c26346238b120a442a5853f17622e3473f816b82d626fc2edc0e104990a762c6858b03da051414e82670bb617e41eb8b971d5e2d4a2fcc5811342237c14281c71681176e2c08b8f16962f1409083d70f790a762c08bb1168e2e345dc8121050a0f5c3e3410d805216045938b2916422d64133829c80db08e4036810d0bb603c45d345db821a2e841338239174616342c0858905222e2c14289a107ae2dcc5d6410d847201b402d8581021a17e421787b112ca099c0b38b51038606e407886230d42176c5918bca96a305646fe48dd894a140a3d8c58108660df42c581ed12ca099c3d88bc116a2071c47188df05da23723d8c05b0f6125962c0843306fa016c5db87b1862a01dc2eb86cf0536398a2fcc7b112ca099c0b38b7717be0c5402d80770baa1b742fc86210372070c6fe8ddf023a2d8c03e810892cb2ddc5dc47b18b02162c0f687b104ce2dec4b28bc117be071c1eb88de96f72d4c5bbc3d716eb03c44dfc54b0a7e1624123828d098d25962c0830311ba26fc0e383d717891ec62c0854b0a7e2d1c5dc8bb707ae0c0c4df827d01e2091c4b2410d847201b42c685810b120a443d8810d16e710bc21983b508cd043602d89d104ce059c5b985d50dba17e431081b9038637f4309811d021a042403f8b7496e72c8c7358bde96470c5403b49d18b121634231858117622e345dc8bb7050a0f5c21d8a248f63162411c82910b1a16042a5853f028a2744217843308ce0e2c12687b093a3162c0f6858d0b0216242318b2304ce2e7c1eb87bd137e27444d088df00ca05345a04b238b1216342318bb1168e2e345dc8bb706060a1421d8a0a80db016c0148b25165e2c9c594831504ce059c03b85d50bb21b7436085f90c4218fc0dc81c3038e071458c8b23007e2dcc6ef8b1b00da01f408e810896e7099c014858d0b0216245908b77050a10bc219827f08ce08ec1c58b1c96d7132c73342f187ae166c1784b459d1220a23d8c58d028a1ec4133859716d608ec5d58b8b16f62d125b5cb6716e62dec59d47b1976e2e345d08b4716d60c0c090823b0f612e7e5a98b9717be2dee09083030f752dde2c4858d08c600a42c08b5916662cbc590843b13a1165e2c0859696cb00a459a89eb8b362cca11cc1f3047124de4df827d12c90a0e1eb8b7504762eb211cc53f03ee151c2548b6516b6152c141824d04ce08e45d48b7117b6381411d893484732d940fb8b5b0a9614fc141824d1bc208e22cbc597125d08e61338581126e275c49784cb04722eba49bc2671d26165c11c8b9f175d08e611d8b770c3608e22cbc93705da24a2264c26504c60f641ea8597098b13242628d509387152c29f824d005216045928b1d16b23692141cb6503ee0a0c5ad42f197c616342c48b7a850714fc2a384a90b02099c1418ba917b6126c2cd82f117b2084c21989a704f6033449a428384ce14fc2a384a91386132c14149c38a7e151c2548581175e124c4ea89eb05da270a5bdc46316f62f8217ac4cb05e92e7e72f816896f71604133859b13a210ec5cc4b6981c22f325b2c1f71bc22ed45dd832100ee2eec19085d70d9e196c14d8b6505a1179e36085e6805337c40144b5f8a1e0cba5abc11b162f007c17f4617834e16b675a85ad024b002c0ca402996ae04940fc8e350b02046c0468e930c2e00a46f48bb48053160408d80791b6600a4720805f0c362ba603b85d70d9e17bc753843295cb0a140a746179c6a160408d80791b663a4c0148e410c2e017c03b85d70d9e17bc30d8ae509963a5c0614ae5832e2ee230dcb9f16ed185e5da8b7117b2017424ac3871625058e5df8bb109962f1a092cb5715ca160429f8db30a92186c5ab8ae51b66160408d80791d26125403b85d70d9e17bc5af8b5702c62b946d984950b02046c03c8e930c2e2ba46ad81c3024912562a4853f072e151c254805f17b62dc45ec8e05070e1d6a092c1a70a7e151c25484951b5636a424d8de304ee0492574cbbf1cd22db458b805f1c19185e5728e930c2e3aa45748bbf00ba059c7028eb095cb3a4c0148b89170a2df402f80291d862b925aec3330a592d5e0fe8b7b1b66058c0fd8617177e2ea42f98b708c2f0a6c18e805f0b02046c03c8db300ee174c2ea85d70db61b7436785bb0b5e17bc30b8b5d16ae2d7e5b48e0901852d5e2c0811b011a01e46d98167002a009c5af8b57034e08ec6d74b5d8b02046c0468bb116ba381c5d0461b8866186c2174b7b80522e140fe816300522dec5c04e158b76014a5bdc02916fa069c0fd8b7f02ce0c7402f80771b6a174c2eb848d0db61b3c281862d0c2e1414745820e96ab009c026416383ea058a574c581023601e46d98bbb17c6385402e83231cf9058e2c082fd0b022ba4219837d085e07dc29f854902c636cc30dc3b50725058e749802917122df45c28e3509360a6c72882d716f6197c0b181a30d42186c0ca4ae983ee00a42c08b5505fe007c6ce8ae896ab07dc0148e411d262d540f98ea900ba39dc24ac581023601e46d98b771d2e12545d74e3580522d6a718c05d1c1938565bb8b87175d37a65b0805d17a7))) (q (ReplayFast.packedGroup 6 0x5a4147816a823300dc08c416b820a386c6d9816b179105a60b4854b01d60bd41318232823316342c0811884c705a407b80eb020a386c6d985810a8e14fc2a4803900ae12841c9825b05060ccc216816b17522f6c5b88e0517b208ec1c3897682d7131c30d82ed04c605aa17ac16901d6152c119858902d203ac2c5825b0a460a0e2c6821703ca05246e4426384762e842658bae83730bb45b781b902d508e6176816a837308ec5d3416b898a24fa0b4c1051c3600a459681f7166a132c0f98b2680db05a403681f903fa2d6a0b4c1b902d601b42a5853f04c605a407880db049207f411c8bce82d305ac13181690bb5098e0b4816b00da07e40fe802916522cb42c085890b162cd41ea8d570a52127211cc5f9179106e6036816b005207e459380f1176505ae2c48169052201b40fc858b02d62efc5c98bb5050a099c4d481fd17b613dc29289aa82d701b40b48589052208e41ec816b0372099c14182630472099c14181f90a8e14fc2c585491ab20aac24f84830c42152c2a4816d05e2067c0118d5d053b032404d426383f20a740fc858b03da099c2a3853f1ab2098c24f848305e20bd42c581ed178e2e645a18e8e85e305b40c741b983f22eec0fc8bb1171a0a142cd8bb9064237842c081b882d701b40b48589052208e40fc83d905e2099c14181f90b120a44178816b0b1a160429f854900ae1324233842d0726038406685f9179d13262c083cb077210b2178c5890b1614a42c08bb117762c445c68bb7050a143c51e8a2b099226aa0b5c9d105e2099c5e28b97050a05aa1ecc1fd00d90a0e2c08037006a16dc59c87bd0f820bb43dd42638b02015c199842e847307e40148581164e2ca459082670c4506f624784fe82d307d40364161862a043614d8df880db04340368b83005203c458f410d80da2df45c2805f04722e0471c8b79050a04345ad8b89064201dc2e986db0c5a06a46d58de7038613d40e081611b6904365be831d00be05a428281a9021905a603b85d30db618b40d48de6821b140c0fd848d1d19021601c805680db00a40b4810d00da08e42c4858b0b0205a41418d570a52016c2a5853f07b206f41908263010a091c4df8597129a2f2c176850f1646174c36d8eb28b2f165c2ccc9ab04fa253a2cbc50f179502160b480291c16016c11c806d02d216041418d570b12162c29481bd06420214131859901e216046ab80290a9614fc597850f01ba093458e823b04f224e2131c2631779131613c8596810b08e4036816905060f640de854b0a7e02142628247176617e61338b6a898b16046ab85890b1614a426281bd837a2f3a1ecc5890b02355c02d8281051a06f419083d904c616660788029164a2cbc03b850f1bca174c0e186db038218b40b78e11041d0f662c4828d037a162c2c08d570a520f642c08d57098b03c424ec029164e2cbc13384cb1c390f662c4858b0b02355c29485470a7e058c72989f109521272141c169050600a40864283850605a411c802907b217e459943d98a9614fc1eb89bf0b32131a1eac02913d50a0e2c48239051a05a403680f116c9098e01480f1165106f60148db882d716044d089a907ae132c5f14169847201b402d858102d22efc5ed8b93050a3ae41318bd882d308e42c081bd02d205ac5c8842f086600a459083b50a7e1524070839284c70c940dcc1b900ed05ae142805b0b0210bc0b5860f0d82176418e807682d710d40aa41698b1208e4148806d16ca098c0b581691759098e2c482910a9614fc3d88b9682d71624148854b0a7e0a0c0b5805b064201dc2eb86cf0cb616241488169050a0f541ec8b150642151c29f84a90536126c16b89a7146e158c132826309890a0e2a5853f17c60f5c0b541bd8b120a440148581165205a45e2842f08660ed429f8549072600a459480e1177905a62a5853f0f6102162c0816317462ec47298085178e275c4d4827b02d21b7430a8e16821b06f4596406d83f608e4014806d165a04340dec0f1179104365da826700522cb45df858d0b0216241488b93050a043401a81bd085e10cc1da846700ae151c29f833311b906f62c089a10b1a16245ec84250842267c70f89a2821b2ed45df858b169d01b611c806d021a06f41418b750b02355c1eb85f981e22f322edc58901e20a32141c5811aae08e401489c316b203744df41bd8b02355c5dc83d7137e00a40788b26821b08e402d85810b120a440868ba117462e2c13382851352268417783d700ee2eb40dcc5d3085e1b6c21a8d52821b162411c82910b0204342178433086a0df414185db04ce184c3d685f90c7e0c740b3826700b601dc0de85d503722d9a31fc2850c7d1eb601485811642188e14289a90c462682309c239021a16241488581086610bc21a82830bb60df418e86128c4307ac038461380522ca40b3826700b601dc0de85d516da06e636e86210372070c30945db8b0210bc21a84330b120a445d88b8d050a17e42ed863f9352188e176899a8bf3152c29f84c7019a09322edc05b020e054c30786c10bb23aac03b428386fa016c2c6858b03da0514141826702ce176c2fc86231682071c47181b905de2e6a311c62304ce17e42c68145050a3a3c4d487b9038e0bbc59c81bd01aa2cea311c02916423abc58c45db84ce0df42c08b8f169604843e087bd0f720bbc13d81bd0f5a03345b6428380b6) (q (ReplayFast.packedGroup 6 0x2d4e59d855500be01745a985290bde2d2a5a9c4b70ee213c458a870a96a30c4413a82af169f1be405e875296971de45a1c4f709a12cee26b83690ed6103c2c087150ef62ca62d285948e2b138c3a4463784fa1c5413c8737049e14ee2d4815b051d0da604e836901721d4c1d0805f00b22ca436986370c8619f41b2853b167616145a0c30f0e912cee02d805d16552ca605c8b290ea52ce62f78668966b0af46be436986d202e43a94b3388420f7a598c05b00be0cfc1a683e10ec52cbe1378722964b19fc1b24369813a0e842ad8b250cfa36dc1b283690a721d24183c05f00ba0c1c2698778965b14ec595c2690e452ca61d08b278ab615d2592c6d30ae92c8e2d385948d4b1a8c352867d16431b541b285370ae92c7e1958b1d89c60c3a58dc47308e2008a4e1c40713852c662f785288d770ff435d4b1584da1c8a588c3990ae92b1605e82329353135c4d44a3d897a1c0a51bc05b00be0fe420784150ec61aec3a949f1842a14b24f5c3c31b25274602f805913a125de02f805d12ed275e202874893a30cac18749c380b60164139814d025926fe36a85749353017c02e84ed0ee21de44bbc46b09a525962d485948d770d0c1f041258cbe37dc6dd81251bf50c8602f83210c79053e0a786bb00cd253e020806e929b380c32c48e38cca013a46ec41702911f2e01582d10cca01323e4c49b18b51f060488112837b142c0de44658796117e232859108bd1eee03386bb02a11ec61a9840f08520fc23d6c0d10716040a377c08d0266044a375c18f044208ba374c113022e02641f846e788321652345c03d0d151b9615282c683cf079c03846e3843e08b2370c3190c791b7e01283090dbb013472680688db700f40384521806a01ba28fc5210a3e1652366c03f0d991b5e01e806e8d9f099c08446cd83ca01c2365c43d06591b1614b82ce8d87022c06846c1808e0b1a35dce030c151ad620485868d6710f402986b19c1e0542353c6a7013d1abe18480688d5b10f40a84619818618640cc46ab83d21652354c4390706054471f80c28d4f37742f040c7870e031a350c63d1b991a7e31e8eb282ff11f40bf469586c20282345c13b00dd1a26338832c8d0f00fc03846839ada11fa340cdb100cd0a9615282a30aa519e608e806e8cdf167c2bf466d8b2e188421f424b8c1e165a122c2450a8a092a335cdf505a1199e02e8e488cc70c646e3449780be125a32dc31f1bdd195603e8e588c9f0164727406b80b201aa23fc55708fd042602d8108837701740dd410b80b6042a087c05b021d019e02c806685e7017c179406980b201a2186c32b06190da62ac836886cf15641b343658ab20d920dfc05d037d0bde02f82f686c715641b1464d9a7e1f2a044c6d70111192e36b86aa8a7b1b8c29e46438dc619aa320c6cf0d5d18fe36786868c231b3c30845e58d9e179231ec6db1d21127636d849c8c5b1b6c331462b8c9a192a313c64d0c79188e326862a8c0f193430346218d521a9a30dc6a90d29185635486828c271aa4340460f8d5219ba302c6a90c0917e636586ba8bef1b2c33645f18d961ab2262c6ef098917be37786b48bd7190c36245df8c861aca2edc6430d15176632186788baf190c32a45d58d421b0a2e9c6a10d611726360869e8b6f1b0434445af8d82183a00ac6dd002916ae36e864e8b0f1bac2c345978dd2161a29ec6e10b0d14a636f858689931b9c2c344c78dca161a262c6cd0a7902262ef8088802b16bc00a449d8b5600521fbc5691b350fce2c083f287eb16041fa43f18b020fc21ecc58107ed0f562b38d92805300a459842f580522c62177c6cb0c4d0a0e1db85690aed0826142820882d708ec725416988a210aa0b1c6a10c810466321866680ef1b6c2fb406d80ee2f24036816900ee04142a5853f1b66092470d8589051a05ac6ce85470a7e0074563819e80ef05a40368029023203c4596805f1b9204cc08e8dd7005216045948b19163600b40b180670b921b742ea8b2300ee2cbc18f8d571665058e01481c3038e356c593411982d201b40148119165a2efc5c980eb050a03dc5eb8db316e22d8403d8b931b9204740a7860d0d9e17bc061837d070638f45ec411982d2046403682ef01ee01b41418581023601e417a816307b2030c2f886c10bb20f521eccb9506fa0e0c71e8b9685eb07f4749416380da372408e828300be058c1428dca82c701b40b481f91b6614fc2a48bc303fa058c5628bc5072638f2141c05f02d201b418e828285df36cc0148b29163a2c841428e2f163601ec0148db3163a017c2c08dc9023a053c306860f0d9e1b042f785d9018601dc1be831f08662cca08cc06d1b66152c29f824d0b1205a414880290b1a15241778b2d17522efc5c98b71023203ac11d828516c2098c07b85eb06ea2f5c36d89410c120d840aa8bd1087a35645ea42ef80da05a46d9854b0a7e09342c48291098e041470d82ef00be0a0c1ea85811b92046c08e807905e90f5602f807685eb174c2eb86db0d9e18242f780c104762e8c5728b8a850736cc5b38b6d050a01dc2e986db0c12053c08e8dc884c701ec060416983ea05a20dcc01f059105a603681691b66152c29f824d1b9204cc0828e1b1b66152c0dc822e847300a459541b9851203c42638029164a2cb458e823b047105ae0dc84c682d307cc0368db30a9614fc12681f70b12) (ReplayFast.packedGroup 6 0x13a4138817d0402075a5d6c3c10e052eae2b38ba98b4615e25d1c5a3078e15ea5d0c25b0b461c525cfc5a705192e6e242854f04592d3e12d85a3169d2e662b38578972f0cac3364b9587662d0a5c9c15d05252e462d4825b0e292e3e2048b7a971b13b42ca4b7789e22dda5c5c3bd06e52e162c981ec970715b41c94b81882a0ea45a84b7b937e131a590c4030aaa0e842cb84c70c262c825bcc4ef03d918e626f81b704d2133c2fc863896ef06240f74b75836e2c6658c84ce96e713242dc851496d7153c1194b6588420f72035c025009a39340354b4f82ae0a3a5a1c5690af52c9659284c696832d0c1b14179808201c20bbc17702f2154a597c07f16252cae02f831f0c792c560ed8070947b12dc5364a37896212b4533447f88d611fa4d4ce2907b925de1d385db0b891df6012830300d1173e0e380670b9e39123bdce4d00cd1dc631085968d2b00c434a45e386c2178c026476b80f601fc60245e38bc602823b1c09702351d6e02380228ea711d43a4c56f0aa5073619281cc8e87143c107473781220342379c61b0de61a4c2fc84f7099a14d42ce472387520ec4163471582ba0a3a37cc34107360d92334c3cd1af118ee31086f28c6f0f3420b84608a67168c12e857e87c715ac19fc59f0af10c1e046811285070c1c3be83e3067e0a0c2d087230c6e1daa141c3e30c7619a43bd87230a66181402c82830df2016c096814b0c361d0c31b876b146e2d8a31dc5330c0a016414186f900b604b40a5861b0e461d0c31b876b146e2d8c31d466987c6186c30786050a660a0c37c805b00be0164096814b0cd218dc3b58a3708ce0c9c5a046378c0a18da334c53307c6183c5ba8307079a1df231dc7150ef518de29982830df20c1c3be805b00b204bc04e8b730b0b15146c543e387c62d943a443e38a660cfc2cb863b07c514ce141858487c70cfc02d805d0a662caa19fcb2f05070f8c14186bd067e26a43bd433f85061af451e428387c6135c141876b082e1c8c334876300b6017c02c860f0c361aec3a9833f06e61d2415683ff06210f8e141876b082e0c1c3be85a10e462daa141c7230cd21d8c183877d00b6017c02e83fb16661a44349867f0bee17e439b8753068618dc1f187710506167c4bb877a85070c1c3be8743050615dc3ad85410736120c156836287c719a43b183fb00be016c59986930bee1cdc3a980590e92139c1f1463789ae26a431b877a8e6f017c02d86690ec60fec59986930bee1c8c20c80bd0e6d1de61b9854d09051cde3a1805f00b20dec5b482ad0ee21d2427383108e470c1c3be83cf0e8519a605886688e170d341b94669860e1df4334870b0ed6100c3a983c70e051c2e33483070efa1cdc5a7466988261604183877d0cd21dec2cf859509ae13bc27689a90e161dc42fc8b150aae1322334c4130b0219a439185948cd3135c334877916eb18dc3b547798cd2135c183877d00be016402e8779061e17e439b87530ab213243a48b1506221c2c15784f10ee11cde1df87028cd3017c02e86690bde25da391c3070efa168c39b82790e452dce183877d1386360439b4b718b0216525b7c59f0b292db6276852c96d7165429f857685972ce418842c5858a006c1654b6185420b1a5a5c54f09112d0e3098596966316842ca4a3d80be01744bbc30f0ef11c0e208834d06e90c1e18387030ee1190e26d89768c6f27443a443e3855e0c4219fc05b00be0cfc1a6834b0ec61d6c1b4c42507c50c1e1838748861f13645a14307947a1b4c6db8369060e1dac187840d0c6d0da602f805d09ae13b45a5877a861f28f4369868f060e1dac51b86430daa0da42aa805f00b22d942638311055a0c3c2ca85a90e6e09ac39149d7831208ca187c05b00be15242c083790ec61aec3a94307947a1b4c6db868f0c860da44eb875316621d245b282ad08062d8402f8059061e120c234830696cf096c11a4b318e920da451e86d30c861a3c4eb87530806017c02c8b650621275e02d805f13ae2cc4599876308220de415e8742947b28f43a144d189be14a42f784d0962315c41244a3d8ab62c4451e4b6180be017426b84ed0e921dec3bc89d116722d0a51eca3d0ed60da42ad857507420e7c3a9875b057a2d6e1a58376947b0da43a4874316c22d9c5b4875308122d6c51e86f896d30af41bd4a3d82b228f25b3c55b16212d6e3a18b610e92155451e815d16b61cdc30282730b2e2d9626e8778947b2d8c51e877a96c71694199846696c31d0c3a485930b220fe420b8a370df21a4c34b861b0bf2181c3798b2707322d6c02f805d16c21dec2718b4a96c3156c199852308be13cc20e859c96b7016c02c814b02ba04b4139873696b313242fc84d296a715342428483008e0a8c1634b5186960dd259dc21f046118962f7862486d30da459d8b4f8ea610243a4470389761c0a59dc369017a161637c840d0e910da604e805b00b22cec2c28369025e2d6a596c571019a09221b4c6010c6a2cec2c2805b00ba0da43b1805f0d1a2cb41f04b3b967602c4597cb2f0df12cee1b48763013a155402d805f00b214a42cb868d0c0a1aec0978b4e86d3155402f805916760da45a9877b09da26a427787710d7a17e43a4870b0c1e2d44264436996760da43b5840f0b0202745ac85950b521cdc1398b5b81621be25acc5550b2e181402d8059025e18de37c86370e45)))) (q (q (ReplayFast.packedGroup 6 0x3b9671d832c9dc712b425d88ac9523155c5484ee19cf617242134d6584a635926c9c3cf1b251b262cf856b0d913b7e1db857c958310842118ac09d5710847554edd88d6133a76dc52b05fd399e34984cc95232a44263491b9cce246a76cc8eb02fa217276bc09d07320d9276ac0b104653b4e1aa8d549da302741194b73840a09c45b94e778d461bc473b4ecf840a080c42e4ecd84b63882765c3550aa53b266de86589d8f094c6c443dd8d1a0f72762c0bb031a08ca48aca1d04e2245273bc563084639da761c3cf0a65158621185609043081c4104ec184b215f275cc2c1090d3ad62048a8c9d6714f47604e8388de393a71fc46f090d386e2ae8e3e9abb0c0c28a4d4b89da2f7a53ec4ed091529de7418a76922329f427584dd122129f653e84df11fd2a9e1a18d4a94f303346ae4019803200841634a7794f210141fd8a7694f329e41ff8aa68e9311bc3a44b6586862d9252bca51096a21a21c7c0d3071d293652b8e1b149a295252bca4f14c60e7452b4eb188da13d42674b7b8aaa2dea6dfc0a11b7e05425cbc405172d3abe15082fa9217242c26e84df09b22432756cead09ba137c4874ead924613ac54f4bdb88460e7c31d8bda86f7106405983c506f53aae2118a1c9d530f3c6b24a9d8a7a248632282869217242c54e84eb1241242e27184e512153a9e0fa85249d4b260c13d8a2c9d3715bc23b85529d333a6456e8401100d3a661fd840710013a5e74b8a0b07fe289274bc3fb080a2822749c4bb10593a4604e812e9d1f13b45df4e8d9d1a1f9c20288069d1b10342038a8e95170f141ba48039006101420387e08f2710343c948039516103440144e989d214f2745c3431d130d045614e778b3a39dc21f4e8789ce0abc5a04e8387fa10242018a829d030ccc232457f879e15fa73fc4230b3939f620484c8968315645a04e77864e13cc291452b854e14aa735c4c90bf239aa739c4a303ea149a733c4db1ccd39ae23684fd099939a619985229523192c5d9491b923613a4273890a9237246c2758a909ccf137c26e89069cc7353c0ea4e6180ca165c30783108fb7398473187db080a1faa731c407081a29e2730c4090806102c3ef4e5f807e01ba72cc7f1081a2a02729c4dd09b62a52728c06103e1393e2b6849e9c9b0b8401d82e88feb0e743fa463b8c7610fa6b6c55d1ad92d661aa80228a7314e4297853109a61a4c1f045398a522d64346853885530aa415084829c930d5c0114e4587422982720c54d0a820e3271fc39d16f538f62378e349c73053409845618ac213e42ce4e358ace127a526c39f149938be1ab85529c5b032c1cb46c38d86040226ac46d09fa13524e6c279139938a613c89e89c3f062c2444771829a1dc270ec4e10b0d37c62ab8df09c370e841cd8a5a9be3136c2358b589bcb156c5bd4d6d873e2dea36dc40d0db535860188df08c7309b431c41bd864a06f25d9c4db1bc914de27b85368c6f056431b4a3d895a28f21b4c34506d12cce1fd8b3293a3138c4e84b5d8b4a2d7224bc31d092d193e012864e971710545c542f3862a0bca5d1c02d1ad911fe26d847e971309845d14b7f89b22eca37cc4030df12df62d08d608953016c02e8b7f03f22df40fd8b890a8e14fc2544b958b422e5270bc0b10de5384601a80569c1701c4704c01b05f5381e24d85ac8a7314e41f04e0580420bea254c49b09520a0a3a0c3bd08b9118e0ad84628e7f0f241df8741055e1cfa6fecd4f03a50dce1d583729beb0ee41ca4df186c2028a587cb0f000200344ec42898512057a6f7c16d033d37a614b82d28d871b0c0814de5855e11fa57fcde515fe138c2708a9095ff379457f84e71539379626c84dd09b62a4a6f1cde3096212f44394de390f212cc5374de194d212f44384ddf895612dc5374a3794d228dc532404b804a012a1f5c09907d5375e21e83308ef711dc01142f385320c04179404b8ef6012a6e5c59f04be15e26e3c4171b7716945f14d5f8a26357a6dcc49b032936de09a806e9b67030c2f68dbd014535262ce8d490ae91dc63b884449b570fb408a4da9824e053a6d2c67d06c5367614384450c42192222cc45908a616526cdc2f90e060b1a6c0c20504e20a1a6bec35f058d35b609380689abb15c41264d59860a01a26abc56d072d354e07a81489aa315442a283969a7f15742ba4be389de16525f0c65d1bee35bc6fd800901852f7e2378484894f15342a083928947129c2a084a297b7156c2ce4bd986fa10c25ebc3ed085d2f5614d82f297a310442ca4bcf89da120a5e6c02b009a0acc2d585bc929b253403442578ad6095c5d44bcb89e216525e4c34106c52f1e10382868f970a5c3e54bc5834e068c66e4b4b89e206245a5822c978713c42454bc188de1292586c5c10cba2c322fec4130291173e03e812302150fae1f5811a800b099c0e380050212000c00785ce800b17fc2fe8e650b9a199c00280668a570aa42a945278a4e163c2954bbb85520bea349c5f90d252ed62b8855288c7105c23146f384a2362229bc4d908421bcc29c85370d6f1adc26646f3884213643798bb48db709d45dd41458b26051436d8142977f11bc2414b61890a120c0238b60977713ac03284c90bee0c4a5dcc57107192ede11180af04652ed61fd842107b5092e202824b06192ece27a846d09992ec615c82c1004506e600b81b8975f) (q (ReplayFast.packedGroup 6 0x23d47478d4b0572355406482489ed302e41e283769ecf15345dd83f49ecb16042098b6e8d37109c0858dd10d353d8e1ab83929ec3093c6c44f5f84de14f27aec24f0dc50a4610a85a705213d6e0238f369eb309445964f578d461bc421f850b0b393ca61ce8f29164d3d5627188849ea7136426e88869ea32c042738a9e9c5f009c03e811f021638bc0264f4f86461b127a6c317070a1b125cec31d17393d2e18286dc9e9310e40a84f47812236aa2f1c0270bc53d1616f844b066d391e037801b05fd092e271824a9517041c72340b3883202cc5454f43878a1c0a707ce0f00993d0615e8bce9e7f0e1c6794f15878a3c5279ec4ef0b4e08542924f298da63c6633e8bc89e2b0af43854f0f89da3c1615e8bbe961b0c5c5864edd89b63b72231c5a908c518de2d0863693a310144e84d5389e2354a385c4110e1535162b58d449def16a438a466b893619ac6dc49d9961a35bc061801100062762597c05b165d13a62ab84e89deb01141634ecb829a101c2204ec59d8a2c2c2718a9e9d8b136426e8aa09d57089c7824e978a86151404d4e7388e20aec2414e5b9e2a122a727c54f0a820922717cdd10b7919b61a18366815b15bc2524041808202b40c4866c9c5b10146b64d5388e6060c2424d499d12008a336c4ed0cd90aae1aa82aa965315c4765466d842207c207ac4230cd902b672d84ed01ea0e640568e8f17be011c5948185017a34f41ba4b29815a03d4594875314992ca6276846f16522d840364d479bca05223a9c46f0a02393a2a5c21f0ea502b605680f519ee13b46a3854b13f2385c13d89609a8f13b46a3854b9652152c77a4d4794ae03d268dc4b5140103d627680f516522fd62c083f185fa01b207ac3f1015b13b472d80bd01ea2ed402080ad029103d61bc854d17e902b61618f19030a3aac07a80ac97eb2ed41bc848906a30d446aa4bb585760d3c1bc4a0d89d6137c5064a8f8ada38ba1f8c3f119ee27f677b8a04915f239c13c88f28a37146c55884051501146e2018409151d0fc60208e5b0a362ed479f88af044608ac1f88146915f02c427680411cb627f428d8bb519ee3cfc0a38149045e04140a580f107e2007c7448d7b012229dc7478483094e10c470b855b1bde3a5c2cd8bf5115d0fc61f8841d1a9213cc19b8526978b11c417d4bb589da2a9e794848487e3046c6aa835907e127f60588d531c4126662c08998919309ec13c88c89333089c5da46d18806111228fc403080a281a28dce5b19ee01042768f3f00da165428f86d10a3639ca368caa716a601b4593855b0da61b443478d4713fa007c238811b07e210c468d893d04f609e479e493d933209f449e4aa78162051a4fecec5031a35541638e89090610bc0c281f5031a355471680ab07a2051c0828e1713fa09e45538f0e93fb2f144fe4ec5890a122c2a78ec5058d3cfe27682fb08e22d8279ec827096a24d25dac3531769396e72d84170b2213b477d4a5794ae0e8479dca5f096a21ba72dc417066e16442768e5a9e7313b424246af805e1aba688c16f038133de0ab85a71b9d300667b8c01034e344279bc2a100453c3612d8f0c9e6b22340c88aac9e67030c004863c9e6301ec0614f2f842a07c2796c4cb037527b64f6806c854f0a9c17f4ed39a363c147694f2b8662027c6de86729def09e44dd4041808200fc77b80708083010427684891e53153c76a4e2d8a8215347168022954f09ec2cd892f12562a9c4984d1b843e2ed2669ccd3050a346a77bcef70a9e062476a4e8988263a2277bc4ed00823bda793c0cb01f53c96696859b1a5d3a261ad811105f60fd2552caa51d122aa2791c41305f93c864a989570742258277fc4b511ed3bee19b852c915f2c9c6a486d90c42110445684fd115d3a5e2ba86d11a8e3c3c74b8efb1dfd3aae6aa8ce71d553c7e2b782270aa53c5e0c48bde9e033c0478b4eab815608ba493c279124d33ee13e8994978b3aac500849319f52d1678d8b44835b06b45f68bc519b13c7650d827913953c162b88e2e808301040bc4de58156008a673c2210446008a5fdc5551bc9089e1128226835b06b47824227844e008a020c18900812fd65fd8ce703662fd25fdc1a903562fea78dc27b04fa21026a4c55b1a913c5e4d6827d12a101060208f171e330aec0598bb7976e08cc11080229e2f01042768f15858e11c424241ad835a06845f94f138ae20d5c11385529df7167413e8efa9e1f3c3c2ce40ad883234f401180ad06e92ca620b8b289e2306240f84f0f84f609e44988421125d3c360588234925b09e44964f0b874224aa4fcca0513f20e844fe4f0982b2117a664cd0b050a3322783c25f04693c166728bc517f104f609e85949e07267413e89409e0309ec13c893a9dff250c4d489449663105c5984ef99df233940d58bf89dfb378c43b8a6d096a29d21f8c41307e13bee75589a29df306a40d98bf2971f15541ce8b8e9def06242444ef5882e056405882330d0e0522779c34307fa0f72025c1cb00953bc625d84b710ed3bbe25d886296c70f2c5b143dd87ba14a2711c5631c461672312c62503a53bb62b385a1079215da4d4c563084a0d144d4859c9a9b35341fe83ff15013536554840915112a961a1834515491a4e3498d4c899f11b42674d6d8aaa35b2775c56d0aa61dee23a877a9dd33a6c0114e239c460e22773c4b91151) (ReplayFast.packedGroup 6 0x2c4a0c9c01318060e1c24d81a90249055602e81fb18190496092890505ad02460488193021f07dc60e4091981e064c60e81551816004c0828e97180601e40fd8c0d0476099c0488209021e0c8c18b83d31836305c219842f06ae38620c9c01318060554605823b041d05560c984cb003a055410444cb864a09fe0fe8c1c841f0c94104c0131806016c0dfc0790b65064e082801303fa3a5c296849f0a9a026a0b1c4350861055611b819e812317fc0b18e650bf6384c0b3823b0cce064c100827e8027004c60e81f7181e07f46058209012230140fd8c0d04ce059c02d8079182203845f280dd00a6301c2dd85c10b860a1430f80770c7a16bc319820f02aa06fc087831d0a6d08260d389028027004c0488c0500b63a52009c091180a004c60781f3181a099c0fa8c0b02ce01e400f8dff1ba206fc08784cb166d004e0098c0b04122f9419281b318220244602805b003a08fc0cf848d0b61004e0d483250122301402d80131bf52cde1e982ff1829013e0d3804e934b2f84167494b8bb20cb24a4c4b1074d240e1048be48ed7147419e435d8bea198416a42a584f226d204ac2410aa60a9404a8d3d06b917ae11d8daf0c3a19841c28de889ff123427f8c1703f2303402e81f5181e07f460e863d0c12166c60d8431086a1144603828502a913fe0fc8c0d00ba07d460781fd183a0c6c28785dd1cba17ac6e884ff0996166c60a8c1b08660f4c1f68c050ed6099c0874199847618646fd8e0d1c26003c0cc46198012002c30c475b86323a7a3a1c6750ce237ac799410380ba37ea072c0e50206037460840e581ca304232fc0e301b6040e11b820917ca040c11f8c0b064a30740fd81f7181a303c0b381a70326370c029462f854a1d6a2eac5130661174e0788c108027126c1928df71c260b440098db889833064105c0f7182107160d38cdc832b252431781950e8606a460583171bee06f66fd805d129506560ca81b317ca30440788285180d0656317848f0a1e0c5c59b820b04e20654168865f1bee174c2ea8675098206f44818b5f0662101429485ef0c8637ea0cac00d062e37ec14b8c130026001c287862f0416070c24785bf1c261904027819509822f94605847900760bc460481c5129707e4606462f8c5e37dc4a4c1cd052a0a6c17d8c1484130384608415384120a140a948cb9196252413e89a4919709ec13c89328b8f252c13d85c691932324465827d11b53e967808f0b9f4a09e45f5827b1e153e9678183a1128f251c13e89a29623089c5884fa3852e07326ebc3171bad3e8603d85b29f3f01742d94f9d874222aa7cdc3311d3a0132569cad30976226a71dce3b065d367613984071b391dc613987709d472c4c5f08bed80220b3a0d2cea3035606945f64ea399b206c45f94cd787ce045a5f8c1a503562fba5f5c27917d309ec498493597d2335c49a8be919ae2faa493c27b124d2fa60d781b1034a2fc249ac1a917d1173613c88428b8f09e449a410980fe172c2e385cd1bd601dc2d78e4b1d4604227ccc03b00ad3e5e1f282f89f2b105c0ac8b629677094459d4b8f8aba2e3a733c2bd06e52da620a83bd16d10f6e17684dd1cce0f6a7c9c25f10393e461e7856704be15f22efc581081e1652296c5450a9e127a261c0250986013c2ef85c488b311642964cd7835606cc0d88cd6967b0c7459e4a9d829a2a723b8c4070ee133a62498ce89f1f103c1fa4d738242054232dc07f070e35cc32d4005824200127c6c54504593e2e2778b6e9f131374206853c9c3f13c41618e1e9f0f01bc0f74f8589b22dea7c1c275080e14f2215c3ed085519963328b9c82b7056c230494d973a0c0c4a64f8184fa26c27bfc5010a493a9e0fe8ea69efb02346d5417582ea08b27bdc22104593de610b8f1789e23c5a7bbc4f109093aae75580229eeb0d4c1534f73869636462b88d9097a316045e84dbf80f636fa703c03500e133e64f682a100d9269e20c837886e70d2c1b9494b934e09f44a54cdd864a381a57ec3851e612bee57d81af034a339257dccdd035233624e6c559081614f245fc9cd144122e6249848f19f119ae19282970cd518c645a86311176231c25588c0916b2bec45f88b9096222d245fc4ad096e22fa57dc4b5097612f457d46318c622c0c2598afc8c6312bc25c8b0882a7054c2d786309ee312ec3cd4f6f80fe042a7b6c3ed05f13dae1e981149ecf0f042304edf804a01325b8c05d00b630aa2ebc5d70ba12ace2788482921f1684233490d95de2acc1d08afc92130bc4483c21f049e010c1174905801a004c6da490389ca137c27f48ff9ece0fd47578486919f13bc0f5481d8ad23b7a2c4cce7119e008a1dbc81d0b1223fc1db890f097612f4483890d11ea352c7478185031a240615c8bb111d3339c467c0a7045d0ede47f8589076e233c5d588e891ff0edc12d88cf11d309ec4744589903a242425a84b3121e23d4486825f0aff167c2bf43b79ed6243c129856b1eda2434371881d076e12cc48443b78ade20741db89010b1224347b6890f0976241c47a8e8f09da0ab415e88ff1e520fe420183fd120a240c2d28b709edb094c19f45898ade087c25e84b9121e241c47a8253030a15e42c78589177e1d246c4808f17610ede2b78f6b121e094c2be83b711e93dae40e84b5097a24247b5890c9eb3087c7ac4f6b84a215bc10f84bb120e))) (q (ReplayFast.packedGroup 6 0x325c03d822302e200e408e8135004632dc14a8e0703be33fc0b38d211eb6348c1c28b9d1ae23a820b3c05b006235842f08077093a1b3c0b38cee82d72ffc0b58c6f004e08bc111823502e2362408e81470e6e04d406f837d189e349c76f85bb0b7a195c6de80a51a423d6c5ce8d2282d731bc5ff8027023a325c03d8763013e32dc2f08ddd00ee1b3c0b58cee8d9f07e43678cfe8ec731bc013811d00f6027c2f385c1026a3b7c627414798de009c08e8cb700fa395a033c22f044608d46058147181231bc62781710a9e019c0a484130ec5019e01c811d031e2ec40ab8bcf00ce085c6844147989e31bc0a0814701b6164c2c88c97023a055c0338d091ad6085a605c0850469302664b80db0bfb17f46d6406780f600b404f85e10bca37742e58067038e33fc0fc862f970e33ba047c553045e023c31741ab83561b12603cb731d7e2e720c5c4f10316354c5d843eb87d60c1c66b8374980b1f5425a878a8317062c24140dd81ba11820c5cb1b0316122a601c60d1bd63a825f3cbe701c231fa4cec3a113392016202840d10092fde5fb8cc30a1a33425fbc5130a1633125f8c2d9094d27ee08983f4936327ec13c89b0816f02a405b802297cb15b430f4be1805624125eac5631cfd2f4602e8e7a96e70c745ea42bf878a0afa0adc5a902b5234e2d388d28be709642f94b71862e1b1227fc56d09fd2dae0ef8d8c96cb00e417848cf842a233a5afc3811e9d2d662778f2e96a304cc3304b3d80b22dc259bc5591c352a462738a90964b13945b94b1f880a2c7a583c3fd16c908961128e9a87ef010c6c742d381720b4a1d6c14d1b39035e1d680d707ed1b9e27786e695d3159c71e81fd17810afe05b82bf06ed2b6e2ac8b2487bb100408383dc95830ab45df415b882e056a559c275098d29e62048f2885ff169c17f40fb88ce368407d4a3d947a2c2427e8b0a947b13dc27c8b06946f09442c480b51b11075e13a8065081a353c0eb49f189d63e0a4f6c45b066d0e3e1c7846093b3094c3714985845a15142bd469385da1a4c26640d786962d4406b839292eb087c769432f862e0cba2ebc02f0562175c03444cf89fa133a087c10f09411ee616e82c48f430c5c4ec479f8f721e84135879e8f7309c413687b892af09d413788e6928713dc76e4907874618fc3068150814b0d8405249059c1e3d222f1c07d0bc5240e02f8b3c91c7023c5ac454b843e152c77448d389de2f4241acb1b1565199e0c48bb68cc3023408a465f99ce27b42a9461f87720e4a30ec92d1285186654484eb1231185e7d185ff864a16d20a2c4ef028917ee5f88bf70362336a2f9c3cf0ad615f22f5c5a709de27c22e9cce70465170e5b584868b6311bc75c45ad920e3d72118c21f04a202d4118453784a21b8a27fc475093d132e10f8a78898309cc13587bc892f163c146436395822b6a17fc21505190b5e277833885a70ebc5a8427f844602ac4eb422984ea13ac730420b84ea13ac032840d1cc5071626c8eb0837f0af41bb854d179d06f62f280a0834f069c13d827d0a8a3b344d141a78ade15040d381bd130a255c15e8bcf130e12f441a41bd8ade06f20d3c56f0ada25d42a08971073a2c9c369867d034e259a0dec4bb1069069e1a0839d0aaa10241b182ad055e261424184d709e2386c469826d1261064e2ac8ef2821f153c2a0824681cb16440a44091946e28f46ef8a74809f113421540138026043c048804f06fa0394068410f837a302c2498193021e185c5f2404f832606f4605810f17ca069c66e8c1d03f6124c6068df30c3a374c33085bb05a6001c0274091821e300c0df8091183906fe0878be5032606f40e28c0a837b064c0878be5036607e4606810f17ca132c70a805d0c7906660db8842832b08a43174193981e064c249810f17ca06540cc41ab8056238a0ccc19303ee30740878be5064a16b20cac1ab032707d4605410f832a30740c9810f091a065460e8013037a305c6d08c1303fa07ec14b8c0b181a082c0d4805d02ce37cc60c8db50c3a17ac3308c0305a60df40cc41bd832a307428981fd037d043e0de8195183a043c0c981bf981606a42498195183a174c60381fb181a37cc6bb8de6821f06f46058493032a30742e98c07021e303c28981a9182e368460981fb181a082c1428c1910c217ac0df828a821f065408741bd84fe065624781bd05060c940ca8c171b42304c14b8df8837b0c940ca8c171b42304c14b82d11bee13cc0de84a2832b13040ca82830a160c942e98c071bae17642ee4195832a303c279820983ea128a0dfc0e11805066632f80d0818f0c5c1c280c7001a3a8a063c385134902460fb8c0f17ca07f42f98c0a8027007c0488c0500260c8c18e8c1b02aa3052009c0c70412302c0098c03037e066460e41bf818e08246058013180601e40fd8c0d047638c20ccc49b0331031e0098c0306fa0824605823b018e306c0488c05037e017c60a820f87da10ca0dfc013037e300a104c0c7183607e460681fd183a01740098c030bba0464104807915d108260488c0507a60fb424b8c1482ab0fb417f40c780f2004c6018209018e37ac0aa81bd181508260aa8c0b046e004c601841d0122301404c801d033e355c27f41558026300c11d8155183a126c0098c03070e01e430c8e0c82ab05540c9c1f7181d05560098c03070e01e40c98c1d02aa) (q (ReplayFast.packedGroup 6 0x185a1c8c3251bf10d8e30b8c9c83db03b407b82f0810f021c16f81ec85e31b3c11741ed83ea07f4293408782da00e404381631eb237ba043c1f503fa021a086c56f06b5021e03383d91d1e0d8c296810d00720bc479e84ef02da0f541998049010e06e40fc81ed0a4210c471083911f4a2f9a1ecc067007207d46f781f904a2385c7278521179e2de4178439187b20e442cd8c8687b332946498ca7070210e41428a1e872301742cd8617193d0d8e03382e086b7087c73c43599bde0354379420d86c200c415a41cd850a322a0b0c58102c106e669e8f6882c3154c1ad816082c72f941aa8e4882c30d6401140c18742224a059cc931f463232033c2dd1b4200e40b6873700ce07d46f781f903fa149c11b85f30c6233e4757848105720af45d88f13044e01e405980f101ce09243d683170182142c2898cfd1f3e324a060c31700f2030410685b31931030603c8527093a10d40b080c1062e325402f8d5f0536017c649848f1bf1058618b85f50bb20cc2059c16d00ce37bc2f98da103fa07d4293863117621cdc05380b281f712d443140b385ba18ba04dc39d0742225a033c0670ade1cdc379822b1cf1021e2b7816d093e11d451b4067807205b40fe80871eb61dec71a8066810f03ec0fe87370165019e0b681fd0a5a03ec08681f900721cdc16e8d43170607d4246808700ce008c14a816080cf1cdc0538067013505860fa816d0072045c0fc82f11b4207f4293873705ba008c15b816301621b5c0898b850ec627ec218816117ee07341c88d171a1e196c659416383ea045c6d081fd0a4e1cdc16e80670ec610c41ec816117ee058c636850d18e5058e1c8868082c317fc24e8cd31a6232ec1eb8362810f00e46d0852705ba350c5c1848d0166008c14a82b7010d045e12d828a821b03c46ea4087862e20a40b1849d086a0cc40438674816714b46a182dd014e026c0dc80b30e06045a07dc73705ba05b46a18b8303fa07d40fc848d007212045d88eaf093e201418b80fb02c2142c0b180f101ce3a5c6db810d041b017402f8d02821b1a7c62883031a4903ee75783170902127c71e82bd057211e46d0852705ba2e0c24682ad01f608341f3843508ce043428984be88cf10d42858467097f175433a8641097e0e744b9827d1391119e233838518ed119e078838519150f9e18b852707ce1272106c527170612341068e8908663c2424e84670a26142c21b8d1e88cf069c564420d862e149c10683e78a26142c086c10d1a25083624e889d15ae25e413d820d02ba16a4232876319ae119a07dceaf062e38f415e84791b42149c16e8b83091a052c3c9843d093a11943b18433011a0f9c07d85a90eb60cc433a86710c8212fc1ce87570c791d6e510827b12f1058e0b18cd5199a0c6c086416382c20c6c0b1810d1a05058e02e81030eb617746fb85d91d6e0cc40b18d3482c3341c69b805d02c120a6289850b0f263472402c737014e1eb60338e968f27144c28580c719251cde06a87368ec711947c78432841b12f45108a0f14f2286204ccf1b1051019e6d080670e6e319416e8c71070a07e463581fd00ba31cc1928ea280cf0264033873705ba36840c486f303ea37bc6a181fd17ca149c296822f1b1603c463e8ccf17ee0e14566889d09762b5a033c7371b42083412880668c67231c412820510c908360fa8e070e6e0b746d081f9041a03c4033420d998230ec07e8cc3038e096c46440998e6e0b746d0816d029608345b282bd1762026431780fd03ea07e46f78ae904b607f42468b830a4e1a0448588c9050a18cc28688bf1482283c4d58a1904da2e3a106c6f302961cdc16e8da103f207d46f781fd01fa12342938681041a18ce6518d051a7201ec02e838516260c8c18e8d3b1eda34ca106c28503861434106863304b61cec1928e248d03323c68a8d1915fa0e143404391850a17fc2868ca31a720e141c845ff94663bbc52041cd990a328c0e6805d0bfd1cde0708d89045e37bc367c1fd0a59043602f810c8d030c941ae462f84a203f21c8c28510b6288c25e8a2081bb103c2d08353172a15a421480dd07210dae1b58d688bfb0ffc23684f507b516d62028792893b2a8c57c8ad707362af21c6c8050fca101c546423b87063a820b8c40d08121f420b5c03b0591051e1a98390812f396420584090fcd019e03380971cbe08d204bcc6f189e00b464b807b00ce025c68481f519de2e1c2f68dbd02d6027a04bcc6f189e00b464b814703f233bc11d8097196e048c03d86a71c95025e0338096828f313c637806719fe051c0b5c123196e025e0898097045d051e0e38c6f005a325c03d868080cf31bc08e8067198e05c464b8147189e00b40b5414782e2325c0a3806718de127407e417180ce05c42fe814082e3019c663822f046a051c2a885451b12384407180b31a4e05c465b81430b22105c147857b1c0e077c0f28cff1a12099c14289ad133a268a0b8cdad0e6e0df41c683ed1a46017c5ce831d0b69051e117822300ce331c6c4811d18de2ffc013816b192e051c3d68d290e6e0c8c1be8b0f17fd05ae03d809f1b8217841428ddd02e1019e033816a893b38440b3807b05ba3484018809f0bc2195c6ee8fa31a562e1c0fe8cee82cf0474290406798de047411a822f01b6325c03d8167189e019c01681c30d0105c668481f50c5d059e0798d2701b6) (ReplayFast.packedGroup 6 0xf1438187d10e15043e251810f109f243425684bb109e09e4430490d921e12d4518827913c9220e1d088831219256625684bb1dc6236e1d088908f3f28c425a885e883f1e7c20f826f04ea236a0c7c0210036063a441c4b5111d21c60ae8b628d3f1a7c4ac8497100635b234fc4ad09763b8c34f8e2d1105125e24b88aa821f21c40874959913212d4565487184aa169c17f824f1eba3d84147890901a6091234fc573095a2b4a24bc4b515dd0bde17b869f10e110462d384970a49091e2b7821f049e3d74484824687eb0d3420889fb011a0fd2493c403081221fa159c5a50565222e69e8f1e900b3c6437847bf91160e7c4464523845e036412444a3821e14040ce84a28a231e2425d87be883f09cc3cf43f78b4a164c229852286db164c2c8852486b30fdc1bc410f9eb215cc3188359021e15cc28884b70bfe12ec44e811706b2155470b879b083e224c40280b9114e2144212836c883f0d0425b84bb1c2e1e6c205839d04e63a1c44343598ae6045c4938511097612dc2aa88b1113a0d6444983c501722144381836d083e229a1b6c3c50e06221c45384e706d90d661ac8510927b09e44284359873e157420384bb096e15542ba83590da611ec7af8850924f144425d84b71c2e1e6a45fc4eb03ad144645f851104aa3bda45fc927117d1bce04e86f2924f22d44938511021f09540ae819d021e0a2a414c56f048d20162c083cb069a2eb438582250fa30adc05b410f8ade07dc08740ad833602b2288ce170a21141e21185551eae141c29e45118fa22bfc3c9851113ce09bc20388291ec202745fd8b21073207b455a45118f26101c25e8805109a09bc6b68f591131141e288850717b5249e25e890f90be09e442648bf93ce20a613c8a32900b12f426c88b68fa32bc425e88aa8f27202425e87948a5b2ad425e888e86ab0d5477544ff89fe1e4c3e841718a5a05c23e9c7d504ea23da3bdc32b0db50ea6142877a871f10741a5841517020ea41c747ad8b02103c4b2479389fe101c52742858f2609f4142479392b212ec415477b92c209f44dd47798b522e4a0b8c17114851d8e12d853a8e8305ec04e8b668e6f249c49e417782ee0702375c27710a91b3e12886808d3f12d45324681817236221b6c34506d9196e32d840d080e291232dc7d3080a1f3a320c3c102bd18be52f839f14b115262ae839d137d150e1368b7a8a5b102c20487ce89ff102c20187d2897f0f340ac890e893b365c76b8ec685ef12ec25688728233046417b447582ba2802233c0bb1bc90fa62d28e6887cf0d0456d43d9831213c45cd43d5817a2b142a889a6878702f4562855106e90e4e2d38b8c86db09bc1ee4363862e0b3a1aecdc51d410d662058f2885e3126c67042b3882a1d02153c0b917590906136826f0f5507361538d85044615440e680b916ce096c1208379008e008c5da86ea84830a9c0f683c50732361412085451712153c2c983f908320db4241829512360acc5fd82bb90f229bc2578a68856709b413787ab0f0a12d43d342a78172096c5b38d850a8a2e240f683c503120bfc08b42958a9e151436784a483db02e45b38d850aa20ddc023825b044615145c481cd03da008c15d8117008e0bfc0c742419b0a154405c824106f2164c2a784831b0a15441208f690a8a2e2414289ba848302e46c2854517122d9c11181cd008e008c15b89bb01722d9c0e68d850446011c1208023056e0624142c843097626d2120c0b916ce011c6c28223039a090401182b7057626d2120c0b916ce07340238ebc83db0afc2c482b7037107361108d8482db0af41e185770b1e16443bc41678a82150c1e18b3482c700dc02b4117822e3bc46f08a66822f29d46f084b910f1001601c800500ad025612080cd02c20252089cea3001a2692086c3ed023503ee02c805f186503de1f482a6800f0d74061400582da001c07380eb014e02c4089803900460a540fa81fd03f2148459e80f71a1a332c6298d01000a32e207bc48f072102ce1ce8ad0810f15c41c984a70a9215440434007800e02ca070c5ed0b560aca05fc201040e249204cc5570ab22ada049c05d00b2017c623406789de2d72003c2f102da019c0788007017e00e407b825104b6097c0fa81630372024c0708e8f066610c478080fb119612ec04c40fb925a3e945f5842319a50386178825104be096c0708f0101f612f404c40fb84f209ec25e882681c3166413c827b1271029614b83908127019c17880f705c1021e5948eaa800f05b401c800701aa03841ac822f0126087c2c481fd09fe0342003c087000e07d46f781fd0be603ec07380eb19360a2c08680a5191504360e68c7881f7001c059c6f31bdd02962868a3901f62902003c1fd000e03c4073852d045d001e01c816d03f207f4246800701d6029c058830700460a5436b8b3d0722326a003c16d00ce04340f681f5022e00e40b181b903f207f42468087009203f412f83d5000e02941b18ca51942319c1b082851432286c25e8858814b32446468c61016600c432c8dbd02ce02921b1c2850a1a1cec7808a2114320e741b143d581fa2f9c63b8c5f190231ec2868361029f25cc50c82771391001e0038c81191230946498c67005a049c0e38285029d001e1ec800707a90f6602e8059183d001e19283911bf6001c00882970bca30846318127013d0f5663a8c7b00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x12d443482c310ee0a142aa819885270b0c24088770a7e0a1420c829312c209dc4db42938aaa21dc60284a311ee1694276828108ea096c1498b9b03fe05ec0eb4481858621dc1428555083221a424084b503321bac4214199903613b412d8b9b02f606644ce448185863cec20c855f10d2128c602865b10ee00a42aa88f70fa6120443989f10c8a20ac1cc81ed12c20534721448189fe256c24087d314be29442af83a116f521de17b88758312354c7bb8a7d0a9e11c44eb8045014e008a437c4eb09ba2472436c01f0b1121a61618875096a29aa42dc4f316e920ae2aa857504621b4a3f2c04105ed1f5e2018b7a883300a441584b512b50b0e16180290e6d0f0e0c28d3c86a3106405e8bb507860d441ba454387ea1c0a29fc53f11ea137447c453f89be13ac524449989321f941ff87fe893310342008a86858707341428f170a7e0b0c52984bd10d10b0e29f849900520b0c2a1827b12bd150e25e8029058609ec41544998052150c25e84990ec620ac2af8875103621bc42183a1080609b47c244998a8612f43fa855502f614fc24c899c8a8700a429f895f0abe23ec42d87d70ec623ec42d8e4514c2100c2a189b88faf00a44af855f0fae206413a8b7b17223912435c86b04d609c4472486b91e209b44d54867852a08b242dc85b14e2137c47d485b89b2139447c4819881610243f2453f805214fc39b452584ea09cc40c42098412149229fc02910b614fc4a9827d135d216e78b82848a93096c2c4453f80520a1427685a710ce3a3c15685730082216c5e0853f0b2a0fe42a48f291f0115264ae88cd09be1522433c1f51efd216e142856d1a963a3c023829519f21b923d7c26f04da1e122a4c55512a623344aa87af081615245594857881222023fac2951c551bb62d3821305190a16014828481df03a4077828e8ccf07e433346c18fea12d455c403f807e010c0a4464d84e209ac40b84bd11c90ede50683b709ba23ba283c6c1097a12d451c410f821e12d42588f531185043e0878b0509ba2a621acc4070a0d095620286ed17a9066e2788964821f13642718a96811f023c557840514fd023e2018eb480531b3c01483590a96023c087853704a2385c1e581891eb2215c26b8255033612f425a8ab90c9a2b445c78a988337140c38a819b1a5d215e1ac810f0a6e06340c280290a9618bc00f8a368933126425e881b033221d224cca71137206dc47d419b833613dc24c47f5912212c444947158e2a12c4448839d11351c56449839d113909562c782550e291fae17d87b08fc721ec206878e8fab10243c647d190ae21645c7885a811f09446c48537011e001406a82448f7f13c478847a78f4e030425888db1159030606088b08f4f12f425a8af507422ae20dcc2bd0f1606140c681b88d831b04431478b890e170c238823c8d8312c4430419b918612c445e408f86b214dc014854b021e023c1ac819b00520b942a5466783ea07aa32fc65f097a12d455c840315e9197e32f84b1115a100c448465f9162100c449454b8ae6378c43b84b514d91296136881886f32a8c25e809b81361efa1acc19d021d0b0e42a84bd140506762b7819d1781066e014833a811f0ae43e84029821e13b404780290b4a0ccc6b5408f8052043c276808f082a39cc161819b1aa602dc333419b8052169408784ed033635aa161c01705860d64487419b805215cc0878041064e13b40478e73082a066c25282ad0906153423980b706f112962aa8c0509461b6c77f881a8947219c25a8a46890329ac26f88f686b339cc241854d0a8e15041ac419b89da39cc2b78e8f1a9611bc02384a5033634f432f42318a7a3e2426f83b6811f023c0878189011e043c27681718916121472d854f008a275a047c10f011e11c45e782ad09da2d8401485a50ae601041188ea702e22d4c2aa8251048a2e446b583270f82107c7c784a3096a23dc52386db0fa9023e087808f0a963bd42408b3a8a97043c014808f0a96222c53e454b89da169475385410a9e0932118ce8f1a96011c118801f05460a84036854a846311bc04740c997e2149a014c10f005213b41288231031a06140648901179d08c6128848504620322317cbb11636120a1bdc2bd06f5032672780c9163510460028bc0853b1fd43f5415f964e2fec3698da5122102563d384eb0fc5023e2768bcf0d821212014c0950ae6043c020829d005210447b9808f0ab6057a208c55b07320ebc0afc5750db22584310815f096a297c52c84110fa9057e3c5886b082221ba047c08f096a18ba047c86b073e21ba014c251021e057c06480291636063411840299b12043c27684850ae6025414e886d02be087c5e78019019a295c06a80d30052023c12189a51df2332442a49a594ae10c40fb8f24933b206c3c5820b10cd258668d885482bf15cc087829d09da21b40208e4f090a0914002815f020121b61e8821f16590a7614e82550b4e389c7b0429d84aa0a7412244a390ce21cc43a84a310d9243e245848505862c6a486c08b0465222e0648d548fa3061451b441188463b2a14ec1fd03ea104211ec473016d02562b9810f008213b47478d4b1eb2011c237856f012a39cc25282270336222c0118d3d016e372414e4095808e11bc2b78019058e2d4c1e88a4d1782001401487491ac6025411e80fe8f4b09c413987a4894713741768e6a878b) (q (ReplayFast.packedGroup 6 0xaf45b48b8b0f1602bc1a78d54807f02540cc814f044600fc1a840b39aa609fc5d88834807f105c0ac80b111ba00fc212408f812a023c2198029012a02cc0478199058603041bd84a1130e25b420280ba818302cc1bb8378811f023c0f680b3012a2bfc159855f0182361c1ce8e2d07b9030615980c10fae1442087c2951d99023e0f6855f016602540cc810f06f60f0c04780bb09022a8a1e1c0b3012a0e3632f87a716f5088e058825b1d9a055c5b3822104460634317858f051d07b62af80b3012a06642aa81ed071a14042b6849915fe14f4369857507d20b4c2c68292871b0fe40f6c0b306ee0de42aa810f012a1114059838d080e14f4369855f0f4e15d2059c1ed012a10cc0f680950586120405941ed972214fc04a81ed172212041a8414f9722053c04a835184f6141a0f6c0b303da025423f41ed83320f2c0f683c28167156c0cc83cb021e02cc0588159082e0d4446e803f07aa109678b807087ab025425186c1171e1092059c0950aaa043c1bb814f016611143608575081638ca1e1c0950ae6096c29d814f0c6102f605e83d5134e06341e143b78efe190c3ba40bb821e3c5c5bd80950052155429a855f076e264c46b893910b63a0a01fc2c1007e02ec2e1415b88c60b640ad4425910e12d454c438d916212d457a4377812a066415e878b030a063469e8b8b071a00a405b83ab076e0e640878b7a816f0af41bb8b3508e202da087c095021e3c5c48543dd910e12ec549439d913a12ec5664285868a10941ee414f812a00a41bc855d1e2e242c5c88481029e12f423a87d1050a20bc13b8844850b2cdc4188277108d053e014809506f215742408b911e2e156c142890b16f61d6c1ce814e8abb0de42a5cb910a7d144655a84bb112511fe2b9827b0bfd0de623f8481012a11fc1bc8511097a3c5c48587db0a4f155426380290daa34fc6a088308a2311fc24085108a4b06342d84511805202541db8aa308fe3c5c48587db16f511fe3ed80950052140425e84b7115622dc2968837074211fa280c7db012a10cc2af80c109ff13fc5bd40c1856603041d084bb15690ace1598af089ff025457f4445888a12c425e879689472b4425a889c8943261c1d08972893f3dc4404449787f61f7a142c8190509120674181fd083111fe2af8f8488cf13647aa44458f3612d440642c380520b0c41e44338052262c25d883c884322641cf88aa87d30fa425d88b1073e227220fc4bd096e3e7429643f9812a22d21f4caf1073e2b32059c715096a02cc55c43b78aba157c4bc42c3896a263a159c4bb11610a1653f840d0fdd08f61d58b5a834f0af453e4095812a06640d3854a83af096c17f41a7831606240eb80a70465057e10c8638812b02540d3819903ae00a40af8ecd0b8e00a425a8b4483af153c1108223037f2ec45e741a782be025467b884e812b066404a85a50666069c5b684ed03ee0fa20d3c53f012a06642d2833310e2164c6b540958566057c0cc80950732069c0e681d7037e149432d41bf839a075c05c891b0b6a0e640cc8555098e1a7c13d864b06962d6c15f82ad056e06fc0bd8bb683af1e7c25684bb10c106fe48d80290aaa0a1416184ff086611fc0eb879f040220da0d3c4ed1e8239cc11e81be812b0acc0cc80951e820af42a68f68812b069c0af85b50ab62fec04a84b5076e20ac44284eb10450ede3c684dd0f310ace2b982b300523e94159841f0fb6057c0148bfb076e09ec5a284b510de25aa159c3f902be066421089590ae6220c15943f983320fe4210c25b0841025604a886f10562a5a210c4ed173606340c2886d0c5d0fe63ed891b034e2fea159cee3092d069e1fc827d0a2209d4251415f82be06641598f0f0a7d057e0af81991f2a10846a581991d1e0ae40af81a714ee3a246aa44418882259c204897088831014201896288430acc29f41a782be069c7ca819887e708b411a80bb19cd0db623382328413119c673822e834f0acc0148f0b02be0acc0cc853f1d1e352c3a982ad05820ae40c2855b00463a242ba86d90c420fcc6a58e8f05720614233875309da11bc1048d4b030a3a3c15c82c108de05e4280836d0a4e351c193814b093e11140d3420983ea05e42808209094203940d3814b08821084211891487e700a42ad83f287f30b0c1368480856733dc0af423182ae373a0afc15f033208c478785b5077a0aca118c15f07f208c474787db0b4a33e45c6423182be15cc23a84bb046116d640184bb0b1316d443f84070f1908c61188a7b081a1fb2118c40b08121f820afc231083e14040af43f38aaa15d45fd86d3076e1624496415f8a9608c4014875303323a3c15c82fb055a3c3c27683e9041210c42c886e907e63c2c0af45898cfa14f45e489108463152c0cc8d4b1d1e0b0415c825b0b11057e2aa8bfb02be2c9c488834306821b4c55f82310fe516260c285888cb709c43d284bb0f0915b605c8f428a4b09d41398525097623b22a5c2130a7d0ace05c82b28a7f00a45a284bb119513fe014878709761ed2251c81709762382109c21304b62e7a240c029104e12ec499443380523a4c4b442b38e060ccc1598b81086511d63f1840b0fa910662b68bc0858700a446a84bb10290a4e1a582bf17ca0a540658eea850b00a44c484bb10750666161854b058615cc3f282c30526066425a841912c209dc42141998526) (ReplayFast.packedGroup 6 0x84c39b415d807e03c410989fc81e30ba401f845f01ce08d40788d89045e05742a28d931e0108d604280e701e208d2310c3810c4118be211863b17a918865af865d0b6e0e9a30ec60b1ba218346f5807f1d42042c1be855187a610b21cec0b90aa20e722ffc25f1af117ae12f86808a4f0eec29345798426280c13c89b88353159c6e54161843e15bc23786c904a6085c3718bbd0af206140c687490b1e058424181a91d8d177610989b08aa315446c54497922e0804453401380260132057c0af092d17362768bbb179e12dc17c45b589da0aa615482fa8b632f145e7434f80be0c746fd42cd89ce0abc5d9817b0bd63cf44678b59064e13cc0da80611dba2ce4189426380e62d22070c3410806108c1cd8bd5069e388c378867d0df200c413182cd01c1168e2ac8e7c8b2305f441f41e98d0e07a422445898426173442a457b862a0c0419645759bba195c1c3832317da065a2b2c32319e5010e6c48043030a089c4ba454d8a9a292a2afc86504f2214a2a6c7d911fa14d610088be8307060c2a68b8a89130b0415c84891761089e2388571044e14d40114489819e2c420c1c4f108e6060c244454d8a9a387c69e455d88da2c622adc41d0d6d155617f8908848b389c12243558f3a09bc42942298aae1384114434f900a2f52114c56509f2108c759416d869e08a40b68354844b1604112454b8812284a2a1c107160d14fe316868887f709f4428421583fe08521e2c6d703dd0d361578366844b0d3411283c485ef05f40ea4229869e08a20b6c3fb05ed059e0b3816c86b3158c1ac434589c62e5a05dc3450175085612d877880cf08540334535819e092204dc5430e061c2c150809a8a5b393c2424527819a03f20f8c4f103e1144620683108a0f05344fb40ff81a203fa1b6c54f08e211cc1b644b78b4a177a05ac0b50c650e4607382e8817f1e744448065104902d605f8a41017e12da053c0a7016a008a14fc29f072114067738aec89ff394c7a844bf87321dc225bc20311e512c60c889d487ff12c440083ff0fcd12c620684011511129610a84ef03121efc4a7848a894700fc78044a1833e37bc7bd449f830a06fe58d81be8933080c45f4497900e1fc41cd87f689270cec170447f9022101c57b443388661f3413789ac88eb3a2c1b3446783fe3942232c80f081a2a6a231c5570d0511164898a8100ca1fc2219c27304d61f121d6c32b075910961958770884310244e343f997d6251a138c27111e609c41fc441f881a01946fe43c7878e09f413d899a878f24a413c893e86f30de41e38b028817187413e892d133d0fe613987aa878f13842738aa086f70dec55484010fe10ea6781827904f624aa1cec3c706ea16442bd427184ea09c43e6437989c6138454a4355880e2a0a109c25b042602141ce8212830f0fcc0c081870411084e12d82390425090612089570f89084e1098f5906f1084e1bc8d8304263bf412d83f906f20ea423787f5008608ac0c2835487f30a5411743f593ae06242a78f7686ab2a3c1aa802287d301ec6d943dd94ea292c1958a6286f307341bc43db85f201b208cc1190bb90f56249848f19e90f0e12e8f8d1751072666c8c3f0392338a142c26f05090ece0fa828c86f300fc1bc439d82c608d2009c027004a004a1c6c88905da22a21bccb9106f10dee20583fd10010de612d80ef149a0f4452d8a63084610c46964377892633d21b5cb01161612e44624351932a09f44f940ef8b46096c6b38ba90a8a03bc117434f880a0ffc20687f885ef10041ff87de85870e84368427f831209fa15dc14b08c90ace20289bc854706245a5822d05720b04673429d8b02103c6dd42938eda270c37d41ef83de07cc0f8427f89e22a9a0c5c27f031508a624b87dc84470bdc15d40dd876603720f6c417097d06a6151836a8333007c74440fb80b603ea04cc5550131035e2b480d6829f103411440c1805e3d2a05ec4dd0d2502ee1ff83da816f0c5c36540b388122a42057c29d07420e7c3f4409b85f60fd201fc09b015e00fc04ac25b07b1023e0d48d0a807f02bc04d803f012a06640598223011d02ce0cc809b015e00fc25e82230f5e1e2413a8816815f026c01f8095033202bc2788f170312141c2458273058202cc22240af807e025443584bd0c9a1294420409b812a15cc318809b015e02dc087809b015e12ec01f80950ae617fc1358850816f12ec01f8095093e09bc42840af8136025401f89e704d609bc519810f1011026e25e84b7007e025404d810f10be09ac426409b897a12dc3c9826f1099023e04787c304da1ea2047c26f04ea239201fc029011e12c425e803f107200a401f80af011e12f404d8467090220bc4168b8f106102be04d81b90331026e01f808f097a12dc0148836807f00fc057855f011e12f425b809515fe026c05b8b7a8137026c01f80bb015e023c25e84b7084102ee04a81990ae60b4c2c682930c6102de45584051101026e01f808f012a02bc20f809a815f00fc2a5409b807e023c04d84bd096e025442b852c813700fc2af84fe807f026c0cc80af1e0a164c73382bd1c7e023c25e8467007e149405e81851a7a02dc1cc8589097a149a04dc08f097a00fc04d8927111a101443d409b815e023c25e8467007e157c2aa853d0da615d4240809a815f06640dc808f097a0254233803f0abe0e3201fc199007e))) (q (ReplayFast.packedGroup 6 0x132022c003010602e402282d905b633c45f980af19060e140618ced0e062e7461f865d129e35bc09fc1370e1502be0018045017202bc061c2a1067616d416440af8106000c0698cbf05b62fcc16c8cf119da02bc09f811d026e030c61f8cf317b21c0a09fc94f187e1c0c1be8381022b10c467940af99da02e4041800301a632fc16d8bf305b233c46548115129e30fc381812106fa02bc2f986c2822b020c00180d3197e33b418e82db17e60b64678811d018633cc5ec8b0e81870e043a98f4880070514678808319de000c21e8391197d000e677800301a6320c18b814519e20e1406140c7860630fa061c14519e233bc6ba80530b76030c0268bf28187039c001c14519e233bc001807f81aa031c64140538cae377416780110185000e6778cbf000633cc03f8ceb17e602c436b8c3f1dbe014c2e285d90a3e33b418a86ca80a73b7c2de85c11c0616bc3be8d730c75000e0a28cf119de045408e8003190603545f98053197e3d24359860d0b7e3b7c6f68c3f19b21b3477c40538c66000e08a811d19de0c640a28cf1086e0e0c09f8bf300a6377416280c3197e000c482413f822a0474677813f0dd504566778319028a33c421b8115197e034c64182c502c6014e1c18052858b0e0c6ee86990476109c65483d316a1014e18c84370b7619c43428053066212f41d3411599de051408a8cf119060e0c21b841d072a15d444b8685074e19c425e8662822b33bc03f8ceb01aa2fcc4a78c3f00b23b7c37085ba80ff05146788cef022a33cc21b8319058a32fc03f8c8301aa2fcc73a8be10652171203fc319086e0e0c1718ca900fe08ec35485f5065304742ec811706590b8e17181170e860cb2171c11d026e1b0461f42c599de04546798319028a33c421b80d319060e0c1628ca916a20f4c21380e70d3a03145f942c5822a33cc0a28cf101a6320c11d8d6f0b8239d40b1c0e717e5045608a8cbf01ce045465f80d3190633bc5f98e750b763774316869319522f647504115855a0514041811519060354171411599de0514678843d02c6045c1628ca9011a36ac29f8114858b058c1628cef028a33c421e8d7301d10b16677814519e218346fb8f4c82c733bc0a28cf1023a1ab43058e030d5e30fc09b861d1951051606c8c8301da2fcc677808307720c5c3d0838719e60514654805b1bf6051e5f985bf1dbe014c61f8ef90d9a06920a2cbf3085633b41a785bf1dbe014c61f8ef9034a04dc71b413f887615d46e64117861203a636b8c3e8107051c3ad808301d20b1467586d7187e0c243b640e98106084c52285070f9d020e0a380ed17e6020c1628ceb023a0cdc67780e90dbe30fa074c11d02962e9c09b813f195203a402d857901da2fcc73a85bb0b8216bc0a883290c7903a60a28b6e818b16fc73a4083828e0b1467580b907a203a40768cbf17e6020c282802b009a17142ec876d0c72198c6794083858a33ac0a380b901da2fcc01580d919060f441be83990566027402685bb0b7a37742d580c501860044041811708f20ad41b283350c2633bc36c8d4107b9051e05c814719e2293410984cb13f209ec7904147828e10c41628ceb06fa2d0c2cf833d19de058c35b41478ae633cc2898b430ad2167c0a3816317e5051e6798cf1028e10dc19a8cee828f33c4679837d058a33ac0158621197e0e9c06986851906051c6ee87148c4310e44bb804c8a2715cc67886210a2632fa310c0d319060e0c2ee4513858a33ac21c8620858b1a2c1628cf10a2633cc1c085dc8a271a2c21842c581721a2c1e882c5066e33bc3ba85790a17144c28586d119c91dd6276859f1ad51dc61c385dc8d1702e41be868b01da2fcc77a82c5054233b41dd80d919061e84677833500821b5c3818c3e8eb703a465f468b86fa33c43ad8bf301723bd41508ced0e062e7461f865d0d16253c2d78cbf023a1ab43b6c33719dd1d6e02280568ea737645ce47499f32040239bc0d517e51c567508b5119511a260698cbe816f3b7c2e085c50b5e176438a8381070a33cc64180d3197e10f46b980b719520c0c3444715961a1c0c6b785b719da0e8c21e8437197e33cc0aa8ca901a63a84641470b9d4232a2381c6651dbd1bee5978c828dd7039c65f46e99c7601a236ac0df19051b4e18d86d183ee33d22ebc3090bad1b2e181832c8d830c2477286ae8d6f2fcc73a85bb0d3f195c5b8469396a20f4c1f682f319d91a260aa8cec8d071f04641453f99da0f4c18a853f05e51a0603f865a8cbf0e1432dc0d51905193609083d30c971984654463b99523db4676463986fa0e2c3d08c828c67034c641454b81c6320a28fc11d0242146e7be8ca889c301ac0e3c1c7094b07ec6714307860e32a2220c38b190510862ab84e10a510ace25284210fb6385c1598440894b00fc28d8b4f0fb5119e12e8baa856709dc15944218a3e152c50542b3856610844e042b388060aca232c5670aed0a1e0a682730c56181c14384671c7110962718424826327bc0988279147505c60c4817085230fc42ca418b8426062c252413193de04c413e89908263385c7ae8131031218c40988261849e0bfa098cf5d02f63d8404e88c1049e119454d89ef101e09bc48f8da300ca2d3424c8b090b4e01942758587117e181c0ff8d99026104ae095812f02960194148891e82bb098475440f18b4a03c40ae8d97046b) (q (ReplayFast.packedGroup 6 0x12408e8127187e391c1f68cf3011b15d43414049815e33ac046833b1f4633d428e8048815f0b6419b808d886a0542045c00316aa31a2019c14b000631a40198bf3004e383c0a5803317e6000c63480271952047c02685bf00fd00ce654800305be3d1419b8cf308a600cc61f8035028601ba01ec00318d2047c03e8cf1007a1a545f9804519d501fe0358cf500b60c946fd406b83ee01265728ce4808b0a8401d82db1b3500f60018c690bc633ac17c83d31c5d00de21a8037197e116c678805907020c8c6fd8ee11bee0f4c5af82f919d500de02c8323000631a409386a08067000c6348059064610d4091803319e2116c3508cbe8067000c634807d06460e0434d83d305f233ac5af8ec90d2900be1c083870a9633c2010c0f317e5005673a8e9d0af5000e01e8ceb002a1b5c61f800319da0c140108c8301aa2fcc0608edf0b7618b40698b730c9a32fa010c00319da0c7400a86d7187e00f46758305006633c41c286c5180e19741e98d6f1d42192a001c0150dae30fc0108cef006633c40018435006e320c1c2802f0aca114465f851b180635ca01bc03319e200f4675801501aa2fcc76f85bb0cae2d7c6798f47006d00be00a803319e200f46758003086a0e14362865d1ade17247508ca9011a36ac6798f6b084d00860198cf1007a33ac00a8003086a0c5c08b8021065a2fcc0178674807b00cc6788015000610d401e8cef129e30fc7578ced008a2fcc76f87030b820e042d78cf308a232fc6b98306808b3abc676831d002a00f4677894f187e00cc6788003086a0b6c06a80e7190632fc1c280490bba04843d8864a807b011401e8033064e01ac1748ef480d700cc03f8cf0807b0c5c1508ced00d619d40018435007a031c196406b806633c400a8df70b7e2e7432f8bf31dbe03a2022c01501160a84676894f187e0c0c022806b17e5022e1af806b17e600cc678803d016e30fa035c35f006633c418b8003086a197c1d186850c7e195c33a85d505aa33940fb83d4808b3b7c2e285d9000610d4196831b19ea13843698ce4807b005436b403381da2fcc019803d19de0c5c0108ceb06de00846758015000610d44a78ef5187e0a8476f8ced0b8a0c0c4a5403d8066000c2258cf301b20ed43b88c8280670f2c0014021802a000c21a81171cea3a741964015800610d408e8021187e04ec65f804519d6054430685bf1cea2fcc00a80ed19e100560018021187e0114675801519de04ec65f8435023a054430685bf1cea2fcc017cdf70cbe2dc200ac04519d6008461f813b197e000c08e8435002a00bc5f94015808a33ac14b80ed19e2008461f813b197e04dc654805b007a04740018ba700e201ac0f381e5162a112466c8ce319e600cc0b28b5f0cb21a0400a406b838610d45d381510c1a37dc3088b5f19e607a42248cd903c600cc6718afb02ca05fa022c021187e04ec65f811d0006011403580839b422fca035c43502a218342d785bf00d637b466c406b82f22e9c0ef81e919c615945e84045804230fc09d8cbf026e32a402d811d000610d467783170d4100860108cbf008a2fcc001811d086a00963588ede804301140108ceb023a000c0998ca90c660094228845b19e633c411d85ed1ba23dbc1e983d705f233b2012cbf319de009436e8edf060616ec67680771ede014e1e982f8808b1bac0228cef000603b4678811d086a0c5c32d804982a20e140298608808b008467580ed05b6035407387488043000c0108cf101da047421a8bf30dbe33bc22d8cbf005f0544062860c80430084641802f0e6e00de6548003086a3b7c2e085af1ae61a22017c0211906022c08e8133197e00bc1828ced01aa2fcc5f0810d19e500be01786dd0e6d00ae2d7815080430e14001811d00561974010402b823a000c21a8d6f0b5e3a840a88ca9026632fa010c297005e10d47a68b5f059e33bc679832508a233d465f87bb03ee071c672400381621b5c001802b008a33ac05c82b3013a2e9461f804917e603b406a8cf119060e140738cbf0042336423e833b14fa19bc01f8a9511762b3c579880b06162bec7ba814d024204a42cb851d170628d430283d502550086001833b00922fcc06a8c83187e000c0768cf100b2011467580370042146430b8cf4806f0e142b28112804301245f98083006e00ac5d382fd05f60f94010801f17c606fc0c74049987e3b7c2dd86570092000c0358ef90676011467580030a3a3e8c67a406b809230fc001802b008a33ac04180b9013a2e9405780c308f211ec080806b0386063c17d4101864e0abc19d888d0f1e019440f82ff10b212fc17340c399d60c9c15980c306160cec28285b109861e54455888f07421a9416181291641030e14b8bcc815f30fc66c847d067600fc28284c2805700ac05780d919e102be01580d5008a0e6417380828057320c67680af005633c2057c04519d603b45f9831d015e1c0c5ce81ab187e197477c81a51ade04fc71b40af86fa0e1c08a40519bb639d2015cc83070a320c676804519d600ac5ce86590cba380c6b78ea11952014408e8137187e00bc6ac4051973a19746b78ea1195201146758051060a148461f4051980e0f4c330402b8732320c676804519d62fcc01580af00a216ec6ee8ea119521bbc080405197e6014476f8ef9034a38dc61f40af808a33ac015811d018230fc09b8ca906ba) (ReplayFast.packedGroup 6 0x17c675802105be00ce0288bf2804333ac0038ced19de0c04285832f0ce6004e75d855105e5001e0038c3f002632fc0018c69024e0084008402581c62fca003c03319de00946758007000631a4022803d06fa0e2c64183170d8a012e6b88f30807b011400980070006012c5f98521009e111c01e8142809f012c5f98521008a004c001842b1e46050a025c045002632fc0018c69009610d421586551951012e0198cef062e01140098cbf000631a4025820f1951012e02d811f0d4101160098cbf006633bc0128ceb000631a4679843b008a054408e811f0a4232a45f98e75011a16ea022c02519d618342df8e7517e637dc679802f16e100ce0098cbf004300cc0034013804a33ac0038ba7002630fc010845b13da0cec16f8bf3008a33d41ea83250f95011628c8517027a012a010ccef000e1b5418b80070042013c0128ceb008a2fcc73a85bb1bba16fc0cb8cf3089a10ac654805b1bf5013e0018c6900f61b52022c0f3000d00860128ceb000e01142dd8e75004101161be80250d3e33aa009c00701e601140308bf306fa00946758007000631a400985bb0cae377436285651e621102022c007008a03cc057404580b2001c0018c6901be320c03d804f19e6159424a4025800e000c63480c3187e00940228011024e048c65f8ca901e62fcc00985bb01be320c2ba804f19e5011600382d90181001e704805319d6000c6348045195201f40038c3f19e201bc08e86950116178202bc0db17e5014e00380c3187d01160038c3f008a04740254045800e30fc022804b9c1201ba022c007187e00f46798cf1026a32fc17d8439000631a41508ceb06c20e04483403d87da055400f811a800f33c40018c6900c200b40038cbf024e015c679803d19520fb417c8ceb06c201146418dbf086a2f5a022cf4711ba2f5a01ec007197e000c6348127002201142f2803c808b183403f400799e2000c634800717e63b7c0228ca90246178c05b805319d501160038bf319e23b7c2e085b70b7a16ac2dd865705d6012c679800318d20fb402282f902d233ac1be8361052e37a41d284ad041901161758007009633cc1f68cf119de004408e8f47085e01a46414007800601dc6758045000d01de67880db1906000c6348361005a0e141f4400799e2000c6348cef002204740918ca901b6320c0348bd719e610dc0034069800631a421a800719e60fb458b8daa800f0e1403d83170aea001c338868512920cc202bc2eb0096000c6348cf1024e10e40088151008a18346758df716bd012e676800318d22fcc013804d0b76195c7578cf116be33aa023c65716bd00ae332804c802300ac5f980110096011c0018c6900d201f4654807919de00b436e8edf060616fc67682a11e6e05540b78cf319c60c64081402b99de142c67780110096011c034800318d201ec641805705ba33c406d802b197d012e0308cd9009607240e581f319c9012e677800318d200b4008804b007601a403d8c8300ae036c16e8cbf19e210f43dd404b8096193c5f94069800631a4016806917e6395476f404b80c2012c0f981c880d333bc008809f19e201a40018c69005a031405085e10bd201dc2ed80c719e60e0421b83a2818f0a840018c6902aa0be465483d30b9d0316677809f00d200441508317018a142c6778317000631a40168f2a818b33c421e8437073632fc67981551952036c37d4069813e33bc0018c69005a33b418180690b961794050800318d200b46778cf119da0c0c03485d10bb20c54196839b1299027e04f8bf3000631a401680611caa004a04fc01119de000c634803b05ba03cc65f80e31906027c67682a1018e009406240c7805a35f46df40c5818a33bc21a843b19e610ac65480c7065615e2063c00318d200b40848068813f00b41818db100d100466778ceb0d5e172c2f286df17e6000c634802d002233c404f800318d201ec2a540118d5e172c2f283610d2a00442eb40c599de000c634802d018a33c40638ceb06c21abc2eb85cb002206f2063c0c519e21414677800318d200b403083170dd20c0c67682a1005632fc0638f9702aa03dc17c8ca906ea0f4c0698bf3016e004a069c2a10b6a05aa063ccef062e33c42828cf3086e3e6c1988bf30ce215d406d8c82805710f46eb802b0ced03162828cef000631a40168317018a33ac18486e8818b031416e8f98818b1414677800318d200b45f986df19d63b7c36e85bb0b8a0c0c2ec8ced004a0c5c1988435018a33cc21582f919520f4c05b40c58cc615d436a8cbe80972fcc66c8ce5035a012a061c94f0542061c0bc402585420df402c802505ba0b645f98cef1dbe0c5c2dd8657059e00440618c8307161b846794025804a33bc060c03313da32fa012c02517e60ebc0604025862e000c634802d05420df402685bb0cae0b3c00880c319060e2c6798025018a32fa012c00318d2049c21d8024818b0df4150800318d200b402683170b76195c16780110daa030e5868d6f1d42065c654815519e50306150803b058d02de0018c69024601f42dd8077021502be0018c691952048c5f9807d1dbe16ec045c07702160f4c17e4037990600dc0a580499906000c07e8f451e7d00de0018c6900f6049c01686a71e6100ce5d3803317e60b7c7a28339066e33cc01b8c3f006a01c46e38520806700cc0018c69011616ec2e086570b5e)))) (q (q (ReplayFast.packedGroup 6 0x10541de8d9f12c900d62b1842306820e6c2ac83e701ea165c759861506363e841c440338322000a018c56b1d8100be2b5857d043e15ac291402d8942000a015c02b155e00b455884bd111900b6446802b155e00b450984b308ce2ab2015c02f00562aac446802d1426119c2578aac805700b450985a709da00bc12b897108ce3cd4753802a805f00fc558402d84f2271a015c25d0005009e01280130472010a012c01d14fa3ce427682c1004e009429680cf163500960138025003a3ce453e8013005624d40fe823f019100ae00e8f3903ea009c53e82c10a82153c58d80cf0499009e0098025003a3ce42398d4b033e24d40d28a7d05820ae4013854f1daa0ee458d80a705123c9a012c3b91f2600fc00e801314fa0b0415c8027004a209479c84731c8210bc1088d49129e07c2013c3330e460ba2012c03f1f26222400e81a7112a10242ac8f39118a352c0988469004a09d41b6879c804b13f444484dd163206dc429401d807e3e4c762801d004e23144638889104a1204098802b0916164c7338895004a0e345bf85f910a609b42d14025807e3e4c01388890056122c2c98e67112a10242ac848708e223144638481026213d400e88250fd622cc1958b25004a2192015cf93007e009c46288c7090204c427a846d003a209444482ad05820af415c88950ab200ac016879d118e053c17587b10ef622ca016c353007e23140cc8413163623fc4cc8105107e057c429402b9112102415688c5118e13d42368825115200ac1c683430bfa02f403080bf16fe107408286b90d7e1af433f862b0c1e0d9c186809d116605040ad814b1b022192013c481004e3e4c0084027802600b42818026805b004c0fb81f50bf5009e01381b3035e2fba013cbfd0362337a00ecf93007e004c5e18f7709e20ab416082bd08de04c4333801d004e09fc7c3402b9d8a23144638889071a13d416584cc804f018476281b503b624d446288c7111222540e284090d7a183c188831305d60e3419587b11165007627881ee8027004c00e802705820ae407585d2804f004c00e80eb0b850096243854f1c5500767c9803f004e10640988003004a140c00e40278026219c0098055004e05d4244819e804f121c71f8473044e067a012c01314fa3ce416082dd0a9e129c4868b1a802700940098039093d009601282b900263552012c3b9002600e458d84830b1e164c6aa82ab09260bf4214839501b61182010c03f0261007e12d8020803b12441bb4013803e007401c854900260b741ab8f931b22128a009c0130072008600f88e880270ee40094015957a12cc44a4013800a10647c980eb01963d8c2538545179e275c281825b042e00fc09880b5147a33a2008c03f1479001e32985e70145000e00a8013002232fc0038ced000631a406d8bf3004e00aa00ac37d005a33c41c08cf3086200b4678838119e600940088cbf0026001c676831d086a11446778057000e33b40018c69004e00540268ceb0b8a17641968303004100b60088cbf01be004a012c011197e004c06f802506fa000c0178017005a03fa017c37d002600b4068801d003e0822016c0031b1100960088cbf01b6004e641800719da004c6f5834e8027000c634800719da0c740088cbf00be3cc41c28cf101e6012a008c013004a33bc008843b187e00bc675894f023a0544306800719da0a6c2df8df7004a33bc0018c6906c600b45aa8bf2805f001c676829b00260094677843b063e0c0400a832d17e619d40168df706c500960038ced000631a40128ceb006200bc01982df17e601342df834e80670094675800719da004c18f805f006600bc7088c3f01c600da017ccf1005e1a140018c6900260094675836108720e041d1402f804a33ac0238012805b00bc0094025805a33c401a8025000e33b4009800318d2009c0268b2b0b7500d6009800318d2320c01a8bf3004e01342ba85ba806b00b467882d9029600dc61f894f009217741d783b507761ee40208334805b00b4009800318d210e404180270d620132016c00318d204740938021929e30fa009c00719da0c740038ced00be000c634804b004233d40098cf1000e33b402f863d0c1200b461f80350cf2001c676805f0c7a18240168c3f1bf619443508ae50d5a10d46728cef0ed60b6c01e8cea805b000c634812700d500860038ced00be000c634802119d6011461f802d0022369c0414045800e33b402f800318d20114025cbd317e501160108ceb002633c46798ba7008a33bc0bc82db05ae112419b4045800e33b402f843d0d4204744a7402180260084678403d800e33b414c800318d2083423e86cd19b100860038ced00be01445f98299000631a41b080311bf6397419085e50ca237fc30482b1060a30fc01a85211c0e04740e18ae50d2a33940078b151e5a338a009ccf3000631a40098bf3004e01342dd800719da0c7402f863c8027004c0108f988023000c63481270021004e0038ced063a008401e8ceb008a004c02f8e5c808b33ac0038ced063a000c6348435089633bc1808015065a2fcc33986771c0616bc5d18c3f1cde1482009c00719da004c3b6403d800e33b4001804518d100860038ced000631a401e83cb004201161be838b173a012c641403d800e33b414d831d000631a416e8bf3004e01340a385bb0cae0b441ea8103094900860038ced063a) (q (ReplayFast.packedGroup 6 0x9e4393409f8112024e39282790e710236395807584f21c7200dc13702722fd43558f068017016c02f805d0b42105c00d8bf51662002c35581e300ea32ac09b8f0680eb0bf45fa8b3103c6105c7c5863707da017402d80751dda0a0c281848f195d01d619c81ec8017002c59e8093011a0bf4049400b879a002c02f805917ea2cc40f08c3d03ba312c62b809f18b207ec1c0807503f2310203ac05f00b201d40d087c90249027e02c805f00162fd459881e1187a077462584171f16070c21a811d035e054c61c845103f6315462d850f00f5002e5fa8b3103c20774005805b00b2027c6168c2703f230a40d081fb1d5e30dc3358c30813f2d5c046c3ed0c6d022e621849b18b901c668881c1044208ca00dc0b1082e006c0ac8148803701c4343801b04be0fca01bc71904f61c3a019c033174200da042cdc9095100de019805f00ba1e0404580850eee00643c180370eb2023435e830e806f00cc0428777011600da042c08b0f02021437e86430d7e189c050809f0e19028632186bf0c46136c05087048117164c2c584d70f02021437e803300be016402e870501161ddc0cd80190e1a1e0c13a830f04061892045c70509ae1e0404286fd0c861afc31180a10e1a13bc04540a180b2017413a82f6813f1ca404286fd006616a402d805900ba09bc13482190e2e1eb412786e31ec219841468e3703b230aa046c0330b52016c02f861b0d76177c3b4408b89721e0a042c033011a14ea041c27d0e5100ce077872900be016c041803301de1da40e687590d761a4433f827d0e2e3d847ac809d0df21d7a019c76f04ba119c12b84a10e020a0c0198712810703bc3b7874d080a020c37e84130b02017c02e878101121e0c1c98b230eee13bc6f880850e19022602f805900ba2c7c59c830e810b09b439440838ede020c386808504261d34045878301121ddc151808d849e1ca413e87168113017c02c8b1f0bee101c2ab80888117020c3868085080e017c02c88d303161d643bb8099055e14442fb8089899209bc39440858e9a13743c04083810613ac3a6408384ea101c02d805900ba07343ac85590b0e181c311812f0e820752040c35b01b23622011c34b1ed20b4c01182b706960afc1b88bb68047020415b834b057e020c0b980230196187a041cd870756020c06580a91d2e0fac6fa4083856e0d2c15f844e810316042c683db06e5018e1cd8d2c808f09b4023405788ce3de2007c26f080e108c2b1837d086a015c271832b010a020c27c84fb01160a1429485970886183c4e8800f04ca048404f8b1f068e0462007c40700ae138c195826f0106022c2cb860f13a213e40468423080e015c271832b086a0df42b1826f010a020c27d808b068a09f422185290c6a165c30789d109f209e4263806300ca36a4007808101120dfc04fc29f0989022627c821b014a240c125408186920874044400f9c4a16cc732800f010206ec134408d814a0c4a045c43506fa10c402b832b084614145ee84350675020e28284070846158c1be84350105021628284f701073acc218833b17b901fe2ab828480af015c03f8083010a09f40ae896b079e3652042c07f00ae17cc1e3405784de015c3a6808b011a020c098809f010a2a0204fc26f080e108c2b1839b013e1a8c378843f0b3a142413e8034813f19f44e68bc909ae2b02046c26f00ae09e41098a10811709bc02b874d080e141454a83790aae08a413e8285026225bc544803515020894525408584de101c78a8085020e26a427b8057153d021649b80291511020e137840709f2158411486f10d1e2a2c02b8083010a2a2454a8f151501021627c840704de08a42b086f101061a3c5458ec3010a09e4503408582ce15b4542408384fa038203fc279042627da017c253005d01f650c84b910b101ee03d83fb107901ee01f88c704ae24f4431407988222f7a03bc2590a4d01be15e818280db10241a6406b88ee02b2034c3fd0cd9015e1cf835880ab063424f405384be2612028c17b050d013e152821313fd013615c8bbe808f13942cb4045808a011c4d1846713be097442582571262012e2508032808f011c5f44049878a0fd2023c0470052278a023c9b304a6011c75489dd04a615ac19f89e10956277a023c84b1366094c2b5833f13c2081c14082a31f26058425989de808b00fc4f1404384be0e72020c279148100e601c88d8807711ac231401989da12dc02283c1079a0ed402484ed00321504241803b007e353455282ad073201040b882711d5a011a01dc0490425006602283c1009213b402584831af600ec242801916c201b40ca403b89da012c02283c100922d842428b53076a00ec021806d0aa608ac07c84ed090635ec10f80d0809701142a384ed0b4a11642ca81f707ed01162ff803f09da012c24182ad0b4a01140218461082a012420b845f064e05c452a87d9149623f42ac86da8097012401d85a5008a13b42a0857708de39042ee846905523a9c01f813110f229745398a4b05da22e427981f701760e04600403b8092011402184ed0b4a012c2428a7d0a8e153c2a0803b0dca10547b3404b810a012602280431d01011e5a08f1c808b13b42d28d6b05fa13b40368448808713b42d2804308aa16542e6806c808713b42d2804308a235aa021c0f109da12dc2d28457052100f60d182f0807316444c640378426) (ReplayFast.packedGroup 6 0x1304040826f1092268403e89db04ae006c23384b1125d01f6040826f109201f425d89d28103130403e87910f8e1fec04084bb100102063c882570036119c3d981910ff901f6260807d007e0624040826f0f8e0f0c400408193420f0c4ed407d80fa1e8c13788de80fb09b413a87bc80ef09f4367895080eb05f429a4071978e18ac01b405f800a08d2027c1b50ab900d607786c9006a167c2768ae91d4e07dc12f83d50b8d00d62cf84ed0032097c2bf8efa805300d40148a14806b3c0c01a819d142d00a6014807c806b00a450c84b310b100a601a8a1b0052285c25a8858806b00a450b88590d9200cc4a04029835200fc50d4001800200d2002c21f04a208b4002803102f6385c2c482130d9e00a45028a550ab2153470b80290fb21b3c52a8213140a09cc0bd8189009e29cc0598a4a800b00141288080800b0014128821f045e15bc2b5857104a2162410980ed01723be41e8805f042e0624048405f8ade15ac03840058ae215bc2b58e1704a2084c002824300be0f4477e80718032088a02fc0b90c8203e2021c2e501e60b8200fc0430172161200bc017003d017624b8a2a80b72b7454e8a2c80b32b7c7768ad880a73b3c41088ea808f159c6c94033832200b612f802c80370974233802c801b156435a400b9bfa168c26885b91ab9002626f84ce800f136429e4001807e00cc00380a1001a00cc00080070e1209d400d805b00b2351412c8733080e002c096812f0296027403b872f0e32003c004400b800e00cc00d85eb0e5a1564302800d1a8a1ccc203825900021c2438c804700130f8c39d400780020234004800704f61bfa004c00d04e6016c02c805d0402002400581d30b0604b430286491c850026004817b000e003400d814d00be014c13b804480a7006c004817b00a5017e38980538b420f34029400b85de191c7214009801a0804139805900ba073c31486051386001c00d825f04f619a438940078002006c005803300b615ac0038505040a085c129821f19621f041244007800e05ec4ec801a800f0034139801b0016016402e800700f608040e786290c0a351414940078d92006a000c071000200cc054400180361684006800700b6017c02e80090d7a186c04480010106100435d836900ea09cc29c8df109ba1d1a03ac01b0b4200cc39680750e5d020e003803300be0174398876104e637c420687448003001c006801b0b42002435e861b0112183c35f86070bf200cc00c80830e621d9c000874481070064003800d0036168400486bd0c3602242f7803300b6017c20086bb06d20f842988083082a01bc06b85dc81071cb43ab827309b214a2004c01b0b42001c02d805f00ba0024044830f09aa020c141801908ca1d9c1df86bb0ead022602d805f0eca100435d836907be1d541c7875c8107016c02f805d0c8613543b082830d76159c6bf87508013006c02f805d0c360024041830f09aa0edc0d482828107001c01987390eca1dcc13984010aae165c273874a801300cc049805f00ba13540044075882a035a038c00d006601c413782730e3101c62038007003600cc02d805f00b201c43988b330d2e181c097809d1d8e0282038c033000e270c0528600806f155c70e40078066024c003800d003600cc051803700ea1c6413e86c900e101d620382790106137438e4037806e09e414e8732806f0a7402240099e2e0a0a003c05f00ba001c18786bf0d7a17e4303860f001200340008036801b002c01986f504f21bda004c07500661caa003c0330125000626c800d0012000402d805f00b20174139840d0a22168c6f8812f000e0ad2042c39b1ced020e02f805d04e6270c30186070bf2027a01bc03300161bdc20684dd0036021402f805900ba0c3c27b80890d7a1ccc30785a1081e037458e831117961cbc193873f0e6a158c22e846b0ab5006e394803304f21cf2005c00b0036385c38b401b8106002e019800b006e094c01b801b00b6017c02c8c4d011632d201bc0370141006e00d80a1003600de13c8036811b09e4383401b811a006c5eb856b0952016c02c8ec70156094c10f89d9185e14ac6aa8b6a811b006c5eb808c814302bc38c409f89a614bc2c3408b826e3b1a00dc0a1003604dc0458ec700e1006e00d808b013e01c2045c27b1cd901c638882790e1d006e050801b00b2356c0fc81fb16ae04441f781770ad215ac2b380d1050601c4045859b184a0e1c2054071803604dc03840a18036023470281c0811b006c7058b3c8037023400d80a701f636b405080ad0ad20e5c1ab811a815b006c02c805f014e03ec0468dad1846028405b8c58814f0284046801b014e017402c8b3d1b5a307c6248b47015a02de1c380ba814f02340fd8b570142006c02d8059186a166c61b40a1811a10ba04fc05900ba0964622408d8b02104c7c580b7014e023404f80a081771cbc13c871e803702ec2778f65003612a42cf86e7056602a4052867b017a1d1439887210e9e09ac2ac852909ba1d9205ec59f017a1c64396827d0686127438840bd84f209ec387856b1b261c6a05dc01b01520cec05180b701760cac03a40bb80b6017465681db03f632cc2868cbc816f1c6470b80af84fa1c42052c0a50e6209e439040a58d1a016c02f8b328037006c2cf80a5015102b66d685691aa23b6a054c733014f09e402240a5811a027c051c73b0143))) (q (ReplayFast.packedGroup 6 0x165c309858700e213bc13d807b0de601a4009804500a200ea00cc0b7017e003c0028875003a00640bd80b3019202f200cc5370945004e04b85a500262f8a002c0490186032404380bb000a007404c80190036028404282af02fa00ea00dc0c9003609e402e401b8092032405d8087000a0264061801d019a161c311827900ca2eba00cc0a5011600a403a8032800b032405d80c300920064002808b005200cc063802b040203440a6826300e62d341448b3e800b0324061804901a6006405d80af01220014053800104a2009c00d40d3803202ec2ac80cd01a3021c29e864504f2390c02e814d008902be11b84a28093012405740cf84f20202024c04901a2033c04040d1817e033e26e800e819b09e403f40cb89663c5c010403b8076003a064ce17094502fe13c80a0815b019c13e807c80cb01fc03280808027103c00940978b02004a02bc03500ad0006201800081270e6c317400b8812002a043c0bf012e0a9c0564083815209ec03d406b809609f402d403f87720334726806b010d003e041800f04f2024a012c03f0049007601f801c80ef00fc03b40c7807e1112020c03f008100e601f8038802b00fc00a40c5807e22ba061c03f0abd030601f8354817f00fc1ff40bd807e10ca05dc03f04e102e601f8240816b00fc05a4097807e025a05bc03f1e3902be01f8eac815b00fc74640ab807e273a054c03f1359029e01f8a2e814b00fc54040a3807e25ba050c03f1421027e01f8aa0813700fc4094093807e28fa048c03f12a1023601f88b2811700fc4894089807e2492042c03f11e5020e01f89f2810300fc4e2407f807e239a03ec03f13e901ee01f893a80e300fc4e5406f807e2362033c03f132d018e01f87cc80bb00fc3e2405b807e214a02cc03f1111015601f889e80a700fc432404b807e20fa023c03f0f6d00de01f8894806700fc3f84023807e2af2007c03f13e6003c55d804b19f5003e01f8033001e2bdc02480371022084c4f980470026008c0378ad500fe0072025c03f0066003c57b804913e6011c00980371022041c13782130ab2064c142841d15aa0ec47ae85ad1ec206044718bb8801f00fc01b804b13e610d4007404b807e27cc019827d04c22652024c03f1d8a00fc0c584fe808f00cc0eb803f13e600dc2c08033001e16a42078bcb06d5003e01f8b0b042600cc007827d03123d744ca4037807e385c12d8ecd118a265414a8024806700fc1a880370066091a01bc03f0066007446284af026100ce01f801704b623141098033026200942598995161601547ae4033807e06741a8400f807e2044137847f003a00dc303855715ee003c56a80331576008c1d58923153e026c032877b00260ab40838e91047900ce01f847f102209bc00e84210d1a2bdc0078ad50a86004c1a983b9007e364467d4031864e0aea00ec033003a00c44c6401d9c5228d47b0824f003a16a41d98244803b38a451a8f611eba093c567801d101627a4579800f1606169c2aa8244806700c47ac898c806309f44f44025846e012c098401d93d2385c13e898c803700fc5114013803a004c00d8e84803b084c00e8f93003a00947768013079214cc51485a11b2e21740198944804b004c00e842d004a28745128423003e097c1e7806300510096761801c8027004c70b807c803b00fc00989db04fa385c4c1401b9c2e004e02f80531d86014c00f801b00620164033805300be0094776801300920acc02d855704f623ac76c8047003a22fc504405b906623444a2897b040213a40a689208093016c4be402580ce004c0128049144d0096012805d004a019c13d84af12fd00960128067805e014a02cc05300261e443fd87c704f61ecc36484b90ffd00c6029805f002600c445187fb150a01644be805b00662b7a02dc46704f6289a02cc8a304ae1b245138ae1040e016c2468d6500b20e641d6405b8d922b8445184b315bd00c6018805b00ce01ec2578ae680cf12e425588a480bb12bc514405b80a6017c02d825f16f9016e029805b003e106a02dc4ef00b500c6029805f0ace3bb401889eb09de106c02dc3f116dd00c6029805f1dda05b4233801b00621f7443e8a09150e2a0c0a680708063014c02f8eed0aae0174033879100f6228421283990062016a033c05300ba12e4029805f04f617cc4c0405d88ce217425c8a2a80a7004c01f801b15c6155c0298a2d00ce3a6454484e7099217c402e81cd155214041668aea80bb00fc544801315c6155c4548801123205f402e820a80cf00fc0298a2d042a00fc0298a2d00262b8c02f808100ce1402040c03f00262b8c454891902fa155c40088bf151101764ed81b715d5014e01f827913b5012613d897c803b014c02e4013802613c40c48048802700fc00d801300be020448c880111522bb40dc84e504060dec5548559098e12cc33f81310a4a2a2445f817b003a38fc15682b908ea339c768408180be004c76180830be60202041c05f010621742598f911451020e02f827904f617cc4974081930209ec515407d84f639c202dc27b10650096419827b10b9004e01f8035002600141098ea4802700fc01a88a900323a644008919003606e455485590c32004c2d38a2d0402016a009c03f006a20040dc8aa90ab2006456e8919151227c4032841b1d3213b404289db158609e40128013145a380417a8b228037) (q (ReplayFast.packedGroup 5 0x159c02b846f158e3be2003c0010006001c0028035168a171c004821703ee062401e802c80132d1400184a11df1000e000801f0752001401a8b4500120fe402f82a3103a002c1e78217081612841cd808f0005002e00085671732163c03c4007800a0f640008005006a2d1410b88c9000e2fe2002c05f0002001475485c6801319a40004007840608042cc4005919612bc5a24001800e09e400080050d9e020a003c005000201dc0544005839a000600780050426093c008819d00420024005800d0172001c282804909660054013805500022e440464011800a003c7ae821f049e002c003801d121212ac4148020801f002c0068007001e0264008806f008e012c01c84990145004613e8008801f003c0108005000e1414109829504b6005c5c8822d030a35545d8804d0b1e0a3c19d8042801f001c259800904fa012a006c00504b63c340ab80b104620394366828a8013001400480450b5208c40028007001601fc02d808100e2156402e8499096605ec3fa80208013001c00784f700e21564006800b009210d400486c70a7a02e4003801100b612e4009801c8013002c03f800700b6080c02480090a29004e02d800504b6385c03d84810049004621a8007001a003c27b807101560024049400d810e00143b182b28017002c035800b00b200dc0038013001a00140248f5d1ec2062404e801d1eb201541a084ab00da00843098597021e0302005c00700223c5c00540118042004400e84ab000d004604a8004801b001c2ac8099019600da004c04506560202003c00700121bb40024007800e003404d826f00f9003670b80ac8013096c0024007813e003c0118007003a02cc0bd80050fea18c4003c0230ab2012404f8409000a00240068089000e107c0e8809b02f63c32006c00503123d74056400983fe01240118559013e102426485f9001a002403e827d033a019a003c007001d00260448009001d0036007804909e23c5c0c480210022013c0f5400980420024003c1b700f900160028007008201f2005c4b90039001e00580070141002e0678007816e003c06480870092156427b800b001a02f400386c704f601ec00c805b040e017c28a84b3064e00fc01040198092156406480bd010e001c32284f70d8e02ac2b182551d66011420e80c3040e017c5e380310a290036054800b801e012400280c9010e02f4006860704fa09e4048806300a6002c0da81b704ce0314379812f00c212e45bb801c8017168c2fc84f70ab2250c0e2801d00423c5c04280b50015004e01b840900b1000613e8000800b001443a801d0132006403880a90192021c05e805d00260abc04040138092) (ReplayFast.packedGroup 0 0x825f000203bc000802f00022d140028003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23669 : (runProg 6 (evenMask 217) (s23669,get4 s23669 0) p23669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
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
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h31 h35 h36 h52 h63 h64 h76 h84 h87 h90 h93 h94 h99 h102 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5034,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1193,(R Z5593 u36 36),Z1193,Z1193⟩,⟨(R u62 Z2358 62),Z6870,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3451⟩,⟨⟨(R u1 Z401 1),(R (R Z5142 u84 84) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1606,(R Z5715 u102 102),Z1606,Z1606⟩,⟨Z2596,Z7201,Z2596,Z2596⟩,Z3713⟩,⟨⟨(R u76 Z597 76),(R Z5259 u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1925,(R Z5858 u117 117),Z1925,Z1925⟩,⟨(R u87 Z2858 87),(R Z7651 u28 28),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R Z4163 u84 84)⟩,⟨⟨(R u90 Z895 90),Z5485,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u35 Z2194 35),Z6252,(R u35 Z2194 35),(R u35 Z2194 35)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5065 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5622,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u63 Z2404 63),Z6909,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3519⟩,⟨⟨(R Z462 u12 12),(R Z5165 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5750 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),Z7271,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩,⟨⟨Z654,(R Z5307 u117 117),Z654,Z654⟩,⟨(R u7 Z1993 7),Z5972,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2924,(R Z7743 u28 28),Z2924,Z2924⟩,(R Z4391 u93 93)⟩,⟨⟨Z971,(R Z5513 u93 93),Z971,Z971⟩,⟨Z2254,Z6404,Z2254,Z2254⟩,(R u126 Z3302 126),Z4924⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5102 u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1381,Z5650,Z1381,Z1381⟩,⟨(R Z2477 u64 64),Z6965,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3611⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5185 u84 84),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1754,Z5793,Z1754,Z1754⟩,⟨(R u52 (R Z2689 u36 36) 52),Z7429,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩,Z3823⟩,⟨⟨(R Z699 u94 94),Z5433,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u57 Z2086 57),Z6044,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121),(R Z4491 u36 36)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5535 u93 93) u102 102),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u76 Z2281 76),Z6516,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3355,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5122 u84 84),Z247,Z247⟩,⟨(R u76 Z1439 76),(R Z5690 u36 36),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2503,Z7042,Z2503,Z2503⟩,Z3651⟩,⟨⟨(R u76 Z580 76),(R Z5229 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5825,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u62 Z2783 62),(R Z7530 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3874⟩,⟨⟨Z811,(R Z5452 u36 36),Z811,Z811⟩,⟨Z2151,Z6148,Z2151,Z2151⟩,(R u63 (R u57 Z3029 57) 63),Z4627⟩,⟨⟨Z1109,(R Z5569 u93 93),Z1109,Z1109⟩,⟨(R Z2320 u61 61),Z6688,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3412,(R Z5006 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5044,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1203 u8 8) u23 23),(R Z5600 u102 102),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R u62 Z2365 62),Z6887,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3469⟩,⟨⟨Z410,(R (R Z5146 u84 84) u102 102),Z410,Z410⟩,⟨Z1649,(R Z5730 u102 102),Z1649,Z1649⟩,⟨(R Z2611 u122 122),Z7237,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3729⟩,⟨⟨(R Z620 u15 15),(R Z5263 u102 102),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨Z2881,(R Z7692 u28 28),Z2881,Z2881⟩,Z4203⟩,⟨⟨(R u90 Z908 90),(R Z5495 u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,(R u126 Z3195 126),(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5089 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1316 90),Z5627,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2428,Z6919,Z2428,Z2428⟩,Z3533⟩,⟨⟨(R u76 Z470 76),(R Z5170 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),(R Z7322 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3763⟩,⟨⟨Z666,(R (R Z5420 u93 93) u102 102),Z666,Z666⟩,⟨Z2038,Z5988,Z2038,Z2038⟩,⟨Z2928,(R Z7760 u28 28),Z2928,Z2928⟩,(R Z4415 u93 93)⟩,⟨⟨(R u52 Z977 52),(R (R Z5517 u93 93) u117 117),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2269,Z6428,Z2269,Z2269⟩,(R u126 Z3306 126),Z4934⟩⟩,⟨⟨⟨Z141,(R (R Z5107 u84 84) u93 93),Z141,Z141⟩,⟨(R Z1390 u95 95),(R (R (R Z5659 u36 36) u102 102) u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2482,Z6979,Z2482,Z2482⟩,Z3618⟩,⟨⟨(R u76 Z522 76),(R Z5208 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1763 u102 102),Z5800,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2731,(R Z7449 u28 28),Z2731,Z2731⟩,Z3829⟩,⟨⟨(R Z704 u94 94),Z5437,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u57 Z2099 57),Z6057,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2959 121),(R Z4535 u102 102)⟩,⟨⟨Z1082,(R Z5548 u93 93),Z1082,Z1082⟩,⟨Z2285,(R Z6548 u28 28),Z2285,Z2285⟩,Z3373,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5128 u36 36) u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1472 u61 61),(R Z5696 u36 36),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,Z3671⟩,⟨⟨(R u76 Z585 76),(R Z5236 u102 102),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5832 u117 117),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u62 Z2790 62),Z7587,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨(R u1 Z828 1),(R Z5458 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2162,Z6184,Z2162,Z2162⟩,(R u121 Z3047 121),Z4643⟩,⟨⟨Z1121,(R Z5575 u93 93),Z1121,Z1121⟩,⟨Z2332,Z6793,Z2332,Z2332⟩,Z3420,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5052 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1212 87),(R Z5606 u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u126 Z2380 126),(R Z6891 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3491⟩,⟨⟨(R u65 Z424 65),(R Z5152 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z5739 u102 102) u117 117),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u52 Z2620 52),Z7244,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3737⟩,⟨⟨Z632,(R Z5273 u117 117),Z632,Z632⟩,⟨Z1949,Z5906,Z1949,Z1949⟩,⟨(R u52 Z2890 52),Z7719,(R u52 Z2890 52),(R u52 Z2890 52)⟩,Z4319⟩,⟨⟨Z926,Z5501,Z926,Z926⟩,⟨Z2238,(R Z6312 u28 28),Z2238,Z2238⟩,(R u126 Z3202 126),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5093 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5638,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6924,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3548⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5175 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1734 u36 36),Z5772,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u52 Z2671 52),(R Z7343 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3799⟩,⟨⟨Z678,(R Z5424 u93 93),Z678,Z678⟩,⟨(R (R Z2055 u8 8) u36 36),Z6016,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u57 Z2936 57),Z7833,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4439⟩,⟨⟨(R u52 Z986 52),(R (R Z5523 u36 36) u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2273,Z6452,Z2273,Z2273⟩,Z3322,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R (R Z5112 u84 84) u93 93),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5667 u36 36),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2489,(R Z6997 u28 28),Z2489,Z2489⟩,Z3635⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5214,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u36 36),Z5808,(R (R u35 (R Z1788 u3 3) 35) u36 36),(R (R u35 (R Z1788 u3 3) 35) u36 36)⟩,⟨(R Z2743 u61 61),Z7482,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3858⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z5441,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u121 Z2119 121),Z6084,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2963 121),Z4567⟩,⟨⟨Z1098,(R Z5559 u93 93),Z1098,Z1098⟩,⟨Z2289,Z6608,Z2289,Z2289⟩,Z3380,(R Z4992 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5132 u36 36) u84 84),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1515 62),(R (R Z5702 u36 36) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2541 121),Z7163,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u76 Z589 76),Z5244,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1888,Z5840,Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z7593 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3882⟩,⟨⟨(R u65 Z845 65),Z5466,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,(R u121 Z3060 121),Z4675⟩,⟨⟨(R Z1128 u94 94),(R (R Z5581 u93 93) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2342,Z6807,Z2342,Z2342⟩,Z3427,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5060 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),Z5614,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2393 126),Z6897,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3503⟩,⟨⟨(R u65 Z431 65),(R Z5159 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R Z5744 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,(R Z7253 u28 28),Z2631,Z2631⟩,Z3750⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5290,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u7 Z1986 7),Z5956,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2912,Z7726,Z2912,Z2912⟩,(R Z4371 u93 93)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5509 u36 36) u93 93),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,(R u63 (R u31 Z3230 31) 63),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5097 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u31 Z1352 31),Z5644,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2461,Z6940,Z2461,Z2461⟩,Z3594⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5180 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1741,Z5780,Z1741,Z1741⟩,⟨(R u52 Z2679 52),(R Z7361 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3805⟩,⟨⟨Z687,(R Z5428 u93 93),Z687,Z687⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6032,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2945 57),Z7845,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4455 u117 117)⟩,⟨⟨(R Z1044 u23 23),(R (R Z5529 u36 36) u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u76 Z2277 76),Z6484,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3335,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5117 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u76 Z1430 76),(R Z5675 u36 36),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2497,Z7024,Z2497,Z2497⟩,Z3644⟩,⟨⟨(R u76 Z576 76),Z5220,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1855,Z5817,Z1855,Z1855⟩,⟨(R u62 Z2774 62),(R Z7491 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3863⟩,⟨⟨(R u76 Z797 76),(R Z5448 u36 36),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u121 Z2126 121),Z6108,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2971 57) 62),Z4583⟩,⟨⟨Z1103,(R Z5563 u93 93),Z1103,Z1103⟩,⟨Z2313,Z6664,Z2313,Z2313⟩,Z3386,(R Z5000 u36 36)⟩⟩,⟨⟨⟨Z387,(R (R Z5136 u36 36) u84 84),Z387,Z387⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5710 u102 102),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2560,(R Z7192 u28 28),Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u76 Z593 76),(R (R Z5254 u36 36) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5850,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u63 Z2830 63),Z7622,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4103⟩,⟨⟨(R u65 Z856 65),Z5478,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2187 u122 122),Z6236,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3119 u116 116) u122 122),(R Z4695 u117 117)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5588 u36 36),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2348,(R Z6829 u28 28),Z2348,Z2348⟩,Z3443,Z5029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5036,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1195,(R Z5595 u36 36),Z1195,Z1195⟩,⟨(R u62 Z2360 62),Z6884,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3455⟩,⟨⟨(R u1 Z402 1),(R (R Z5143 u84 84) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u31 Z1608 31),(R Z5725 u102 102),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7217 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3722⟩,⟨⟨(R u76 Z598 76),(R Z5260 u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1928,Z5860,Z1928,Z1928⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7674,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4171 u84 84)⟩,⟨⟨Z897,Z5486,Z897,Z897⟩,⟨Z2196,(R Z6256 u28 28),Z2196,Z2196⟩,(R u62 Z3191 62),Z4723⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5069 u84 84) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5623,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u63 Z2407 63),Z6911,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3524⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5166 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u65 Z1694 65),Z5758,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z7286,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3759⟩,⟨⟨Z657,(R Z5308 u117 117),Z657,Z657⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5976,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R Z2925 u116 116),(R Z7754 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4403 u93 93)⟩,⟨⟨Z973,(R Z5514 u93 93),Z973,Z973⟩,⟨(R (R Z2264 u12 12) u36 36),Z6408,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3303 126),Z4929⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5103 u36 36) u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1387,(R (R Z5653 u36 36) u102 102),Z1387,Z1387⟩,⟨(R Z2478 u64 64),Z6968,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3613⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5187 u84 84) u117 117),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1758,Z5794,Z1758,Z1758⟩,⟨(R u52 (R Z2692 u36 36) 52),Z7439,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩,Z3824⟩,⟨⟨(R Z701 u94 94),Z5434,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u57 Z2089 57),Z6048,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2956 121),(R Z4495 u36 36)⟩,⟨⟨Z1076,(R (R Z5537 u93 93) u102 102),Z1076,Z1076⟩,⟨Z2282,Z6520,Z2282,Z2282⟩,Z3357,(R Z4976 u93 93)⟩⟩,⟨⟨⟨Z265,(R Z5124 u84 84),Z265,Z265⟩,⟨(R u31 Z1450 31),(R Z5691 u36 36),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2504,Z7045,Z2504,Z2504⟩,Z3661⟩,⟨⟨(R u76 Z581 76),(R (R Z5231 u93 93) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1866 u99 99),Z5826,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u62 Z2786 62),(R Z7568 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R Z5454 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2157,Z6160,Z2157,Z2157⟩,(R u63 (R u57 Z3030 57) 63),Z4631⟩,⟨⟨Z1112,(R Z5570 u93 93),Z1112,Z1112⟩,⟨(R Z2321 u61 61),Z6708,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3413,(R Z5007 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5045,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z5601 u102 102),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨(R u62 Z2367 62),Z6888,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3470⟩,⟨⟨(R u65 Z415 65),(R Z5148 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5732 u102 102),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7238 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3732⟩,⟨⟨(R Z621 u15 15),(R (R Z5264 u102 102) u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1943,(R Z5869 u117 117),Z1943,Z1943⟩,⟨(R u52 Z2884 52),(R Z7693 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4235⟩,⟨⟨Z909,Z5496,Z909,Z909⟩,⟨Z2222,Z6300,Z2222,Z2222⟩,(R u126 Z3197 126),(R (R Z4909 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5090 u36 36) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1322 90),Z5629,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6920,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3534⟩,⟨⟨(R u90 Z472 90),(R Z5172 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1706 u99 99),Z5768,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2667 52),Z7337,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3778⟩,⟨⟨Z675,(R Z5421 u93 93),Z675,Z675⟩,⟨Z2044,(R Z5992 u28 28),Z2044,Z2044⟩,⟨(R Z2929 u116 116),(R Z7762 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4427 u102 102)⟩,⟨⟨(R u52 Z980 52),(R Z5518 u93 93),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2270,Z6432,Z2270,Z2270⟩,Z3317,Z4935⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R (R Z5108 u84 84) u93 93),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1392 u95 95),(R (R Z5661 u36 36) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2485,Z6986,Z2485,Z2485⟩,Z3619⟩,⟨⟨(R u76 Z523 76),Z5209,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1764 u102 102),Z5802,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2735,(R Z7452 u28 28),Z2735,Z2735⟩,Z3830⟩,⟨⟨Z758,Z5438,Z758,Z758⟩,⟨(R u121 Z2112 121),Z6060,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2960 121),(R (R Z4539 u102 102) u117 117)⟩,⟨⟨Z1088,(R Z5549 u93 93),Z1088,Z1088⟩,⟨(R u76 Z2286 76),(R Z6552 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3375,Z4988⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5129 u36 36) u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u62 Z1504 62),(R (R Z5698 u36 36) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2512 57),Z7113,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3672⟩,⟨⟨(R u76 Z586 76),Z5239,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1871,(R Z5833 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z7589 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩,⟨⟨(R u1 Z830 1),(R Z5459 u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2171,Z6188,Z2171,Z2171⟩,(R u121 Z3048 121),Z4655⟩,⟨⟨(R Z1124 u94 94),(R (R Z5577 u93 93) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,Z3422,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5054,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1217 87),Z5610,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u126 Z2384 126),Z6893,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3498⟩,⟨⟨(R u65 Z427 65),(R Z5154 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1658 u94 94),(R Z5740 u102 102),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u52 (R u35 Z2623 35) 52),Z7247,(R u52 (R u35 Z2623 35) 52),(R u52 (R u35 Z2623 35) 52)⟩,Z3738⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5275,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1950,Z5930,Z1950,Z1950⟩,⟨(R u52 Z2897 52),Z7722,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4343⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5503 u117 117),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z2239 u99 99),Z6328,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u126 Z3207 126),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5094 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5640,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6926,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3550⟩,⟨⟨(R u76 Z479 76),(R Z5176 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1735 u36 36),Z5774,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u52 Z2673 52),Z7348,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3800⟩,⟨⟨Z679,(R Z5425 u93 93),Z679,Z679⟩,⟨Z2073,Z6020,Z2073,Z2073⟩,⟨(R u57 Z2937 57),Z7836,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4443⟩,⟨⟨(R u52 Z989 52),(R (R Z5525 u36 36) u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2274,(R Z6456 u28 28),Z2274,Z2274⟩,Z3324,Z4958⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),(R (R Z5113 u84 84) u93 93),(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36)⟩,⟨(R u90 Z1424 90),(R Z5669 u36 36),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2491,(R Z7000 u28 28),Z2491,Z2491⟩,Z3637⟩,⟨⟨(R u76 Z573 76),Z5215,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u35 (R Z1789 u3 3) 35) u36 36),Z5809,(R (R u35 (R Z1789 u3 3) 35) u36 36),(R (R u35 (R Z1789 u3 3) 35) u36 36)⟩,⟨(R Z2744 u61 61),Z7483,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3859⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5444 u36 36),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R u121 Z2121 121),Z6092,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u121 Z2964 121) u122 122),Z4571⟩,⟨⟨Z1100,(R Z5560 u93 93),Z1100,Z1100⟩,⟨Z2295,Z6628,Z2295,Z2295⟩,Z3382,(R Z4995 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5133 u36 36) u84 84),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1516 62),(R (R Z5703 u36 36) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2542 121),Z7166,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R u76 Z590 76),Z5245,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1893,Z5841,Z1893,Z1893⟩,⟨Z2825,(R Z7594 u28 28),Z2825,Z2825⟩,Z3885⟩,⟨⟨(R u65 Z847 65),Z5470,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2183 u122 122),Z6216,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3071,(R Z4679 u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5582 u93 93) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2345,(R Z6808 u28 28),Z2345,Z2345⟩,Z3428,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5061 u36 36) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1253 57),Z5615,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2396 u102 102),Z6898,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3505⟩,⟨⟨Z436,(R Z5160 u84 84),Z436,Z436⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5745 u102 102),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u35 Z2632 35),(R Z7256 u28 28),(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3752⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5299 u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1987 7),Z5960,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2913,Z7727,Z2913,Z2913⟩,(R (R Z4375 u36 36) u93 93)⟩,⟨⟨Z958,(R (R Z5510 u93 93) u102 102),Z958,Z958⟩,⟨Z2243,Z6356,Z2243,Z2243⟩,(R u63 (R u31 Z3231 31) 63),(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5098 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u31 Z1358 31),Z5645,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2463,Z6941,Z2463,Z2463⟩,Z3595⟩,⟨⟨(R u90 Z483 90),(R Z5181 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1746,(R Z5784 u117 117),Z1746,Z1746⟩,⟨(R u52 Z2681 52),Z7388,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3806⟩,⟨⟨Z689,(R Z5429 u93 93),Z689,Z689⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6036,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2947 57),Z7847,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4459⟩,⟨⟨(R Z1046 u23 23),(R (R Z5530 u36 36) u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u76 Z2278 76),Z6492,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3351,(R (R Z4968 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5118 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5678 u36 36),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2498,Z7026,Z2498,Z2498⟩,Z3645⟩,⟨⟨(R u76 Z577 76),(R Z5222 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1857,Z5820,Z1857,Z1857⟩,⟨(R u62 Z2777 62),Z7500,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩,⟨⟨Z800,(R Z5449 u36 36),Z800,Z800⟩,⟨(R u121 Z2128 121),Z6112,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 (R u57 Z3019 57) 63),Z4603⟩,⟨⟨Z1105,(R Z5564 u93 93),Z1105,Z1105⟩,⟨(R Z2316 u61 61),Z6672,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3388,(R Z5002 u102 102)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5138 u84 84) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5711 u102 102),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u52 Z2572 52),Z7194,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3707⟩,⟨⟨(R u76 Z594 76),(R Z5255 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5854,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u63 Z2833 63),Z7627,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4111⟩,⟨⟨Z864,Z5481,Z864,Z864⟩,⟨(R Z2188 u122 122),Z6240,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3120 u122 122),Z4699⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5589 u36 36),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u62 Z2351 62),Z6836,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3445,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5039,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1197,(R Z5596 u36 36),Z1197,Z1197⟩,⟨(R u62 Z2362 62),Z6885,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3456⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u31 Z1614 31),(R Z5726 u102 102),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7233,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3725⟩,⟨⟨Z599,(R Z5261 u102 102),Z599,Z599⟩,⟨Z1931,(R Z5863 u117 117),Z1931,Z1931⟩,⟨Z2878,Z7681,Z2878,Z2878⟩,(R Z4183 u84 84)⟩,⟨⟨(R u90 Z899 90),Z5488,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u35 Z2198 35),Z6272,(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u62 Z3192 62),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5071 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1276 121),Z5625,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2413 63),Z6916,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3527⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5167 u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z7289,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3760⟩,⟨⟨Z661,Z5310,Z661,Z661⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5980,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R Z2926 u116 116),(R Z7755 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u52 Z974 52),(R Z5515 u93 93),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6409 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u126 Z3304 126),Z4931⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5105 u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1388 u95 95),(R (R Z5656 u36 36) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2480 u64 64),(R Z6972 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3615⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5188 u84 84) u117 117),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1759 u102 102),(R Z5798 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2722,Z7443,Z2722,Z2722⟩,Z3825⟩,⟨⟨(R Z702 u94 94),Z5435,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u57 Z2095 57),Z6052,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121),(R Z4523 u102 102)⟩,⟨⟨Z1077,(R (R Z5540 u93 93) u102 102),Z1077,Z1077⟩,⟨(R u76 Z2283 76),Z6524,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3359,(R Z4977 u93 93)⟩⟩,⟨⟨⟨Z267,(R Z5125 u84 84),Z267,Z267⟩,⟨(R u31 Z1459 31),(R Z5693 u36 36),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2505,Z7048,Z2505,Z2505⟩,Z3663⟩,⟨⟨(R u76 Z582 76),(R Z5232 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5828 u117 117),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u62 Z2787 62),(R Z7578 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3876⟩,⟨⟨(R u1 Z817 1),(R Z5456 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2159,Z6168,Z2159,Z2159⟩,(R u57 Z3032 57),(R Z4635 u117 117)⟩,⟨⟨Z1114,(R Z5572 u93 93),Z1114,Z1114⟩,⟨Z2323,Z6713,Z2323,Z2323⟩,Z3415,(R Z5009 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5048,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1206 u8 8) u23 23),(R (R Z5604 u102 102) u117 117),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u62 Z2368 62),Z6889,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨(R u65 Z418 65),(R Z5150 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5735 u102 102),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2613,Z7240,Z2613,Z2613⟩,Z3733⟩,⟨⟨(R Z623 u15 15),(R Z5265 u102 102),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1945,Z5878,Z1945,Z1945⟩,⟨(R u52 Z2885 52),(R Z7696 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4247⟩,⟨⟨(R u90 Z910 90),Z5497,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2236 u99 99),Z6304,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u126 Z3198 126),(R (R Z4910 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5091 u84 84) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5630,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6921,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3545⟩,⟨⟨Z473,(R Z5173 u84 84),Z473,Z473⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R u52 Z2668 52),Z7338,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3780⟩,⟨⟨Z676,(R Z5422 u93 93),Z676,Z676⟩,⟨(R (R Z2052 u8 8) u36 36),Z6008,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z2930 u116 116),(R Z7763 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4431⟩,⟨⟨Z982,(R Z5519 u93 93),Z982,Z982⟩,⟨Z2271,Z6440,Z2271,Z2271⟩,Z3318,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),(R (R Z5109 u84 84) u93 93),(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36)⟩,⟨(R Z1393 u95 95),(R Z5663 u36 36),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2487,(R Z6995 u28 28),Z2487,Z2487⟩,Z3620⟩,⟨⟨(R u76 Z529 76),(R Z5210 u36 36),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u35 Z1779 35),Z5804,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R Z2740 u61 61),Z7475,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3833⟩,⟨⟨Z774,(R Z5439 u117 117),Z774,Z774⟩,⟨(R u121 Z2115 121),(R Z6061 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2961 121),(R Z4547 u102 102)⟩,⟨⟨Z1089,(R Z5556 u93 93),Z1089,Z1089⟩,⟨(R u76 Z2287 76),(R Z6560 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3376,Z4989⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5130 u36 36) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u62 Z1509 62),(R Z5699 u36 36),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),Z7123,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R u76 Z587 76),Z5241,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1879,Z5835,Z1879,Z1879⟩,⟨(R u126 Z2809 126),(R Z7591 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3880⟩,⟨⟨(R u65 Z840 65),(R Z5461 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2173,Z6192,Z2173,Z2173⟩,(R u121 Z3058 121),Z4663⟩,⟨⟨(R Z1126 u94 94),(R Z5578 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,Z3424,Z5015⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5058 u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1223,Z5611,Z1223,Z1223⟩,⟨(R u126 Z2386 126),Z6895,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3500⟩,⟨⟨(R u65 Z428 65),(R Z5155 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z5741 u102 102),Z1659,Z1659⟩,⟨Z2626,(R Z7251 u28 28),Z2626,Z2626⟩,Z3739⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5277,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u7 Z1981 7),Z5942,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2902 u64 64),Z7723,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4351⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5504 u117 117),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R Z2240 u99 99),Z6336,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5095 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5641,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2454,Z6929,Z2454,Z2454⟩,Z3589⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5178 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1736 u36 36),Z5776,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u52 Z2675 52),(R Z7356 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3801⟩,⟨⟨Z680,(R Z5426 u93 93),Z680,Z680⟩,⟨(R (R Z2077 u102 102) u103 103),Z6028,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z2939 57),Z7837,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4447⟩,⟨⟨Z1023,(R (R Z5526 u36 36) u93 93),Z1023,Z1023⟩,⟨(R u76 Z2275 76),Z6472,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3326,Z4960⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5115 u36 36) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1426 76),(R Z5670 u36 36),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2493,Z7022,Z2493,Z2493⟩,Z3641⟩,⟨⟨(R u76 Z574 76),Z5216,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u36 36),(R Z5812 u117 117),(R (R u35 (R Z1790 u3 3) 35) u36 36),(R (R u35 (R Z1790 u3 3) 35) u36 36)⟩,⟨(R Z2745 u61 61),Z7485,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3860⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5445 u36 36),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R u121 Z2123 121),Z6100,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4575 u117 117)⟩,⟨⟨Z1101,(R Z5561 u93 93),Z1101,Z1101⟩,⟨Z2304,Z6656,Z2304,Z2304⟩,Z3384,(R Z4997 u36 36)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R (R Z5134 u36 36) u84 84) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u62 Z1520 62),(R Z5705 u36 36),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2547 121),Z7190,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨(R u76 Z591 76),(R (R Z5247 u36 36) u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1894,Z5844,Z1894,Z1894⟩,⟨Z2826,(R Z7596 u28 28),Z2826,Z2826⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z851 65),Z5474,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2185 u122 122),Z6224,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R Z3094 u28 28) u64 64),Z4683⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5584 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2346,Z6815,Z2346,Z2346⟩,Z3430,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5062 u84 84) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1254 57),Z5617,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,Z3506⟩,⟨⟨Z440,(R Z5162 u84 84),Z440,Z440⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R Z5747 u102 102) u117 117),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u35 Z2633 35),Z7268,(R u35 Z2633 35),(R u35 Z2633 35)⟩,Z3753⟩,⟨⟨Z652,(R Z5303 u117 117),Z652,Z652⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5964,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨Z2914,Z7729,Z2914,Z2914⟩,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u87 Z961 87),(R Z5511 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2245,Z6392,Z2245,Z2245⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5099 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,(R Z5647 u117 117),Z1369,Z1369⟩,⟨Z2472,Z6953,Z2472,Z2472⟩,Z3596⟩,⟨⟨(R u90 Z485 90),(R (R Z5183 u84 84) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1752,Z5786,Z1752,Z1752⟩,⟨(R u52 Z2684 52),Z7391,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3808⟩,⟨⟨Z693,(R Z5431 u36 36),Z693,Z693⟩,⟨(R (R Z2081 u72 72) u103 103),Z6040,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R u57 Z2948 57) u61 61),Z4463⟩,⟨⟨(R Z1047 u23 23),(R (R Z5532 u93 93) u102 102),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2279,(R Z6496 u28 28),Z2279,Z2279⟩,Z3352,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5119 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1433 90),(R Z5685 u36 36),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2501,Z7035,Z2501,Z2501⟩,Z3647⟩,⟨⟨(R u76 Z578 76),(R (R Z5224 u93 93) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1859,Z5821,Z1859,Z1859⟩,⟨(R u62 Z2780 62),(R Z7512 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3868⟩,⟨⟨(R u76 Z803 76),(R (R Z5450 u36 36) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z2131,Z6124,Z2131,Z2131⟩,(R u57 Z3021 57),(R Z4607 u117 117)⟩,⟨⟨Z1106,(R Z5566 u93 93),Z1106,Z1106⟩,⟨(R Z2318 u61 61),Z6677,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3390,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5140 u84 84) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5713 u102 102) u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u52 Z2576 52),Z7197,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3708⟩,⟨⟨(R u76 Z595 76),(R Z5256 u36 36),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5855,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u63 Z2836 63),Z7642,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4115⟩,⟨⟨Z877,Z5482,Z877,Z877⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,(R (R Z3121 u116 116) u122 122),Z4703⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5591 u36 36),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u62 Z2354 62),Z6838,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446,Z5031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5040,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1200,(R Z5598 u102 102),Z1200,Z1200⟩,⟨(R u62 Z2364 62),Z6886,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3458⟩,⟨⟨(R u1 Z405 1),(R (R Z5145 u84 84) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5729 u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7235,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3727⟩,⟨⟨Z609,(R Z5262 u102 102),Z609,Z609⟩,⟨Z1936,(R Z5864 u117 117),Z1936,Z1936⟩,⟨(R u52 Z2879 52),Z7684,(R u52 Z2879 52),(R u52 Z2879 52)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u90 Z907 90),Z5491,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u35 Z2207 35),Z6284,(R u35 Z2207 35),(R u35 Z2207 35)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5088 u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u15 15),Z6918,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3531⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5169 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u65 Z1703 65),Z5761,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7291,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3762⟩,⟨⟨Z663,(R (R Z5419 u36 36) u93 93),Z663,Z663⟩,⟨Z2030,Z5984,Z2030,Z2030⟩,⟨(R Z2927 u116 116),(R Z7759 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4411 u93 93)⟩,⟨⟨Z976,(R Z5516 u93 93),Z976,Z976⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6412 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 Z3305 126),Z4932⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5106 u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1389 u95 95),(R (R Z5658 u36 36) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2481,Z6976,Z2481,Z2481⟩,Z3617⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5190 u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1760 u102 102),Z5799,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2723,(R Z7448 u28 28),Z2723,Z2723⟩,Z3827⟩,⟨⟨(R Z703 u94 94),Z5436,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u57 Z2097 57),Z6056,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2958 121),(R Z4531 u102 102)⟩,⟨⟨Z1079,(R Z5544 u93 93),Z1079,Z1079⟩,⟨(R u76 Z2284 76),Z6532,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3372,Z4983⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5127 u36 36) u84 84) u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u31 Z1461 31),(R Z5695 u36 36),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2506,Z7052,Z2506,Z2506⟩,Z3670⟩,⟨⟨(R u76 Z583 76),(R Z5233 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5829,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u62 Z2789 62),Z7585,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩,⟨⟨(R u1 Z823 1),(R Z5457 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2161,Z6176,Z2161,Z2161⟩,(R u121 Z3046 121),Z4639⟩,⟨⟨Z1118,(R Z5574 u93 93),Z1118,Z1118⟩,⟨Z2325,Z6789,Z2325,Z2325⟩,Z3417,(R Z5010 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5049,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1207 u8 8) u23 23),(R Z5605 u102 102),(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨(R u126 Z2377 126),Z6890,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨(R u65 Z422 65),(R Z5151 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5736 u102 102),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u52 (R u35 Z2619 35) 52),Z7243,(R u52 (R u35 Z2619 35) 52),(R u52 (R u35 Z2619 35) 52)⟩,Z3735⟩,⟨⟨(R Z625 u15 15),(R Z5266 u102 102),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1948,Z5898,Z1948,Z1948⟩,⟨Z2888,Z7718,Z2888,Z2888⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z913 u84 84),Z5500,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2237 u99 99),Z6308,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u126 Z3201 126),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5092 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5636,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6922 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3547⟩,⟨⟨(R u90 Z476 90),(R (R Z5174 u84 84) u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,Z5771,Z1729,Z1729⟩,⟨(R u52 Z2670 52),Z7342,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3795⟩,⟨⟨Z677,(R Z5423 u93 93),Z677,Z677⟩,⟨(R (R Z2053 u8 8) u36 36),Z6012,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u57 Z2935 57),(R Z7765 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4435⟩,⟨⟨(R u52 Z983 52),(R (R Z5522 u36 36) u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u76 Z2272 76),Z6448,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3319,(R Z4954 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R (R Z5110 u84 84) u93 93),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨(R u90 Z1421 90),(R Z5665 u36 36),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2488,(R Z6996 u28 28),Z2488,Z2488⟩,Z3633⟩,⟨⟨Z535,(R Z5211 u102 102),Z535,Z535⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u36 36),Z5805,(R (R u35 (R Z1787 u3 3) 35) u36 36),(R (R u35 (R Z1787 u3 3) 35) u36 36)⟩,⟨(R Z2741 u61 61),Z7479,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3854⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5440,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u121 Z2117 121),Z6080,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2962 121),Z4559⟩,⟨⟨Z1097,(R Z5557 u93 93),Z1097,Z1097⟩,⟨(R u76 Z2288 76),(R Z6568 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3378,(R (R Z4991 u36 36) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5131 u36 36) u84 84),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u62 Z1510 62),(R Z5700 u36 36),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2535 121),(R Z7132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3677⟩,⟨⟨(R u76 Z588 76),(R Z5243 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1885,Z5838,Z1885,Z1885⟩,⟨(R u126 Z2813 126),(R Z7592 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5462 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2177,(R Z6196 u28 28),Z2177,Z2177⟩,(R u121 Z3059 121),Z4667⟩,⟨⟨(R Z1127 u94 94),(R Z5579 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2339,Z6805,Z2339,Z2339⟩,Z3425,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5059 u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5612,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u126 Z2390 126),Z6896,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3501⟩,⟨⟨(R u65 Z430 65),(R Z5158 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5743 u102 102) u117 117),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u35 Z2629 35),(R Z7252 u28 28),(R u35 Z2629 35),(R u35 Z2629 35)⟩,Z3741⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5289,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z5950,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z2907,Z7724,Z2907,Z2907⟩,Z4363⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5506,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R Z2241 u99 99),Z6340,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 (R u31 Z3229 31) 63),(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5096 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,(R Z5643 u117 117),Z1341,Z1341⟩,⟨Z2459,Z6931,Z2459,Z2459⟩,Z3591⟩,⟨⟨(R u76 Z481 76),(R (R Z5179 u84 84) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1740,Z5777,Z1740,Z1740⟩,⟨(R u52 Z2677 52),(R Z7357 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3803⟩,⟨⟨Z683,(R (R Z5427 u93 93) u117 117),Z683,Z683⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6029,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2940 57),Z7839,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4451⟩,⟨⟨Z1032,(R (R Z5527 u36 36) u93 93),Z1032,Z1032⟩,⟨Z2276,Z6476,Z2276,Z2276⟩,Z3328,Z4964⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5116 u84 84) u102 102),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1427,(R Z5673 u36 36),Z1427,Z1427⟩,⟨Z2495,Z7023,Z2495,Z2495⟩,Z3642⟩,⟨⟨(R u76 Z575 76),Z5219,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5814,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2772,Z7490,Z2772,Z2772⟩,Z3861⟩,⟨⟨(R u76 Z796 76),(R Z5447 u36 36),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 Z2125 121),Z6104,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2970 57) 62),Z4579⟩,⟨⟨Z1102,(R (R Z5562 u93 93) u117 117),Z1102,Z1102⟩,⟨Z2310,Z6660,Z2310,Z2310⟩,Z3385,(R Z4999 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R Z5135 u36 36) u84 84),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨(R u31 Z1554 31),(R Z5709 u102 102),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2548 121),Z7191,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩,⟨⟨(R u76 Z592 76),(R Z5253 u36 36),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1897,(R Z5848 u117 117),Z1897,Z1897⟩,⟨(R u63 Z2827 63),Z7619,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4071⟩,⟨⟨(R u65 Z854 65),Z5476,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2186 u122 122),Z6232,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3118 u116 116) u122 122),Z4687⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5587 u36 36) u102 102),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2347,Z6817,Z2347,Z2347⟩,Z3441,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5063 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5618,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2402,Z6905,Z2402,Z2402⟩,Z3517⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5163 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u35 (R u1 Z1675 1) 35),(R (R Z5748 u102 102) u117 117),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨(R (R Z2660 u99 99) u116 116),Z7269,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3754⟩,⟨⟨Z653,Z5305,Z653,Z653⟩,⟨(R u7 Z1992 7),Z5968,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,Z7731,Z2920,Z2920⟩,(R Z4387 u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5512 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2248,Z6400,Z2248,Z2248⟩,(R u126 Z3301 126),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5100 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1375,(R Z5648 u117 117),Z1375,Z1375⟩,⟨(R Z2475 u64 64),(R Z6961 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3610⟩,⟨⟨Z493,(R Z5184 u84 84),Z493,Z493⟩,⟨Z1753,(R Z5792 u117 117),Z1753,Z1753⟩,⟨(R u52 (R Z2687 u36 36) 52),(R Z7413 u28 28),(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩,Z3809⟩,⟨⟨Z696,(R Z5432 u102 102),Z696,Z696⟩,⟨Z2083,Z6041,Z2083,Z2083⟩,(R u121 Z2954 121),(R Z4475 u36 36)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5534 u93 93) u102 102),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2280,Z6512,Z2280,Z2280⟩,Z3353,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5688 u36 36),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2502,Z7038,Z2502,Z2502⟩,Z3649⟩,⟨⟨(R u76 Z579 76),(R Z5227 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1862,Z5823,Z1862,Z1862⟩,⟨(R u62 Z2781 62),Z7521,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5451 u36 36),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z2136,Z6128,Z2136,Z2136⟩,(R u57 Z3022 57),Z4615⟩,⟨⟨Z1108,(R Z5567 u93 93),Z1108,Z1108⟩,⟨(R Z2319 u61 61),Z6680,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3405,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5141 u84 84) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 (R (R Z1574 u15 15) u23 23) 31),(R Z5714 u102 102),(R u31 (R (R Z1574 u15 15) u23 23) 31),(R u31 (R (R Z1574 u15 15) u23 23) 31)⟩,⟨Z2585,Z7198,Z2585,Z2585⟩,Z3710⟩,⟨⟨(R u76 Z596 76),(R Z5258 u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5857 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R Z2848 u23 23),(R Z7647 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4131 u84 84)⟩,⟨⟨Z887,Z5483,Z887,Z887⟩,⟨(R u35 Z2191 35),Z6248,(R u35 Z2191 35),(R u35 Z2191 35)⟩,(R (R Z3123 u116 116) u122 122),(R Z4711 u117 117)⟩,⟨⟨Z1182,(R Z5592 u36 36),Z1182,Z1182⟩,⟨(R u62 Z2356 62),(R Z6843 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3447,Z5033⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23669 ok23669)
