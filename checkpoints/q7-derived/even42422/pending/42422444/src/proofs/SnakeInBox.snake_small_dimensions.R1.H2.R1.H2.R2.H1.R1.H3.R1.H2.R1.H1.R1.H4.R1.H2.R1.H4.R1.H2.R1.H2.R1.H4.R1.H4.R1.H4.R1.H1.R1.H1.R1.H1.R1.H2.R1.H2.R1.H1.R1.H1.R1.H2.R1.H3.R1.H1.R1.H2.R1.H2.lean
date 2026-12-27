import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s30637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870016523) (lf 90117) (lf 90117)) (node (lf 126455515504802) (lf 119853479051304) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724082885) (lf 1130484879457419272) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 8560172030501967134728) (lf 2007253) (lf 2007253))) (node (node (lf 24740152582149) (lf 105562445217856) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 6711361588) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1130488178931875862) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 6125057704176870785044) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 1116978477548339228) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 8265060179407863906358) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 1130525563669954602) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 909828290133966874) (lf 3391803) (lf 3391803))) (node (node (lf 516127) (lf 1116987273641295912) (lf 516127) (lf 516127)) (node (lf 117111747322053) (lf 9150539929242110165056) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355080093896) (lf 6272523563778688778248) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 8560226095687728234544) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 981879282806915079) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 900814488306352172) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 137997836812296) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 7010429357724455305228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046286980976582794) (lf 119856096428122) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 1008916274136809524) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826967) (lf 765696606900404250) (lf 1826967) (lf 1826967)) (node (lf 3211535) (lf 765693306419363860) (lf 3211535) (lf 3211535))) (node (node (lf 10671546515) (lf 85769020981276) (lf 10671546515) (lf 10671546515)) (node (lf 4228341807) (lf 1035927976699265078) (lf 4228341807) (lf 4228341807)) (node (lf 6778806339) (lf 1130534360165761072) (lf 6778806339) (lf 6778806339)) (node (lf 3408201) (lf 8560081973902582349860) (lf 3408201) (lf 3408201))) (node (node (lf 794653) (lf 918834384642424872) (lf 794653) (lf 794653)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960495) (lf 6051207670890045292552) (lf 7449960495) (lf 7449960495)) (node (lf 3391869) (lf 1044957171689521246) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 6711312395) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 94565114003500) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130514566540247052) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 6125012663782550487052) (lf 2105581) (lf 2105581))) (node (node (lf 1695919) (lf 774704900767809564) (lf 1695919) (lf 1695919)) (node (lf 100067571941522) (lf 119853479051316) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558297154224275530) (lf 1130500274499485732) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 909808494495481876) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 8486421093999130017820) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744825) (lf 109957874253882) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257891) (lf 1044939575007182910) (lf 15638257891) (lf 15638257891)) (node (lf 3391835) (lf 828759099599880230) (lf 3391835) (lf 3391835))) (node (node (lf 12013854883) (lf 136347495383080) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 112157300392012) (lf 14027399305) (lf 14027399305)) (node (lf 202317522337872) (lf 7010501413119470108680) (lf 202317522337872) (lf 202317522337872)) (node (lf 85771235426332) (lf 1044957166320730200) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 9664798852) (lf 1116992772475125814) (lf 9664798852) (lf 9664798852)) (node (lf 8707655931444491223180) (lf 94565114347564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229187940496) (lf 134702523645972) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 210014640521278) (lf 855760900920426508) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11879456905) (lf 7822194192156302082076) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 954863182198292534) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 138001058676774) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 792716003695263766) (lf 3178801) (lf 3178801))) (node (node (lf 1946329101) (lf 1035913683048103964) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 1117015860944044090) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 1103509466014089296) (lf 8121032807) (lf 8121032807)) (node (lf 3359079) (lf 1071947978161979430) (lf 3359079) (lf 3359079))) (node (node (lf 94569074278532) (lf 109958276907048) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 123152416669792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 7231916385199915925512) (lf 2007219) (lf 2007219)) (lf 1008892087766876188)))) (node (node (node (node (lf 548871) (lf 126453166161960) (lf 548871) (lf 548871)) (node (lf 26940786663461) (lf 123152013983784) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 1130493675550572552) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 8560226073697495678984) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 1008918476045942860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 900825483422728244) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486509076) (lf 1130500273559961622) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567))) (node (node (lf 5704687637) (lf 7822239228152575868956) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629402) (lf 8265096208204882935862) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401457315920) (lf 138001058758704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 936833390794637338) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 109955995041832) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 981890278997311552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 7674476113383164837896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506547) (lf 999903583229689918) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 94567328940076) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1008900880973856812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1103512759717183496) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185273) (lf 666609716570521612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 385055) (lf 123152416636939) (lf 385055) (lf 385055)) (node (lf 97318457409680) (lf 954875276826345524) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510288981) (lf 1130507970409906202) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 792714904183635988) (lf 3227927) (lf 3227927))) (node (node (lf 188437) (lf 8043645193033766928412) (lf 188437) (lf 188437)) (node (lf 106115691372719) (lf 900825483422728250) (lf 106115691372719) (lf 106115691372719)) (node (lf 126459072495778) (lf 16443179096) (lf 126459072495778) (lf 126459072495778)) (node (lf 3260747) (lf 1044936279626416164) (lf 3260747) (lf 3260747))) (node (node (lf 10625756967207314882576) (lf 100062269456424) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 57729259970569) (lf 981894677043822664) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833871) (lf 7010438362724686807048) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506557) (lf 936853182003937342) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000375941) (lf 136347495333899) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 864785693569187884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223437) (lf 1103509461450686476) (lf 6510223437) (lf 6510223437)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261))) (node (node (lf 139277) (lf 864776894657396764) (lf 139277) (lf 139277)) (node (lf 1387172460461588500) (lf 1035951066443415604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610379350171) (lf 1130514568150859812) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 1044916484390453268) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 954848889621086236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118384) (lf 112157300195386) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 134703328460868) (lf 16577798375) (lf 16577798375)) (node (lf 3277151) (lf 855785095410728998) (lf 3277151) (lf 3277151))) (node (node (lf 8338730055520019054755) (lf 981890277923356712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595131529) (lf 1008922871475208276) (lf 128106595131529) (lf 128106595131529)) (node (lf 958563) (lf 8560027915313891016712) (lf 958563) (lf 958563)) (lf 85771235524636))) (node (node (node (lf 13422952585) (lf 112159514787898) (lf 13422952585) (lf 13422952585)) (node (lf 1433647) (lf 900819985864507444) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1103489670777962516) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 936825694213242892) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1035927976698921014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 1044936278686892054) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230805) (lf 94561490010152) (lf 121506572230805) (lf 121506572230805)) (node (lf 1859779) (lf 7822320312737077985344) (lf 1859779) (lf 1859779)) (node (lf 8121032805) (lf 134705073340504) (lf 8121032805) (lf 8121032805)) (node (lf 3539303) (lf 909828291207708714) (lf 3539303) (lf 3539303))) (node (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 1117019159478976612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 8560081958509419560968) (lf 2056419) (lf 2056419)) (lf 1116978478823964700)))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 548883) (lf 548883)) (node (lf 57727649128487) (lf 7114358824) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 1103478674856214536) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 8560289124092278980616) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 116555346771979) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 1008911876090232884) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 1130514567211335702) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227913) (lf 6494001592850987663380) (lf 3227913) (lf 3227913))) (node (node (lf 85771907383428) (lf 819740901202378780) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 8265123229802647207990) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1130514568956166192) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375425) (lf 747687704002871332) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 123151745187880) (lf 10671579287) (lf 10671579287)) (node (lf 1646787) (lf 9150593972437638709312) (lf 1646787) (lf 1646787)) (node (lf 1630363545428901930) (lf 6051198663690790535176) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424633) (lf 1044942878038360132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 9328607284) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 1116987273641361452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 1130485979237498892) (lf 14966989007) (lf 14966989007)) (node (lf 1121531563521933496) (lf 6051207673089068548108) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302673) (lf 7114358795) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 112157300195380) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 137999044771866) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 7231979442191768993812) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 864776897476165660) (lf 5972877321) (lf 5972877321)) (node (lf 105565935485086) (lf 1008911876090232890) (lf 105565935485086) (lf 105565935485086)) (node (lf 107598678058756990325784612) (lf 138004280049768) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244369) (lf 882795692824231972) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 105557411708968) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1117002666804543560) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407076245678) (lf 6051225685288554807304) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 8781695118660283990078) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221666949) (lf 918834388870463542) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 918828888695078956) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 1130488178797658132) (lf 123709085573321) (lf 123709085573321)) (node (lf 1810621) (lf 7010501415318493364236) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 981870486713860124) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 7114358836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029609626) (lf 1130525563267301412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522857) (lf 693636811892932630) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 981870487385358364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 116555346772026) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577847527) (lf 1130517869235929162) (lf 16577847527) (lf 16577847527)) (node (lf 3490145) (lf 1071957877524906022) (lf 3490145) (lf 3490145))) (node (node (lf 29140078370853) (lf 105560230330408) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 116555346903124) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 7674593206973476683784) (lf 974899) (lf 974899)) (lf 864776894657298439))) (node (node (node (lf 221195) (lf 123154631229498) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 100062269456436) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1130517865612050452) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 6272568606372032331796) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 900805692213329948) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 1103512761730449446) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473717) (lf 7674728322658879438870) (lf 3473717) (lf 3473717))) (node (node (lf 990878240020267148) (lf 900814488306286632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412161093) (lf 9150485886046581620800) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139051561) (lf 138004682096728) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457387) (lf 101166881636400) (lf 3457387) (lf 3457387))) (node (node (lf 56628540153895) (lf 1117004865827602472) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 137998105485324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 101164197281800) (lf 1859763) (lf 1859763)) (lf 3489988619)))) (node (node (node (node (lf 1204357) (lf 900814492802809900) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 136347495776296) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132620) (lf 1130507969201946632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552966797) (lf 119853479051275) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 1116998268757737524) (lf 3288703017) (lf 3288703017)) (node (lf 1827027) (lf 1103509462121775126) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 7674593213570546450452) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747780) (lf 954848888547131420) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362592315) (lf 1008906378800791606) (lf 4362592315) (lf 4362592315)) (node (lf 140752589652176) (lf 1130525564072607792) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522881) (lf 765702102512386084) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 136347495333928) (lf 14966579351) (lf 14966579351)) (node (lf 1892559) (lf 1116998268758081600) (lf 1892559) (lf 1892559)) (node (lf 1957999) (lf 7010429355525432049672) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 1044949475108126800) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 116553870114827) (lf 2483134469) (lf 2483134469)) (node (lf 95668988559498) (lf 9150404810258172526636) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714443) (lf 1130496974353940492) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 7453160222693544607756) (lf 2056429) (lf 2056429))) (node (node (lf 1433739) (lf 126453166194790) (lf 1433739) (lf 1433739)) (node (lf 3959840803) (lf 116554944118836) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 1103473179177041956) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7453367392674450538516) (lf 3178785) (lf 3178785))) (node (node (lf 729097) (lf 900805694092541980) (lf 729097) (lf 729097)) (node (lf 175926223028272) (lf 1116998268757737530) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 1130517868430622782) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 999889283538681892) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 123151745237032) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 981896875664425036) (lf 14027399365) (lf 14027399365)) (node (lf 7449944145) (lf 6125057697579801018376) (lf 7449944145) (lf 7449944145)) (node (lf 3539327) (lf 8560226109981379395658) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 100064887078966) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 8486484153190006341676) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 1130494775867523092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986733119) (lf 765688908372852748) (lf 7986733119) (lf 7986733119))) (node (node (lf 5436219409) (lf 85769020833820) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 136347495776308) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853197) (lf 1103475378334548006) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 738672808166719510) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 1008892085149630492) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 1117012562409111610) (lf 5570650179) (lf 5570650179)) (node (lf 1908841) (lf 134704133767248) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 882796792335859750) (lf 3424613) (lf 3424613))) (node (node (lf 55528894341157) (lf 981894675969933352) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 9150593986731289870426) (lf 58829979607107) (lf 58829979607107)) (node (lf 13651122103079349665842) (lf 8781397851398063046664) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 954848892238331932))) (node (node (node (lf 1269899) (lf 9329000506) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 105557411708980) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1103509461987557396) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 6125012668180596998164) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 1008892084880834588) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 8265042165009354391606) (lf 16644513974) (lf 16644513974)) (node (lf 14967070927) (lf 138001058709546) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 738675007189975066) (lf 3408183) (lf 3408183))) (node (node (lf 990895282651824268) (lf 1008900880973791272) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926090784102505085681668) (lf 8265096213702441074752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835915977) (lf 1130534363923857512) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375473) (lf 8560145030894435418160) (lf 3375473) (lf 3375473))) (node (node (lf 88859811120685952419553286) (lf 1035944469373550632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 138001460928574) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 8560145008904202862600) (lf 958565) (lf 958565)) (lf 105562444922920))))) (node (node (node (node (node (lf 155653) (lf 123151745089547) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 1035947767908483112) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301387) (lf 1130485978969063432) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023543) (lf 7674755336560062316552) (lf 2023543) (lf 2023543))) (node (node (lf 24740957921293) (lf 109960491728968) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819243183) (lf 126450682773556) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623812) (lf 1130493676490096662) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3449251) (lf 6272631656766815633428) (lf 3449251) (lf 3449251))) (node (node (lf 29139004465171) (lf 819740897981153308) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 918834386253217846) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338137) (lf 1103509463463952426) (lf 6510338137) (lf 6510338137)) (node (lf 3440955) (lf 936849887898239002) (lf 3440955) (lf 3440955))) (node (node (lf 778271) (lf 100059182432296) (lf 778271) (lf 778271)) (node (lf 117111478853765) (lf 8265123235300205346880) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093896) (lf 6493884492663606050824) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539313) (lf 1071953475720118320) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597579) (lf 981879286095626284) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 918828887084269612) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1130525561388253192) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583256) (lf 7231790286609372577804) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980775231620) (lf 1117012563684425818) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 109957874253876) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830104726) (lf 1130496975293464602) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244303) (lf 7010555462912068419604) (lf 3244303) (lf 3244303))) (node (node (lf 12282159251) (lf 1116978477548388380) (lf 12282159251) (lf 12282159251)) (node (lf 4228341791) (lf 100062672486454) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 138001461477438) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 855785095276511268) (lf 3424585) (lf 3424585))) (node (node (lf 6510092317) (lf 954863182198259752) (lf 6510092317) (lf 6510092317)) (node (lf 44535120437257) (lf 954873078876897352) (lf 44535120437257) (lf 44535120437257)) (node (lf 909415) (lf 6124994647185017716744) (lf 909415) (lf 909415)) (node (lf 3416479) (lf 1071978769453793374) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 9328951348) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1116987273641410604) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465225) (lf 1103496267310956556) (lf 5436465225) (lf 5436465225)) (node (lf 2105565) (lf 6272586616372495335436) (lf 2105565) (lf 2105565))) (node (node (lf 927837191354318986) (lf 85765396955164) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387172460461703204) (lf 119853881704500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224275482) (lf 134702523777060) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 936830092259754004) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 918820093004709916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 1117002666804314170) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 1130531062570352702) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 792724799788285990) (lf 3440987) (lf 3440987))) (node (node (lf 15235080355) (lf 900825483422728232) (lf 15235080355) (lf 15235080355)) (node (lf 15638012041) (lf 1117004865827799116) (lf 15638012041) (lf 15638012041)) (node (lf 202317522337840) (lf 7674584199774221926408) (lf 202317522337840) (lf 202317522337840)) (lf 774704900767711243))) (node (node (node (lf 109960827576452) (lf 105557411708935) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486540) (lf 1116987273641754668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 138001058529300) (lf 1728595) (lf 1728595)) (node (lf 210014103650366) (lf 8560145011103226118156) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14026940553) (lf 8043555121041219354652) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 981884780365168694) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1130507971215212582) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569))) (node (node (lf 1279038238836817932) (lf 85769021325340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 7114358842) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 1130531063778312272) (lf 7047274569) (lf 7047274569)) (node (lf 3408231) (lf 8560289140584953397286) (lf 3408231) (lf 3408231))) (node (node (lf 11544076450) (lf 1117002666804314152) (lf 11544076450) (lf 11544076450)) (node (lf 113813212455107) (lf 1117015860944076896) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056439) (lf 7674638242969750470664) (lf 2056439) (lf 2056439)) (lf 85771235917852)))) (node (node (node (node (lf 155659) (lf 9329000488) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 1035951066443415592) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1103473177297993736) (lf 112713566560397) (lf 112713566560397)) (node (lf 974951) (lf 999873890375893000) (lf 974951) (lf 974951))) (node (node (lf 81000833945388945089052676) (lf 112159514984524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 918839882200645684) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 134702523662358) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 7674584206371291693076) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 8043600157037493141532) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814563866) (lf 954863183272247350) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025212113) (lf 1130507971886301232) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244351) (lf 6494001601647080685604) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 112155286732840) (lf 4228112407) (lf 4228112407)) (node (lf 918844288368394372) (lf 9150566950839874437184) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 58830516477995) (lf 630578720528236552) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 1044939579503476798) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950750852) (lf 94565113888779) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884478223274941366282) (lf 94564711301164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284712) (lf 8191020978444014092300) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 647215) (lf 123154631311456) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 1008918473160097844) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426865737) (lf 1130511268944838682) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 855785094202769428) (lf 3277079) (lf 3277079))) (node (node (lf 1543675913) (lf 8265006121918684200988) (lf 1543675913) (lf 1543675913)) (node (lf 106115691372703) (lf 918839882200645690) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731139018789) (lf 16845832280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375437) (lf 855774095059959844) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 1035927976698888232) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 9150566955237920948296) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960527) (lf 7231799291609604079624) (lf 7449960527) (lf 7449960527)) (node (lf 3539325) (lf 8191291221909447508030) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074117765) (lf 136348770959412) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 9150449846254446313516) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 1103512759985618956) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 693631314334793740) (lf 2007229) (lf 2007229))) (node (node (lf 3288473613) (lf 900805692213231644) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 123152416636980) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1103496268921569316) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 1071938082557329428) (lf 3309863) (lf 3309863))) (node (node (lf 120407194837147) (lf 8486457122796149047324) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445602264933595545776) (lf 1008922871206674490) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257831) (lf 1103509465208782916) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 8486511196778003169364) (lf 128107132035209) (lf 128107132035209)) (node (lf 958547) (lf 6494001586253917896712) (lf 958547) (lf 958547)) (lf 819740903416971292))) (node (node (node (lf 109960827576452) (lf 116553870163979) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 954863182198259764) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 1130511268542185492) (lf 1745107) (lf 1745107)) (node (lf 141303889002688) (lf 8560226075896518934540) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812127763) (lf 819740897712701468) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 100062672142390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 137999850078246) (lf 6510338139) (lf 6510338139)) (node (lf 3375413) (lf 855766398478565398) (lf 3375413) (lf 3375413))) (node (node (lf 103914386137229) (lf 819749693805658152) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 8043681241621995257920) (lf 15235375299) (lf 15235375299)) (node (lf 7047258185) (lf 138003608223832) (lf 7047258185) (lf 7047258185)) (node (lf 3359083) (lf 999900283755282474) (lf 3359083) (lf 3359083))) (node (node (lf 11544076420) (lf 112156897542184) (lf 11544076420) (lf 11544076420)) (node (lf 927853687049044106) (lf 136347495776356) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 855785093397463048) (lf 2056403) (lf 2056403)) (lf 94560953106439)))) (node (node (node (node (lf 548899) (lf 94567328546860) (lf 548899) (lf 548899)) (node (lf 57727112241161) (lf 136347495727144) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 1130500272620437512) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040055) (lf 5534689831825006821388) (lf 2040055) (lf 2040055))) (node (node (lf 112711552868493) (lf 116557561544788) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 105559827677236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098995421161226388) (lf 1130517865746268182) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293449) (lf 828753600833699860) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 9150404801462079504412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 8486484158687564480566) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 1103496269726875696) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 8191102056431446442020) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 6711312424) (lf 12819095707) (lf 12819095707)) (node (lf 1695945) (lf 1035933474257403968) (lf 1695945) (lf 1695945)) (node (lf 1630361895557480490) (lf 6124985639985762959368) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3449251) (lf 999910180299456586) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 105557411659787) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 819749694074175532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 1130488178260787212) (lf 16040730831) (lf 16040730831)) (node (lf 2056411) (lf 6272568601973985820684) (lf 2056411) (lf 2056411))) (node (node (lf 1433745) (lf 9329000548) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1117004865827602484) (lf 3959857203) (lf 3959857203)) (node (lf 6510288969) (lf 1130525562596212762) (lf 6510288969) (lf 6510288969)) (node (lf 3244315) (lf 7674701299961603538964) (lf 3244315) (lf 3244315))) (node (node (lf 172041) (lf 9150449837458353291292) (lf 172041) (lf 172041)) (node (lf 105015575691422) (lf 105559827677242) (lf 105015575691422) (lf 105015575691422)) (node (lf 13134604253569890156580) (lf 138004682702958) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342673) (lf 909817290588504100) (lf 3342673) (lf 3342673))) (node (node (lf 3422904355) (lf 109955995090984) (lf 3422904355) (lf 3422904355)) (node (lf 12101532535098593321028) (lf 9150620998433449492552) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040706222) (lf 828747002958528520) (lf 16040706222) (lf 16040706222)) (node (lf 3441023) (lf 936856480538820676) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221798021) (lf 954863185889493046) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 954857685714108460) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 1103472078591655956) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445858999802391134396) (lf 738667310608580620) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5435957257) (lf 1008892084880736284) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 136347495727156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224362949183415074970) (lf 1103509463061299236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 6272631657866327261206) (lf 3195179) (lf 3195179))) (node (node (lf 981871590655615114) (lf 8486484144393913319452) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1153027620096901296) (lf 1117009263874179130) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911015) (lf 1130525565817438282) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 855775194571587622) (lf 3514795) (lf 3514795))) (node (node (lf 55528357437477) (lf 1116998268757737512) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 1117009263874310228) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 747672310840082440) (lf 811091) (lf 811091)) (lf 864776894657298443))) (node (node (node (lf 352267) (lf 9328951354) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1035927976698888244) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 134700107235348) (lf 1794259) (lf 1794259)) (node (lf 3219847) (lf 7010438369321756573716) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 918820090991247388) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321435) (lf 1130534359494672422) (lf 15101321435) (lf 15101321435)) (node (lf 3506485) (lf 7674755344256643710998) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873428) (lf 918828887084204072) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55530505183301) (lf 8265060184905422045248) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032777) (lf 1130531064717836382) (lf 8121032777) (lf 8121032777)) (node (lf 3506539) (lf 999900284157935664) (lf 3506539) (lf 3506539))) (node (node (lf 56628540137507) (lf 981901273039798312) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 137999716098084) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1044936277747367944) (lf 1728691) (lf 1728691)) (lf 9328558120)))) (node (node (node (node (lf 1335429) (lf 918828891312324652) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 819749693805723692) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 1130514566271811592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023607) (lf 6272559594774731063308) (lf 2023607) (lf 2023607))) (node (node (lf 6346382602072256233604) (lf 119856096378970) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 918844280247222324) (lf 4362477613) (lf 4362477613)) (node (lf 14967005335) (lf 1130534358420930582) (lf 14967005335) (lf 14967005335)) (node (lf 3293453) (lf 747678907909849108) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 981870486714007580) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 8486511180285328752694) (lf 4362592311) (lf 4362592311)) (node (lf 1859683) (lf 1103509463866605616) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 100059450884136) (lf 14966841503) (lf 14966841503)) (node (lf 126457663258818) (lf 7822338331533634011208) (lf 126457663258818) (lf 126457663258818)) (node (lf 7449960551) (lf 7674512142180183867400) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 122058139484248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 116557561364532) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 1103478675124649996) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 7674521151578461880332) (lf 2056413) (lf 2056413))) (node (node (lf 1695883) (lf 1117019160754192486) (lf 1695883) (lf 1695883)) (node (lf 3959840787) (lf 1035944469373550644) (lf 3959840787) (lf 3959840787)) (node (lf 52232909905995) (lf 1130494776941264932) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244321) (lf 7674728321559367811092) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 9150485866255372320796) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 954873077803057210) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012188368994) (lf 104461457096766) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3490133) (lf 1044925280483475492) (lf 3490133) (lf 3490133))) (node (node (lf 12013838499) (lf 6711361576) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 1008918473428697164) (lf 15638012101) (lf 15638012101)) (node (lf 7449944113) (lf 6272631650169745866760) (lf 7449944113) (lf 7449944113)) (node (lf 100064886702087) (lf 999913472794493008) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 1122313) (lf 100062672109575) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 981879283881033772) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 1130496974890811412) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449862207) (lf 7010555458514021908492) (lf 7449862207) (lf 7449862207))) (node (node (lf 9731940489) (lf 1116978477548240924) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 864791188308705334) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 1130496976098770982) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 8560027923010472411158) (lf 3440941) (lf 3440941))) (node (node (lf 1946378261) (lf 8486511165991677591580) (lf 1946378261) (lf 1946378261)) (node (lf 6644392003) (lf 123152013983802) (lf 6644392003) (lf 6644392003)) (node (lf 7047274597) (lf 138002668650576) (lf 7047274597) (lf 7047274597)) (node (lf 3457381) (lf 936839987864404006) (lf 3457381) (lf 3457381))) (node (node (lf 55528894275589) (lf 1008916274136809512) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 119853881786458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 6494019600652427411464) (lf 2023669) (lf 2023669)) (lf 981870486713761803))) (node (node (node (lf 1400971) (lf 136348770959418) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 109955995090996) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1130531059751780372) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 6272586620770541846548) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 85768618278940) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 900819987743703094) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 1130507971483648042) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 828753601236353050) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 94564711235624) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 954868680830386240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093896) (lf 5460866824533992112136) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408241) (lf 7674728336952530599984) (lf 3408241) (lf 3408241))) (node (node (lf 88859811120685952352403462) (lf 116555346772008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 138003608412254) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 7453367386077380771848) (lf 958549) (lf 958549)) (lf 112155286634503))))) (node (node (node (node (node (lf 286725) (lf 6711214091) (lf 286725) (lf 286725)) (node (lf 126456052433063) (lf 119853881704488) (lf 126456052433063) (lf 126456052433063)) (node (lf 130306155323595) (lf 1130488177992351752) (lf 130306155323595) (lf 130306155323595)) (node (lf 991351) (lf 909801897425715208) (lf 991351) (lf 991351))) (node (node (lf 24740957888517) (lf 1117002668079775816) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040468655) (lf 7114014772) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623764) (lf 1130494776001740822) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023))) (node (node (lf 3557007381) (lf 7084369465202851627036) (lf 3557007381) (lf 3557007381)) (node (lf 32439015923739) (lf 8486421108292781178934) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338129) (lf 1130531061228175402) (lf 6510338129) (lf 6510338129)) (node (lf 3473723) (lf 101165405241370) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 3892740136) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 981890278594658368) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644907208) (lf 7231754255613330292744) (lf 16644907208) (lf 16644907208)) (node (lf 3359091) (lf 936853188446388286) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 1008900880973791243) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 954857684640104492) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 1103509461182251016) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988130267224) (lf 7453151215494289850380) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 253969) (lf 123154631262304) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 109958276907060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 1130500273828397082) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 7231916391796985692180) (lf 3260687) (lf 3260687))) (node (node (lf 12282224791) (lf 7379562406379015110684) (lf 12282224791) (lf 12282224791)) (node (lf 4228309039) (lf 1116992771199893558) (lf 4228309039) (lf 4228309039)) (node (lf 15504007363) (lf 138002266783818) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 882806693040783396) (lf 3490121) (lf 3490121))) (node (node (lf 532497) (lf 981884780365135912) (lf 532497) (lf 532497)) (node (lf 57730333745221) (lf 9150539933640156676168) (lf 57730333745221) (lf 57730333745221)) (node (lf 909391) (lf 6493929528659879837704) (lf 909391) (lf 909391)) (node (lf 3441021) (lf 1071984267011932264) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 126453166161972) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 8043645201829859950636) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750395977) (lf 1130517865075179532) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 819740897712603164) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703188) (lf 1117012562409111604) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558297154224209946) (lf 138001058660388) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 8560226080294565445652) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171377) (lf 1008918473160097850) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040927463) (lf 1130534361105285182) (lf 16040927463) (lf 16040927463)) (node (lf 3473755) (lf 8191147093527231856678) (lf 3473755) (lf 3473755))) (node (node (lf 12013887651) (lf 918839882200645672) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 9150621000632472748108) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385142991847472) (lf 738665111585325064) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 774704907143184412))) (node (node (node (lf 109960827576452) (lf 105557411708939) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 100059450884148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 855765300913094676) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 7674728317161321299980) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027202705) (lf 774704904525938716) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 1008906378532044854) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 1130514568285077542) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 936849887629803542) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 1116978477548732444) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 136347495727162) (lf 1663171) (lf 1663171)) (node (lf 7047274537) (lf 1103512764549021776) (lf 7047274537) (lf 7047274537)) (node (lf 3424615) (lf 7010555475006696325162) (lf 3424615) (lf 3424615))) (node (node (lf 94569074278532) (lf 954875276826345512) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 1035951066711900256) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 792708307113869320) (lf 2023651) (lf 2023651)) (lf 85769020735495)))) (node (node (node (node (lf 286731) (lf 136347495235591) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 123152416636968) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 1130494775062216712) (lf 130305886871693) (lf 130305886871693)) (node (lf 974903) (lf 1044909887320686600) (lf 974903) (lf 974903))) (node (node (lf 81000834017446539126980612) (lf 1035940073810214988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 954868679756480564) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 138001058545686) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 738671708655091732) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 8264961085922410414108) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 954863183674900534) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490641) (lf 1103489672657010736) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 828753601907441700) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 116553870114856) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 1008911876358930496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1630363545429098570) (lf 5534689829625983565832) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375481) (lf 936856486981271620) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 1116987274916986924) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1035922479140732972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 1103463281961631756) (lf 14027448523) (lf 14027448523)) (node (lf 9445854497302812360888) (lf 8559955859918876213260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81605370723245044590002182) (lf 126450683117579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 112156897542196) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973385289) (lf 1130514567479771162) (lf 5973385289) (lf 5973385289)) (node (lf 3293463) (lf 936849887495585812) (lf 3293463) (lf 3293463))) (node (node (lf 188425) (lf 864776897073512476) (lf 188425) (lf 188425)) (node (lf 105565935550638) (lf 954868679756480570) (lf 105565935550638) (lf 105565935550638)) (node (lf 13134604255219359170628) (lf 138003608961118) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3457357) (lf 8560145024297365651492) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 100062672109608) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1008916274405441608) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040902862) (lf 675614716802023432) (lf 16040902862) (lf 16040902862)) (node (lf 3359103) (lf 999903577189843006) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221601413) (lf 100059450884103) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 900814490185564204) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1130534357749841932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941725) (lf 8559982881516640485388) (lf 1941725) (lf 1941725))) (node (node (lf 5435957261) (lf 918820090991149084) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1117015860944044084) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1130517866685792292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 6272586621870053474326) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 9150539909450900865052) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231151800) (lf 116554944118842) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911075) (lf 1103512763743715396) (lf 16040911075) (lf 16040911075)) (node (lf 3375457) (lf 101166210547750) (lf 3375457) (lf 3375457))) (node (node (lf 29139809902627) (lf 105559827677224) (lf 29139809902627) (lf 29139809902627)) (node (lf 1044949476249731208) (lf 9150593983432754987092) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974947) (lf 828753600028393480) (lf 974947) (lf 974947)) (lf 85765799510027))) (node (node (node (lf 1138699) (lf 119852807700491) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 981884780365135924) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1130514567077117972) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 5682272796012252938260) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 85765799706652) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087631) (lf 1130525563401519142) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 8560145016600784257046) (lf 3391797) (lf 3391797))) (node (node (lf 121506572181645) (lf 94561892663336) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 134705744511064) (lf 7047258153) (lf 7047258153)) (node (lf 3391851) (lf 1044936280029069354) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 1035940071326973992) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 1117019159479009382) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 882806691161735176) (lf 2056371) (lf 2056371)) (lf 94560953106443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749699509993516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 126450951569448) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 134702523547656) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 5682263784414951669772) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093893) (lf 1117009265149542484) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1035933474257109044) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 137998776336406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 7010510426915794632724) (lf 3178765) (lf 3178765))) (node (node (lf 116558702747794) (lf 864776894657544220) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 981884781439172662) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1130517867491098672) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 8560036937906308562980) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 126450682724392) (lf 14966579355) (lf 14966579355)) (node (lf 1892553) (lf 105560230625344) (lf 1892553) (lf 1892553)) (node (lf 15906480301) (lf 6272559592575707807752) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 1044946176573243466) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 105562444922932) (lf 4630585349) (lf 4630585349)) (node (lf 95669055742090) (lf 819749696892747820) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695947) (lf 1130493675819008012) (lf 1695947) (lf 1695947)) (node (lf 3113076) (lf 6493929530858903093260) (lf 3113076) (lf 3113076))) (node (node (lf 1695889) (lf 136348770959460) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 981901273039798324) (lf 3557187603) (lf 3557187603)) (node (lf 8120967257) (lf 1130531060154433562) (lf 8120967257) (lf 8120967257)) (node (lf 3277083) (lf 855765298966937620) (lf 3277083) (lf 3277083))) (node (node (lf 729109) (lf 7822320292945868685340) (lf 729109) (lf 729109)) (node (lf 1581121) (lf 1035933474257109050) (lf 1581121) (lf 1581121)) (node (lf 13134604255219358924836) (lf 1130511271360757822) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375445) (lf 936838888352776228) (lf 3375445) (lf 3375445))) (node (node (lf 6644129827) (lf 116553870164008) (lf 6644129827) (lf 6644129827)) (node (lf 12101532530700077006856) (lf 1117002666804592712) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 131407076245678) (lf 7453178234893030866952) (lf 131407076245678) (lf 131407076245678)) (node (lf 3473791) (lf 8560226106682844512324) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 981884783653765174) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 8265123224305089069100) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556881) (lf 1130493676355878932) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986864223) (lf 828755799320117260) (lf 7986864223) (lf 7986864223))) (node (node (lf 401425) (lf 85768618180636) (lf 401425) (lf 401425)) (node (lf 11437512780695877238806) (lf 126450951569460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 1103512761596231716) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 6493992586751244533782) (lf 3244331) (lf 3244331))) (node (node (lf 981870491076804746) (lf 981870487788011548) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1008926169741606970) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1130531063375659082) (lf 16577781927) (lf 16577781927)) (node (lf 3375461) (lf 8560145025396877279270) (lf 3375461) (lf 3375461))) (node (node (lf 29139809902597) (lf 918844280247222312) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979623499) (lf 1008926170010091610) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 8191102041038283653128) (lf 811059) (lf 811059)) (lf 864776899690758172))) (node (node (node (lf 614411) (lf 7114014727) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 100062672109620) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 137998642118676) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 675621313871790100) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 954848888547082268) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 864791191127326774) (lf 12886417590) (lf 12886417590)) (node (lf 15101321423) (lf 1103478677137915946) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 936831191771381782) (lf 3522869) (lf 3522869))) (node (node (lf 990895282651873420) (lf 954857684640038952) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042054213) (lf 918839883811356736) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032745) (lf 1130534363252768862) (lf 8121032745) (lf 8121032745)) (node (lf 3539307) (lf 1071957878195994672) (lf 3539307) (lf 3539307))) (node (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 138000118751274) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 1071957875511640072) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9328607272)))) (node (node (node (node (lf 1597573) (lf 954857684640038923) (lf 1597573) (lf 1597573)) (node (lf 10920940888539839889416) (lf 94561892728876) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8707854109071898083468) (lf 1103496267042521096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 1035947770391609434) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477609) (lf 954873077803057204) (lf 4362477609) (lf 4362477609)) (node (lf 1728663) (lf 1130493676758532122) (lf 1728663) (lf 1728663)) (node (lf 3326221) (lf 6494019607249497178132) (lf 3326221) (lf 3326221))) (node (node (lf 3691241495) (lf 1008892084880883740) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 1008906379203444790) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 1130531061630828592) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7010555471708161441828) (lf 3178821) (lf 3178821))) (node (node (lf 237585) (lf 864791188308672552) (lf 237585) (lf 237585)) (node (lf 1646665) (lf 8265060189303468556360) (lf 1646665) (lf 1646665)) (node (lf 909419) (lf 666607517547266056) (lf 909419) (lf 909419)) (node (lf 3219847) (lf 127555697705048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 119856096297012) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 981879282807029804) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 1130500272888872972) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 675616915825278988) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 136347495776267) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 116555346772020) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1130496975964553252) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 882786896731209748) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 8265060165114212745244) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691421873) (lf 981894675969933370) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118798886) (lf 138001460691006) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 1071946878650351652) (lf 3539285) (lf 3539285))) (node (node (lf 15235063971) (lf 126450682773544) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 9150593979034708475980) (lf 13490495625) (lf 13490495625)) (node (lf 7449747505) (lf 6493992579054663139336) (lf 7449747505) (lf 7449747505)) (node (lf 85764591550471) (lf 1044949469739286608) (lf 85764591550471) (lf 85764591550471)))) (node (node (node (lf 4899282953) (lf 100062672109579) (lf 4899282953) (lf 4899282953)) (node (lf 6936768500368374268044) (lf 1008900881242652716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 1103478675661520916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014640652382) (lf 792710506137124876) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11879456909) (lf 774704901304713244) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 900819985864540214) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 1103478676869480486) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 8781397859094644441110) (lf 3457325) (lf 3457325))) (node (node (lf 1946378253) (lf 1008892085552283676) (lf 1946378253) (lf 1946378253)) (node (lf 1614019) (lf 1035951066443415610) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 1103503968455868496) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 8560226090190170095654) (lf 3506533) (lf 3506533))) (node (node (lf 88253503491431971867082756) (lf 109957874253864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 1117012562409193562) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 765686709349597192) (lf 2056437) (lf 2056437)) (lf 981870490002604060))) (node (node (node (lf 1663115) (lf 954868679756480523) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 116553870164020) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1103512760522489876) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 7010456383720266088468) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 1035913683047710748) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 900819988146356278) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 1130514568553513002) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 747682206444732442) (lf 3522871) (lf 3522871))) (node (node (lf 253979) (lf 1035922479140667432) (lf 253979) (lf 253979)) (node (lf 117111478853827) (lf 8486457142587358347328) (lf 117111478853827) (lf 117111478853827)) (node (lf 16644907238) (lf 5682227753418909384712) (lf 16644907238) (lf 16644907238)) (node (lf 3441009) (lf 882802289893998640) (lf 3441009) (lf 3441009))) (node (node (lf 127005875298467) (lf 1117009263874179112) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 138004682154094) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958517) (lf 7674728314962298044424) (lf 958517) (lf 958517)) (lf 112155286634507))))) (node (node (node (node (node (lf 548869) (lf 9328951336) (lf 548869) (lf 548869)) (node (lf 1035927981531652258) (lf 1117012562409111592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 1103472077786349576) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 936823495189987336) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 981896878281670732) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 136347495383092) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 1130496975025029142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 7010501419716539875348) (lf 3514795) (lf 3514795))) (node (node (lf 5704491029) (lf 7527091322972686172188) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629418) (lf 918834386655871030) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288977) (lf 1130534359763107882) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 909811793030365210) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 105557411659816) (lf 4228112411) (lf 4228112411)) (node (lf 954875284611965122) (lf 8486484164185122619456) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 61030076801099) (lf 7453115184498247565320) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473779) (lf 104465953390654) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597587) (lf 1008900883859898412) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 981879282806980652) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 1130531058946473992) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 7674512144379207122956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 253959) (lf 1035951068926492768) (lf 253959) (lf 253959)) (node (lf 105564995961004) (lf 1117002666804314164) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769429) (lf 138001058578458) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7674638249566820237332) (lf 3293455) (lf 3293455))) (node (node (lf 100066162565266) (lf 7822284264148849655836) (lf 100066162565266) (lf 100066162565266)) (node (lf 96111964126363120197550110) (lf 1035927976967716918) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 138002669437008) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 101166076330020) (lf 3195211) (lf 3195211))) (node (node (lf 794689) (lf 1008906378532012072) (lf 794689) (lf 794689)) (node (lf 48933166948361) (lf 981894676641169480) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 828744803935240200) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 882809986475393086) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221568645) (lf 7113965579) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 864785693166534700) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448841) (lf 1130525561656688652) (lf 5436448841) (lf 5436448841)) (node (lf 2007277) (lf 7010456379322219577356) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 85765799608348) (lf 1140957193) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 123152013983796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558295504352788506) (lf 1130507971080994852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 999880487445659668) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 8265096193911231774748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695665) (lf 1035940071326974010) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 1103496271069052996) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 8560081975002093977638) (lf 3490139) (lf 3490139))) (node (node (lf 15235113123) (lf 954868679756480552) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 981901273710936148) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317119488048) (lf 8191093033839028895752) (lf 202317119488048) (lf 202317119488048)) (lf 85765396856843))) (node (node (node (lf 13422895236) (lf 109955995090955) (lf 13422895236) (lf 13422895236)) (node (lf 8707709976289488437388) (lf 864791188308672564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 1130507970007253012) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 909804096448970764) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 774704904928591900) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 100062269489206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 1103496269055787046) (lf 14832738461) (lf 14832738461)) (node (lf 3260721) (lf 101165136805910) (lf 3260721) (lf 3260721))) (node (node (lf 103914386186389) (lf 1035913683316555804) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 126450951569466) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 1130534362313244752) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457383) (lf 792726998811541546) (lf 3457383) (lf 3457383))) (node (node (lf 11074289796) (lf 981896874993221672) (lf 11074289796) (lf 11074289796)) (node (lf 120410282221763) (lf 126450951569508) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 8191147077034557440008) (lf 2023603) (lf 2023603)) (lf 85769020735499)))) (node (node (node (node (lf 286739) (lf 136348770959400) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 126450683117608) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 1130496974085505032) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 1071931485487562760) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293082253) (lf 112157300195339) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 981890277923356724) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 1130507970141470742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211529) (lf 6272640663966070390804) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 819740900799725596) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559213) (lf 9150539923744552026166) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1130511270421233712) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 7674593222366639472676) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 119852807651368) (lf 6375858207) (lf 6375858207)) (node (lf 954875284611965060) (lf 8486511185782886891584) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1630363545429098538) (lf 5682263782215928414216) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408249) (lf 107764488273988) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 100064886702132) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 94565113954348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712335) (lf 1130484879725854732) (lf 1712335) (lf 1712335)) (node (lf 1153058410315284664) (lf 8781316788803793485836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187979) (lf 126453166162020) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1035940071326974004) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1130517866014703642) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 101165002588180) (lf 3162395) (lf 3162395))) (node (node (lf 729111) (lf 8486367050803601473564) (lf 729111) (lf 729111)) (node (lf 105565935550622) (lf 981890277923356730) (lf 105565935550622) (lf 105565935550622)) (node (lf 13134604255219359170596) (lf 134705745166440) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178833) (lf 7674728330355460833316) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 1116992771199516712) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 9150593976835685220424) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040902830) (lf 8559964864919107715080) (lf 16040902830) (lf 16040902830)) (node (lf 3383707) (lf 1044939574134636606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 100064886734902) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1130485979774369812) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941693) (lf 8781343810401557757964) (lf 1941693) (lf 1941693))) (node (node (lf 139273) (lf 954848888546983964) (lf 139273) (lf 139273)) (node (lf 11437260579116744491030) (lf 126450683117620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956933029675162) (lf 134701180977188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457321) (lf 828747003898052630) (lf 3457321) (lf 3457321))) (node (node (lf 711654513434574986) (lf 8265123215508996046876) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620231151792) (lf 1035944469373550650) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504007335) (lf 1130534361507938372) (lf 15504007335) (lf 15504007335)) (node (lf 3408225) (lf 1044936279760633894) (lf 3408225) (lf 3408225))) (node (node (lf 55528894275619) (lf 1035933474257109032) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 1035944469373681748) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7231871349203642138632) (lf 974931) (lf 974931)) (lf 85771235573788))) (node (node (node (lf 106507) (lf 119856096297018) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 1008906378532012084) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1103496267847827476) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 6051207677487115059220) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 864776894657495068) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087583) (lf 1103509463195516966) (lf 6376087583) (lf 6376087583)) (node (lf 3424565) (lf 7453367393773962166294) (lf 3424565) (lf 3424565))) (node (node (lf 846763051944411276) (lf 864785690750451752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505150531) (lf 900825485301841984) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738601) (lf 134706147213400) (lf 66527500738601) (lf 66527500738601)) (node (lf 3441003) (lf 936842186887659562) (lf 3441003) (lf 3441003))) (node (node (lf 56628003282983) (lf 112157300195368) (lf 56628003282983) (lf 56628003282983)) (node (lf 981896882577490058) (lf 137997837049864) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 936849886690279432) (lf 1859795) (lf 1859795)) (lf 94567328481320)))) (node (node (node (node (lf 1138821) (lf 864785690750451723) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 1117019159478976552) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 138001058430984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 1008926172627337306) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 105560230330420) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653250196) (lf 1130525562327777302) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195149) (lf 7231871355800711905300) (lf 3195149) (lf 3195149))) (node (node (lf 116558232961156) (lf 918820090991296540) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 9150566945342316298294) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668560) (lf 134701986283568) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473729) (lf 7010528450110397169700) (lf 3473729) (lf 3473729))) (node (node (lf 12819095703) (lf 7113965608) (lf 12819095703) (lf 12819095703)) (node (lf 1892547) (lf 1035933474525855808) (lf 1892547) (lf 1892547)) (node (lf 15906472108) (lf 6493920521460625080328) (lf 15906472108) (lf 15906472108)) (node (lf 3506553) (lf 114361558040656) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 112155286732811) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 819749697295401004) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 1130494775330652172) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 7231799293808627335180) (lf 2105595) (lf 2105595))) (node (node (lf 1302667) (lf 126450951569419) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 1008922871206674484) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 1130534358689366042) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 8560145015501272629268) (lf 3490077) (lf 3490077))) (node (node (lf 5972860937) (lf 8265042150715703230492) (lf 5972860937) (lf 5972860937)) (node (lf 4362592305) (lf 105560230330426) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 1130514569895690302) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8560226089090658467876) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 119852807700520) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485861384) (lf 8265123241897275113548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407076245678) (lf 693629115311538184) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506559) (lf 1044942872669519940) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 1008906381418037302) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 981879283478380588) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 1103473178103300116) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986864191) (lf 7010528436916257636364) (lf 7986864191) (lf 7986864191))) (node (node (lf 663569) (lf 1035913683047612444) (lf 663569) (lf 663569)) (node (lf 11437512784544503480342) (lf 1117019159478976564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853205) (lf 1130534359360454692) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 7010501420816051503126) (lf 3260715) (lf 3260715))) (node (node (lf 981871590588432522) (lf 9150566931048665137180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 119853881704506) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1130534361910591562) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 7674728331454972461094) (lf 3391845) (lf 3391845))) (node (node (lf 55528894308389) (lf 954873077803057192) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 1008926170412744794) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 8560036922513145774088) (lf 679987) (lf 679987)) (lf 954848888546885643))) (node (node (node (lf 1155211) (lf 7114014731) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1116992771199516724) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 1130525562193559572) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 6051225691885624573972) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 981870486713958428) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321375) (lf 1130500274902138922) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 1044917583902081046) (lf 3359031) (lf 3359031))) (node (node (lf 8117414155484147122316) (lf 981879282806915112) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 8043735284817523802176) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047028777) (lf 1103512766159634536) (lf 7047028777) (lf 7047028777)) (node (lf 3285391) (lf 855780692129726512) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 116554944118824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 138000521404464) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 855758701897170952) (lf 991349) (lf 991349)) (lf 105557411561483)))) (node (node (node (node (lf 1204363) (lf 954857688331354156) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331913224) (lf 864785690750517292) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 1130517864806744072) (lf 1695823) (lf 1695823)) (node (lf 13872496543863466164312) (lf 828743704692031500) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7527046280383705464964) (lf 119853881704459) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 981894675969933364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2023647) (lf 1130494776270176282) (lf 2023647) (lf 2023647)) (node (lf 3162383) (lf 828755799856988180) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856606773254) (lf 85768618328092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 9150593966940080570422) (lf 4228341815) (lf 4228341815)) (node (lf 7181475939) (lf 1103512762401538096) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 792723700276658212) (lf 3227973) (lf 3227973))) (node (node (lf 532509) (lf 900819985864507432) (lf 532509) (lf 532509)) (node (lf 48933703852101) (lf 9150503904843137646664) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960527) (lf 8781316786604770230280) (lf 7449960527) (lf 7449960527)) (node (lf 3375485) (lf 130854232637528) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 123154631229492) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 94564711350316) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1130507969470382092) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 6051225687487578062860) (lf 2105589) (lf 2105589))) (node (node (lf 1695903) (lf 136348770959466) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 1117009263874179124) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1103478676735262756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 7674755343157132083220) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 918820092602056732) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 1008916274136809530) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238713586335782) (lf 1130525565012131902) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3359067) (lf 8560289139485441769508) (lf 3359067) (lf 3359067))) (node (node (lf 11476983971) (lf 7114014760) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 1035940071327170636) (lf 15638077641) (lf 15638077641)) (node (lf 7047094321) (lf 828752500516749320) (lf 7047094321) (lf 7047094321)) (node (lf 85764591550475) (lf 8560289163674697580624) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 79791760605864921497911300) (lf 100064887128118) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 1035922479141126188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 1130500273425743892) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 210014640652350) (lf 101164465717260) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14026940557) (lf 774704901707366428) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 918834384642457654) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 1130500274633703462) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 6494019608349008805910) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 123152416636986) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 1130525566220091472) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539301) (lf 1044926379995103270) (lf 3539301) (lf 3539301))) (node (node (lf 88255274378863047984037892) (lf 1035937872303685672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 1035951066443448416) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 828759097586614280) (lf 2007251) (lf 2007251)) (lf 1008892084880637963))) (node (node (node (lf 1155085) (lf 1008911876090232843) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 123151745237044) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369477) (lf 1130534358286712852) (lf 48933972369477) (lf 48933972369477)) (node (lf 3318163) (lf 693635712381304852) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 85769020932124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 9150485880549023481910) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 1130517867088445482) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 828755800259641370) (lf 3359035) (lf 3359035))) (node (node (lf 253975) (lf 94565113888808) (lf 253975) (lf 253975)) (node (lf 117111747289283) (lf 954868681233039424) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638249672) (lf 6051162634893771505672) (lf 15638249672) (lf 15638249672)) (node (lf 3457393) (lf 936845485422542896) (lf 3457393) (lf 3457393))) (node (node (lf 100067236438178) (lf 1008926169741606952) (lf 100067236438178) (lf 100067236438178)) (node (lf 1495239061920055308) (lf 1130480481410842632) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2040053) (lf 882780299661443080) (lf 2040053) (lf 2040053)) (lf 116553870016519))))))
set_option maxRecDepth 524288 in
private def p30637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc0cd819707e235d464d8d5701d612f40a250a9844a421c853c63d0c72098c133807b0512428a850c2250c7a18e405780b101660cc415190a104c6429613390a3837208e2850c225016202cc19882a31a420cd483180b5015e08ec31e86370c66024c06f80db07da359c1a98c2b1aae41e416d805500ea33cc136820f20d91ca605686b10cf71e743504009828a1ac435a86730cf61a8439480ad00120f6a112c2251a65427e35a87770e51416631e863720b141be056906f0d714276319908f80f2054a835d06b02ba01dc62642a58c7a18dc196833305060d4a112d08f044a348419f833101620a92112d07b1a0e089411e8cd7047e31348479099185642740cb909aa13b0ccc16e909b825a326a84cc04b212f036c030509583263f2a847c22520f6341c05980bd0506348411e823f19ae3134025908f147a424e099812d18fe326c848c0ed024d423e059907b1a0e08941418d21047a335c11f8c4d05ba326c025812d147b018461542278f361a32112ca3d1a660cfc6908227044a078c66b820919e6423c16d8332947b089c8478330844f089c51e508f844a0a341418cf31a4208240f18cd6947b18cc411882120f241ec68380b10336065c0c98d75193632dc0758a3d20c942361f983daa10f0cfc699507b80f641ea802c15d0f891b9e20383ec865f01f480242278c66089a112c63312ee0894113c19b032635d465b84bd20c908964bf896d0fde41ec6838225044e0cbc28f87eb0fda18cc4bb9079062a1b9c1968331059602cc146828319e634840fa86c70cee1a8c84380ad01960344626908b985642260208060a10f419c1eb90858cc61634841c7b121031e8c3b646e79a660cd44bf896d0fde41ec68382250fd61fb4319897720f20cfc690906d01aa359c838841f20ce0f5c3738d751aae13f422a83eca0ff0b74093507d8d9602b433f86a6a0e718cc839507b851208d20f1c1e3003607aa83cc17b0c6605f40bf8cb7193641de03c9072814f02a40539075836207d27eacfd5193541ce07a8156a0e30a7c05686e120df1e6c34f506d8c66036414f86e10cde1a7c056842120c91b9e31980d5053e1b84373866f0cf61a7c35e80ad20ce35d427e84ff035205648358153196d28f665b906b20ce01c431e863b0c6612f452d8a3d044a238c0a2817502e61ac435a8049013e19cc33d83f30d421ca41ed80ad06ae035c6a784111acd41ae0ac815b02ba31fc62690698092026a833c633084e41968108d56a0c702c40598332a0c30a3482fc1b703fd417614681b70401416e3da877f8b861a16342877ea0b302cc070905786a60cc282ac01d00520782829c0471fb9414606d8064a063411432f4fcb8c662ff603c81568f1b18147e546fd873610ec251432f862a0cbc37e8a630c0a197c3d6868b0f1a2ff416d8d329fab0b746994bfd8c0a2ff42f485e30c4215642ab856114bd1bf619786370bc617743178d7105ba04bc64d432f8dfa3f541978a628dfb18cc52b8a5d09d635d40cd86fd018213f2197c63b0c6e414451a80b3051a0a0c6798d21206233cc2f485e30aae15e44bd820f00d230aa196c32f017a0cb27eaca35062a183432f87ad0d161e7c7ea50518666066c289503f8c020e04271848e8dfb066c81f83328d131a2437e5033a0661bfa827c6010c5d07060e081c30be9411e2ff85790c551e5e242873b0c461a1e3438796a07f411c5318a5d096a17dc827903e8123024420e504f862a13a4826c78d0d161eb4825c6050cc141263c786ed8f461bb2823ca5d2086069c52350458f5a1a2c39cc79f0c691a0e39c86830f4b1e9431a50438c2a17fc33382f30c5d41062e78660a07f1814311503da01200aa81dc68b0f5a40e630686608def1ebc37b50378a121cdc3d1874ea06b1eb4819c7af0dd5402e16286ef8c6a402c377503194be07c44bd502f8bee188a816c7930e7140ae02781e48e7f1ebc39f50298d061bec169471d8f261bba336c025004e14a2234c3110ca50de6232846906f2005438e879b0cd9118632e85c10f5a1ebc3bc445988b202d423043898032009c1c440ff8942126407f502781c20182812c0f10221408e1b28feaa04301f421a836507e12f160768110977f2efc2ad856917892efe5e18561177d407e088802503cd4076361879b0dc1406e3098630a0330c3c32950178eee1aaa80ac43520270e6c2a4c5410a9217d2808c0bb0055403e2fc8535201b18d43ac900b8f261e92804c1bb037a17d2803c617086a0e6a802c43707e1400e309862aa003137c20c4fff8bca17bc2514ffd8c2218c27fdc0ed02253fe626f841c9fef0f2c0324ff58862117a7f9c5850afe184431786370be93fc607080649fdf0f240324fed850a16d27f5c07d086a0fa27f4c5e30945143631b863b0a31142e286850b0ca53f9e60d84bd18453f9625186171fc53f6e03e835f1fb53f8e21783b91fc30d741cd4fdf885e0f041cd4fdd81c60f1c0314fdb880210b41f44fd98c6a0ce43d087a30e253f5e30484b50c453f562fb86349fa7139c18986529fa31ebc3cf4231837e08c27e7c5f70c4214bc3c787578f461d5a7e6c6350dba1e043d345df8bd6177c2ca84df0ca51146228845701853f2e310865f0f1a3f263d787ac81fb03f40a84fc788de11c40154fc58b3e16840564fc38536171a30fc5f70c3d2ef6223844b1779) (ReplayFast.packedGroup 6 0x440603d8289046a08e411d81ab147943fe2d190bea1fb1e2c36350fb81d61ba287cc59d12fd43de104820f181143ce121823f197942ee0cb82dd20c60ccc05c80c1051242ec093801901da018462d8133181d1a463c58690a17742ec3618127003203b40308c5121d704cc60250bb8d8618f431d8633024e006401380ed00c20fc40b990bb180231b41078589137e281409f88d8a17704cc09a8c208fcb18cc8108c1a8cdf0894138800921d642ec879819705ba0cb41998335017203041448cdb024e1b0c64f817d21de18f431d8633004e03b41f88c5902e633940ad85890fca255405684bd0d3e33b433784fd0d7213fc0d450f58b7a33a285dc06d00e201cc64f8cdb032642ea875c0c521d543ce0048ceb990a04bc67550f18b123392877c633085243b68108ce48dd3015c37450eb81a2032c6069089186d43a616190330611439e3d786fe9ac716f42dd8d62a1cb18cc8104b978b462e5a61ac23d1869438e2d18b268d2f1e7434b50e1859641d27e8c5d90c6a3f443c250dfa08a19823d6c5f7208a412a345c68b0f5a198286ecfc90ea9436e2508d5ea1b3128462350d781be4356025809aa1a71e7436950b1a1621b1a868c059217d433e0be815d219b02b404590cb8d3e1e6c34a50c980ee010404d4b678b3a2d9a863c063218b18f431d8041008605da373c42d0dcd430e35180aca18316f467f50bf836207da373c0770c661b9a85ec63d0c6e17b42f182ed06a60cb285dcfcb0512009411c50b9851208e2849c633085241ce8108d108d8701e48394009844a0024361828d0c7a18dc1a9832d06620b8c0588c8d212604a4030804318c542de8108cac9fef01147fb50af80c2010c0228c549a4f16f469350578f3a1b8a410c04300c11b0e853907b051a18f431d863305b60cb4831833303fe0cd405b80bf02f6066c0c9801b005206ac0db817507e220843618ca5187a330467b8d191a22057425e824111c51b0e02b90b70d86415c11e823f18691b0e02b8cc9215e1b0a85bc63d0c7605d43198c39197a328c67e8d010486057425e88e29043065c05b907b1042321a85ac78b0d5142ce2ce89d0a1631e2c3515093825a305a004d09300111ba605686a30cee1aa408f467f8cfe1ba2850c5bd195d427e84f8cb3031a320284fc1850312325a684c58919211abe038807319450026146863d0c6e0024198833305b60d4a340cca5030a3222004c0b1032e00246418129025a3154604804900c100260cb80b100123224096908918250026112828d00ee42b40048681035e065c0bd80bf047a1abc03b86330b7a3234693805720ae1b9c69246af85b607fa340c28d03fe0b6c67c40098c7a18e41468077215a097c11286330036009401490950d02342405880bf02f6066c04f809b07e20fcc0ac8009032e1aba004c025212a06ac00d807304ee428402b8009215e329468c8d1101d610ac25e858907be427c0a246b58eee1ad2857c215047a415c0308c1aa0af09dc03984290b1208ac36986730d4203540564009998232746688cc901d603540044d09851a0ccc16d905700c233146848215182d428631e8639051a42b412f882106660b6c1718c8c9043009484a80290c6602fc0cd819707e232246418c811922325c11e8589097a296a357c6af190d1a0631e8639051a01dc856825f044a1a0416d81fd104242bc8508cf8a0af18f431b80b120ad42be2d18a14a143088c2d389bc904325fc2d3897c8d03009484a8029003618f431c828d00ee42b412f81ed0c660c54196906306660cd404f809b017e05ec0cd819707e605641f886811912321c64b8c8319023244138807301aa10ac25e823d104241c2340c63d0c72097c02b86af0d86162434089ac8d8709dc0398d111992354c11e80d5085641c2340c6330b1225fc4df8a05056e183416886f90d021c0418484bd19a208f468c46af99ee328c6808cfd01aa09c403880eb001310ac25e8008844b18f431c82250d5e01dc3618fd5051a428412f90ad837e08e2850cfd520f234ca845c1af00e610442038d4f1aae00fc1ab8014a0f30cfc16d832c9fab1b0c66b86af214233cc7ea820b21153f5683c8fd4a10f0b2c19a90aaa03b407414f4fd58d86335c67981ad00b21abc03b90a1044a3f546908283049a341c0398273215a421c19982cb03ea1b1c3c586a30186107c0565087844a1abc1268d0704e601cc02c819b1aea419c05686a30cee1b1c83a82cb210d42b635790a1019e422a843d08706593f563618cd719e606b43578077044a08ec31e8639052a097c1448239004a425465b80711faa035451e4fd585121abc03b90a1083e419c061819b1ae928f61368059015a41c435183350cee0cb436382cb03e91b0e35790a1044a08ec12782530096341c690807304d63f540bd819b032e35d464d906700ae035405686a30cee1b1c8568cf30d8641c483a833505960cb2361c20f1479089e11386c2a15b1abc849c04b036e079a7eacfd5215a30aa7ead093025a3f52856c6af0096428403050ab853e40740fa50a98f361b0a357c6af016e42a2357c225214e18f431c86af04ca42a40cb8c9b025a04a485550a9844a429c14190a8a15731fc615804f204d42a684383308d5f313411290a7019241e4141806f047618cc125823919ae00940148039212a32dc0ae80890d2a19bc35790a90662)) (q (ReplayFast.packedGroup 6 0x17ac08e82a5025e31d2152ca850c7617742f58101021212445a840a7814e1e7c654811b054a04a463342a58bd604760778fcb032a3fa2053c2a50ce62bac542832d0c4621e4053811d0c7a18ec6288173020a2482053c63d0c72407465386ff194a2bd464e81d10412029c64f825f051a42b257ad01d0dfe32948319061009e327c107806118091bfe19f832c8ce7452433981cb03ca29d2339c6ff222e45248a1867303260ccc1448af5067e188c31e863904be29d451b85fd05660744874467395ea0cfc3119147051a0a44339866ea28f178c2f5911f0666066c25151438dfe450c8a346ffa29229d45fc91490c460acc18486ff0f5e1bac16181d71645453e3028620854b0a940c98ca6a227009400c81e68ce732941078c05222619ca8a6c0790c66055c0a9863d0c76009400c80ef03c2094c0bc466f8cde337a3a0c7a30e81452e2f185eb094545268a591490df1452e15b860d05a6046c8a5903922921ec28a5c5e30bd613a425151498f461c048795141877e116a08ec6c3067e064c84a9063066600641488061228204740968673182545068a481331805445e3119141056e445a8a0c62314ea0acc88bc3090dfe1ebc388829d06711e463c98790a17b1a9c056479f99521b0c6474623937e18f431b879f062a0c6418f89d1135a0d3c1a682f31432265c2fb86050566188c85e82c50dea1c6c3cc86210ad2284285ec63d0c7617742f581010212041409989fb11b212540b98179009a1b0c06e80611805188e1798a190bee265c311904922811e7e85e879f101618f431d8633228e4524080813322960b746408c03032642540a98019222d452e4df89ad056e183416986f90f461c041845149a292065c36182dd024e03b46285149990240746275147991a45163618ca68e6f1e8c39b51438252329c80e8c62a28317f409482c4a17b26fc85e86ff0f5e1bac4cb8129227f17f415982c4a27b0384410462385e62864302812f0c451e7e3cf90bda17a26fa3cfc6ff0f5e1e7c5fc8634a26b08e467d5133866a44d48994a4194820c64524513ba26a2cda89bd137148144e619f8ca6a26f0c7c51b5135863e0c6457a513386362baa898c22f0daa1e2c363912fa17e44b629b85aca2570acc16151299a6e10a46a2512380f2448a893c1930665448e11b8235004a02f47e546c383221b0a87cc0790c6603bc0b28154a1e70adc18f8308a17b0c2415989969a630a44662c4330b651fae3f58225198a43e2693cca30b1232b2662c2950fd6002411280a719c208241078211198a305c6988d2720b302c482c4d279fee349a3f5c0a70522448c3f58ce10412083c6628c17008a43ca7f3cfe718091fae83d90bd0bc617b41488333014e448c17686c30d5e07ac19883350c6625b44bb87eb0b66107c21c8433087e13bc83880d91abe354425e8cae89df05042778cb2a2470a442a985aea24310fc2d950bd8522029c14a80bf032e16dc2a990bca23b10cc06141eb84d609b466d40a7852a029c3378291223a448489182db224a303410a8cbb009e07aa892c04321e5448e05382950cde0a4488c8332a2430a4488f912105b6154c1025121990a04a462c511f832e0b74199511d814e0a54337911d0c6625dc148863b0c6e02fc219843f0666145416d897909d633b288ec0a7052a19bc834c2910b654076077909494b702c405b9068947b28f4617815b186528f60b0815d18a107962fe8a5a814f407405381e5052241ec31e863b0bba17ac87980190082010c0228047212a41fc0ba849501aa447435782091479447662a8129190528f683d8a3d118225d40838c5aa1e7018405a85b2a03b029c0f2907b01aa43cc00c90950d5e41fc80e8a3d041e43dc601804f223704a460050f3a1e6446c83fc19720fd446e83d90f3212a1abc0f280d5014e407451e81eb21ed407687f8c0e947b0a440d8901d147943ce0f2829121e6446605f85b2a1e700940f2829101aa029c136805906620cd40f090f70fda41c480ec41f0b65029e0f2829104da41ec31e863b0c6605ec052910506660cc416582dd066a441c03c8fcb02a6009400c80ef02f2078484b90f7203a029a0f2d0f303ca444c0bd8fcb01de006403c863302a618f431d9117a12e05e288ac17f1921444e0bd9113003241fc8835113a20e0b74831806094b70acc87441e5a1e605ec319911314b625fc520820f21ee05046028fcb004a00640f251138b3a0892883c17f02fa3202882c17b02fa05fc65186c3190d43ce14a86729ac708ac33dc0ad0cf61b4a61ad0f3186a30e2339c673044a4414030806701c60f0c6b15105844a44141e183c11ac5441600e80090bd2178c03480b1016602d4831833107360bcc2c28556a17710a421290e5188235441e0905180824142339c2250cde42ec882867308521f92339c2250cde42ec88280d500b209c48838c0f00e602b433b86a10ce61b4c1388299036201cc11585890fc9441e03d8289046a08e411d90a7049e00940d590f7212a28f40388c04a20b0354107910500f60a2411a8239214e00940149095220e44040389111825a3202883c633083e1094214842b07e235446a980df0336030a882d107220a443e21490e5221b04b4648510b8c6644268108cfca20f01cc87f5105841e035433b90ff825a321a33bc05904e202b435186770d8e43fa881c59d1429) (ReplayFast.packedGroup 6 0x3f140cb8af50cb632a25cbc6370c7a3f140cb9167069e10ac57a817b00e645dc64f8ca9194a06c41078337172d459e21580cf15ea18cc8b38733193e45f48108d26a2fb2bd40bd80bf017a02dc02a8239049a42b401481ab18663274037802f041645ee05691718f2e1a7c29b879b0d1a45c28b3c42b019e05ec02a8071015a45dc34f879b0d2a3f140cb865b00e202f405b8cfb046a093411d9167187d45e632d8cfaa2ef10ac067817b00aa01c405686a10f3a1c9c7e281970c664084038842b0c66196c5fc8d37097a45d62c48b5707c21a6e18286550d3541f62c48b569f8b16a48a54797a0fa07da34dc35906b63f422d4c12d033232142d4820f191245a457a8c810336323c1058c83215a321c181879700e209e4067817b00aa1a6c64d8633045e1b4c3ce90210d42324421480ac8d37066409691690b3a326a2d4c12d033232140cd8c8f0bda178c17885a922662c543cb8af5190201c413c80cf02f6015434d86cb0e961a9c05683d721ca324234dc279063607d22d4c12d033232143cb8af5190201c40cd8c8f04f2033c2f685e305e205ec05f80bd00aa18cc34d81f70a6e16a42db8c89193640846488429015a1a7c350879b0f3a1a543699175190e0c0c2c4822e8b531e5c57a8c8100e2323c0bd863d0c6e0a541a7913b22d2326c2d48b968f2f02f405b81ab036208e4643469b80aa04b40cc819b191e2bd464080cf00e217b42f182f102f602fc05e863d0c6e1b2c3a586a70d360d3c89d8fc50f2d1a6e0cc812d019e2bd46408071190a066c647827902f60154365874b0d4e02b4363878b0daa1a6c05f80bd22ea321c0d88303045e16ac3cb517595ea06646408071019e02f405b8235049a08ec8b38c30a2e7162467d4b9784f6015406880ad0d461e2c36381f70b3614dc5cb517187360e7402f516f8d961d2c356811ea2db0c644cd515b847608a258ac31b22b52bc63198af1063e2cba2cfc59f162945ae1818326a2d302fc05e85b2a26b02f405b81ab036244d28b3c02f02ba02228b2cd07215a335a884c63300e601d4884516384ea09ac6855161817e02f4214885b1ae9457e2c48d52a2bb09f46834cbda1aa32f482fc0bd20bd2bd60968af4a0cf10ac83350b1a16207e28adc63306322b8a8acc65b1a0d455e05880bd05552bd63618193191e02f457a5155884e02b28a9cd0b059a32228a8c283224d42d685a86b2a14744cc59b46d98e961b62695c1391a5533066608cf700f6428a8a6d14d196d42b60dc90aca29f0fc4664514d8606341a38fc78b0e3d45260dc8262a28f03b483f424d80ee093411a5143850a16ca89bd0cb01594496025824f0372078288bc79d21d71a8405650e999ee0c0c68550d580f60472856c07b049608da830c6910d313fa60c98cb185060cc264ac0730451314683080ac96bf17dc8a74b079f9603bc0bc4a3786320ce242ec27f04711cce0a986c3014e17b42f1873303260bc43618193032a02fc05e812d0f3e325c32d8c9b10b7154c2db47338dfe054a387c7b10e031e8c38046ff9f9603bc361812d0266313a34ec04f03cd19f605882aa8c47016c2f5cc9516bd054e05386230bd632940a98c05041e329c64f82df2221054e2f58ca502a6314402180610166038c8928caf0b7a32da2f5c15318a244f41f7cc05027232c2190c65b19650756399870f0d39073603b80dd04a643520a9c135196104760df82870471029e053811d063e18dc31e80a7226644ec18a834f02a61bfc31d8173122228f406e8c510c4617ac87541538c6e18f4053913322760c541a786ff023a188c31d863300f20c7c0e681d5032a054c0bc80dd064217ac0968c008643188c053811d0dfe04a40e641d58c46029c08e86ff039a0c7c0ea812918ed07563198b15226644ec18a865b09d62c747f4812918fd073618f83210c662c54361913322760c540e681d5032a325c32d84eb21d2326a0eac6370c7a44cc89d8315229a0d3a0e6c633162a217442d86c300f218dc31e913322760c541a7863b190629d40e681d503a228dc1508af502a63f2c0bc8099004e039c1268b0707de321c648822b07a61b6400a874b0cf92bd63618af498ab1884591c6350f1e1e8c3d04b0d8de21b3e3c086ce8bd718ec2ee85eb00c201140238495164629d458681d70212315257ec019008205e40aa46ff814e047431186ff00f21b0c87c80ef1f9602f405f819516a22bf409686370c7a44cc89d8315069e18e45ff9117059a303415290ad1812303c1328241226d445e611913322760c543198b150cb613ac61590e99fd22c7257ecc971806017418f865b15fa326c1ca85b6a0df41bc0d450618eee1a9264ac12f0272300a5afcc95025a308237fc0a7226644ec18a863d0c6e1bfc640812d180a010c03080e1069d2d4605888208dff029c0768127017a02fc0cc8cb30cb616cc65b411d814e44cc89d83150c662d5c08e86ff19022d44076812703322d7c6594b518dfe3144874906116a143a631e863b02e643a25afc65b09d632dc7f48b5ea1d3041c49050618c7617742f584909fd318f431d8637069e145463ac28519891bfe361811d014e1bfc0778fcb017a2bd605f8195192e196c3cbc5b319351bfe31d85dd0bd612445a886c3023a313c0848a848d0f17dc23284af0f2d19ce343873a854b0a0482f411d823a04bc658411d8236))) (q (q (ReplayFast.packedGroup 6 0x61c8ca519b867e34b2835c2e320d5216e02a811d047233b40dc827910b63342276d161097a0624038863320420a2c147828504d2030402a8cfd1a223394068820f036216b429b84ed0f2d16a62d480aca32b44b43cb5161887a16ca8a7cc4104c6447e11f918698ef18f431c807b046a08e406181b9229d05060a0916118ee447c1489198a23f462c88f517b847a1faa88fc14120d704b46844141828245ec8358d3f0522447c696506b80e20c0c680807b023a0a2c835823919da354c0d581b904f233441059195198a357a8cac05501a610843cb91918a6e10f42db517b98ee466414884bd22f6462e21c85b2a2f734dc148911f1a4931de25e814100e20c0c8cb807b023a0a2c11c81ab037241ac6628c76a29f037c133506b80f60a2c11c80290c6610e41f84c7780aa35446728cc9087a034c2118279041616dc29b8796989f10cc57ac28b0b65216e056820b006616a6351869100bd02ae06785a9017e02f431980ab2042216c8c84327993635140758303029102ae0558af50b524354357817b017e02f402a8633064e066c0cc83d122d231dc810914f20d61ac43ce86a1189e02b2835c145028e03ac1818c8e98ef45a419381990c6631dc8108c4e98ef31dc8b480bd017e16a4193819b07a206640558af521aa1abc0bd80b100aa18cc05686a10f3a1ac4369872720d64084096915f991e324465e83e098ef453c193c5a921aa31dc8b480bd017e0f441128277064e41e467c4c77a2d216a41938c7701562bd486a86af02f60154056915f20f2065c646515f8d421e7439386d30d621abc0bd863322be051c0a28011221e0c0c6a2902107c234da8afc17b016202dc3198159221e41ac8af902102b6057469b8c67187e162402483df07e602728afc63306062d5c81091598cb6457a835cd4520d60c0c11d8149001e08a2887ccfb211745646804d338606162425e84bf045e2fec32b8d329a13325c25e8c9094b735d425e9064815716a405f80bd0c66296c0cd819907a202ac810885b189f04b436acc9b0852324233ad0d510b644321e8c3d104ea09dc42d8d4487a3435467d885b216502ae0558a5b03322bd42d490d50d5e05ec05f80bd00aa18cc05686a10f3a1ac4369902110b6453c1e88143001e03ac1178d0919350f4652d914f033613a4181918a8157296c0cc8c4f22d216a486a910d064e2bd435780b100aa443c0ae80ab027a04fc832906b189a10841eb83d10476094c6b38b49045a335c84586d50f1619d2886d10b0852341a627ca5b033616a486a910d189e456e8599194989f296c57a85a921aa1abc0bd8055015a1a843ce86d3027e05640cc832715ea16a486a86af02b605740968c4f186207348ad510d8b5202fc05e885a94b7296c8869161825a325a886ca5b0c6612f4810910c94b716a463b90d5232e2bd4357817b00aa18cc0cb9199060609d40568a5b0d421e7435886d322d2050c007822f233645ec6ba4c77817e02f431985b320ce45848bb4a5b82b216a486a9197032e466413a830315ea1abc0bd80550c6602b4350879d0da645a48ce8d752042056c0ae8d5318ee311c2c48a5b047608b28ced199233712f432d90658c6641928ccc6331a7e408425e8d36a32f442c25e8d00a32b33ec13b8d44a31704b48c54c8d825a32328adcc871862320c52d81af22b5464e05880bd055146462d490d515ea463e399915d9a4e32da1f0c58907c1453e2d490d5033243fa87dc65b1a0142ce13a915ca0bf41e46964327864e417c68581970c45417e19380bf017a417c84985b31a41417e2d490d5064e33dc13a8af5194a0c0c5fb86af02f602fc05e80550c6602b4350879d0da64084688885b1a4216245ab822f0cae12fc699c1b503663f4265ec27506060044009814907b208ba311c12d1911169687d8c86864f16a486a80bf017a02dc31e86330c6e18e42d98009069e42cc1938337053a351467d8d230b4a00a40db83f104be34dc2c4897e8b4b16a405e81ff05be4632193c5a9017e02f42d980090c6e18f41a790b321aa461457a863920be0c9c65b8d07230e097c0db85a9017a07fc69982df21350c9e57a85a921aa1abc0bd80bf017a02dc02a86330b4a41c410a832703fe32f489d8029036e16248a7432795ea16a486a86af02f601542d280ad0d4a1ddc38682cb064e16740a9830319f20b7c311505f95ea16a486a86af02f601546a285a520be41c2859c0bf017a16cc14d8299231e42cc6a2518f85320a6c4d88299053602fc05e85b315ea16a486a90b32299417e10a905f231b04b4647518b9a7e066464751898d3e02b28c3c337060628ea82fccc71a460b7c82f5185a2c609bc67d45a9817e02f42d985a8a3071abc65181b10f2d46063198427216d45f62a28d1ca2cf0c0c5aa4fc58c66109c8108d368b533f140cb85a9172f2e5c13d827d19c52e5e67982791a8916a62d481391ae116a60678fc5032e16a457a8633172e33b469f8cb322ce3404181917d22ff10a48bb517da2ce34040d88af5196601c40bd80550c6602b4350879d0da608bc8bdc58922ef40846a9516795ea32cc038817b017e02f405b80550c6608e401481ab03720fc46688d53041600cc214917a972f033c7e2819722ce2e5c8bb917d0cb6338a8bec0bd22fe45f4107820b198145fe0cb865b226945f6215817b00aa01c42d18796a2ef) (ReplayFast.packedGroup 6 0x2b4350879d0e4e408469b9159018609fc8ba8cfaa2b318cc03d9173114134ce182859f19a310bc69c459f827a18cc2f685e319a2107c8ac91432042128417886d51a6643bc166859ea2b318cc8ac906722fe35d28acc41f228533468d991c1228646f418291c122862e5c09e8633204233448e2830322b22d5a8e2c0ab0cb6357c68080e510b533460c3807100aa02b4350879d0e4e1b4c358813d0c66359c668906501ca0c0c0d88cbd07b621bc0a3822907e6021c0ac823b014231328e0c305087a10bc6af865b1acd0d563ce8726860b0c1422080ab0c7618cc31b83552377146427e485b80f609fc061465580fa0fb21aac43b060b110409e807100aa18cc1828d6b0caa34fc6718189204234dc8a18b971a4a02b434f86a10f361e7434686b10e4e470c1aa801323820e7442d4d6b8c66108c21091768cab0c148a18b9700e2061c02a86550159216e1cd853700ba1e5a32ac63320421a843ce8727027a01c48dd8655236e0f848df46558c664084350879d0e4e04f40388d6b19a10d6e06e80c286b30154056869f0f361a3402f80050f2d0c1609e807100aa18cc05d80c1083e216c69f8bf90312408421e8d37172e3494056869f0d421e6c3ce86950d621c9c8e1800700220d641ad8149238a33ec18286551fa147160a08235187e08ec1fb808ca3870f841ed8cfb07ee050461f51c18c66408469b813d00e2015431d863906aa001c008835700be051469a8213041605646a18cc70776014c0e68419071546fe32d8d529ad7196c6a98d0107b605041fb8c4690b7015421e841f00e2061c5cb80ad167a216c1d6865b1ad52cf6350879d0da61ac40c3807120ca334465e8b3ca37b33b432d8cf290b746ec42d4b3d8d421e7439386b1030e107c05a80bb027a01c48328cd107b60c0c1f983f507ee051c6a78c4d02b2013404e485b8c664084350879d0e4e04f442d8cd106060e4c59e485b830e107c06080bb027a01c432d885b1aa60f8468051bb8d421e743588187027a01c40088149028a0c0c66884410c7618cc31b8515034216745eb51b999b6050461b51b7888218dc31d8515027a18cc6ba8cd122cf14148b351b5987e050467d413d827a46ce02d919ca36341a469251af8a1a13f28c6c4a1231946b606e91a4a35718cc8d4c07d07e12d9e2d18b66a18309c413d8cde9693430467b4b478c7618e403f83f708322d242d38b46a34f0b342c48aeaa34b0a0406141b38d621b4c39381b2a34710948d0c67720c9467e03e863307e20d7c1f686390502351406180dd1ff1467625085eaa2fb0cdc59b50db850216ca5f9c3dd0b592fc686d8c9287bb015429b8797041e084c8be424d8942326a116c18700e209320dac0b501820aa20d9c30304ea061c03884bf197a16241ee822f10f208b41f9800f035e06d40d9823b0cae050c0ac80871fa22fc45f9804b0145466e21f86768edb1db43d187b10cb94656218843f1acd459625090fea13712840968c84a0bf0cdc14f4d738c7618cc31b843b09fa030c072851887a709f4038818719b612841e94d338942426a668c6a30f161b1c683807b023a33cc18a8b97015601548b2827f041606b411c81f5004a0b2c1668127193519de14785b289df10fc2508af521fd13b6137827919bd0f4e1268c8684ef10fc8a1424d81d60b34374413d8c664084067813c828309fc126413d828209dc6ba8d53085204f469f83d31a0216242768ced20be0022276c14104ee35d41e98d0100e204ec2768d19041e19dc27789be89db02ac141919b06610f4e03880ab00aa01ec08e828919da08e4199827b035606e41658cd1041607d4365874b0d4e05f4056413d828209dc6ba842900e201540c3827d015a1a843ce86d3027a43546998d00827b050413b8d75085201c40c3805504fa02b4350879d0da633b409e8d010b120c0c0d8822e827b09dc67681411aea10a4038818700aa09f4056813d1a32083c2de85bb1abe35cc1e980b301820efc22d83f309d933862c38fd089db10a405686a10f3a1c9c2ce85a307ba004c3cb43d3815610bc63b413d80f61a843ce86710d3e1e6c34a827700e2015413f824d046a08e4623823b035600bc276808907a604f400a466f8cde33826a2c07d1a8941ae1af80dd0839351621680e5018509de319902104ed34961128d4489db00bc0464277897a0504833818900e2355c13b84ed19fa349469b828d0506033c8ca4d25897a050489844ed84ee050425e8d570512196c69b4277828212f46ab84ed19fa09dc833818900e2015469280cf015934960a084bd1aae13b467e827701561a8c3c586c7226234dc1998331059634948358ce4a2e302d415544ed828212f46ab9067031201c48ce84ed22e1467606880c71a220934620519599ca34441078676a2e3015403d811d0472339401481ab037209ec66480ad041600cc8b84d2580aa41d41078d25067e3442898c65b1aad13b605d8141097a355c833818900e202ac02a811d0472339401281ab037209ec66480ad04161a8c3c586c703ea0b2c09383331a120b3469b41418c664084276814100e201546a9919d0866467c1348285051e0a441458d1919da34fc68080d10362083c0c3919507ae44c28cac43300aa46528cfccc5233b13b46a9807100aa357c069842122c203041348285051e0a441458d1919da34fc680820f0362)) (q (ReplayFast.packedGroup 6 0x313466b804f1691188e3198b570b3a359a1e9c00321aa33e400190d519f605f42128305230a04f431e863707a6169658a834f15e10f4e86a807105960b7c2d2432783ea05f40388055084a0c1400190d5230a02b4350879d0da61ac41e98623064e34e2311c28f03ea04f40388633060621bc0a48147001e03a40ac8229047608fc11e8cc518e231146668677009e02d404d43d3a1aa33fc193c4330ced000e0fa817d084a04f403880550c66188c5cb80ad0d421a8c3ce878b0d621c9c3638003064e34e46718d252042083c69b90bf07c214dc1ab8fe31a690c9e09e8b970c660c0c5ab90e5064e43c4679432782fa01c409e83030292039c0558055041e41d485f82cb0b46049c193400383ea05f403880550c462e5c056869f0f361a342128305027a02ac31980031a7233446718cfb204231dc1078d3701660f4c7f18d35006a017c1d38d3c87a702b4350879d0e4e17a42f185370aae1e5c1df88a08007188c0018cf321361a02001c1f502fa01c402a8623172e109409e820f17520f4c03d86e10a6e168c212820f00e20154056869f0f361a3483280031fc6017c6a783a71ae10f4e311813d1a0e0f4c86d4ba999fe359c2d186e180f602b434f879b0dc2167c3cb82cb03562c5411b823b053d2d2606f809a8d03196c676462382fa0c14038843d0c46458c5a4868120fa338a340c07100aa02b4350879d0da61ac421e8425060a04f4319830310de05240a3800f02b208a411d823f047a2fcc3404b4983ea05f403883050c46458c21e907d19d1188e21e862315ea33ea311c62302fa10f4212826f15ea442c66d8bf9073a01c402a80ad0d421e74393843d060a04f42d985ad01660f74450c45b00264232340cc3721ae32ea311c42503ea33a467f8d3904f201ec1458239046a061c0d5823b229910960fa8305027a02ac3198d15084a188c690800919be0f6c217868119ee162450282131a3a0efc02e8ba88d030a2463b4623884a0c540fa83051a2a166421991b0884b0c14860862283eb04f431985ed0bc607d420f8425084235ac83291a320d240842508d3719ca13bc1788c910ceb0c0c1668ae287b718cc83941f5860a43b41ed80091faa16f40fa466f841e19ba0fac30521da0f6c0048fd50cea01c409d805519be07d405681890d02128468c41f58156015435086a30f3a1e2c39386c7114233dc03d828904720ccc66081ab0596082c0fa48a18c664084688813d00e216241f083df140a0d5c10984471a1e34741dd8ba887b732342de90ed07b643548ad807100aa04f46468b49030e02b4350879d0e4e1b4c358869f0f361a3409d88a087b744b48768c8d169232342de8cbd00f643b45cb807100aa02b434f879b0d1a32348328cf3041e000c02f83ad1ae1000e0388055015a1a843ce87270d6204f401680070006001401783db028a453462683f302b208ec0514cbda1da2e5c65e8c8ca29b01c402a80ad0d461e2c363813d041e41c40fa82cb162932f60388055015a1a843ce87270da61ac434f879b0d1a43b409e813b0b7a22868328d07229a32f4450844707b5323618290ed0c47342c6908c8d0942188a876d0ed22cb10f483450eda1da450e21e8676a1db43b4896c187030a34ac2508c8ea1db430421e830500e243b46718af504da41f467d50ed80e20154860826f015a1a843ce87270da61ac434f879b0d1a10f4182813d0c6616b4896830311420524008800f088e0f741ed90eca25b430421e85ad0b660a2c5fc8545075e3412860c30500e2342c0c3843d15ea19dc67b8cdf09da41f60d88bf2a0f33484646c65b1a312fe60388cdb041e44b41ac4b498b7a3492450c13d00e201540a48003001e017c14c82288ceb2e5c8608fd487a32d2468341eb83d609cc66f4305827a02ac319830521aa0a041e8841f191a19d42d9906717f23494214907901ca030c2d588a097f3419c09e80ab0c662fe434d50798c66357c6a8919f09f9323620f8425084246821e8c3d1060a0a0486a813d027602ac31e863b0c66323419982e320fa16cc11290ff20f203946a280c300ee22840ba85890fba0574620507d885e41e60968c92991b0f44182828121aa04f405590b10b6641f483c8c8d228541f669c8d2501ca351483e80c2991b18cc6465143a2f2341a858c43b087a42c466890db8cb61a6a858c43d085e359a646c30310de196c06180e51acd2cf621f84331abd0f460be83d1060a02ac1408c8c87a32cf41828281027a02ac31983d10cee41e46928d3f204235cc83ed1591a6d41e614090d5027a02ac319869b22ca2fe6181886f1ae51a6e3198d011aea4084181907d1aa50f460388055167a0c1414083d1015a1a843ce872721aa04f4319907921622fe467d8d2520421a6c69b50b189d2196c8db5079967a436c182488787ee221a59ec305050202ac59e8c8d866641e41718c8c967b2cf421d8d2a967b0c1486a843d22b604f403880550c6602b4350879d0e4e2cf45fc8cfb1a4a408421d8d371a7e1a6e2c491c30d362d5a59ec30521aa10f48ad807100aa02b409e8633167a196c85883030b3a2d5a858c43b1a0134ae0c381891a7d0c16055830505060cc419f8d2a8b3f42c405643058c66167c182841f228634ce8109128860b167c182918d1a7d0c16182859f1a7203945fc813d00e202ac02a8633031234cc8a18b971a4a) (ReplayFast.packedGroup 6 0xc3198c19183630ac181858916ae12847f3413d81ae34e2074c00301ae307a055c4250155033e0208ff081571284887406b808e01aa054c041212d0296052827504e6338a052c13d19f5002625e8d2c800b141427840038156001406780a5051a0ccc17180030012441c054843701d1002600180a500120012001c005014a02ac146833305b60cc431e863706a6051c00280a501560a3419982e321aa03a400180a9087e08920a3c005014a02ac146833305c64354067909f23362282052c633204200140558633014a01e40ab8025217202943618005028e0894001c0cf00061ccc88285892229051e0028291224202a636180cf025a060c64b40a583f2033c05280a9000a000c0558055193e3294107814700f641ec144823904760cc419981ab210d051e0029165114100260a38008819f43941ee8005019e02ac146833305b6000c65340cf819e07aa182cfe922a20cfc17641eb800a02ac31985ed0bc60c14134833106660c8403c86c302ae0bb4012833f047207ac87f4321800a02ac13483310006327c136913919490c161ee81f9000a0c540018ca5195a327c182841f085246c2182c20f000632b403a80050156015405691010d462284651878b05221b1c870833283f3001400180ab0bda178c141833106660cfc8a282ec800b000c0028622828f10e433b40058c6640841e9800521aa228431980790156055c07786c30cde0f4c00290d5114218cc03c80ab02ae03bc36180030e664354182400583020fb41e98b97064218cc03c80ab02ae03bc361866f07a62e5c1f683210d8617b42f182f100061ccc2cf8221000a051421483d7028d0016891863300f202ac0ab80ef019e1b0c353872707e201d402a80ad0d461e2c363869f0f361a5411d80030e66083c838859b162a1e5c0fc83d5000a06b4166808d1906093c618459f967a2bc2190c003196e32946568c9f00ea10a4190818b014212846404321841e0344001873300aa0c8464082cd0b36167a190c00309420c82182c6ad060a162434046ad8d62326a2d2cd1119ee162469043dd81561bfa1e9c43d0cee06041f6843d0dc201e436180ab0c66055c07783f1087a16b421e863301560fb437080790d86033c0ab80ef0b660a2c07384ed00aa14dc3cf820f07a642fc03981b10d960f743a586ad0b4a3244502c2cd023d16962f685e305e20fb400187330c7a18dc1eb85a48f3f0fb4393cc890256317a370c4ed000632b464f86e109424442370c00315ea328c0d88075194a03440508cb323022fca277c4bb1fa10fc6642812b18b10fb600180ab0c660fb4654879f00f213ba1f6c425015618ec31986390dc2281486a828101d21c9c450844100fa0fb41f8906b234928163199021084a2e5c37080ab140a03a413f863300f202ac0ab80ef0d862bc43378b3d8c6601e4055815701de1b0c00187330b120f4a578c63300f202ac0ab80ef0d861a9a502c0030e6602ac02a8cb7193e32b44508075085201ec856814104fe35cc64e8c33014206b410580c70b361e5a074c63d0c7618cc07448a18006463a393c0030e6602ac6578cb71a8a349a370c0030dc2030405d8425015618cc393842f195d1b8606080bb084a000c05586330876028445090d521661b843618157004a03bc100902121aa000c399854b140a1a9c2c485b91aa9281668385b91a092286001843b014210945cb80c1017602ac31986e10e4f1b0c0ab802501de08e481080030e660f4c35385890cdd1b86069841f018202ec001873300aa18cc65b90211a4e32b48568141046a01d464e8c33047602b401983f721960232358c589190d1a9e64d8681825631fa337cc91025631b2311c79f195218cc03c80ab09df055c077812b18cd1096142916087bf18ec319863900f201dc03e8c330832221c65643d3990e0c160958c5a827b09e466d40e980f242740ab80ef018603740bc40a18316063c64b86c31965000e067813d060a000c07483d3044a00240a290ef041e02821e9c0e90006107c83440e980060c1409e863d0c6618dc07483d3028a0f7c00183d30c6634ca1e9c00300b60f4c7e2919d1a7d0f4e1e980e9060a04f431e86330c6e0f7e181834f07b70cdc59743d38006107c33b83051a16000c09e863d0bda178c31b83db084e3464250834f05e2047658a8af081d3000c182813d0c7a18cc2f685e30c6e03a48338145028e10a4886807b023a07d41a7902109420bc469b8327866e2bc20fac63322ed051e31e86330c6e3494683807b023a33cc1a7820f066e27220a2d0931a4103a600180112216109c2778d008023107c57a4003860a04f4212800300220894004866f014318cc2ce8a048023000c14881f501560ccc212801104d6028466282cb00e233a41718c9301d6061437440a1884a004413580ab00060a4419982cb03ea01c402a820f20ea1b2c3a586a7015a062459e85b2802310940fa8003052234c4055833305960cc419a805519fe01ec08e907b047233a411d81ab041e09b48554003884a07d4182813d00e20154319817d000643548c280ad0d421e7435886d30e4e0c9c1e980e91a7234948108d3722b216241f083df0022004c1f981450456056411d823f187e037c05040e9a30a05f40388633060621bc0a481470c46003c07480eb02b208a411d823f047a4394340915f0cb6128434d468198fe)))) (q (q (q (ReplayFast.packedGroup 6 0x9e48b48321196e42b40a08235047210a464e8c330476006c01c813d0192028209ec003180a0fe41fb8cab1fba32ba055c08102f602f405b80030bd2178c03880ab1832338c02c91350cf22e5c6929129027a33ec8da90ad0472331c01486590aae350c7ef8539041a34e40668796827b02ac33c91291a4a2e5c0408ce3226a34dc0018c1902f602c42c4813d07820f7c02c8003183201c461f80c9015a1a843ce86d300ca08ac0228241198d04f604080ab19c634dc33c8d250b12178c8948b97226a01640018c1900e205ec05f80b1016e18ec2f48639027a02b4350879d0da608ac11d81570082027c32b84170aae0d741de839a82af34e469b863d0c7618e461f841902ea0fdc0ae89428157020405e80b7000617b42f485e30cf202ac60d8ce51aae055c1788c91059a06cc67e8239005219642ab8d551fbe16e46a841b39aae0c0c2ce8aea82af19e40558d5707da0202055c679172e020405e80b70c7a18ec2f685e90bc6055c17883d3215a050411c8175005202ac0d98071000618cc6068c03185630245ff8059059a10a401c815d0192244486783d5121502ae04080bd016e0f4c11c8235047618f431d814102ea42b411085ed0bc6055c178867900e205ec2ee85e90c6e18e405584190cb2155c31583dd084a0c7c33b82cd19d22d1c8dc43dd9ace31346bc83f7177d0f4e04085ed0bc6055c1788679172e02c41ee83d307820f7c2f685e305e20f7431e863b02ea13bc181859f0b1224845a88a3c8b3f33cc6268c9b059a057448144ef8c66341c5fa8cdb1872321c166815d1216240c0a3891087a70f7405885e90bc6167c02086570aae19d41818b670bd2178c2ab86390c7633cc64d8d79059a2ba427784170ac60ef456e41b38cb2155c7ef41578cf2020405880bd016e06640ab82ff0782431c1e9801b008208e40d943d3816201920d9c63321160c0c0d9869b0cb60f4a0d9c4bd14b6311c2c4815d1241055e04081990cf22e5c0bd80bd016e0bfc092815700e219bc18181f91aea1a6c6af84290b1206cc06b879d0d4221d405641f9897a196c0fc4679a2d2020233accff19b6321c21080d70459167e31e863b0c7210640ba8675060613bc33b82cd19d2167c61b46779926167c618467599fe336c61c8c8707ee057416689068cdf18dc31d85150c6633fc8cb8d010a0a2c4418f8b548c47311c6af859f82ba0fdc48b41eb8c6e18ec28a80030c663f9c61181eb183d13be3198aeb15c60f5456f43ed833246fa1eec003181e0c0c1f640818102000c2778c0482af0f7411c40818102000c2778c18819f01ec13f80cf047102060388157010201ec13f82350476050485681870b3e13bc3114425884a166c871465981c2006c32bc3c300c9188e00180ab1835167e072842f018513be040807b04fe08e400d80e101860e4c03240ab800630ac2148c0d00b202aa212c63316262c9c1ea8b0486030c0432b8fd087e3039421880c287bb038406742ff800630ac13bc65b1845055e040843d04fe16ca067c01b00c102ae0018c0d183e30245ff827900720fdc06680a1a26e0232040c081014244b419040a1815632a413b80a0815709dc69540818d5e000c31e863b0c6618dc31c80ab019e0c8417f8081183234dc69280e10b12055c05284fd0a320f040328043008a01048628a3d04ca331c61f824111cd02960018c190c6646641ee83c100ca010c02090c5147a2552040c5ed0bc60bc40528303010233946488d5700b206c407582cd15d6169c8b781fa81030c0c2f685e305e2029431983ed01c202040ab83f116ae1ab42c482cd19e50fc618183ed01c2020431983f109fa33ac070863b0c6e01641668c9b0daa06cc3ce86a1015a14641e080c900ca010461841578876055a1f8c4bd1a120b346764081860618cc426884f15c62bac1eb86ad0b120f640758cf3036208b408f86ab0d521ddc3c586790dae1acc00a8229028600b4040823b02b2026c62643ed8006303460191a718550bfe0678321015602940018c0f19f633f466d8c871a0e038421490fb045a0bfc1e080c918720f7e020806485ff18cc21d91ae828f0c0425f865719c1033e2f685e301560bc4001863b0c720a1463a814702a632a46568c05193e320465780e1059a10f40618077019e0f7a0fac65905fe13ba0a3cc75015618ec3198637028e10f48dd8c75050a17b42f182f10c7618cc31c81f501c2030c03b841907da34dc8cc8d39110e30fa1f6c6330606213c437887910d234241ea82cd19c907d62f685e305e2000c3198c0d180630647f38674828f31d414285ed0bc60bc4001863b0c6618e46078cfb19fa336c64380e1059a10f4061807710be2154067c41907aa2142055c0ab084a0c84250814701c2029431981f51a6e4664692858907ba0f0486380cf12aa057461f43dd9a7e18ec31986370a2a34e42828bd683eb128419086af07ba0fb432d81f487db0c0c250811b0c6610a42c4887516ae12f40d9879d0d4202b406480d7188e2fc41e080ce87bb0c0c25080e10c66296c0fc83c1218e033c1e9c91b02ba31320fccd750c7618dc28a81f91acd0c868ae8152844b035c0564157885e055c31b863b0a2a107c05282251a7e33b46ba8d5f0d36016406b91170365089631984bd216207e469285050b122f5a0fcc63322cd07ae2828b5482af34dc8988d52828f) (ReplayFast.packedGroup 6 0x8da031cd251a1616f469c400599c6018c002411d851616da031cd3d094204bc6474037808a0192002c17d0c6e18f41a780711a7e109c25e8005189e10cc68580d500b209b405686a30f161b1c67d803704da016414e912e806f33ec0018c1901c6342c13680590c7a18cc31c8b2f1712088c522907104be08447fb8d42800b05f40388d0b01aa01641368d3f084e02b435287770e9212f40028d3880230044040863d0bda178c31b834f006e018c6888d57066e44c46a9819905e20c02031c037017a02dc31b863d01020d3c008813d033208a411a8063049e08ec2f685e305e20474276818700e208b419b80d522760f5c12683018b3a44ea126ccf319ae01641049070845b17b42f182f119be2fdc6909153045a1674899422d823a12fc180913a845317b42f182f10c6e18f41a784ed045204740c38071066e035489d83d70d5a015c05686a50eee1c341268589045a336a126c18719e6341c166916a8453169487490a2827b0204008813d20f106a63198b2f166e12f4050c5891ae900de31b863d01020d3c00884ed030e01c4001863b0c6600dc60d8ce51a22355c02c833701aa028403d91311aa608a403f824d09fa14640d486bd0eee1a9485d80ac849b107c1f642299a220354038863d0c7618cc620817500c60574060893109fa16ac27f906e8143344419b8d570c6e18f41a78cfd0606167459b40378c6e18f4040834f002200dc050813d049a08a2180c58706022b6a126c07b09da061c03880030c7618cc31b833701aa09346798c0d21de0f6c27e851903521af43bb86a5015a015c2508c8487b733cc21890f4849b035419b807b030e01c431d86330c6e01641268429015a1a7c3cd86b907b60fb427e81a90a310fb602c807b018210c411a823b049e16f4838820919990f6e06a842900060fb2126c05901aa0cdc03d818700e2000c31d86330c6e30ac1ed84fd0a3206a435d878b0d5209340758a04835313fc06d804103520564277809c87b7016403d80c1232a08d411d824f20da082466b422989d213b431e863b0c6605d403180c109fa13fc0c38071066e03541ed8c3702ba1f4411443db830e01c402c822902ba3134214822d21b230c2114c633045104f60408011027a02a417f413d8c6e18f41a7863b02ea04f20a2c821147904f63198337027a196c5fd8147188d04f63198d75189a12f40ae8928814313b466f81451a42196c68c83db187a032411684a11911018e03d863d0c72429411a40378c6e18f4040834f00220a4c031813d084a00dc03b80db0876030a01bc081002218dc31e834f00c618ec31c826302ea167c050813d0c6e18f4040834f09da18cc2ee843109fa13fc01b45dd8c6e18ec09e8633087646ea2cfc6331a0e2fd461c8337028f05744948915028e24c2212c0031856303c2c4830322f9018e2f685e30b4a43a46908b370cb644cc1128d188023018c145807b047206e411a823b010213b40c38071084a33946888cc900b2082419b80d5002241c2212c08100c60a2c88c86390c7a01ec1458235047206e4133823b09da061c03880030022109421f80c301b6167c60944258c6e18f41a784ed030e01c4212859f01b610f4061459f8006303406a90f700b20cdc8384425800618ec31986371826346406d84bd018610cc28a8d150a0a2e0c18c8b5480c745a403140a1a23e30da031c08100c633f418180031836344431e863b0c6618dc1a783370142036c02083d3087e13f428c83dd878201921e9c633165e18ec31b8d5309d6144c59840a199fa344431e8639229d018e0508433010213b40c38071000618f43198637069e0f4c6068cdb19be038c181833701aa218c59b8b2f07aa0f5c25e8b2b015a33b434f84fd0f3613fc22986b90352056c0ae8c59186e012403143d38c6e18f4040834f014210cc2768633027a13f427f803707a60c0c1ee80a9084913be2298064884b000c31980d5066e2cdc59783d707db08b42508c0287bb0204050813d09da18dc31e834f086618cc27e84ff006e0f6e00180a918250f4e00180a9181d089625082f0806f016431e863b0c72098c0ba83d3006e0f6c18182250c7618e419b9187166e30d41ea804516563f7420d43db8006447c5ff40378606016403880030c66304c61e80e30192057446f8921123609041ea83d7219e00dc85743d3830e01c43198cf7187205740658337045306a449889290d7a0f5c62841b38d4a02b209ec6370c7a02041a780ab015218f431d863904c605d409e83030366089425e911f188d089631983da836718cc61e8d1902ba12f448d413d8c6633dc61c8d0102ba0cdc25e89288157000c3198c0f18263f9c18183da814302ac66d83030102337c31e863b0c6618dc1a78337165e12f40508cec8157020405584ed0c7a18ec3198637069e04f40508059030e01c40ab830303620894350879d0da608a411d81b2844b089468a8d5f01aa4552112c421044906ce02080db00ee18ec31c90c9013e431c1de841682af18dc31d85150c6633dc6808cff066e12f42828b82827b18dc31e8081069e18ec3198639083205d4050863b0c6618dc28a813d0606188c25e891b16aa068c597413d8c6e18ec28a8cf71872340467f83f7066e14145b940ab8006303c181863b0c6618dc0f580a1887e46ea040c081016e02f40bd80ab195232b464f807500b2)) (q (ReplayFast.packedGroup 6 0x1882312c5f70c49120e2fd84828a6b17e429a452d8bf214b2297c5f90a5d19de2ff90028ceb1e4c3b246718f261c8a337c7930df519663c98758892b1e8c24a46358f161b02318c79b231118be38d87188c5b1c6c384462b8e361bd2311c71b0dbd177638d86d08bb31d4c3a845b78ea61d1a2d5c7530e7516963a987248b3f1d4c35b458b8f021dc22c3c7810ecd13be3c0872c89db1e043ad44258f5e1092269c7af0ed513463d78760899f1ddc3a440158f3a0052266c79d0d7d12fe3d58634892f1ea431a44958f4218d2249c7a70c6912463c485d8891f1e1c2ec44258f0a176200ac67100290fb62fe912a87d7184482343e98c26413a1efc5ff1ff90f6e027902487af01f41f440a380ee028a04fc077013d0f4e03e83ea847301ec11c423380f608ca118c07b046108de03d823687a317fc31543518c0212421a4c633099d0c9e31984d0864318cc26943058c66133204ec0770139026e03b809a8603180424b42ff8c02124a13bc601091d09be3008494849f17fc316424d8bfe18c211ac5ff0c5d03f603c80fc82a301e40a8414f80f2053a0aac07902a900261e78008845f01ec42e400380061f92116c0451fe108ae0718ff68453000c61541f9800630820fac003183507a60018c128353000c6074181800630320b8c003181105be0018c0282af000c600415380062ffa0a3c003183105160018c26827b40240f440e98f021b72067cdb502723c1a064c1710ca205ba056c26f01aa417a053d0570da5028627e847309a5018e13c8059030e45ac83a86c70f161c2a008c3510c8a0d22004c0050bda178c00486c306090026004800505060ccc0cb819b2295002603180e1019e018c2f185ed00220bb405480a10942054c31e863b02ea03843198821147a00244aa40a18bc617b400882ed094218f431d817500c6038431b8639014232cc1908c3318ea106465785150a0a0fdc0a2893c814300140318283014e18f431d817501c218cc05084bd028a1f72050c0bb0b660282053c00500c6178c2f6801105da065c053801100c6038431e863b02ea18cc31c8cf9104228f448d822311c6020413240a785060384061841f00ea12f41ea8ced1a02311c02c82730192433c016806080c702ac008c00505060cfc33e8330800b001400880630155029603780cb048600e40444011800a000c05680050006029c00880a521aa18dc31e834f000a018c36180031826300c19b911b0006303c6098bef0c7a18cc31c90f901de2ffc1318fcb047e290452281951476162c0fa8c22815b018c60c40a780c6306a052c0050d8617b42f182f10c6e18f4008834f05e9018e05380a50c7a18ec03090970162018a053c0ef16a23f2a008c005014e00440708005014a0182050c0a11a0100460088281000a000c8a18c2b000601e432d8c23032a35ca055c003182d00460028011014f000c0538c188023001436185ed0bc60bc400880a7a04e029602180790c7a18ec3198afc80c705e484e40118276029c36180790006303460d8c0304f20604166801118561624607827f047200947e5819504ed004603a805900060a1463a8c1f01d2108405686a30f161b1c00881fb035606c411c8c0e80230a148c84005800a435400891430641004600290d5000618f431c8011014a306469b8d0b19f6450c692858900c6038c05580650086011402090c504be30d451e88e681573494685800318320f2c1144063814a0014008914300c5029631b863d00220d3c00290d5014a344467e833706062cdc1e9919b0b3a355a052c6370c7a00441a78005014a02ac0ab80e3028e0c0c09e83dc828f038c31b863d069e435467b8d07066e0f041ef8bf50c7a18ec3198175028e30e20abc005002218dc31e834f014a435405583d1060604f40ab80610c7618cc31b80b1016a46ea0abc15703f20c0c68c8337035104f631d86330c72010c02090c5008e28f420d891b12420f5448b40aba2860012052d0d50006304c055919b084900460088005000604f460c40118022000c60d813d000900460028011027a000c615800321aa303c181858916ce152c61389bf0ada2d8a008c011000a0a048904011800a43540018011183234dc67d80e1228634942c480a4844b02b435287770e9213c2008c005002204f417f41eb8cf608ba008c00521aa31d4008813d8c7a0204070828121aa18e4154908904c9020602290268023000c607830303d500160028c9f00b232b403a8081195213b465281530c7a18dc1a78181066e0354008813d064232dc03d8429044a08ac838823b0b3608dc0d58796844b32dc8508ca4827b32a464f81530bda178c09e83d7044a0c9a09ec0d5030204f4657822b045904f621f85bf0b5a151465a40118102001465486370c7a0d3c64f84ed194a03540c08cb323020cdc0018c05002208ac1168321196e01ec09e85bb196908b602c84330b6616b41458537230508ae0018c0501c608241088c9d1fee32d2008ccb30006301465681530c7618cc31b8639195e14542828b8307aa2dcc0548418800b00440408d3700e205f40029129045a342c06a8ce300b209b405686a10f3a1b4c69280031832018c07183cb0456019467d8017027908ae1368003183206c42c4822b047a08fc6639099187d08b66928d0b045316ec6a1413d81c618f431c83cb1fee019400d804104ce) (ReplayFast.packedGroup 6 0x22bc1ca8882988b30643fa4c1785620b12417c31100ee01e460b46a38bee20bc3518b96987f1f3c41d8105107930f638e83ec986f057470b478d8bee0c7c3c64c35848208f472d4c338dde0fb2618c78f18571bb41f64c279ca208fc78e4c238f821f2430481d107da18ac3cc8c1898430b4c17c4c13982607440ec88069827304c3f94c1b8bee306a60fc51f0a5d2fce5f9815d17e601dc03d815b1c35306e5918c198aea188260bc4e102e90b4e16983110da9304e0e98842981315b42974b3d82120b1439e8871895221be23284848d4701dc03c8101021205dc272885285a7008400f82c10cce0b4c00f8017022202ec01185ff08d61e5c30987a10c761a8c1e8483b80fa01e426b8c0885a7007c00b811116ae01dc03c87cf05a6213c3e5882f10a60acc16286f30b56305c60c807d08ca215437081a110ad1f6637088548f9f1f3c083810510751f3e3e481090fb10b4e169801f002e04445ab87d9015e005c030807700f2305c097812d1b390b4e00f8017022202e401081ff015e01845ab80b700f601e443787cf0f920adc16286eb0de61bdc2d582d31b26363416683331b310b4e15b812d0272304c16985cf090921be00f801702222d5c59e883105620b1437985ab10e201f403b8079182e1b844378465183304bc2424871834221c260bce6d02ba384a609ce71060639b259ec01f002e044405c80b706660c7c59e4c0f890a3036162873d8c561cf236ac077003e005c03c86d5019130262368320980b0aac12e4c038bfa212a5fcc66717f1300624986850b812ffe03d8079061a32843564bfb83ce09923bfc77f09252fe618f886097ef124c5fac4ed0a592fce03b807b00f2390c0b08e7a97e3005c01081e697df1d642c74bd780fa208c3708826967b01dc03c8b2b96562cf25dfd0290f652ea63448798972f0acc8054b8980fa01e45b9c47306412d9e326864f02e92d5e00f80b7024d19ce339848496ab184c11a4b498d0a124a3b8c7710f492d1e3418482967b39f40b08e469657056c0ae8e20964f0a1c0df8200860f27dc4f2837313ad071e111873921ce0c1a0e2c1c5038e17d258ac07304d642f2368c35d0da12c4e1e991a9162313643b04b058c16197a57ecf6f04fe3dfa57ac46509852bc628f853295d70fdc1fa8e2295c70a6c7ec4adf8d0a1e5252dc66505af184c17a8234859f0b3c2e882d69483013c08b4143830a03ac0a14089a0c2022251ec07b0512030a51dc28d03fd281602981e6937f149430c85f4814f09ac14f80a71929255606080b50402006c03242ad8b6e1edc3a2858b0b3a16342e6865c854f0ab405982a68e2b1c7438a494389ce02640bc493d927a26642b68ad2927b15d42b4899292431aec1a949178b4615942e146bb8d761462488c51d0a5d239e29e84d10ea9238e0998df691bf199c32948b789ba09da08cc0ef029d045608c8019022922b633286769143162c3c9488788da09da3a5c8ad0bf21d2a43cc5fb092521d62bf83d090d314b4431c6590edd0e3e2fe8492870f0e1c00e838e90bb124c428c6850b8d213606f809e8fcb19943eec4f30a251d2e3ac874a8fa3135c23683508f5f175429647ab8bee12523d4c7370eae14b42e984828f4f11b4137430b86320c2a2c8c73909a616423d1c61b05d51e8623582fe8f3f0ac418d82d28f3b124c2c585928f3713743cbc46b06a11c0e381871d227d1e4e2ce85908f17167c24b47898e9e14223c3c5b90cb91e1627584c48f0301c403a873308ca1dde3a18771a05a12123b5c605205d1d9e14483308ecb043c137476188e60d22123c29b048d1d6e08581628eb3162c24947538e720acc873830c8ea30acc186474b916e1cec456474780ea01bc3a3473b80ea01cc39d4749964640ba3a3c44907f91cee28f85928e671194263472d8512449a393c07702e91c963278651082d1c8e26c8320891f14f42c3848e8e37013404e47198caa46a41af8ff88e1b13840bc470b80820272384c4f908e60c1237fc19101ea053a28bc5950835144628b86430a211bee0238fee8deb064409346e188e6135427983048dbf033401d83fb01191546019805e8a9b15342a885f486d314a42fa436786d20d9c2fa41eb80e609d418181ea844f089c0fb46dd85060cfc36946d7885e0e6a36ac11709ca05d2130c46b04ed095e12b82608da7039415546d187760e6a365c4230c611b260cb80c28d8f00940884345868a194a129c25303c51b060cc81268d7f039422d46bd89c6194a35dc28303360fc235cc46b207d1ade159830681170fec04546b38792019a358c4e306a11abe01481e684b7096c12c865286830d0432946ada1ce1ce2355c02907151aa614885b48d231a4402f46a785ba0cb2130c413013d0976130864f04b91a9680685328d470eec809436386ba0e321b0c36306c217d2350d0450cb91a7e24b85d98bb2142208fc6c9202e047a177c61b05d10b9e17385e705dd1a6e075811e88cf01643cb437988ce0de2340d007094519f61b2901487c301d41f0467b8bfe406a33cc04f203d017e02a805e8a6317e429845338bf214ca0a1c07102850236037808c829301c40a4408980de02220fdc05903f507de02c81f6823f015c08f408b80de022a163c5fd058d0b162fe82c4859317f416444898bf61222243c5fb090d12162fd8484858717f416146218bee))) (q (q (ReplayFast.packedGroup 6 0x1e4a39dc7f10fda1654447873b0a3e1dbc32c872b0ff91fc6039806f03b2092431185fd097d1fb6415873b0a3e1dbc32c87ed0e57075c6044591998e164441b85950fe116462c8884100ea01bc1fe872b09a633222c8c841198e16f42fc807500e6164442347f190220a643f84cc98e76211a663c8470fe2167466347918f222d7a663c841108e1cec2b690810ef6170a662c55f03a62442660c281040932f60768019004e0e3462f838a815b08f4056411d8872047265dc19b09f932ce39b848497673e547d285891ed915ce2b58cb28ac715ac2b1857317d1277e5d985610aea277a5d9c9e30aca2eca65bc0e1055532d66598bb10aea2772659c5770ae6284a4eac37706ea2752657c7bb0b851c2e06d870a995b010c7fd4cab88da0d2208cc195023132a62fa8361097b149c015437b8a8a12f201fc03f074214ac1bd48e581ea41fa2d7c5af195223740eb88e4995307440e988fa8b5f230446a81d9118516b62d680c10b5d19be2d1865f0f6619bc33a82d10baa14f2473c51d1222168c473481b8c0e147440d86208d33139c0bc46358d3218d40ef4ca789c609ba652c4650905217e0d6885e962b04043cd46d9992a1b6458a4ca382c2056c7254ca19f463e4c2c48f6a993f13943cb4c9d89c60c021a3c24301190d161a383449937168c29d4c978b460c6c5824c938c560b22648c62120920b12647c6690a2532360ec82c9188e14d2644c27321a1321e0968ef4990b41345af46e3899a1b8a641c12f1b55217e104885e990311ac45b4c7f9b4204bc6e24c77a2f606a263ac00903e931c670183f91b1131b63768c16915f22bc6eb4c678a3a14b262fc4e30f2d316e302865c98b3165404c841c98a30c648254c458f1e30fe37682c29867075c1f64c23984635ec0ae8d8e984705840ad8d7c838f185417981c6981f04242444c038412082c6f24bff92222fee62382c297f33b640968dc497af083c09b8e84928737c40978da6823f047c0fd45d98bb2198245fc5a30cb917662ec87b691770c6c81c88b5867218bc3dc48af841237a2455c3131285228e26d8652912f1cf489f48959e1e084c6e14893841e082c78d4889841638223c4c7d90f1121a63258bfa90c3018400d81fe90bf09b423341c98bde17cc0e4485781f603c40b94855822e0444429c4e504ed1a4622686910e611a6e808839a897b10f41cd4149897a05220c2c1850d35213e23a836b0be9212e00d81108e13059408c43e589b20f94384483f88a2143a41ec4930b161632416c58b0e89209e413810502122522413c8fb020e2ae240dc78f0eae14b2407c6070c3d202e235861b0be9202633490188fd3010c03347e38c2a21d23b6c51f0a5914562e785d1181d13062708514855b13ac15685d30b9e1db42c642ad89d60ab426047d9894a15ac1ba87a88f971dec2e343ff892613bc1ff47c98e3a19643d7c7af05891f162ce851f10d21632260c4eb098116c618985950132098a2d0c04d01450d2e2fe8c32849f3084127834b0c26093a1a5c6670469093e2be824f18420d2c40480bb0172202c2d8859b1f490d2e1278c21017602e403e807b06963db47ca85b1117216247d2434b849e02e461080bb0b6202e401081ff069616847d247bb8cb21df22d0c59b10bd0d2e0f88f4e849f30842ac824f0696071c2d086a391761594407434b849e0d2c2d0c5750ac220221a5c24f0696184c407434b8ab2159445d82d38cce19da127c24f0c22220c113424f910630842ac81c7044f203c2b688b4838f199c127406d80da0b4c43d884f0c1231142fb8b22831b089c02f406d80da0b4c610818d056e168445f882d1806088c41d88a30926071c5ff80e9062a2fe409f87e906220d2c14a884b116a076412245a180da0b4c416818d112a22fc2fd82b7063e071a1ecc1d30a690f1e1e38e3b07ea38da1e3c3f707f23bc215dc44b18010ae616085f4831b01b46108861010b199c5aa40838d0621c2036cc2116ae01f41e386a30f8a1f243e588570fc61f6442985f7027e119439c873f09a61ccc2618427027e1eec03b806d00f601e442f822307b2390c7668bff010602140c685d505760ae42c780150b4243aa3f1c83b10aa04fc03d80791dfe088c42f47c996ae30841e386a30f8a209c3e487e3107620f42fb84bf0c5630fc89f47e38bee02e40108079027e0adc76784bf0c5a0c2416681ff1df51f263e485f7097e18ac40d87e2904f0f1c3518c210f8a308c4138223056e01dc00f801700f62ffc72a815f02263a7a413c8930c1217dc24a878f095e40ba411c4530a31207e7e4865e8f8b20bc42b87c5105e01f403d881f09ce136c44488971156088c1ea8f68903f0c4403b801f002e01e408b8176892316ac24847c58c1220bc188807700f213940bb8101107e44fc3158799115d1a8e0d087c50d45206e0ec83ec902b139c20c46a38f960c4435147c58bee12543c78fd6878f205440f881518422d5c1e384e509ba209a1e3c83b104601f403b807917ae1f1409f8e451e023b3c2358827116e3c1425b8131103236cc81f83c710360fdc78148278f8a06844134bd78bee01dc03c8311105e05dc41381011fae204c3c786ed227d207e40982b70bee207c2578109058a1bcc31585ab0f3212147eb846517ad313e162862b0f3240ba626c52f188f13b437848af8c42220e2b485610ae6) (ReplayFast.packedGroup 6 0x427604c88148ea717f43a9509b894e2b825b4cb6916e22e042528b9096d32da425584a716d9426614e8990a12f3d044498ddea1270b041b04aef965a0c7c577508d86360c64576508b89c2343a844c0f101e617d234fc5fb0d3d145e2738516a10f136c182508385660ac4572507d98622d7a83cc0ef02e941d60478174a0e70c644c2506f83e22992800c4a51f65313614e877e8f231e4462d47198b3a11821f1c1d918990cbe800871907c60cba668c5f919a141b62028652a0d70dd46c4506785fa0bb2799cf191e66162479e50658a3e163282fc4e91055415e30c85569ad707646b54cf98eae33e2826c6692099413e332904d89c214623bbc777098541263d98660a08f1844332904689a7199441144558ab6166c269444f88aa113c061503b89ca0d42819c2b1201940a60808f06a01b40341a85027855e39ea292c6170bea12f629284bc99c7175c2614bfb8c0a338a578cbfb15e114ce2fc81d90f4a196438e82c9058604042ea853304dd04f6029813c9a6716742b684d28e6b13ac81d873489a717e424a87391a661dec26985c3047a3fe236cc26b0db1407e39e8486a03739ec80cc1010f2d207e40f8778a02f15b44d34095812a1a6280ac659106d40360808e7a9a230ac46884dd783ae375a803c5590ced1e2625287888b4b15c402e85a507b1400e2e784c2890b12a408487a51cf640b42424ffb853a3fea041c10901053ff60848c929ff715b42e1453386da14ca7fcc51f0b1d3fde2fe90df0ba239ea7f7c1d91f872fec60f471785363f0c19cc71706713fa63dd85c68f13112c3c44fe78a46183c2cd8ca583e214f22e5c4870b961db257acca515e93f761b682608f530424783475d8f521c841db45a58eba16941db4d738bf235ca7ebc5f91a653f562e585349fa3128c21d84fc9f9f05cc0ba8fc58092045a7e0c2b116793eae2598ba48e2f1a1438b4fa3895a2a827cac29b053227227c9c2990b853db600d8f6b804a045a652c743205a32927b4c29d12ed3c7602681769cab0a6c72a4f0f821239ea72ac29913952b7e21b83d2901f395456f880e8f2b1e542c3853c90e304244384f07856239ea782c59d0b813c0e306865e8577167415d4f01895212b45d74eff8c1a19ba5b4cb6916f13bee14b833896d312c45b44ef19f7a14147e04ecf8892112c54d4ecd88921702763c5f716453a7e28185071f5539f67d485051f5939ee2fe900a9ce30d7c1e94e6d87aa062272dc4e504c139562d185610b8139463048d3c987f181461f4e4b86be3faa61fcb5f1f9e1e3c2ea8c3e9c8f13ac86f478b8bfa1e2a722c221184d38ee0ec81d712f138de30c85270be9380e0ec81d71301336e2fb8cda9bd3075c4be47498bee1d226ebc1d912ed370e028838a981317dc6044cdb9a7a1e942e88cda9b6b07445044db39ad22bc2626cc4d05911dbe3b786750a7936ae029804f04dd369e2fe84949b4335448418d7c92df07640eb896e8123139c0484d89a01a1db26bec5a70c1619726bcc4651aad35d61bb87a89ae707646994d7183a227da606cc0d091134fe69f875c884b0ac430784249ad7075c4ba4d69988e0b226b3c6051a79357e30c82ec9aaf17ec5a34d5585920b142eb85d1090e14ac310455d8c0e1572649cc93097d354e249858b1aa3148c2d3858c9a9f129c0858c449a8b311c1634c458a2a31126a1c0df013934fe2d584888abb15743104d3d8bfa1d2269cc683091134de568856f132d34d61b2843507a534ce28f900d0a5d20f628f883c9a63185c2fa4d2d885a117a695d13f058a0ac45734d27834224b23b2c4e3070a1d92692c30f11bd34862fb85f915a534760128027047203048d44d07817a02fc6834d19820244fa3a8c13b0ea1345615882c69a23042416246878c0a1a1a687c5ff0cca194a685c47500551a1e08486869a13040409d8176905b40cc35b479d8bfa2e5a39dc4870b9716ac3ae45c9a27e41245af44c78e7617242e58593105a131a39dc7390f3a1cfc39d4d07847200a48d447918f221eca407c561101d34160c880f502a131168178c358f1e1bb439b8c34890b175c2424625988a1892680c51d0ab62fda67fc683090d33ee8408cf98ef6170245fc60b117d33de41b85c319e7082429e4ced88ee17d2675c01d03cd33a6151826691bf17fc46f4ce58ea240cc1f64ce3a09a40ba670c4530a1d337e2b48b2299b71c741624cd78bee17ec55f4b058b462c12668c569199b12543c78b5e83cb0c640f24c1b8c0a306a3acc7590f25332614e885c984f17e46134cc78896217264dd13f16712ffe2838bfe98b33b0c2828ec6986b12142eb82c4984f147c3ce4c098c0a1d22591cb230c492ffe2828d689627156c5ff469181a61a420f5c18703d5239e21c8b12911f156c473481b8aba206a434c64710d1211e3058c9a868f30d461342ad80720d1a0c4c59d055905260c4814890171804405408b819a022a420c4e718b120de2ad891090570c6c81c46f581ea1bd212bc0df04ad195e07086568ffb01c43198075216d1fc63198155004e423c05f91a9032600123a3c66516a908c614382308e77174c26344ef80e201cc3a843fd8c9a1904287438f8b220e3c3f880750e761934320806f0e8e0ff445484410a310e3e277838e8493076412447f180ea01cc3c985fd0eb11cee39d85fd11621fb63ac807500e6)) (q (ReplayFast.packedGroup 6 0x22944598e6d1135223645388b9113a39b44464d818cce401a391cd811b76090c6ed4479804e11e4391910d060944ee477872b11912ea62b78ba88f8b107420c836d079e1f1271dc26501bb037404e4869874644ea036c02100f6005c03b886900d9034606980d11a2536d64c88ac703a628a22b3c29d0acd1abe02986af0719297671d8db514b90b0e2ea82c2a2970efc2c251458bfe16128a1c1d3144944ee6a5805320f944e613d826d1a3d44de0d6913584da07da6aec5030a0e357238dc4110e3544ce28e8bf6a263011c1b1507d8c020d8a7f4c569174520fe27a883e9f8f253408489009efb17fc76c46198c320bc27a3c3950b093c860eb907c994b183c6524cf7852a33da78ac1d3183d30fe08c83048d57006c35540a38092028a009c0130f2d2ea60eb8c3e966f0e8c7be45679fd214d2168c31f0c12159c1688ba916bd0b460f882d0915f2cdc4578dc8966f2cdc107820b1e412cde78a82151e8d28fe31e863904be31da50ec29d12e91b8e068826b035e00cc11e8215053e1b8c0ee496d89aa13840a845218c9a1944131409f89ca3f1a020c041013d07ae51f8a1d03ae25b20d2c303085216240f581a5166d0dbe855835f00090ab6235879704ee01445e241df8f361374009c05104ed001e1218013000e1b1434b84cd055a077c290836f17ed44be07780f3069144b6272826ea25705840ad8e40a253031c02f5003851608e232ec4eb1f921cfc801865ca24f0dcc29651218bf6125273cce791c31447e00e80649dcf38a40ae8e7e9cf3057473c4ed99dce3b64509855b142d446e509899903b2260288cc1d103a62b4a773c5750ad215845074a1b943629c40e88a349437075c0e98a1a9dc30c7c5954ed98ada15945f446358072090c31a82ac92873b9c4a14da59b4a04e40968ee09b4b44646d24c7f98fe04e476c5119825e3792773c139025a3b9a88bd0090d393a3e188817484eb09e413a8e8ea22b42240884e71816202fc22d442d885a39c2888c4dd0a31441e00c9106a21f0adc184510d832a053a885c0e30a31029e0d7823d014d441e013838aa12700a40139092a20b414c28c5101808a079a87fc95b034e24ba87dc0e30796117c8288459085a106a74fc6650a3139f674f8e7c850f243446981f112b506fe0df828703fd43e60768b51024d43de870820501f202f409350f580862f12878c043022d0f7607283dc916b2c1414e88b4a1df0a148b88feca1db0a3c102436b8bde0d24190836b15bd43ae21b83d68f1b168c2b0878ca1d3167467c8c1ea1cb17043dd852c9f8f3f1c13b50e38b0e1ed2192c18f064a41c286ecb0521ba20da666c5f7199941c606c842320e133de28f84ed0b1633dc2974cfb99f616323c3c74f0f621e1c2844bbf8cca0f422d4c60d177e40e202ac0550b5143860e082028fdf01ec03b825d0fdd00fe1fa803e880f037c2168407013a00741eb4cab89ae32aa86dc7370e413b660968ed8a1b3034402f4b1383ae2c4a636cc6d0f6140d681a913ea1af042c60b50d585660c22168c2b705a117c627182768bcb17c42f282ec8ce719cc30f4ff98eae42044888cf79ff2072c110825e8f6714743d887b30f6a1d5c33a868519ed43460e2823899c3137c670488f8c16223a28bc0990a2d134e26f84d2855b032c156415389aa054a443c4d7110d34862fe8d2097af082c5eb4d398bf634e2867c5f90929432e15182a10185432602180649fb30a747ec50c7821644fa627c105189d43161338265054208e2674c4eb2071023e0478ce8a183011c033472780f21c9a85fc07700fa106a37ec1230df942f609182eca17717cc3d1409f81b6027a5c4c4db17111c36188870c9ecf11942434f6589d2144a79ec19b06613ce67958f391e7911c6236847117f93d7e7f580049e9305e40ba80ef14812e265c4814d00553cee7a4820b1bd53c6679d8e0d04163d7a122c2230489054e2798760811707a404581529e2f0acc83d4efb8ba21982676c61719d911ee18c847a9cbb19140bc4e5786323bea40cc7ef00ba20621a3c3471eca395c1218f16967f01f459f4e599cb23d9c72e82411e3d396678c823d0486396278cce53047e3c6283dc31906113ce632d8f3898ef07a40028c7702e1397e17e82e8960f194c5838174864f028419347eb9e4e397c1218f70811741ec3f5823f035100ee01d808aa17301746ff50b783262ff280ec17502f201e484a80ef203a01440028b3f86be00aa258c4b1167e12ac5a544b1894e12c2859d0b31b3a04b473a50b3825204cc6d650b1851208e263bd07b18ed425601480250c662ff484a80bf215746ac00250979be23dc41078f4c99af17f466b5087851a08027cdc43b073511ee77d871507d9053626d814c87a73e1c7cd865b1f3d053623d814d07a6404656f832087a7136c843834907a60534808414b82960d22846c6191e8a17d257bd08d15ed2cee1ae869a933b42ac8b6899c9127425c6df88931e1912c62588b3aa15f02cc05883309e8b0af47a250ad817e0e6a851c473210d425e85190969e8b0afc0154de79bce3d1410d8dd49bcf08441098de6a1570c6c18f89b0974312bc25a8ba0a14b1394236832102ca1f4257bcb39063e2bda7d5cf4d1e4e082c6f84f019e023eac5e650a3842a08246e650a18c3611dc15f85f4a13f13947e3802b021a0d42312c2b30c49) (q (ReplayFast.packedGroup 6 0x322436290d303620c6464a823b054d0006000800b00c638545fe84b90996389421488af07c105260a48e7683270f2c0bd41498002002c6178c2d1c3e0f0c034812700ce02d424e82d9003a404a07fc0470d6503e62dc8e2c81eb0d741bd40e781ca1b4c1a285950551031622d84df08bd01560728192800339dc13980e7004e03d470a8071018a0b6c0008e2f050a0a44145828f1c3a388470d8e1901aa0c0c02c84a11c56239c7128149084e1ca2000c0c50002387407a82831c4203dc07f8466800303e407b8025185e30b40008e1906ae048c10140018456035416d80c5018203d470a8071004e1284715842b000235ec02a85370a7238d41cd405581aa02cc42f8e170b7638d401b400185b603d470a807104e6031406080f901ee009c6178c2d00020e748098e2d076238a2000c35900aa000429b80351c5a1b4471142db81ea05f470a41b3897246a2062c00b018a38840918332818b03d470a80e7004a13c406286b5036610fc21c8e2b1c4a05241818554836713c407c80f7185e30b42a685b509e1031627880c501ea38540c382db1c3201640388273003e002c0d9841f018618c42508e2a8c63108c71840c5803e002c06280d7018610cc71345558472386a278ce2f099f1284233c65b1c550b6e6c182da86af153c2aa85f485b700940ff427384e609a401281ff04e60d5c717827d05b50d5e1398269004a154c10042739c3209cc70d8269004a08e2138c4f317f9092e10790d8833310f400582851b76005c05d86571c59064e142911c82f7038c034403f801609a41388dbb1c39002e6ed8d7b00160e74446400b9c52372c713800b084638ac0cc8ed48017002c71081971ced002e6e58e2701ae00fc00584671c25002e4308e191b96389c06b8279001500fe29b8dcb1c4e218470c8ddb1af63b8c1e183bd1c5a388c71485390a0e38bc75f8dcb1c4e218470c805902f600fc0c981b30c62133c397844d07e6408c25c84fb09e238aa0c9c36510c2386413c8e210326066c473403f9b96389c4308e1900b205ec05e8e2511720d5c22687310e5e1c7c318803f04e609b470b8e1b1c3a06e412582329dc702fc058911f07353afe03980751c360474712446788ce3afc7174ed5825e384a6e5cddb1af60f046ed8d7b111b02c40344001842609ec00048619cee376c6bd8d8310c10b6e16d8e2090c302c405e886088cf38a405880bd1bb635ec030812f0036384c70f84671c320b7c0ff44679c52376c6bd812f1c26064470a8071019202c403080451c2e011c0bd8279035a372c716888d041a3b54233819d11a93b566ed8d7b016238a46e58e2d00d202fc29b83c11c4e16fc7f68e1c9d7f066471581971d77196c7104dcb8272372c6bd4e779c2604bc7144e35878638b20fdc3c1223e3f7a0c5c5b91c4d047e2dd8e1c801f0f04713400d8b7e389a005c18b00ae0b3400590c30dd243f400781fa8017002c006811e9c63389c0718de79af6376e09c8e289b970f0c0344dbf8786152c4aa839a9b7703840614db9879601a2069c0d300bd360e16f8e1e85b70b6c70f48af86ae388c1de806a885b16ec716422b842208241078e2d1c2e35ec2de822b1c4d0636200842c800314e44578001001a0632698cd311c5a08340408e169a630f0c1a341858e0643520a1c185216a050a1bdc3bb06f52e8678084b71741328e25784b5179130de57b8c3706321f0418d909a986f2bbc2538af395e60c7c598423f847e090411e8e34847f38c411f8ed497e7129c54884a7021624aa5c0cb811266042c54c4a25824a238630d84a291bb2894470810911b9289608281071449052e26d814a95d72bac75d48b991723afc1fc8e2691730fec1fa8e24913b227469448b3803a0e6a457c27b04260d62452c5ff05fa318244ec13518c11e8e17e87a29137013483e488b91163ca47a7820b1be5222e4458213041a36fa445cf0d04323732441c94b021223f23e0c31906362b92351c6a3034e068446446a39396067c469414f81f6053a34dc8af0f821a8c34d88af0f821a8c6de481984020bc23f0c0e321911f3e4c3896f13991f064578217043208346e5469b842236e21a3c0e100d10c9e00d802907190aae2358d30844f0c641a341c7821639ea089cca31dcd02ee4418227114a008c00f801700421564155869b0cee18dc19380bb0d72222a05dc0b9016e156400b8021003e0aac05d86770cce18dc45287d5066202bc03e85b500f2190c050867b02261f3c17a87c10402071c03088191bce367c32d8d9885570aac2ac86770fab190c32287268557184445280b70ab20aac41d846b07a23f4432182ac8557360405780b9055636044528017003e044c3e787d5072a00840f387e09033084c10d8e908fc3005c057806500ee01ec12e889d1032229c44d47d597e61f540d387e0913b01ec03b825d00f2363c44e90051af5229e120823f1d0922962ac88ad044d20f62fc883c8ff316547e947f5825a3b8a3f9cc371ced1f063fa87f30bfa0acc3e0810120151f063fc807700f2067c06487c08d47084c10d82191e15071e05c80af0ab20aac0e386a2913b01dc03d87238e4622746bf823d1b05227611f82411b790d1e03b807b068d226e03b807b1c36385c11e8e1c911b385c2958e22864f02ec05b807d00f2184c5df83d10c860c9a445c88d1136156c445489b8ab6) (ReplayFast.packedGroup 6 0x2af42d2892115a116961638acb0896169439083b7026634e22d2c2c715961f64568452f858e2b2c552844b145e23fc33084e70622396c3cb836d00a2019c568899703f2169429788de8cc32ac46048ad91b02199c1638acb08921d3427486610a121734305874f15aa1d5c1f58aa5224e2b423a6cab118122b6433382c71596112456f8ac309d614243a68fc9117e2b541f584591f752b7e51788ff1a6a428a54bc5f71a6e2c8a517c2c703422b2a490c36d06ea396c55e48518372400a415c2c709662b2a3c4c5a3103d1a0e0d38a968cc32b44330856d132d19862668ad5132e1e2455e8661154a17e424a82c71596112c3a784b30a1119861638acb0d722ac422490cf0ef61e3c3d885c70cc20cdc18a8a970d06199c5af8ad88f130b1c5658789187d1de616384a9159513362fc9045117d0b1e1638a75099a2a5c3bc819f11fd1336266904315b10b1e163860d15a217e4274885121bd1fd62ac8bbe8ef3265c2668ad90cca0b1c27487f515aa411c5528577124211042188adf14ea20ac54b8779052a0a643418a2f03360ccc05982890b62116a3bcc997099a2b643fa8ad5208e2a9416384e90aee24842208adf14ea171c3bc8fc92072214618f8a84905720ac14e88510f692b7e3fa8ad5099a2b644908441132e411c552857720862a5c14e85c70f0618bc51b8a84924313348278ad88feb13842668ad90fea203e2208e9e8feb0b1c274860b0b46265c2b284608d8b182c339c5a30f6622fa206c40d15bd0a2e33484e10622248414544cd9a6e3332163c2c7132e199460d8ad886ab17ec1aa42c7858e1b1454b8bed11fe1fd43398ad90a26137426f8abd022a041c40784cd1d86411c4cb8c47154a0e1c56880e306ea42e2407c4ad154a203c5684c47932e13348238aa500d201746ce480fa08629d48238ad5132e168c28e884b0b8119ce1638bed11fe1fd43028673188e2b5440784af157a2b447ee8c2c988f1fd476384b7187f0e54552467389ba135455e8ac3095e119408386728feb1fd469b8ad897db138428947f58ab20f4430889970aca2b52362c19f0a26138447f4683852a0a641a7830f145d0b1e22082c7157a1374287452f8b2a28ba163c4410bf6143c27084df09aa23fc5588ac3020e1a0c16344cd95aa16b42d18eca858f1194243837715a10ad60de869c83bb076448841038a5e311c16340a58b3a168c5f640398fea37aa00ac43308bd001e10481ad00b2090c01c806f0d8a001c34b84cd002a02940ee82b5020639ea618c5230b4e14f20a5c4fb0295086614c8218985f167467c876c903f207c2e04c2d8b4607ea2b1c0731ac508fe2b1823f1c65063627986e1031a14424efc5651fcd0b1e15982c693bb35a441b49d583ae35a439542eb85d60bb4146800a92ab041478348e78a3a10aa3b8c5fb0ee122be235879704ee2256028835d071522362e1877d0cea211a444c609110717dc62a4861863e290a42fc1d71011212e3be867519491cbe3d685031acd1a2e30283ed0e5e1bac281868a901317f424984bf09da18ac161852e8f3f44fc623876c8edf0acc328900c8e8312d46b346f98c1a0ac42fe84951cf61be4094879e8e6317f47fe472f98621daa242c5fd09091ca682d86628e3f04b40978d8a8d97041408489268d6b041408489188d670d14294866d1095151e2a390ec8caf412c184c7b10e021d0467183088c6337f41fb8dfa89e30f1c777430789e20c1c4f5456380fe08fc76982431dbd1556551854d953614c61bb8a9c860f0c1c278837113b913c64ea8306899f220c08381051575132e32886450a25029e06a83370606029a264c175009205ca079c0f31a15119e61f8b72887f01246a1409d8092027221cc56313bd0dee0eb837b059110b60228066843315b42d18caf19890836216820d0432141444a42199e26084c6e3420d843208346ea85051ba110b62168f3f0a0a3cda216c42d0872082c2828f6288731414708442d91123d72215c3770a59109e1c28ca6883f190c20e43e1862605ca1bdcc470a610ce619c85c286b3041473d4355820e1dc21a2c027003a044216dc107021223e216cc2d9128a041455a42d9820e042447b42a9832a2ff2152cd510a461dba145c66906220d32139ce0b1c1e196c6fb422b8b2a116a0fdc55b0a3a43920ccc56115a9062e0728ff482a3042c44b848882930db41e785168137037c04d411f8b2a427206bc5a30efd034e188834e818b190c72e40ad81ae1b2a01ac0350746034a01fc4c902a1003e22d80c508be1654404400d837e0a9413240018002379a005c1c1040100060a48e2d000238bc0cc8e1d0016038c006400b800238bc0cc8e1d087a052471680bb0016030c134828f05160a4470c8e1b1c4208440d8803f0a6e07dc87e86e5015a385c2df800f006d00fe0008e2f033238740a48e2d007e0032000c1491c5a000429b803f031503e60328955116500fe07181fa800300042178e27029203e2000c1491c5a000401f8e1d0422085c70c8e1700c706dc880403f8002052471680bb001603848d28d311c3100060a48e2d0176002c0008e19007e387407091a4807f05242164001800238ac75d81491c5a02ec00585bb1c3a0a0c6dd4001829238b408f81491c5a02ec01f800b01c2216c6dd8e1b0506388400082cd099e384a000cc890d8a0d540708001066a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43a4872e8e5324cc37cc6f9122513ee328873921ce068c3a490df09d21d8409d84fb21aa30242538b2c896312c40d187288e932bdc61b8c088e53240439484a711e912c654c8c09094e2a32168c14f0232185c30d82d1159a119e5648a7f0f1a29ba168c1190c360c4c84182d1123a071c5a542d18232186c841814f0626185c23381c712be256c48682d111a5119e08c861b029e185c5e68bcb16120b444fa41198232053c18784b10e921eb43288473069213a40a7830f0626119c18c88e70bfa2b340d1890091cf437c2e881a7159a0d644af47ad96722a643c3c5fd0f4a1c7468c87d08e93053c187831319ae1e9438e8749128e2ce23a4c313029e069c66b87a50e3a2f345668b61218e257a258c4b1096a12c430285f70ca211cc08c834909d212543c38ec6896312c4302830f062624ac5988a910566313c18784b10ca20464239834909d21d241ca8b8d099a2e3a3a4c4b716d912c62fb865108e604641a484e9061e12c43a4904515791d26258865108e604641a484e90626259c3a0c3190f5912c6328847302320d2427487ad199a0c643a085751371046618783130276239c274811912ba17dc24a87b10e92258c4e78d67199a1f44258839513a2129c2b08b5c93a315845a749cf957a259e0d188ec8e9325742fb830f0626239c2748119092a1ec44b38749157a302425387d11519259e4958c09094e1f444934749861e053c18988e70232257427489670bee12543d88c5b0c0a1f443a48b69094e0e545be496796620acc0e387d116f11c3e628870f1e2d257618988e7023213a409d814f061e25724b1c3190e72437c87385d120f525763e88cd7092a1e9439c87b10e3a439c4ae846788ce2d824aec94706323bec83d4947970244fc54c48e788e60c4c56c472998122402356c64b0c7a2b522e6c6ad21e513ee27d8aed15ee435227dd0f308cf2ce40d1892287ff17f40858cdf1245053e189814f0c2611cc0a984f315b1053e189814f061e0ffc2338a7911da068c53f4467861e0c4c0a783ff0c8a194423384fb0b9a0c4c322865108ce0c3c596868183462d2a2e6c6450ca2119c1ff84fb0bfa184c24981c709da17541e88559090a2d142158b5a89f72474242891887ff1914328846709f61a040cf8a8b15222a342fd849309da0ffc54483eb0cee2a4c54a855911cd0ffe2fd8371088a129469c816107fd13ee27d846788e609843cb867708ce22bc21a83950da113ee15984fb038e173227dc3e709f5053e3098645029e0f42340c8f9034e23ba2e6c79d020a13ee49381a7128d105e08283550bae39ea1f3c2b31e1d0aee2fd85fd1519053e1878313082e1944325863d0c8a11cc1f383e50d0213ec0a78b73079e2b7c27482bb03322c8c2ce883c829f053c80942bb8ab217f42e687290576147c42f89c312ba272a15dcb8d05762dba394cb9510be27422e6c5590b9a258c4b3872903462f824b3c1a314111ca62fe85590e522d044b38b5a8e531564394496391aa247c4b18729853a167418c87288b9b2e742e6851f17ca24744e782b303ae3f0a5f2c51f10be232c4aec59d089633ea2e6c5cd12b92e765ce81a310be28325cec51f0346217c4e7c9b906321674842468188e61a024b3c29d198d23662fd85fd1319105e30984730ca219141f5867715be105c1e788d909d22b643b048d98cee15641f586b9139e2e744b38be5141a068c46c4be58b3a368441e8a0e882f0f9420b49678bfa0a743bf85a30b3a2f940d18966973b06645ce829d1186068c4c84b9d8b3a1ca42e183190ef6448453e49cf8cee15641f589cf130e2a543628a92939f1ae433b855907d617f439c84bf1f9218ac4e7885f104e44fc59949cf939e35f44e844178ca2193c36883bf082d2dfe25684a9173905461ba815096fb2df42d38b7e96472b1c47d81a315251a06340830495bf0f9c37084f30a1e114c3404ad98dfe128a56ac35705d92b4618782fc8d0311cc3b086ff0d012b2e81a8c5083cb072c0f24ac386322fea55eca7f18a22a42558c92d02162dea552c651062644bc17245f395022d345ad891f1a9e2d922f3c5e70bc217b42f990d0952f03ec0aa4a85863e40e223cc60b18610aae30082aa87cf0f9c23c4a758ade3c820a6c0250299023e188808e8fb313843ec4a2f8cd22fb2045d0a70115265e03b91ac805f00bc89449218cca33820efc46b03bd23fe0c89076887b10f4319902120d200121adcfcb01de18f43f8863b00f2009c855817905060d6a38dc0df0e3520ae18790c48ddf17ec377414d80320532411c63d20391f6632287dc8ef3137c411474d857a38da341c1e303ce06e4290440b8bee17f45624343809e40f2172c111022a01444434207804e00a41728127017a0e5c10342e585c20b941b34169809a0d7c205838a807f06540778169007d0cf619e83430ca51986087810d097918861e583c910810a3614682048b9b06840d389308b4b17dc249849509da1e3c31085cd0ba214b473d836d02020bfa163c2950882171a0ccc2c715960664341452f852a034a0ccc661157a14bc4158aa5058e2b2c2d28ad90bee1ae45588449072a2b540cc866f8b4630022d2c52f10562a943338d810b4919863bc852f8a5e2a5c56c452f8cce360429785a596aa0fac1798ad5132e29d40f8860f150a0c7c337452f9b0228bc47f8aa50a5e) (ReplayFast.packedGroup 6 0x24740858a7e8287148c65240a7922a041453c40578286069405386450ca2015c18b82b70a2613a409785a8814f050c3228651035e180c0d280a70986144c274831b209632143d886ed0ad234ac540465789ea144a261ca87182e1bac2898fc920bd029e0d2860302860c4c080879b19ae0c6c30680a720620c6c26584e9117616ec64240a7950e029c4914143834a06bc189811900ae180c0a18aed0cae130c3c746578c0a30644cd44c39b4e29920a1c319099613a40a186571596244c58b813f09863c5a32bc319028604043cd8656828729b4475814314ed195e32b810b161e056c3874657922612bc4844603835e0c3c52d44c38e0e18b42db87b92082130a258c4f71449119e09c8135025e3632175c29d11b509561008b27050209720d7c31300ae069412a81af05d6119c0a784cb09d21d02233c255034a0c4c02b81af05d619443228f6508ce12c4257819f11e912c60cf890088cf0c647fb42eb8c361944325863d0c8a11ac0ef879b1902040408880ed2142128c27484f50e520c64175913f0dd61bb409c812f1f921c4c28c8663146e414c2dd8dae85d70c640cf8901096e321447885690ac20b461ca8ace835f0c4c328864b0c7a06bc0ef879b05d6007c08841af915a069418981150232191432880570a2613dc84784e90e8e095423382d1035e0a740cf8a3712921c4c0eb8c2a88cf0c641898467146e067c14e88c288cf1c447e48663080f16740cc41af93e6233c09f81ae85a30c643288645021204e409785190326366416e8d8c84ab0c4c12a88ad0ab20b4446388ed10be247a175c8ad0c3611ac0ef879b19020ab42518345077613d47a2901285a3067c0d2428f8b3a300212ac25510f602ec66642698ad232d212acad10c360c4c325863d04aa11ac0ef879b068a04447a280ed0d5a0baa12ac057034a0c4c0cf8919095e248a0d2c25504d20694187863d051e0b4415782b110162b6a168c1a50f36040473d826885234284088428f834a1e6c080879d04d109560d28c810a3609a431e864b0ca20c3c189825506da1e6c080828f0f3a2cca147c5fd0202124c25f84ed0c5614b42b48c9a84d30c3c189863d0c9619440d2825504b32a64666856915250956640879b03be11ac3098467115909465bd885f138d0696265805702320c4c187864509d206945bb84af095a2e2c5b588ad07d615645c28b870d8a27220d2c1a5165a2a341ac8926835f04143288645115a04e428c81931b1d069632281a5122a23bc25686cb05a2249489f83eb0de224b449784ed0a3a44ea0d2c645034a12bc2568b39165222b41f5855916662cd436289b0834b119409f84c30e8616dc38e87b7034a12bc4a341a5a18e12b454483eb117e2a520a1c13f0cad029e0858b5280af0c4c328864500ae077c3cd8c81022203b407780a71da21464829812d1b6d029e02b8313014e050a075c5410555029e3cd81df022203b464086510c8a1464829871b02ba1c7c71e40578996128408c8313099613dc847811502860c3c328864500ae0cb41988283059609a414885190226101c0538337096204fc16c40a79cfe39d47548ecb1d8201c40be80eb01aa10a43744057899613dc27a81430ca2191428c81190626423c08a830f022601dc203825104b2095406f80c3014e0a3c3018e7f1d6a39d47658e8d1d823a8402b81af0349029e053860382b612c60948ed0814f39fc75a8e8d1d423aa474d8209014d0cde082810714f9050e189830f0286191447688ef0ca2192c31e84b11202184c4568337022a11ac45b81df08cf0ab434343378a32119c19b44b18ca21914301446791da23bc18c88ad0e8e0bd416e8eb502661cba19bc8ed11de144c85984e901c62b0c4808db91159050e189830f0ca2191426584e902860c5419690af0a320cdc5fd892308ce1d2219bc6510c8a132c189830f0232050c8578519065a13a419b8ac308ce1e6c2588749915a1d1c16e8db92165119e3288645099613dc189830f0286146419882830ece045423588b70e3619e412e43378ca2191426584f706260c3c08c81430a320cc4141876708ce11ac45b879b06da1c6c080825d1262072c6d9892c8287046418984cb09ee13d4322863d0c9619441878519028611ac45b81df0f36414c0808111003e03b40788337227e18ac3cc876b0e9224cc30988ad0e5242223a4c31907e10cde48a833707e337dc0968eea866f0cdc18d8da512060fc430d828105e1050e27b908f022a1d2425081428e93045423383191ace3ad42588133115a1cbe0c98df688cf24a449386cb08cd050e48a86b51cea3ad473f831b02851ca62a086d08df311ac7f288b68d0f128c1a283bb022210ec07890128c073d9456144b192ae053c4a6892308cf225c43742d19252249c499868711dd053e7e38107020a2afa08cc6450ca21f741878313029e11cc32881190c2e186c16884b108ce180c37c81a30ede40cc48146f984ee0db40d188fd103623ea301c30f0626053c08c861b05a212c42fb86030df229e4533831f21be1f442748aa48df311cc328878720662b6a233c1190c360b4437c830f0626053c08c861b0962185c23346f98ca211cc3c3903315c912c6258895f09f7067c5c844b1896213ec4998b3906b30acc1ac44fb83461be2258c90103462a62168c1190c36180c0a7830f06260b4466b84b109f6)) (q (ReplayFast.packedGroup 6 0x32aa3dbc1a7175d1ec61348ccc8b9b04fc2e645c98cd2034a2b4c569154e2bfc3d48ba48ad315a47f48ccc8ad333442b48afb154617243d88e508b932a8c08485c88ad32b742b48888851720bc1458a2e8f6312bc7f44237838a08da3d6c5f917ed1e9e61989e28f3311ac2924415882a396a318c63118e20fd41fd8d868f0b1e144c4479597fa3a3a163c2c710811e36272860106a209dc0878787a1260e2a3c2c1d912e11dbe0e2874386261d0a3b5d009140915a62b48b428e931654692444d889a307a2b4c56916811d0e2ca809904c91d063428cf70b851136226875e83f70ddc0fd473d86fe17c2397c1fd20ad18c63188d848e470824605471f83e2159477f471b85f2250a388ce911b2e082c74242cd9b5a0b346fb470f89ae1e9a383cda5027204bc63f82091b4508fe3918e59026208fa377c7570dda0b0c39546e9862602642ca82668dc7156c28e8bf4846b184411a46898a3a1e52167c689059d1b3e10a8dd28d9714742ad852c8d8b014478e46bd8bf2340235ac0a51f61179e14485e68d5b1bbc16285d719fd1a2e2c685c089171804844848b06851a1e43190648d031a64273864f0839198e52e8db48c47188c3f945558aaa2ae41b88aac8c4705840ad8e3e889b188c122426984d215cc65a856d13c510862838fbe87ef015c13341d580de01d4724408d88420fdc22681d5011919765f18beb03122f721f0c4e107c113c67cf85bd1ee10f1e1e384f11c720fec779462593020a6c4e9460389aa1f922fbc6650a1d17ce02581e6805f017c0178031000108062f78d35060903e61e18dbf0a9600a407c80b30401169605880bf08bd16361fa858c8adf180435e45039f363ffa261d1191381129e2818ef0886f11cc25143ff914e0002175c0c902f2136c85b42c981ca117a08cc2c9161a087a075c3771a7e10aa053c195086e3f2c01391aa810715b442f40578626194405383ff00ae03ac49182b30106406c4a6408380ae029c189847d029e029c189805701d60ffc4918083227e1bb438982eb146d03ae0cf808280af020c0d380570626020c07583fe820714744ea40eb8c2619140cf83d10ab2256442f88d281070ffc07580a700ae0c4c18786510c8a020c598892b17222e3c16c8b7902162e3428e81031395020e08c830f06260ffc07580a70ca219140418b8b12522e1c59782d916ee042c5c289c90a3a040e0eb855f0205020e3228651061e0c4c05380eb0106068449982d9124d020e1ff85fd0105125e39e886e87ff015c189830f07fe23bc0d08a9087ff067c1ff42d985b219da148c2911f462ada16cc79704c20b641a283bb1f350ffe1898057076b069c47c42d98c2611ac1da4291896612a454e42518bf23622075c0a701d60944148830f1532015c0d18acc84a30c3c05380eb04a22ce41488119171604fc02b8b91061e2ce42fe8753092e1ce42db865d0f0a16245cc425184a2015c053811901d60a4416c81a316c10b6689f86eb21ce3c5c09f81a317b10946082829081d70a4418786510c8a03ac16c819f0c2e0f442ac82b31cf60404085879704a10ed615684a285b303ac30b830f0c8a0f442ac82d91666217c4d842d98c8a185c1e8855901d6015c1da89b910be2d6a075c29100ae0c3c0758a7f034629e2075c2910c8a0fac02b830f01d62a840d18a8881d70b64148805702320c4c18780eb15260c3c189811900ae0a4416c80eb158e0ed60d1829081d704fc328863d0c8a0ffc07581a30bf22644186c3191fb103ae30b83d10ab217e454884a508962a3424a84bf0f4a217413080eb0e4218b432c836d055e14d41da86e306190ffe322813f0ca218f41ff8a91094e2a341ba84eb15e9129e2fc82610cee03ac1b6854b0ab22a5c225900f1dfa261c104885c87ff1914328863d07fe1e5c130867701d6014481243ff8bf2068c55b846506ea2d1a16cc29100ae046418782d903422e0a16cc19f052304641898291061e24a402b81a7129d0a46053805706260c3c328864b0c7a191414882d9123a23e44af83eb126e234c02e895903ae15c41f686f10d9e0a7410f42d9862619141878057014e18f43258651034e0a4648a88ef126624ac1598291120a23bc7e0892705ea0fa2148c8ef167a249c3cb82610cee014414883990e51069622485c6814f069416c80a70f390b661ff81a500ae0b642358b5b0ad216921ffc1a500ae0b640538b4b0bee12543d2878f0e3a40b46aa8b5a862f0d747cd42d9834a029c25a8cda856f071412e41a5834a015c18782b7033e2a4215bc1a1034b015c18988f9096a0c4c08c88f700ae23e4476830f034906be82990fa814f0c5c08c8313035e029c16c41af8626015c0d78317056e0c3c0d38a8c814f06bc1898057062e0adc25480a7061e041c0d2c1a511dd0ade16d8ab6835f06bc053805706260c3c15b847d17e6042c55888c90ade075c31242b7856e0c5e08086510f2d0ade18781af16f62ea44e341af820a06ba10bcf271ee208247a641af981204043288797014e04641898319035e129c34588cf042e13ac4a242178632314464287b90c5e085c51b41af814e015c18988d314ea25620d2c4eb1585029e08086510f2e029c0d285f719be2a02053c313034a015c30e80a707fe17ca053c313061e029c189891900ae1a020d2c313020219443cb8057034a1ad453e41a5894e) (ReplayFast.packedGroup 6 0x90c74e4b23820a23a258bc2bf217920de6a28836909f213c7f543538c82193c1a94b0f961a027a362c4e5021e1b148964b0d821e0e0c8964b0986ea2aa257fc4ad181d2b762fc8adc860311bc84f8385021e0c0257ac6b107160bfa576c375143b112c800499b838a2a9203dc07b00ee098a45dcfd70331027e45d809e812b0e3453a809492df103c20887b308d102460488064823f23e41a14055a2d201548c5811e928f1cb42d8409181c6024247cc02919d5096e12d8f4891cb451c47281728f2b1e54117473d86ee121a35dc6f50ec1178e26b896e8b07135c4a3446f88de1cf21eec6332042001421d8cbb0c6e18ec0cd85190c7a0a0c79e833f0d7602ec2f684a10bc60ccc176801707ba05141df87470a96160a255c33511f1129e27484a6854b182c152410b8956042a492c2b10566266a451c72d16cd1a2e2ce868a819b0c44451408d819a02323cac04915d91bf6235879700260d1437e461f89c224943ca451585362872085c10b0a2a30d430f4af38216407c86b4aef81c2099a550c4471d9e2a82576caa5013a02cc11c4aeb9d2a36641058e8694973cec79146259496189222bc04308ad2b9603d8077015e02e460240238042008c294444f889e1e9a369c0a90102098a1a0c3410da5292e14e8a4a87ab2f0c5ee83d517d52b86804836895bf166c1ea8cfa94970a645254add86ee44ca56dcedb025a372222bc45700c11d761ba875c95b340543d2495f815e0192496c44712591a962fc86a4887f10fc28c445d8d560d8429440f3805603cc07684a2879b0f341c9845c92670ffc741453d8a3a14f2392c4410e491f063e08af289f713ec49981a712bd24ce27d893295ab2ed45cf83d517551cee1bb873b08552b4609c812f1b51115e22b8518959b0f1428c441b9a5a106a561cf9d025e3ba2451c63311452afe05980b50b692a9671d825e8d6b15ec21c86b494df2bbc18c831b15c1278e5de89e289f7068427d47898c161e22536d0d104b9299e640835d10c50dbe31d86330c7200141b78a668d87161456143ef957e128a0bfcaa514d905f60be817f074e0eb47bd417f9bc60e7c6f0417d94de37920b7c17d02fe0fbc361816e958709a40a249f18a32144c072843108b5188e3118c228757082c7ad43a993e22862112c42304490e9656183a907620e941d58dfc8a4b33b4292802a917322e45758eb8959742c451f4ac99b2208246c94ac387522b0c1d3839f1c112b0e70083ad1f692afe05f9090957b009c1c649e98896111c4f443af818a0bac1a743a9875e0ea41d083a31c190ea670383a91f79278e5cf8449175d246666689e28c47188c10589189563014c1c542358cce08d2552caa51ba20e9c7ab4aa5875a0e7c6e74a9983e2246254bce0d025a3bda1d7cfb71f660ebc6ff46cf8d9e300c6e2820f1e3d1b3e7a186cf1e2129d6028838c94df2cdc7bf4a6d9ba63d641d18f5a94cf107432a4a65885e0b22343c687183d29766ee8e0f0b123812527d0cb04b91b363668a4f075e0e846f64a4f9be60e8c7c8481f8b3a207a4f8c9f107aa281a4e9c5f920d5274684382ec8913111c24446cd9f3237bc1d48f8c843f1b3410f49cf8bf6124c27683750a5a174c6ab484b90963b324d8c4dd115a0eec13049718ab61474075448986e2041c1db90db091125be236894706be0c824b3c9bf097a42324b1c6e90e8609fc86843fb87ea0fec733415b9e2e056c89f495d8eae1cdc29685d3090d253e03d807704c925360c68c80928f11b48088caa9277206c6664931a0a21fa40bc492f92de1f3c0e98a1e858f0b1c374492d88962eea495c107021223c21dac19f0769249e493819f1a4e2e32434c30f20e9060e305818290470e74434472f8a4e1cba0a6c02702991ece31d882283ab01c40ea45a78c7a18e4117c267045e0992152c5a7054919ce2b687b2830715b433940ad830602b2434c3af10d110962fe8424924f24b40d389589107206c441492589c21c340778e8e92471904322825e923f25d414d89c6923b042c78346098c12181c5904919a25639e23d8c10b1819187630e87b08adf16542b747998c021e622abc4bd0aad2456025804f02f111a6270866908d11aee1a686bb0a250d0605980c108b90cee19d83408dfb1bf4088491388d612c2045c08b0009241653f83191521240e09182f08dfb186c37e48f9833e43fa473c61b08d6225a46dcdf102663aba464c3d51aa5231e33690a091770df484f48b7a176002a0a5c4730295229e6eb898e912f18042fa863b06a1022e63a808a9113004c0154885815221ee02b82648bdf13942f7866106a117ce12f85f304c5218e0ef838b1901210622885189037187476c861d0fe70e54134471587da1c5451b47e5821a00aa3eec32b0185149623a852486130c7c67484eb027e0c223dcc4dd0a251ede27984368f4f137c28c478d85f20a2a3b7c3130ad30264273817485ef15a43d88bb115fe2d0c2fc82f7127617345d5878d0e710bde13485690f622ec457f82f7154e2d0c3b78bab0f1a1bac3d3478d863e3f24873903909d21ee4887476f968617e418f860d1c8e2ebc3cd8c81020228bc1b687c909d2412217bc7b116e20cb45a18aff063e0bdc7c58d230af61edc2b4846b0c2e1ec45538bb1110a18043cd81df19020404086878d19520db464682c103761dbc52747b98276))) (q (q (ReplayFast.packedGroup 6 0x260c4b581d913511f1606a8f288ecf26bc592475188de22220a4c59d09ce16540a442638e5a098a264c107020a29aa115c1750992037c1154713a0a20992374c04901de059408841778396139c189809902ee1d0a36dc4df1a1d19b66fa820f1ee9189655b8bc9010627d2266c42d16c1087e0eb829d219e087a253c93b054e078c31280d505fa3c6a210c809117508fe25384211de107d62d19102813f1b6c1dd86770cce1f5433d86450c6e19042ff849f093212841de839506ba10ec27491170cda40fc04f81f5038a0bd47a282f11a6a066c65d90a50ece32c434d823f12fa13344bd466d8db60eec33b87d50c6e17fc24f839506ba3dac015866d21111b6e25086c7877a119a115c41304562132356c42f077e404a344c42f2281047e5f8811e8c0f181c74981351e99181e3038dcd0d122082348d0610dbd1a263488f4101c21a22348c6911e9616f42df8f511e9e151455f469181c61a266e6860782723d322c4c5f90e7115a663d8c790ca5052628f80990f8a11040a4444d8e26395a142c1d108f508861228c3d0db5074e14c81d30ada11320bbc17704421d4202ac569050a01522b4c6e910a216c22b1c92b126a041454e455d919e04144c6443d875a1a42177cf4505dd0ffe6838fca87232fa41c88ad683cb0c6404c81e50e261bb4380913f1a1243520f2ca37052a15a4374813b03c90ea62fd86ac8723020c50b436f8bfa2fbc2ea8e7a84f7444c48a825b1672079a12dc25b03c5053e4138cd1029d07d627286010cee184c23583910f2e18dc0e08b0d0fc906c62fc8b308353181c344855c83030ffc499416f80361b1a06ad11b01aa44647018a3081ab284c88c8a62801324ec1d44003887a1f3c00e836f01aa002400140d5803a0dbc3e78181045209ec02c802903d2206400281f5216210a40d48a3f01aa06c42c4905502de08ec2b14819879e000a3e7c633005228ec370d02100090dbe8288065016a038c831836e89e720b489f440389c218cc37084f30fb2100c287469593e21722341c4e5115d19760eb8b7c8aaf27ac5088a091cda280224dc65d093512ae2fc85fd1545126e4e68299148d005e00b895e883f218451c40438c82107a01dc03b1f0e04d475587e9078619ea01dc03b00860e5421640af975a069c5b74043815e02ec2ac803b0c2202a41e886430c8a1994333849b018a1fa402184ab05ea07f404f8264895702bc2ac803b0c220f4432280a90cca199c24d80c5104202d4059864302ea03bc02180bb0b66155a24dc6a3050f15b449340af807614dc05480af0af22e943f48069173e038416f8287093604d45cc8d3b1cc2001c795449b98ca000475180071d0d0a1e7a981351d2902be01d8537015235047318f2d015e3de40038f551f5e2e7409782df1dd902be89e8b52800f06b40038209226902064d48fc1140100ee01d80a9010218540578069104203141e183d0815f020401d80b5015d09965a7817883df198c0d381e1925e1f3c54981d1148d02be30a80af07a20f0c4598066815f02a43218645018a05d43f480ef077a396c8784081807602a4040913d05ea02b633380d281032e7c37a80c8807702a401d8665015a0204022842d00c202bc05980b10d062102056c03b115a00ec33281930a3213740568115173d02b633281930a32135426e850d0a2202a46568d05165602b482181e10b5e3cac09a8e8683c31944326826504ce09fc65b40ad8c4e17fc05486c10936006403080b301c229b40f7403b815200ec1798667015a07845cf86f50d822cac33b8559032639f4486895b050e3bfa0f0c66705e6009400c806101c20d3c18781e103dd0b662d781a10cc507be0548b9f0dea2cac2d78ad11e5502b601d8667022a44f41a7865105b100ee17a86150076010c41090f5022202cc01280f1103100ee17a84ab0d4602a45cf82df171e064c07f803b1d6a3acc7588507073e0f0c49b403b826a39847a9805903de058403781351f523e9c01d8695015a12847d64b8f8aca2d4e7d781351d6d12ae87f84ab03422e3a49bcb53126d238e5d388e31d692e9e09a81391b312e9603480670fd202c400c8127173f2e7c094812f1d692e7e73981351dd52e767d78139026a04bc6fc8eb721f23bb242dc6450c820a9c8ab885b04c92e6609a8f769723294c6b88ab89703014c026822e8f0b2cbc3c2407d80ee01f420c46d78dae0e925bec29d0e292de62fe81d1192526be0e989ae96ef0cb40024b738bfa324a5b8ccd119452db627984d5191d28163558a0495a304bc09a81391dae3a1c87c8dc08807100c836446788ce42ca1f8cad107e11c1e38386ce96d703048b84b6983263a7a55ec01915792d860548aef00d12d76885806896a706840cf8b6c969f41e4878406380c2018c82c82e8969715f476c81448ecf1d9c65882628cbb0a7414d897a87ab0f5432e4b478626165404c84e7160d21be275903710dd136631984d90e912d162d1860b08c313a42304b178c362c5a41fc83f01852d0e2b285a316851c961b6872496872d247c94b3d834e2a4a59cd0951f9d2cde2758ba6966b17f44c94b318bf617f455c4b2f83ae074c5104b2d83ae450a0a4cc2f029233ea594cd570ba61eb2513cde9145922de0cc81d7116d229e4538dd703a6289a20dc41b08b122de0cc81d912fd0b9e30a85ff116e0b9a1ffc00107fe) (ReplayFast.packedGroup 6 0x1a0c1c38311153611e402e84ad06ea37fc3f4819305aa0b3c50e82448493199c1f5861307a20c4482185ff09ce24c41248a2f209a100c16784f72122187c2f5841311bd092633383eb0622139c49881990bfe032c20482910b361fe40f1846f00ba112c6e28249165911be6998a20881302140cc851f2086199c610861307a20fac2ac8e5b08d6317c2f7836d0a5a15143aa8fc9081212cc5348a7b0b3a12aa204c46f2086021433385ff18420c0418884e71262166c3fc88df091607142048f3314ba01743c244798d062aa21d7c3eb07e60dcc3418459070e3eca16ac9310c9a133202ac0550a6e0b4e33381438c2621d202ac14305a6015482182d50ab20ebc51a84790de2161c4ef8a6088f3410c42882d5146a344452943ed8c1e134429f43af8a3a075c395812b0ebe18ac1f68a3285ab17f45a142a586220cfc0bc80c90e5a148212ec2671146097202ac0550453199c098c3c30ced015604282d310a2189c2ac814300aa04ac38f831f169a1c7c18a821d056217f408485a303e2183c29b90430bfe16b42308229054a052c0a68473024e43846ec8f6102623b72152c5a303e2183c16a8523054a11e424784bb17aa0ebc5dc42d597c22f045ed84a9089221ba10ec6670bfe1fe426c86e080ab217c2d1904310b2199c2ff821d16061fe402a8228843b182c821846116323b346d3877a825707c4158860f0a3a075c39587550ebe1bdc2ee862b05aa08740958d148cbf021419f86cf2226290483f84668b3718ec49881f88287050c0cc42cf8622410c270904d02e6064c37a8466828714dc42086670c260f442ac8085208616b42cd884b062a0cfc430865f03e2050c3b4812f059d197e821860b0cbe19cc53848619ec23e0c0f8820921ba29c2425c66701a60a5430983d10b36156442548518776396a425c52311192106821828d198202b240fd11314811f967448e8d073e3a2a3e4c40f08b11f063e789dc8f5b0ddc7ea873c8d7b1af41c847778bf22cd23b0c59d08c11c463888ac9042a083c74043c7878e04c4318475d85320a7452447399caa25e239ac13919051ade5ef895915322c6234acc5f140a1e822afcb011632157c57c86950d6d1ca607f87e90f411ade1b99017201d0b0e25f86a50c560b0a35ac10907511a560eb89a68abf032c6688b1f0cce269c1f581d71636157c58e8c1f0ebe18ac33ec3ed06bd17de42f80ca8b5328d46688a388b27020c01d458f91e640fc478455d9a422f0c5ee88c917d512ae18f8f02892f12cc256862489231574083810911850c96646832489131f243d244358f2e190c1f44429892e305a190c66506410ffe31983fe8603139418043f986ca10d48d5867c87eb16b435a43e18cd221021d7c56510950cce18883ae861f12b424442f386ee0ea211ac615177e13744058c8107c21ca2115c465007608ac256813b0eed05de334860119024444145896f05f226c453340c78566236473d8739069604042ae90e702ed00ee06389c300760c644d940c7818e410c0ad40c7818e267a0c2c66709c21a5208dc46509223d9a063c98905620c3c73d87a90202327c4eb403b80760bcc4ed815b2086069c4e1403b93120bcc4ed830f133e00ec06389d702120fd44ec84db0ec21f044d940c785e6276c4c4899f0562056c309830f09ca11ac251811b0dea16a43b08184807726244cf803b13ae0424274898918da40e201dc3330076262417989db02b60c3c2728261034e0d747cd89c3046a26cc0638cba866700ec0cd80c106650fd639a887086730d1c069403b82b600ec25083f085e70c3c0ad87470672270c179899f0c1a413422088ad0ab2207c4f0433982b60c3c45684e116d20ce41fa88e286730cd40ad874705ea0b7419c83f58202262418784e102b6199428984e91fed0f8627a842f0bed0ce60ad88ad061e13845b48466800718cc0018f5e861f0c3c465819f13850c3e0ad9043133e26244aa88ca830b13ac4ec415b84d22462057c0af16de056c57d893b20862ec20adc0af16de18745d8866702b613a418783e1061e0ce449c84e502b613a45518cab168204ec18f901903090f8659b87b917590ce64aa8aa2861f2a8c3d48ba282b712ac5a09045150902be0ad8335015d056e55184ab0f4a12fc38e862d16820acc18c815b20f644fc5718939027604041f08a4c84fb0a743f2410b82161892124c5710eb9032e0cc824504920c3c563851f0196167413e84ed0b161a143a0876d0b2a1a2c555427d958e17e42494249932209240cc859d152209f4482833884fb4264548424593220914124c56d158d09162038a2913220a640cc85c30ef61d5c78a8ac6830f20f460083f50f59057e2358b0e819715b44c8403d83b2147c159822307da339457886f10dd600f4074858b21ce0924122858f0b261adc065815f07f209f4214818721991f0609d81848d7f2dac35f47af8ada075c6a28534858f0b1c455836d02021eba236c571081b017410f435f96b629fc04189b8864b1b2c3ab877b0eaa3f242d18b05185a22fc64b83250b850c8633387c0818f180426b863306760c543e8810108da09dc0c2813b19560c84747835f0819022617e89d0805f031c044802e909b03541a5482d8106281a3b3c767147120668498dc2901f249473d4461a09a28bc22084608fcb203c42e44799afa438c23c47cf9436)) (q (ReplayFast.packedGroup 6 0x199c30883d10bfe11ac156863b01bb409c2a440598cce18441e88579208617fc080882718be1e843cb846b0d56441c31d82c10a9100fe16980030cce410c33b80590d72047c0b786790786080c06e904305a6184c333867700b211ac08f83bb04c200fc095413183ae0744528403f8dea00fc25140dd809203745e2870682570b4c02c86b90cce19dc8218003023e0eec443834507260f5c0b78203077e0f0c33c89b1073a04c4095863102723cd41fd8f308257000c169839d0cce016482189b10d72047c33b83c307760efc0b78203110e0d141c983d7026219e42358559028204ec2c78907127e04ac4a041419afe04e4729413b82ba36c409c8ef8826311ac09d8141034204c20a0c0cb03ae2eea09dc631041604e47ac83fb1eb504c62c781d7127d047e333867702330eec3d0407f9b2204e4746405985a6199c33b83c3208604c400181150232184c2ff815721ee01640f187112326049c012802708ee03dc1b440598bfe0214821861302620464001811502ae43dc37a866705a619dc2ac8057023e0a5419f814d0282073403f8aeb04ea05b402c817d02760c0c73f81391b1d01660bf8059063e020c5904059a27e1bac87384ef0de6167c7e486f10d0a0acc02c81f116262c2c48785a3117e0c8c3ad85c50a0a04fc0ce8224829b410c08a85ff0c26055c87b814d02da05f40bfc17f1e0e2ba20bfc1f102062b9a0bed06f1505053604290430cce045402b811f067e17fc309815721ee1bd40d8814d02da05f40bf81f114e105fe0be81f111d6308c1058ad882db05b46c9417d91fa3b84539414d822a410c33385ff0c26055c87b86770106053208fc34f023e41fa0a6c6f5022a05346c98c2312c207c4487414d8dea04541df814c82db04e474d414d8942144435b813918b104c600181150262119a09dcd9504163a0a098c66702620b4a08fc0252226080c38841198cce19dc2ac80032086040408c87a1099e0334413812b2086033409d811f066d04ee476811f863e1c7a08cc2d30cce0eec33b40cd8992242408488ea803b007459d40c988d61e8418b84a2815b3a340978e6e812b0d1408a839b1f3611ac1f7401d803200748568126811705bc02880f280ab3a6474d839f1d2d000e02a80852086022c0568003012a0cfc06489470edd032604283110c26199c1e883eb09ce24c419f88e503c6152c38340958cce184c1e88003043a02140f19043062230841cb83eb09ce24c42ff80d3052a464c0da80c9024e42ac46f80cd003604ec04a8e5b022e1a640a089970392046204ac613072e0fac273893107a215642ff809508d61e6425182af023d04ee2738fcf082a2d9a08fc13b0552100c08c836d06c6317c08087af015e0b1437886eb0d0a439c2e3844b163243cc1af411990aa119a066c1b50c260e5c85591930bfe0f4427380c906023f3c160854908e62ff2064c02708ee215c85585488007199c30983d107d60c4482185ff0d060e1c36a811f0192009400c814d2226019c8108541019a000c06981850a4a0a5442b824902d9033600c8025010a184c2ff866707a215040a6902107d6019c889833f216228fc84484668193047c33383eb0d060e1c18880850bfe032419f811902fa05fc0f18597019a408485b8fcf02da41443f4833282ff199c1f580c9023e0214188868320860b540bf8fc508cd05fe19f8311054a290412e417d8d060c440be4119810a032419f86670c260f441f58683070e0c440eb80af023205f62708a2f16da0aa47e7411988b2046482887e905d504660be854b041205fa064c66707d6184c1e880d3030a0a54124866707d6061419c811f0d060e1c12080c909b640840b640c98482410c18886670c260f441f58683023e0ce40698003030a032436a88df0b2e0a54333861307a215641cc85452196065408c42418cce0fac341811f0672290423340c9852a0e1c7e784db204209240b68a41019105b622c846717f205b4120411f8cce0c4404285ff048a094c08f80d284a7239483f863b0349047e04290430dea0914333861307a20fac2ac85ff052a0cfc0018185034a049c3609169093a092408c811f0193094c06442498bfa15640eb80af125a217208ccf39026a04e408c42458cce184c2a083d08483125c1e38b7f1735069607b8cec815b015404580ad05a5050e27380e781520992056c6670c260f442ac904310a2217c59087a9179d022e333861307a217fc056884102862b3c07381991506074c51687f909b2188404c90210115039e05690430cce184c1e8814310a22aec5678845155e0ddc07384a90196138451782cf159a115c27b90910e69039e1bb86670c260f4442880ad108215641888d750ef6039c32f81f9034a032c2708a2f209a343c2e484f708a20a842cb41a58a5e0692073c0ff079641347d98449019502b633383eb062202b4057805d048a139c498824101ce4134703844b0195090682184ad09662ae40bb80ca81cf021418884e7126202bc02e86670bfe166c3fc88df03c628ac2098dc50532362c6f2824101ce09fc6ee42458c260f441f580af0d062ab41c38ab9088e12b41b88dff03263eca056c66707d60c4482185ff04921a0c12283af09c228bc82684f504f613dc22d80e501be02b4583825d0b2d0ebe1f58683070e11641488aa1075e14c47d942458cce184c1e883eb0492) (ReplayFast.packedGroup 6 0x13dc0c990910bd611a412d85972196172412e80df0d1100f603f9043007901fe821866700b2184c1e88625134640a416740598c260f4442886828097003c00086670c260f442ac80032086012c02c8e5b18be0db40808177141228343cf835e80b3199c30983d10ab2410c2ff8625134627dc4fd8a2f05623fbc27b8b4712e9012e27383110cce184c1e88559208617fc23e8109007a28bc82684d308060b3c32b827b0e2613a427b8441007642445a384ad0bd62fe423487cf0456183438c88a717b500f63d489a6801f0004333861307a215640019043007a214400789251e1e27dc4fd89b51ae6031c4ba400f8cce184c1e8885107d6156400784a913ca11244fc85fd0cdd003e333861307a2410c428800f089227943d489a0801f199c82183eb0096042400789ab141e27b415883771819003e30990430d3e13a400784db0d7610da007c109001e25c4040400f801e2682025c6670c260f4442883eb0bfa156401fc66f13f100f6001803f007a00ec25984ff0d060e1c18389e5088a11647d9403d807e0c44001803b0966166c0008667208617fc27387f9101e04043cb87ff13f627dc40089b5007a25d201fc0030002410c084880e801f3f044f340018006003c82186670c260f44000898b007e032c4c185590892012c4ca8789063e2612025c98b075e264a01fc0010622410c4c186670c260f442ac85ff09c228bc82682cf16da195c27484f7032604040bb898f21221834230898d0bd6168c234899507d608aa007c0030002410c4c186670c260f442ac8199001e18343b0400f8bfe199c00089850196066427383110c260f442ac8993001e26541f5803b1262112c25981f90ff2237c4b4822313a6263472d846b0f9208dc7b7400f9326032c0cc861307a217fc29b857f10a226340a184a908aa07e43fc89688003410c333861307a21564461800107d626544c9851d001e2634248803f1316134c095403f81d61cec25484650196263c3db86f502a5003e00086670c260f441f5899513621ae4065898b08921ae44c589930a3a15641dd8887131e2b7c0cc40018002230c333861307a2410c2ff800f068a025433c80f70255003e01d88c3001e00fc4c68491095a3b0c0258667089601563d380ca809700ec223898a807f1e6c095400f801e012c248400f801e199c30983d108820db401d8559132600fc4c6804b98be1e6c22c403f895a257439083b2801f00ec3d0898d092212b475e837513250006333861307a2410c114819301fe02a402d88c30ab200ec1a380690fd2019c2168729016602c400d8019131a12440ff8127095a0c3c00080ad00aa3aa475e81ad06ea18d2001c667208617fc001803f0c220f442bc83970136016400790c120a201a43f480670e5205ec05880b5003600642a0804b01960a4403f9063011b42ac15c407f88e603f409d811315da23d2025c069016a05ec33383d10e5210b43f4905121820d1c2ff8b690a221e9c2868b6d0c9a19441eb84cd069e12642fa85e70332012c45c81811445012e69988dc801f199c30883d10a82016408f81410f36021403f86672086033402585f90bfe119c37a8153011a003c0d281270d8241fc8c984cb069d02360fc84ad011a23d203fc04b00ba047c03f408d956a173453e407f8cce18441e88545080e367a025c11f02821e6c02c86670c220f442bc85ff0ac6055c025808d165e01fa046c6670c220f442bc811f02821e6c2b181570a82119c007c6670c220f442bc90430bfe069409386c1016202fc007851080971e6c54e84ff0ab2072c0f180570096118c2ef87ad1535012e0f1823b039640240f3802d009600040cc90e90b3a02343434141823e184433383d10af2032c0a085450a96057409d80ca82bb410c02e84b31b3a374c34a865f019a0b342508272829b049c23341418196047c333861107a215e41cc854b08ce12840a0805d09661b3c70582c90a0a381a0a0c6670c220f44065857902770684478411fa08618441cb866707a215e42ff86790732152c2a0811f01ee032c09d88f114d22a7c1848a7a8277032c02e84b30d9e0b242258e0681ef15040a0811480b3410c30883970cce0f442bc85ff015e23ec07b8059022a19e42a0813b0966032c0a0c7b903be03c209dc1150bfe07e4844811103be04ae0d080ca80b3410c333861107a215e407b80af00ba04ac02c8d9c825712cc25680cb0f362ae207bc0af068e430403487e900ce10b4394817b0166006c4138ab90fca07fc256805504123aa204dc03f0cce18441e885790006410c04180af00b2026c1a390c100d21fa4033842d02f602cc00d87e503fe01541048ea91d4a0e7c753409b8cce18441e88579015e0e5c2ff809b0a8203dc23584a308ce19e408f805d01e2014402481df0be243ac22c8631177624b42598e0681e305bc1cc846b022203c484483f907ba2b2c855411f8c66422417240f781360454233409b80b2199c30883d10af202bc82185ff0dea047c08a815701ee04ac26f874903c61e9c28986c10032069404d85430c4601742d78d908257410c333861107a2016408f811501ee15e42ff811502ae045437a80af0a8212840d28b11024e1694095849718b104ae3128b1917aa125c21440f78af202bc07b8459125a01746cd40f782ae0e5c2bc84a10bfe1444738812708ee03dc356411f80b2)))) (q (q (q (ReplayFast.packedGroup 6 0x47c07e80570136007c30d82f10276025c4058529073211ac300854900ae253c015810d01de320404f807f074a02bc0a0893b154a160c5da8ad51c89050623585f080ff11642d28a6500fd04ee07e8097023e202c09585270a0504ae04b811f0c3618041b3411f80ae026c04f86c2803f015c4a7809708d623841ae843b1f360e2c00f86370c660f74855825f051232ec0cd844e803f11ac300880b12ce198400f40fd80ae253c04b861b08d6180409180fd00a2026c07b8361071600ac0e2874301e503de319902101ed03f623580fd0c7609da07ece5b0c36015c23586010be20326064879481ef02ac83f800481e3071443d40c78b0a027e078879708d6004c063861b01e6027c31b83d101ee02643d940f7877622ba04fc09708d6180430d80c701e2004c3cb80f306c2000488b8ae5213e07143a18dc3013e19041dd83d0813f015c078860101ee11ac30d8797222e031c009809701e60d840008ae5213e07143a18dc31016070c08689670202343c329825f10f618a489e83410dd2178c04f80fd0237032c08cc79d06bd03f611f820d0eee155c25f855b0c5626f489f899481ef025c30d8601018e0d84405879708d6004c02b80f3021a00041f480890e4e19040de81c503860bbc12f85e50506049419840f3803e0442078c0c7012e186c02b846b0c021934321863b09c61394246880b06c203ac3a683eb17022bd2075c52915c2032600d899a818f025c02b846b04c2396c2f887a10c9a18ec405816f056a1e5204bc097018e0afc15e846b019221543d04097818e0afc15e84e30b2a42fc04b8c9d005604441b2851681bb15741c840c781ba0af415f80c706ba00aa063c2bd057e037402b86d50222031c3cb40dd857a032404bc05708d6165404b8427009e08ba066c5850d99032602b846b002619342728b810f420f6c3ca40c78c9a079c4a740ad802219aa04dd05115de019204ac37d0f41023649d834713c6116470481331d89022601586d50221021606583b5034223ba040c93b09f5009e00f81230d8d007e23b8123057e007c012861b004e0e541de83bb010212c445680850cd204541c0848d087e444c1f0893b06520bc412a80d51db22b6a042c02707760204456839502460afc012861b01121e8a040c02702460eec1de83950102249c351856d0005020609180011db2000a013d113004e006400f80250c36019c53a910701e610ec04086390c7a0f7485591ab216217cc63b408182460afc300847709c61bf42a4801900ce000c134823500020a1c01d856b141223540d189cc80072a5c097800280ff165413385f3012628f202ccc6118c6194a025c00105f100fe2d68292801f139c3f4801d001e40fa00ec0e70229003e0548b5108e205d2001c1391b5d00060018001001e410c02588c505620074333861307a200fc62f84911cf5012e00e90430cce184c1e8803f18be12442ac804b00b201fc4fc89a313ee305c37886eb09da02040ee89748103317c82189a3056227dc4fc851d10021ffc1f986670c260f442ac84d913e610941f681f30afe0e741bc81db106d01fe02c804b003a410c333861307a200fc62f849100fe136404089a9140210a47e084ad1412134c01d4081803a136482183750076134c3d489a508ca269c254835480ff410c03f87a90f8226aa02cc04b2086199c1f5803b00b20dd403fc7a913510166333801d2086184c1e8803f18be0162025c04b003a410c333861307a200fc62f84910ab23af4635807f07d600ec256849713ee137c646874912e901fe82186670c260f4400e803f18be12441d48c5f0109012e00e90430cce184c1e8803f18be12442ac836d01fe055c025807f011a0204042c9f9134627dc60b86e30de102060408084811b0f9436840859402269464682b112ee1ec402b859509521b6c4ff408188ca2bcc4d485cb135901fe2fe88c5119e235446b82b10c1e147464688c109b2046c468404b803a410c04286670c260f4401f8c5f07d60e5c1c6801b157a03fc2ff83990a82119c24e907f011900fe30985ff068a04540b7846b0d7217c41c287290d3a02545e2854101e2128a00ed04300960204025801d0cce184c1e8904300fe02b4309866707a2012c00e84b300760fac25485fd0ab200fc259803b00fe1e841e483c50272366a03fc4b300760464248401d809613fc333861307a217fc00e83eb00761164225807f0e52381c04d81331d85026e22c807f08d6356c08080dc803b012c821809b003902b62248f071341026e22488cd12aa268200ec04b0cce184c1e89043013602b4063801d09220e1c1838ebc818f410c309866707a2012c1df809a815b0efc04a409b8c2601fc00e8119010304040d08f071189007604a87a10192441c355801c80ff04542488ec28097012c821807f11a625542af407fa08601fc4d8805880ff410c533805989223c1c4d1404b80b211f408a81090cce184c1e88559208601fc025803a80ff042433383eb00fe0bcc4d4407f923a1ef43df88d511ae0ddc19240598cce184c1e88559208623344d089eb21ae1bc437586f309da16ac02c83eb13da1474633841708fe109202cc47d00760c1c57f404b895a11f422383711d863af40c98e710712053201ec42b0ba61cf2007c0010006003c02590430cce0164188861307a217fc01e84e1105e28bc82682cf0cae) (ReplayFast.packedGroup 6 0x3e12024c00916ee00ac2ca805709ba180420c850b1276137401585950832320400780090df2144c65e863716ae00ac2ca800f001211ac3008751065a2bdc1fa8617201203c2015c02b001e22540088c81010100ae3cd8081002300ac2728057002205ca015c057001e1394008846b0d8a012401f800900560bec49d832d15ee3e1c09c8dea805711ac429835d08d6015c00886c5021a0024026802b10a6003c3b786aa809b11ac05b883b105e2d5c12786171fa1012603280db02e900fe007800908d61804000803f0c6e17b4196867707f2001201fce5b09ca1e5c004846b0c260d74086805700221b14007860100461f540448343038a1d0c40c401189ca11ac3008079193e043c08681650022184c72d87b306ba008c01583430c8203c2008cc9f021a043c03c800f001211ac300803f0092185c25e80111fe202ac15582c10376258c17b8787009a0332008c0570012327c0b2803f0092004449d832d00c22bdc691406180f2327c087810d097a185c0b2800908d6180415582c103760ada008c01106a6098a026cc81007e327c0b2810d09ca003c00480570b4a11640268fcb0b6215bc39680ac809b039422c85950835012601f8009001e1bd42bd8439158500fe00482f88047015c2b7800f115d005e17c8f98801f0e5400b836d0046003c66886bc801f008c35c8009001e00fc3e8806307a900fe01f8023002e0e0c004804905460be42be8ed900c23e7409c8df28093012400780230d72013403b83d4809b00fc011801707060df435c800900ae178c5c486e9009a0be41a940778012018e3048882809b45241334049802e008c00786b907060df408880ef0b0624ec1ea400f802e00fc1c1800f0c021e6c26e86690a26012408886b3093e4222024c03f004600243c6403f8046005c35c803f009224ec0c680dc8093008c6688048807f00fc668803f0046012600b836d0d7900fe011800908d600fc5698b25056239ec08081052076259201fc027007e182458c8bdf056215846488101020a40ec4ac403f8c1212d469e4027967a032a011c0170012000400fc61307760bd412640178f42005c72d8678802f09843218009002e0b5c72d8c810102005e00b86b9072a1e846408001054615f441083cc802f015c130864d1cb61ae43d086430012099c385809d016242444a1801700021c6a00bc2d705f5003e00486b90c6618ec1308e4b000a0cb40008395077a2d2a004c46b0c36025c04f8009001e1ae400b837d003e17a431988971fd600141ca86330c36417401184a305da10ec0cd86791fc613f482682fc8047014c30d812301ee0b74031401f8012180404b800f002e186c235876a802f09843d08e5b0c76202c1ca86b2801f1804235861b012e0024007809f002e10e42c0842d0289005e47c8ae0801f11ac04b8601001e26fc004801709c62ac4004801709ca19e43d04017801e180430d800908d640246d581e6801f18ec2358397073209dc855846b001218ec6d5863900ae0e2c007801700fa01ec36e80aa801f11ac004863b1b560e2c8558633003e32ec23585e9012e186c02b88970946022c091800f01ed007e23580090c7636ac31b84b10f36113c0798283051216c2004c0970c3611ac300801f0012008403b80230b4e17d2004c01f0012012472d837d08d62c34013810d007e027c30d86010056013459381c105fa18e444280aa809b11ac0048049161a396c1be8027021a00ac00f803f0d72027c04b861b00ae180403f84a3144a0eec1c983b9077a34d402681c505fa397c44586a91962097c1fe8ed9047e2ecc506407f807e027c04b861b0942419a026c0f7000a42bc41040498012009c235804904ee004c07940498012009c35c861b00ae11ac300864d0c760322013c6b9012e186c02b846b0c021e5c04a87a111ce40ec326863b0706009c4a7879901d500fe00486b9012e186c02b846b0c02007c024880b007e1e5c04a903b0c9a03aa01fc01f012e0124405802300121ae430d846b0c021acc272815f038a00fc0a5836b04021c2427c8a4e807f11ac300861b0092007c04b880b00460024359815f0386396c27288c70d72213c01f82f111c23f8c19590b707264134050403f8c02012430d8009012e11ac00f880b00461acc0af81c50386139409288ff10d20e4c86580c3065200fa024c0090d72025c30d805708d618e431b85e90c6618ec4a7889704ee004c72580f3000a0434047832b065220fc7e8882101ed007e1ca8009813e025c2358601003e1e6c02480c7009a3274137870f0c9a18ec30d884f1276015c266835708b209a44f1808d1f721a6c004404d8092027c04b846b0c02430402686c306ad013602480c700fe430429b809f00ae025c00f8d210f36186c2358601072e01342718595084e253c07e80ab162e32a207ec0570b2a253c30d86c30676240c654404d92760e2c026845904d2278c0468f5d1e6e3e040038e6a80ff007c3cd809f00fe1394040407f88d6007c1a84049813e160400f846b0d62007c04f843900fe012204dc93b13c501fe02b846b0c7218ec0a2826f008e026a024c01f012e186c02b846b0c02202c22e912d04de19341b380ea803f1804235861b012e007c31c85950c9a0d9c6e18276803f015c00f801b009208ba00fc0970c3611ac300811f101604ac00f81c106ae14a200fc12b012e)) (q (ReplayFast.packedGroup 6 0x1643008137103e3172017c059015e06e40f3804f005e304462e81371a2d00be01780af0372079c02780ad014a01b4029821b041e339c62b8cef026e16f42a28d6e80a701b401780ad014a00d660e8c0b018602da017c0af224a01b40dc81e700a6013c01681e3047602b406d80cd0c8e192420e8601006a310c6a38c6f060e0e740b0802e806b16fc2de80351a9615146a64035806a1a3c34b86df1892151462540db80b2344c6088c3b1a1a1a4401a40af815a016401980db015e346a06dc059006632fc0528cdd035a304403680d10bfe033c05685370b0a0e742a8868d215207dc2a29138806702b40368033019b30742df80b78b7a30942a28c28806702b4052806d0066339c2df85bd19de15146784033815a17fc05280cf016e00cc29b806d226e42a4346824b073a15cc2c28d61019a00d444d8d4a816f01b466585bf0b7a02dc66940cf819e036c603820f1971036e10a8722819f01646088cbf0416337205bc54519a902b603685ff1db215f46b080591a3616f42d68d76814b01b402c864b0bfe191c0f680a50afa3b645938c251a36358405680b719a6097c10a80d512fa25ec2de81a8816f01643258647036e02da056c23b03c6016468d8cd3047a340a052c0ad014a01b42a585531ac216f46bb40ad80b2304409c8d16814b0164052806d1a2616e42a98d1e814b01b42dd85bf0aa63592036c06d072a0292036c0ad00d902967be806d80da02941df8d6c814b04e405240cd99a6016432585ff0c8e099c064c93b01a902962ff8c25014a15f2036c5ff0b0a30940368d6c814b02942ff914a814b30946b6839500db1924325863f0c8e00ec03680a500a2031e09a8568818701641098211182102de2f981e2815b17fc13440a58c020ee41b1406d87620e9c6a5405980b202942ff8f4680b3016405286490c7e17fc30083950942144c5d080af1ad901660368059015a02942ed85e105da0cfc30c406d814a152c02c806d05be02dc64c86490c9618fc323812d0252309489e8568816f17fc3f980a480db02942ff87f31a5d016602c81e30bfe180417c8cc301aa33445c884af1a510166324864b0bfe180402c82f9003a227202cc06d017e17fc17c8c150c92192c31f8647026604b402c9091191501b605682a3054201b4325863f0bfe0be460a834d0d9204b464540af8bfe1fca056c0a50bfe0e542c2826905fa34ba052c5ff0afa17fc76c80ad0bfe16b40528d76815b206c2d68d770b46206c2d68d7719a2029e2ce8be6812f035462940058b46182c3d29031219e300435086750ef6063c29e85c304f2001201dc03b015e025c2fc80a715120c3453d40a78b2602ba050c51f030d025e0008096813f3b3c06540978c3a2a9c04b80ae813b0c4c0f240978106056a04ac0cb02162562049c9e90075023e0f187c4811b198c33e80ca81172dec4e380831519022673d85d70ee1021e3009009027a40ac17f4005800a41c203fc49d1abd01ee0ef80f280ef15341b98b0880eb069c52a407396d21944266407187d2000417a406f9f2a3da45224065956a018e4f98083178d01065598901010e28c2002c0050c0a0014668804118322012020c78f0f560012011c1150c024452002c077000a008c020810510650106002807100de058c03b80230f1620ca011c19f000b00143e3800500ee1f4c2fe802301161f0a011c04100c6008c03b819f10fd018e031866500ca01c403a807300f61dcc2db807f098e019403a8073184e226203dc0630cca019403a807300f61e4c03fc07100ea227c39984c5112213a43dc407b80ea01cc39f87930b1222c2011c041000a01d403987df00461d142c587930fcd008e031866500ca00143ed807b00e201d439987d709ba008a020c00500821f9c00280650fb601d40c440798bf212fa032c00500ea01cc03c80410fce01940444041834601dc020407980f201fa044c00500ee01c403987cd06161f4a03cc07500e61e4c3ba862d000a01c403c830b033e1f3203cc07700f101fe0318603115100fe2fd84be800b018c03b8005007e0224046807e811300fc40b886500e201cc044408d80e201cc0d3835f06161c042268802811320cc67281d10fed01fe41281a7102d01f63128109019500fe01f81b10fda01c403988770ea6066203cc86509de20ca020c07100e621943a98832800b0104189807d00ea01bc03986330ffa001461c807f188100163fe90950c66026488490b10472001406086548083199403a806f00e601043fe9123187233f437380a70981010603b838f011201e4845904f0082059c0468467079622b2046c7d911fd0106823808d0082023c3ec9022811f01c403a80ce811b1d2c038806f00e6390c0ea8231023a39047278539077e3932044c6650ef201e603c88330b222044845808d011e20e203cc07d0112042403c8867095a1e04301886c811301bc039808f10fa2074044886a811f1f6427086650f2e32040b581670a323f6c0ea408d8bf6022e03780731f9a091a044c4ef0e0a03a4123407f9a3a0ffa03ec38f211501ee3f887fc80f31c0c27740778002018a032c8a10e09018e42485fd00ea01cc3ac88bc80c331bc62e85bd18f9013619487dc809300ac4a685951902003c024816908020cbc28840498012003c015879b00920cb417b80931902104449d8af705f643247c38deb075a) (ReplayFast.packedGroup 6 0xea0c0c4ad007505fe225803a82fb0eb401d4177894a00ea0bac577007505b625c84fc82d312e4847416589722ff20aac4b902a900be1a4802e82c7136c017416189ae00ba0afc4d5005d0576239802e813b139c04e40f380a203ca0adc00105ad055e2fc8ad88253101c07180ef1a42055c094893d0141055e20380e301de3484249893d0b2a20f41e78251051e1c943a0415388a6144208fc0ef023e03dc0e980e282a315ac01d414d81960d7c331834a8297042c78385a8828b152c44940e39276038a0a1c93b0985023e49d808e808324ec020413d92761d9a09dc93b083d04de49d8390825724ec591412992762aca091c93b11d1047e49d8a86823b24ec53b411392762032088c93b1485043e49d89c0821724ec51841059276260207ec93b120103de49d899881e324ec4fe40ef92760664077808301c503be49d8a18814f168c05340eb8dae00ea074c305005d039e21186d881cb0dc401d40e396ca2b4c07280e315a621345b240e586b22592071cb6515a60acc73d810900222f4a06ec6bf0002161206dc5fd189903562de8cf281a342043ab851f0d161db200ac01507f1033e00a86ac8017005400540cd802a25ba063c0150675030e00a8468816f005410340af802a0cf2056c015222d029600a90928133005487b4097802a1fe203dc01521c101e600a90a080df00543a64065802a32a2031c0151fe5018600a85f480bf35ac5c840338b7a37d2017c02f000200cc02f405986260b52019c05900662b0202cc033131e01647fd90cf0ef50166019840680a715b4029829d0f9500ce0d3805900c601840ec823b066a00cc0f1806f054e0bd478d4033805e00cc270806103b208ec19a8615177e078c03782a71e3e04e474f81931b79018e03081d905361c541af406180c20194019801100b2018c31281090bfa433c03c87a50d6a2dcc3bd862b0cb214ac1bb81cb058e2eda031c06500660044242806280eb15b410f4069896600ea032c07500c3018452b833500ca29642ad88a703c625dc03782a713ba223c10f8f1f02022f5a032c06114ae00bc823803b08da25da030c05900c200ec019802f115a00442ac8063095a273a030c06100b200bc30a8033208e01a45df85590022019404189e715ba280a034c0990b2a2484229832e80c300bc19a8a5a80b300bc02c88ad0ab22804017803309c217f413e4059834e2f52017c02f19a22b04500802f0aea00bc5af8da70f1d0116223803a806b0dd401d4033927600cc02c804500c200d401d904712a6168c4a885f9125212543bd8ffb11a10166022806900f6067c02c407b80c2041401a803b208e067c0228b870a3a27544e44069833e2a3a01ac03500d2011449d819f171500d603488f712ae12dc03d8035188a251203dc06100d2255c30284b7205e1e3c37688f70f3632040ef810101e6305c4854069808a01a4494807b12a215ac20688d080db1374036406980c201a426e8665012e01b4038409780c21e6c034c06900f627cc50084ad02a226da034c11500f604140308665073a011402e8069095a02560cf808a80d33674828806700d22d740898019016225b203dc045151e067c47b406d80f60982030c04500c2017e02f8a8e80c301b447b81a300c101b60cf891b11a219744a84061808a2e0c065835f17aa19744ff405f9392020c5c24059808a2e12029c1d70ddd0116000893b006500d60828109128900ce5ac8957158a102c0828b96805f2f744168ac4802b00bc01983c3006600bc1e0801500b217fc01a8395006500d676c8034806717fc8a28269005e00cc3f080450c92192c31f8647018d00ce01d80450bfe00cc8a282691a960e7c6b040458bfe011402982691ad9014e8a28045802a35bc02c8d17005e01141e585bd1ab1011600a8d6f00b2345c2dd8d6c806b35dc68d85bd1ac1005601786470c9600540f1804503ce06e43694015806a04d400a802f00b2192c2ff8647199e03540548266806b00bc324864b0c02007432380590c9600d413380150bfe025a00ac01509d2166440d8790802b0054300802f0c92192c0734035815200ba00ac02f002a0f040308015006a1804029805f00da35645ff82db0c4901b630084811aba189202fc06118e618045b8405380a6017c09a8c6880c3180408a405f877a00ba029c02f00b2345c6ac8d49079216fc6b64015806a1804017803b096e005402991311a91014e30084b71ab22ffc1d0862506ea025200ac015005d00d6324863f0a2500560718014806700bc300913080630e7c01d402f814a01b402c85ff015a14dc01780350066304467a8cdd01a23224854868d00620e742b985851a3500c602c86010aa2017c65f802d0062444c08b8c5c806717fc01a802f015a14dc052806d00b2192c323803303c6444c11d85f3003606ac02980d100c2339c136913521fa42a4372868d053e0cd4057839d0ae616146b0406180b20344323864b03c617cc0d5801b0476444c29b86490c7e18042df80b701860cd4066805f0062045c2b4854500c103363468693215219fc89a829f04d63362061c0b70bfe191c02c864b03c617cc0d5801b222614dc057868d215244d417e8606816f17fc1ce8585104502be300805f0062045c4524053815a01b40664035815a029403680cf00a600d4300820f103e04cc62b405380b202940678c111a2e))) (q (q (ReplayFast.packedGroup 6 0x3dbc57e8232807704547e7801d01da321c703402b800204540b1804d004e059c374801d1e92381c79a812d034e3bd44c382df0755009e0658081005626340138993006a30bc0cc402b810200ac02e806d02ea0a7402e85c70efa1e0c338862f146e29f40c08035007501b655c81811c0e01b403888fa81030054827801500ce0b2c33283eb031a06c4040866f1329020600a806500ce0b2c33283eb031a00ac14e85c700f344843bd4077915a0052038c01509c219945ae406d82b2041c08a8ec28057000403382cb01160aec015811511de041c03681811d8501b600a80010cca0fac54a818d0cdd00ae03382cb09c201b4000806701160b2c5498001130e05d402e8181006a01c401d83130e42287c3ab802a80e30004270898700da060402e89311c0d01b600a80010cca0fac2878a95031a2d12033c00105ea0132032c04111e9011e3408699008e2af4193864f167e2052030c0050d5d01460c080690c4901360268def02723e5a026cf97025e04d47728ead01da0014878404b8c4a032c03e81811819007e0ba801e809301746ce40418002025201ec747002900e603b8554805706141ec402782a205d44c9400180020052011c74f0b9e32ca00fc04519910056002801f002a03da00fc0150251006624987a509da40b401e40178952022200ac04b01e20f9c087401382ee003e01a800e8023121c16285d50b19003e0a88b28801317cc0db8922800b004c00782690026002409480050396202407140098026003c0048585009900160098005002e038a002c36d000a003c0098c810282026a002c0050022004c0408049094d00160088005002a00642ca840f1902007a00cc00508d600642f8401f8026002407180230841006600a80050822004c008800f001200643cd816f05f220ac0894019802a0014208836d00260044007800900320b241fb801e8033003c00a80110b4a414c002841106da004c2718009086210cc00f805704ce0be42c286c3015e00647d0865b1f49007e0718023201d004600284e3002a004c00780090022009c0158039019a104482985a5062205e43d99091128631fc063801f07e100e6009802b002211ac3b2800f0012320464e80910b4a4244088402b881e104c2028c81193a043400785a50c8200242358b6702ca03a40c58ff520c6034a013c0130022129a00ccdeb007204cc8488eaa800b0054007845900260024002802b004e096400c87170215009e0098c8106da1e6c080806501c5001600a800f0026116443183970009008e09581d90196068407e401f827a04ec18f8142802f09440774015802a004c0078584802b004c0048016801f003c0098009072a023a009c015003e008c009889480470024130864300e1004e0048613003e000423584e30026009c17a8067015619ec056857f0a82152c0118011065a0a9c449899d1f0e3c8c0348662804f00243328070803f0004004815b0c86007c13040158002002417a84348013002400a864309ba139401386770ab2010416c84208083005426e8027000213944934027802a002431d861b08d6021c00a84e502c213742358027010218ec30d804102aa1bfc0b480fb00f20bc405e854f001501061958168804f0054271800909ca009c2d080a30f41009e00a800909ca038c01380fd0082048a013c0090192009a020c1d90081009e00a84e3001213940b084dd004d01065b9814b0202040a013c02703420d7a013c13f1c7e0d2c0204015801204140008015004e210c4148881100e304c23d8872804f0054004806d145604140008a93004e19944c9829704c2441430d8bbf0f2e03cc028846b054e07a405c8060804f00540828001004e01b60048797020a01b4000810103de2dca036c797020a0984079861b0cca2efc03680b98cc22b342bf406d8012041433281e304c21d1c88280150f2e0144000810108d601b4030817103c202e40f58319028e1a9c2f540b983a202e44dd40618c36018205cc22309e60c640f0849b044101b65308b63172a0a14508401588d60414130879700a2005428d80b90a3e01b40cc40b98c36156405d83d10c6e0186030835d1e8901b600a85d50f2e040400482c50de213b428f826106da22dc29a4015802a0024082800104c20db40f786a480cb17e42444015820a098430d8665177e005456688ae802b0024082866503c61e5c036810d04c2186c5df80ff0ab2244c028836d0002040423586b90fc60a9c00a80b9066201944098835044e20c2032c37b07c61fba00ac37f0d723d14032801518ed044e06482690b0a3ca2088c0c903c609a42c28ada820b00243cb80e308d60414299811e820b0404085879d0221040e1b687a081ef047c08540c382ea01142e3408f9db215f4026c2f9011d006608e831b04b100160718ed9009a001409b8019020604a2002c113047617e409b83350009013600c80e3026e147476c80c9009a277410c810a809b038c08283e301ed012e04180e280332c5400c8001029d00665178101062219a4025834f0e1a4134270831102e60654334865706b6030c12b801904e1012e386904d01be19a42708657105e0134025828a81d30584074414b8bf20b0a095c10b0256052a0c6c5591db22efc30a818d135615b4590418d8aca156c4d4403b876e00ea0c4c4430075061e1d1803a80bb017401d41858ae2) (ReplayFast.packedGroup 6 0x5e00280010ab2005c4c6899302ae403c4ca80910069005e0008559000a202439889f6801716743bf400180ee0014000800b0212022c0d3807c8017001403b80cb0002002c09981a700e2028c00b8030802741cc051400b80ee0212003c993159e22d404d4003800a00e2000c013018e03c406581a7000a004c06380f10196002c04580a30952021401780e31d92001c40f8f190002000a018c005018e038c0038e0c805f028c00bc56d0135004e03b80050026022c00b8013010e020c056402d80ba3792014c00513ca27dc02280588027031c0d3801301c5000616f8000804b034c00040218192000200dc065007600aa009c0cd0235003e28a808a801b0604007400b805e0002004c181082d001e05481230189000607686410c8a0004003800b037e004c004810f132e0032009c001021a004c2a5857e802703b431b800b0002031c059807b02ba00f4003828d000a06c40df810d0a8e1e9438e808d09d611d410280c1036605b40478f891ee6328408f810a8017000407686450c6e190401e810d018e152c59385ad00260b8c25082e1093a02dc1e980cf0016013414080090a0e0532009c001021a03e44a14007800203b431b810d017a001c009854b01f2006c0824013817a0004086854b0409001e00080ed0c6e043406381250a960262000c00100260f0c0864001800202c408680130df603b43208643007a06bc003809320a2010a009c001020e043401e801301221694026802100c5004e01280130c0d009600080ed0c8a190c4a1803d000a06440908fcf01f5006e0cb89428027000405f80bd0b6a041c336859d0332020c05340078002041c05f80b101da190401e85a500de0134009905100d6001c01b83f6802701840144001821a00041e1802d0026224c0e59097000202cc086801b007a001401280310e621892018c0050952022c5e7829d01d1009606584a91571006e01680130002425c059810d0ab2006c075818310be069c055401b821a156401e85f680270004059803d000a038400281b1021a15640098005007a28244fb84851325004e28e84950ec6211a000c02d006600c4031801b021a156401e80050362078c449885d023a000400980688037018c02680ed0c8a190c320803d000a10bc22f80df00360fdc0f38915009e009484b82910106040a018c02d01da19048288033000e10b41fb400783c6001401e80ed0c82043432181af009a01148288043013e15642bf8537000e085c09880311e4900ce860810d0ab200f4002802d0d5e224c46c802101da1904049804d08220fdc14780330fd625fa019c005007a0142010c10d0882012c0be802101ea00ca025c0f509e100b601e80b514ca0134076807f00c600141b680c7020200b417482af02fe012a016c063000a0e1c1f986af01da18dc06380d7014a042c1c6817f03123e1c0168dea81af03b40028a4b01fa3eaa03fc10f00fd02d605a800503620a54086855901ad03a62d1855901d222fc075c501077e0132074c7b50d0a141c2e240b5816600f400280b501c3282c4ca848513f102d605a80b3012a00f40d38bde816b0014059803d0106032c55d84a901ee101c7cf40b3812203a2030c0e900c601840a2409381261164026407f81c208b4828811080df425c01b8216805b00b421e406380c600c40be8dec80c73e3c0c38df0805300c40be8fe11bd90086026817d1bbd006e010801b0afd0096013818111b5008600d8029025603aa00dc11303fa006c01480211e8a02cc01284bd016a0014031811708ce00a4037406380fe018a037c49d05ba42ac0374113804a02cc0588127022600bc076411381a6250a059c0b50166044c2d9872e822700bc07440fd822605dc07e400791b20c1c0498e651ef63d5c0038f2e8257001419340418082252a094c9eb03b225ca057c08b006a039405741238c86191400e401584fa0052039c07300290006000891e823f00043ae411d80021ce2042c0010109044e19080148223000442d410f80022daa086c67b0029042e000899c820f00048ab410585ce0052081c001124d04060008cb081ff00040f040fd800229ba07dc0010d4503de00090ee81e73a7c00a40f1977e0052077c4d3002903b65aa801481d30f7c00a40e387a20052069c6290029033633280148193189c00a40c78c260052045c001011502ee00089c48173000454540af80022dd2056c001171902ae0008a94814700044c3409b80022a4a04ac001172502462bc8014811f000415340878002272a040c001143d01b60008b3280d3000424d406780da1894033904f0029019e015801500da1894011804d005e185402cc0150fea00ee000808b00a617f45a48f0513f500be00082f4805701044a440278082233a011c02700da00540008027009a12a40118ec31ab6041c01581a7130e23bc549856d1f7a18a42bc8a950b4608640fd8a1f012e2a2a015c4a9034e00044c388ef00ba381c054842d068e01647348f351efe090c50f40238002013417a802700ce009c01d831500d20454080886f02c600ac0ae802f09d2142401185d880d3000418a80690952022c4c688b5072a2aea01dc027007601c6254806d8002019a01dc0010202009c01d886f00cf069c045403b80ce00ac08a8163004e3ea40008f091eda04540d3803b062605ac50f902b14f239a479a83030486)) (q (ReplayFast.packedGroup 5 0x67c00c400d801a001401280010ab2006400180130f4e110400d81d70002156401a8566804b00042ac80030032004c0eb8025000a18940bf8052804b00d480740198006003c00c80238106000a00cc005002202540458003021200040488013030201740118019015e0e1c3f48dfe804700140068011012a024400980230fd241440bd80470f4e040a011c005001a01740458181000604240fc8049022a207c04b80ff1b89004600280110116001c00181090bfa2e5c0364019800a02bc1c38ebc8023000c00980c70b460034071855901b500360128000800f000c04180128007004c008800705a200340bd8005004600140088ab90002009400c8002801b00140088ab90002009400c800d004e000e28c87a702be000c6bc4027800a0034011c0cb02fe008a006c001003207e40068011053a0094016808f01ba067c04b88fa800f003429b8011000d006600080050022003455c81810122001e003831915010046006829d000215642fc8010802f0244000400d800a026c00680a30116000400b8035012202ac03c8916802f026c000800d0146005c04880ab0d961eec48b4017813600040128559001a028c00b877b0186171c05c844102fe015200bc0050002156404587570e6e14b42e98181000a120c045400d800a026c00b80ab01160004048800c802f026c05182990102159402b81990b46182c28e829d0532020414a80170032009c3b1853a804f168c0688ff90b2a02e200cc51d0ef61df43ab867501aa244200bc005011607ec2e080b90ef616547fc4013800a0004007898d0ab2264c0098091006a2ca4002800f131a000400980910301004e4ca8013000a168c30588d920610046203877e801f001400080170022003c0138029003227da014c0051ad600d435a4027800a2364048802703b235ac51384850c16168c0178662804f00144fb848501de198a007c0050022236400b8001001e024402f8017025200042ac81090066168c56e80690efd003e002801111b2006400280010ab2003c4f2804510b90046002800100420044013801913ca0114033802908b1009e00280110002156400c802713ed006608481810111004600288d9002e00042ac809103ea004400c80270062174430581c7142a052446b4027800a009c0a489fa8063000404881f5090a042408c802f82a613a43504019800a27dc24280ef1411004600288d90ab200bc018823b0066182c00880bb13d61fec4f781cf0f3a30043bf90310d420dbc06c831d01cd004600c8879007e1e9473d8c011422162c315902d0bae0042019ca0f003227b2017c005005d00c60028109005f27944fb80a113f5) (q (ReplayFast.packedGroup 3 0x4c2ac80190006009c008801700ea2f7c0cf801509c22582004c0190026000c03a80070026005c14e8de501ee029c7074007800e003c0848002800f001c00080130ab2002400180190bfa0a7400f8b79003617f40058bc1013a2d8a00dc5fd00162982007c003003217f4000800f0ab2001c14e800b0035001600280708053001402c401d800a0072013c005036100960028040803700145e8400d800a2f3a004c007000a0034001802b104e002449f80e507510026002802b0012000a006c005000200340098019053a006c01280270b2a209c08a810300e60122013c08f03c616bc78f4025800a00340c0802a8037) (ReplayFast.packedGroup 2 0x19000e005c0088009000a002400080130006002c03a800d0212067c5bc896114be1384189801d0b5a029c765400980b6000600380170022002c00480010042009400684e1000600a422080f28013002409c800302120222005c0130022002c0118bde8017069c00c40098012001600380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30637 : (runProg 6 (evenMask 217) (s30637,get4 s30637 0) p30637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h90 h93 h99 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4151 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5166 u84 84) u114 114),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1951,Z5960,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6861,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z259,(R Z4448 u114 114),Z259,Z259⟩,⟨(R u71 Z1161 71),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z6172,Z2151,Z2151⟩,⟨Z3331,Z7082,Z3331,Z3331⟩⟩,⟨⟨Z440,(R Z4950 u90 90),Z440,Z440⟩,⟨Z1459,Z5457,Z1459,Z1459⟩,⟨Z2459,Z6484,Z2459,Z2459⟩,⟨Z3591,(R Z7356 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5071 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1749,Z5615,Z1749,Z1749⟩,⟨(R (R Z2716 u84 84) u114 114),Z6719,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3830,Z7725,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4221,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z6016 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6892,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z297,(R Z4636 u117 117),Z297,Z297⟩,⟨Z1210,(R Z5356 u90 90),Z1210,Z1210⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6245,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3384,(R Z7114 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4975 u93 93) u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u63 Z1568 63),(R Z5494 u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2515 57),Z6532,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3653,Z7520,Z3653,Z3653⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5091 u84 84),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1830,Z5665,Z1830,Z1830⟩,⟨(R u56 Z2829 56),Z6750,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3874,(R Z7766 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4291 u90 90) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5231 u93 93) u117 117),Z1082,Z1082⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,⟨(R u126 Z3201 126),Z6919,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4904 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5391 u90 90) u114 114),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6360,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,(R Z7159 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z615,Z5007,Z615,Z615⟩,⟨Z1639,(R (R Z5526 u93 93) u114 114),Z1639,Z1639⟩,⟨(R u99 Z2642 99),Z6593,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3735,(R Z7578 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5113 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1851 99),(R (R Z5739 u114 114) u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6797,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨(R Z4052 u84 84),(R Z7849 u108 108),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4364,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1125,(R (R Z5299 u114 114) u117 117),Z1125,Z1125⟩,⟨(R Z2082 u120 120),(R Z6130 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7005 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4927,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z5421 u93 93),Z1381,Z1381⟩,⟨(R u126 Z2390 126),(R Z6412 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z7244 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z663 16),(R Z5042 u114 114),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1694 65),(R Z5570 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2671 56),Z6682,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3784,(R Z7629 u108 108),Z3784,Z3784⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5134 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5839 u114 114) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2953 121),Z6831,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4172 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z5172 u84 84) u114 114),Z971,Z971⟩,⟨Z1956,Z5976,Z1956,Z1956⟩,⟨(R u57 Z3022 57),Z6876,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,Z4528,Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5340 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u46 46),Z6192,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3339,Z7087,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z456 12),Z4956,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5466,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6496 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,(R Z7388 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5076 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R Z5628 u117 117),Z1760,Z1760⟩,⟨Z2735,Z6726,Z2735,Z2735⟩,⟨Z3840,(R Z7738 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4232 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5201 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6026,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3115,(R Z6897 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z314 7),(R Z4659 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5363 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2255 12),Z6260,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3425,(R Z7124 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4983,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1584,(R Z5509 u93 93),Z1584,Z1584⟩,⟨(R (R Z2556 u114 114) u117 117),(R (R Z6554 u28 28) u108 108),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3666,(R Z7529 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5096 u84 84) u114 114),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1834,(R Z5683 u117 117),Z1834,Z1834⟩,⟨Z2837,Z6755,Z2837,Z2837⟩,⟨Z3878,(R Z7787 u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4307 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5243 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),Z6094,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4908 u84 84),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2325,Z6380,Z2325,Z2325⟩,⟨Z3503,(R Z7168 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z625,(R Z5015 u114 114),Z625,Z625⟩,⟨(R Z1653 u80 80),(R (R Z5538 u93 93) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u99 Z2647 99),(R Z6614 u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3754,(R Z7588 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z859,(R Z5119 u84 84),Z859,Z859⟩,⟨Z1860,(R Z5768 u114 114),Z1860,Z1860⟩,⟨(R u57 Z2935 57),Z6804,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4380 u93 93),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1129,(R Z5315 u90 90),Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z6138,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),(R Z7027 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4935,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5426 u93 93),Z1389,Z1389⟩,⟨Z2401,Z6432,Z2401,Z2401⟩,⟨Z3550,(R Z7255 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z685,(R (R Z5057 u84 84) u90 90),Z685,Z685⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5588,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u56 Z2677 56),(R Z6690 u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3792,(R Z7646 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5141 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1919,(R Z5855 u114 114),Z1919,Z1919⟩,⟨(R u121 Z2958 121),Z6837,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,(R (R (R Z5179 u84 84) u114 114) u117 117),Z977,Z977⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6881,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z288,(R Z4575 u117 117),Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z5345 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u108 108),Z6212,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3353,Z7096,Z3353,Z3353⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4962 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),Z5481,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6512,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3614,(R Z7497 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5081 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5636,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6734,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3860,(R Z7746 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4260 u90 90) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),(R Z5206 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2012 71),Z6036,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3121 u108 108),Z6903,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4679 u114 114) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R Z6280 u108 108),Z2259,Z2259⟩,⟨Z3443,Z7137,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),(R Z4987 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5514 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2584,(R Z6564 u28 28),Z2584,Z2584⟩,⟨Z3691,(R Z7542 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5102 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R Z5696 u114 114),Z1838,Z1838⟩,⟨(R (R Z2874 u117 117) u120 120),Z6765,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3882,Z7796,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z5262 u114 114),Z1110,Z1110⟩,⟨Z2061,Z6108,Z2061,Z2061⟩,⟨(R u126 Z3209 126),Z6950,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4913 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5404 u90 90) u114 114) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2345,Z6392,Z2345,Z2345⟩,⟨Z3515,(R Z7184 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z647,(R Z5030 u114 114),Z647,Z647⟩,⟨(R Z1657 u80 80),(R (R Z5547 u93 93) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u99 Z2656 99),Z6656,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3762,(R Z7596 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z875,(R (R Z5123 u84 84) u117 117),Z875,Z875⟩,⟨Z1873,(R (R Z5775 u114 114) u117 117),Z1873,Z1873⟩,⟨(R u57 Z2941 57),Z6813,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4069⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5321 u90 90) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6152,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7041,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),(R Z4940 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨(R Z2423 u43 43),Z6446,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3568,Z7267,Z3568,Z3568⟩⟩,⟨⟨(R Z700 u80 80),(R Z5061 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1723,Z5596,Z1723,Z1723⟩,⟨Z2682,(R Z6700 u108 108),Z2682,Z2682⟩,⟨Z3806,(R (R Z7693 u28 28) u108 108),Z3806,Z3806⟩⟩,⟨⟨Z926,(R Z5146 u84 84),Z926,Z926⟩,⟨(R Z1923 u117 117),Z5878,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R (R Z5188 u84 84) u117 117),Z986,Z986⟩,⟨Z1974,Z5996,Z1974,Z1974⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z293,(R Z4627 u114 114),Z293,Z293⟩,⟨(R u56 Z1195 56),(R Z5350 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6226,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3375,Z7102,Z3375,Z3375⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4969 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u63 Z1557 63),(R Z5488 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6524,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3619,(R Z7508 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5086 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5648 u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2825,Z6739,Z2825,Z2825⟩,⟨Z3864,(R Z7761 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4275 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5220,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z6056,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z6911,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4696 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R (R Z5376 u90 90) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3469,Z7146,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z4996 u114 114),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5519 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6584,Z2620,Z2620⟩,⟨Z3710,(R Z7561 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5108 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1845 99),(R Z5726 u114 114),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2884 56),Z6793,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3886,Z7835,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4348 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,Z5287,Z1119,Z1119⟩,⟨(R Z2077 u120 120),Z6120,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 Z3230 63),(R Z6978 u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4917 u84 84) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R (R Z5413 u90 90) u117 117),Z1370,Z1370⟩,⟨(R u126 Z2382 126),Z6402,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,(R Z7211 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z652,(R Z5036 u114 114),Z652,Z652⟩,⟨(R u1 Z1677 1),(R Z5564 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2666,(R Z6674 u108 108),Z2666,Z2666⟩,⟨Z3778,(R Z7608 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z882,(R Z5130 u84 84),Z882,Z882⟩,⟨Z1888,Z5821,Z1888,Z1888⟩,⟨(R (R u57 Z2948 57) u61 61),Z6817,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5327 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6162,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z7055,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z428 65),(R Z4945 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5447,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2438 107),(R Z6456 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3574,(R Z7316 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z704 u80 80),(R Z5066 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1734,Z5610,Z1734,Z1734⟩,⟨Z2700,Z6712,Z2700,Z2700⟩,⟨Z3826,Z7703,Z3826,Z3826⟩⟩,⟨⟨Z942,(R Z5152 u84 84),Z942,Z942⟩,⟨Z1931,Z5918,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6854,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4163 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5167 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1952,Z5964,Z1952,Z1952⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨Z261,(R Z4492 u114 114),Z261,Z261⟩,⟨(R u71 Z1163 71),(R (R Z5335 u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u46 46),Z6180,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3333,Z7083,Z3333,Z3333⟩⟩,⟨⟨Z446,(R Z4952 u93 93),Z446,Z446⟩,⟨Z1461,(R Z5458 u114 114),Z1461,Z1461⟩,⟨(R u16 Z2461 16),Z6486,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3593,(R Z7357 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5073 u84 84) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1753,Z5625,Z1753,Z1753⟩,⟨(R (R Z2717 u84 84) u120 120),Z6720,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3832,(R Z7729 u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4224,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5197 u90 90),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z6020,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6893,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z298,Z4644,Z298,Z298⟩,⟨Z1222,(R (R Z5357 u90 90) u114 114),Z1222,Z1222⟩,⟨(R (R u107 Z2238 107) u108 108),Z6248,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3385,Z7119,Z3385,Z3385⟩⟩,⟨⟨(R u107 Z535 107),(R Z4977 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u63 Z1569 63),(R (R Z5495 u114 114) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2518 57),(R Z6536 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,(R Z7522 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u16 Z774 16),(R Z5092 u84 84),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1831,(R Z5666 u114 114),Z1831,Z1831⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6751,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3875,(R Z7767 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4292 u90 90) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5233 u93 93),Z1088,Z1088⟩,⟨(R u56 Z2036 56),Z6082,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3202 126),Z6920,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5393 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6362 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,(R Z7163 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z620,(R Z5008 u117 117),Z620,Z620⟩,⟨Z1641,(R Z5530 u93 93),Z1641,Z1641⟩,⟨Z2643,Z6596,Z2643,Z2643⟩,⟨Z3737,(R Z7584 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z853 65),(R Z5115 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1854 99),(R Z5741 u114 114),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6801,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4369 u93 93),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1126,(R Z5301 u114 114),Z1126,Z1126⟩,⟨Z2083,(R Z6132 u28 28),Z2083,Z2083⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7007,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4929,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R Z5423 u93 93),Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6416,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5043 u114 114) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2672 56),Z6684,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3786,Z7630,Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5136 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1898,(R Z5841 u114 114),Z1898,Z1898⟩,⟨(R u121 Z2954 121),Z6834,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4176 u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z5173 u84 84),Z973,Z973⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6878 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z269,(R Z4532 u114 114),Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5341 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z6194 u28 28),Z2171,Z2171⟩,⟨Z3341,Z7090,Z3341,Z3341⟩⟩,⟨⟨Z459,Z4958,Z459,Z459⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5467 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2482,Z6500,Z2482,Z2482⟩,⟨Z3609,Z7490,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5077 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u114 114),Z5630,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2738,(R Z6727 u108 108),Z2738,Z2738⟩,⟨Z3854,(R Z7739 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4239 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1046,(R (R Z5202 u90 90) u114 114),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3118 u108 108),Z6898,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4660 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5366 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2256,Z6264,Z2256,Z2256⟩,⟨Z3427,(R Z7128 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z548 12),Z4984,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1585,(R Z5510 u93 93),Z1585,Z1585⟩,⟨Z2576,(R (R Z6556 u28 28) u108 108),Z2576,Z2576⟩,⟨Z3671,(R Z7535 u108 108),Z3671,Z3671⟩⟩,⟨⟨Z811,(R Z5097 u84 84),Z811,Z811⟩,⟨Z1835,Z5685,Z1835,Z1835⟩,⟨(R u63 Z2839 63),Z6756,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3879,Z7788,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4308 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5245,Z1103,Z1103⟩,⟨(R u56 Z2047 56),Z6098,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3206 126),(R Z6928 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4909 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z5399 u90 90) u117 117),Z1341,Z1341⟩,⟨Z2336,Z6382,Z2336,Z2336⟩,⟨Z3505,(R Z7169 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z629,Z5016,Z629,Z629⟩,⟨Z1654,(R Z5544 u93 93),Z1654,Z1654⟩,⟨(R u99 Z2649 99),Z6622,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3756,(R Z7592 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z864,(R Z5120 u84 84),Z864,Z864⟩,⟨Z1863,Z5769,Z1863,Z1863⟩,⟨(R u57 Z2936 57),Z6807,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4064⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4383 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5317 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6140,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7029,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4937 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R (R Z5427 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u63 Z2404 63),(R Z6436 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3563,(R Z7261 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z695,(R Z5058 u84 84),Z695,Z695⟩,⟨(R u65 Z1704 65),Z5590,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2678 56),(R Z6692 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3801,(R Z7649 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5142 u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1920 u117 117),(R (R Z5858 u114 114) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6839 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4192 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,(R (R Z5181 u84 84) u114 114),Z980,Z980⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6884,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z289,(R Z4576 u117 117),Z289,Z289⟩,⟨Z1177,(R (R Z5346 u90 90) u114 114),Z1177,Z1177⟩,⟨(R Z2186 u108 108),Z6216,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3357,(R Z7097 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),Z4964,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1546 126),Z5483,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6514,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3615,Z7498,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5638 u114 114),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6735,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3861,(R Z7756 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4263 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R Z5208 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),Z6040,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6905,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4680 u114 114) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z5371 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2260 12),Z6284,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3445,Z7140,Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4989,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5515 u93 93) u114 114),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2585 u54 54),(R Z6568 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3696,(R Z7553 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5103 u84 84) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1839 u35 35),Z5700,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6769 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3883,(R Z7808 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5271 u114 114),Z1114,Z1114⟩,⟨Z2067,Z6114,Z2067,Z2067⟩,⟨(R u126 Z3210 126),(R Z6955 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4914 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R Z5406 u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2346,Z6394,Z2346,Z2346⟩,⟨Z3519,Z7203,Z3519,Z3519⟩⟩,⟨⟨(R Z649 u93 93),Z5031,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1658 u80 80),(R Z5549 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u99 Z2658 99),Z6664,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3763,(R Z7601 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z877,(R Z5125 u84 84),Z877,Z877⟩,⟨Z1876,(R Z5777 u114 114),Z1876,Z1876⟩,⟨(R u57 Z2945 57),(R Z6814 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4400 u93 93) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5322 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6154 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3320,Z7044,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z422 65),(R Z4941 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,Z5436,Z1427,Z1427⟩,⟨(R u107 Z2428 107),Z6448,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3569,Z7278,Z3569,Z3569⟩⟩,⟨⟨(R Z701 u80 80),(R Z5062 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1724,Z5601,Z1724,Z1724⟩,⟨(R u56 Z2683 56),Z6704,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3808,(R Z7694 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z932,(R Z5149 u84 84),Z932,Z932⟩,⟨Z1924,Z5898,Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z6846 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5193 u90 90),Z989,Z989⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6889,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z294,(R Z4628 u114 114),Z294,Z294⟩,⟨(R u56 Z1197 56),(R Z5352 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2228 107),Z6232,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3378,(R Z7103 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z493,(R Z4971 u93 93),Z493,Z493⟩,⟨(R u63 Z1560 63),Z5489,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2507,Z6526,Z2507,Z2507⟩,⟨Z3620,(R Z7512 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5088 u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5653,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 Z2826 56),Z6743,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3866,(R (R Z7763 u28 28) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4276 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6058,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3198 126),Z6912,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4704,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),(R Z5377 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2306,Z6352,Z2306,Z2306⟩,⟨Z3471,Z7147,Z3471,Z3471⟩⟩,⟨⟨Z599,Z5000,Z599,Z599⟩,⟨Z1633,(R Z5522 u93 93),Z1633,Z1633⟩,⟨(R Z2634 u35 35),(R Z6585 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3713,(R Z7562 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5109 u84 84) u93 93) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1847 99),(R Z5732 u114 114),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2885 56),Z6794,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3914,(R Z7843 u108 108),Z3914,Z3914⟩⟩⟩,⟨⟨⟨Z141,(R Z4353 u117 117),Z141,Z141⟩,⟨Z1121,(R Z5288 u117 117),Z1121,Z1121⟩,⟨(R Z2079 u120 120),Z6124,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 Z3231 63),Z6983,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4919 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R Z5418 u93 93),Z1372,Z1372⟩,⟨(R u126 Z2384 126),Z6404,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3530,Z7213,Z3530,Z3530⟩⟩,⟨⟨(R u16 Z653 16),Z5037,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u1 Z1678 1),(R (R Z5566 u93 93) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2667 56),(R Z6676 u108 108),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3780,(R Z7623 u108 108),Z3780,Z3780⟩⟩,⟨⟨Z884,(R Z5131 u84 84),Z884,Z884⟩,⟨Z1893,(R (R Z5824 u114 114) u117 117),Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6818,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5328 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6164,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z7056,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4946 u90 90) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5448 u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2440 107),Z6460,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,(R Z7322 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R Z5067 u84 84) u114 114),Z705,Z705⟩,⟨Z1735,(R Z5611 u114 114),Z1735,Z1735⟩,⟨(R (R Z2713 u114 114) u120 120),Z6713,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3827,Z7707,Z3827,Z3827⟩⟩,⟨⟨Z943,(R (R Z5153 u84 84) u117 117),Z943,Z943⟩,⟨Z1937,Z5942,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6857,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4145 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4167 u84 84) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5168 u84 84) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1953,Z5968,Z1953,Z1953⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6870 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z264,Z4508,Z264,Z264⟩,⟨(R u71 Z1165 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u46 46),Z6184,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3335,Z7084,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z452 12),Z4953,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1464,Z5459,Z1464,Z1464⟩,⟨(R u16 Z2463 16),Z6488,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3594,(R (R Z7358 u28 28) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R Z5626 u114 114),Z1756,Z1756⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6723,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3833,(R Z7736 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5198 u90 90),Z1038,Z1038⟩,⟨(R u7 Z1987 7),Z6022,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6895,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4652 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R Z5359 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z6252,Z2253,Z2253⟩,⟨Z3386,Z7120,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z538 107),Z4979,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u63 Z1571 63),(R Z5497 u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2547 121),(R Z6548 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R Z7523 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5094 u84 84),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1832,Z5670,Z1832,Z1832⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6753,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3876,(R Z7768 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4296 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5239,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2041,Z6084,Z2041,Z2041⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,(R Z4906 u84 84),Z334,Z334⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6364 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,Z7165,Z3500,Z3500⟩⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨Z1643,(R Z5535 u93 93),Z1643,Z1643⟩,⟨(R u99 Z2645 99),Z6600,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3738,Z7585,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z854 65),(R Z5116 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,Z5745,Z1856,Z1856⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6802 u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z4056⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4371 u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1127,(R (R Z5313 u90 90) u93 93),Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z6133,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),Z7011,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4931 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,(R Z5424 u93 93),Z1387,Z1387⟩,⟨(R u126 Z2393 126),Z6428,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,(R Z7252 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z683,(R Z5045 u114 114),Z683,Z683⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5575 u93 93) u114 114),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u56 Z2673 56),Z6686,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3787,Z7634,Z3787,Z3787⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5138 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1899,(R Z5843 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R Z6835 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4181 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,(R (R Z5174 u84 84) u117 117),Z974,Z974⟩,⟨Z1960,Z5980,Z1960,Z1960⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6879 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z270,Z4536,Z270,Z270⟩,⟨(R u71 Z1172 71),(R Z5342 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z6196 u28 28),Z2180,Z2180⟩,⟨Z3351,(R Z7091 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z473,Z4959,Z473,Z473⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5469 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2488,Z6502,Z2488,Z2488⟩,⟨Z3610,(R Z7491 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5078 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u114 114),(R Z5632 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6731,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3858,(R Z7743 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1047,(R Z5203 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z6030,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3119,Z6899,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z317 7),(R Z4675 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5367 u90 90) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2257 12),Z6272,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3428,(R Z7132 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4985 u114 114),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5511 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2581 u54 54),(R Z6560 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3675,Z7537,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5098 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z5687 u114 114),Z1836,Z1836⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6760 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3880,(R Z7791 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4313 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5252 u114 114),Z1105,Z1105⟩,⟨Z2052,Z6100,Z2052,Z2052⟩,⟨(R u126 Z3207 126),Z6930,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4910 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5401 u90 90),Z1358,Z1358⟩,⟨Z2342,Z6384,Z2342,Z2342⟩,⟨Z3509,Z7176,Z3509,Z3509⟩⟩,⟨⟨Z632,Z5019,Z632,Z632⟩,⟨(R Z1655 u80 80),(R (R Z5545 u93 93) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u99 Z2651 99),Z6626,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3758,(R (R Z7593 u28 28) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z866,(R (R Z5121 u84 84) u114 114),Z866,Z866⟩,⟨(R Z1870 u108 108),Z5772,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2939 57),(R Z6808 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4391 u93 93),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5319 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6148,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z7037,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4938 u90 90) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R u63 Z2415 63),Z6440,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3564,Z7263,Z3564,Z3564⟩⟩,⟨⟨Z696,(R (R Z5059 u84 84) u93 93),Z696,Z696⟩,⟨Z1712,Z5591,Z1712,Z1712⟩,⟨(R u56 Z2679 56),(R Z6694 u108 108),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3803,(R Z7650 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z917,(R Z5143 u84 84),Z917,Z917⟩,⟨(R Z1921 u117 117),(R Z5864 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6840 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4196,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5183 u84 84) u117 117),Z982,Z982⟩,⟨Z1969,(R Z5990 u28 28),Z1969,Z1969⟩,⟨(R u121 Z3048 121),Z6885,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z291,Z4584,Z291,Z291⟩,⟨Z1182,(R Z5347 u90 90),Z1182,Z1182⟩,⟨Z2187,(R Z6220 u108 108),Z2187,Z2187⟩,⟨Z3372,Z7098,Z3372,Z3372⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4966 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R Z5484 u117 117),Z1553,Z1553⟩,⟨(R Z2504 u80 80),Z6516,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3616,Z7499,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5083 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5639 u114 114) u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u126 Z2818 126),Z6736,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,(R Z7757 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4264 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5216 u114 114),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6048,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6906,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4688 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5374 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2261 12),Z6288,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3446,(R Z7141 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z4992,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1606,(R Z5516 u93 93),Z1606,Z1606⟩,⟨(R Z2586 u54 54),Z6572,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3707,(R Z7557 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5105 u84 84) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1841 u35 35),(R Z5703 u117 117),(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6773,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3884,Z7810,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4340,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,Z5285,Z1116,Z1116⟩,⟨Z2071,Z6116,Z2071,Z2071⟩,⟨(R u63 Z3228 63),(R Z6972 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4915 u84 84) u114 114),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1365 u28 28),(R (R Z5408 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z6398,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,Z7204,Z3521,Z3521⟩⟩,⟨⟨(R Z650 u93 93),(R Z5032 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,(R Z5559 u93 93),Z1659,Z1659⟩,⟨(R u99 Z2659 99),Z6668,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3775,Z7603,Z3775,Z3775⟩⟩,⟨⟨Z878,(R Z5127 u84 84),Z878,Z878⟩,⟨Z1879,(R Z5817 u114 114),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6815,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4405 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6156 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3321,(R Z7049 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),(R Z4942 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5439 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2432 107),Z6450,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R Z7283 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z702 u80 80),(R Z5063 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1726,(R Z5602 u114 114),Z1726,Z1726⟩,⟨(R u56 Z2684 56),Z6708,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3809,(R Z7696 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨Z1925,Z5906,Z1925,Z1925⟩,⟨(R u121 Z2964 121),(R Z6847 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4215,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z994 u28 28),(R (R Z5194 u90 90) u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨Z295,Z4632,Z295,Z295⟩,⟨(R u56 Z1200 56),(R Z5353 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6240,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z499 12),(R Z4972 u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u63 Z1563 63),(R Z5490 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2509 57),Z6528,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z7513,Z3632,Z3632⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z5089 u84 84),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6744 u108 108),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3868,(R (R Z7764 u28 28) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4284 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5227 u93 93),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6060,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3199 126),(R Z6913 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4715 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R (R Z5378 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6356,Z2310,Z2310⟩,⟨Z3472,(R Z7148 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z606,Z5005,Z606,Z606⟩,⟨Z1634,(R Z5524 u93 93),Z1634,Z1634⟩,⟨Z2635,(R Z6588 u108 108),Z2635,Z2635⟩,⟨Z3715,(R Z7563 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5110 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1848 99),Z5736,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2888 56),Z6795,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z4049 u84 84),(R Z7844 u108 108),(R Z4049 u84 84),(R Z4049 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4355 u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1123,(R Z5292 u114 114),Z1123,Z1123⟩,⟨(R Z2080 u120 120),Z6126,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6988 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4921 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z5419 u93 93),Z1373,Z1373⟩,⟨(R u126 Z2386 126),Z6406,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z7226,Z3531,Z3531⟩⟩,⟨⟨(R u16 Z654 16),(R Z5038 u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5567 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2668,Z6678,Z2668,Z2668⟩,⟨Z3782,Z7625,Z3782,Z3782⟩⟩,⟨⟨Z885,(R (R Z5132 u84 84) u114 114),Z885,Z885⟩,⟨Z1894,(R Z5826 u114 114),Z1894,Z1894⟩,⟨(R u121 Z2950 121),(R Z6825 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4431,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6166,Z2136,Z2136⟩,⟨Z3325,Z7059,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),(R Z4947 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5450 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2451 u127 127),Z6472,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3579,(R Z7328 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5068 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1740,Z5612,Z1740,Z1740⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6715,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3828,(R Z7708 u108 108),Z3828,Z3828⟩⟩,⟨⟨Z958,(R Z5155 u84 84),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),Z5950,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6858,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4168 u84 84) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u67 67),(R Z5170 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨(R u57 Z3020 57),(R Z6874 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,Z4524,Z267,Z267⟩,⟨(R u71 Z1167 71),(R (R Z5338 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),Z6188,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,Z7086,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z453 12),Z4955,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5460 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u16 Z2472 16),Z6492,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3595,(R Z7384 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5075 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u114 114),Z5627,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2731,Z6725,Z2731,Z2731⟩,⟨Z3839,(R (R Z7737 u28 28) u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4228,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R Z5200 u90 90),Z1041,Z1041⟩,⟨(R u7 Z1992 7),Z6024,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,Z6896,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z311 7),Z4656,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5361 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2254,(R Z6256 u28 28),Z2254,Z2254⟩,⟨Z3388,Z7123,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4981,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1574,(R Z5499 u117 117),Z1574,Z1574⟩,⟨(R u121 Z2548 121),(R Z6552 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R (R Z7527 u28 28) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z5095 u84 84),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1833,(R Z5681 u114 114),Z1833,Z1833⟩,⟨(R u63 Z2836 63),(R Z6754 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3877,(R Z7772 u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4299 u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5241 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),Z6092,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3204 126),Z6923,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4907 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R (R Z5397 u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6368,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z7167 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z623,Z5014,Z623,Z623⟩,⟨Z1650,(R Z5537 u93 93),Z1650,Z1650⟩,⟨Z2646,Z6610,Z2646,Z2646⟩,⟨Z3739,Z7586,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z856 65),(R Z5117 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z5762 u114 114),Z1857,Z1857⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6803,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4375 u93 93),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1128,(R Z5314 u90 90),Z1128,Z1128⟩,⟨(R u57 Z2100 57),Z6136,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),(R Z7023 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,(R Z4933 u117 117),Z387,Z387⟩,⟨Z1388,(R (R Z5425 u93 93) u114 114),Z1388,Z1388⟩,⟨(R u126 Z2394 126),Z6430,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3548,(R (R Z7253 u28 28) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z684,(R Z5047 u117 117),Z684,Z684⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5577 u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2675,Z6688,Z2675,Z2675⟩,⟨Z3789,(R Z7639 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5140 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1902,(R (R Z5853 u114 114) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z6836,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4184 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5178 u84 84) u114 114),Z976,Z976⟩,⟨Z1962,Z5984,Z1962,Z1962⟩,⟨(R u57 Z3033 57),(R Z6880 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z287,(R Z4539 u117 117),Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5344 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u108 108),Z6200,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3352,Z7095,Z3352,Z3352⟩⟩,⟨⟨Z484,(R Z4960 u114 114),Z484,Z484⟩,⟨(R u126 Z1541 126),Z5471,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2501 u108 108),Z6504,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3613,Z7496,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5080 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u114 114),Z5633,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6732,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3859,(R (R Z7744 u28 28) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4256 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5204 u90 90) u117 117),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6032,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z3120 u108 108),Z6900,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4676 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5368 u90 90),Z1235,Z1235⟩,⟨(R u12 Z2258 12),Z6276,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3441,(R (R Z7133 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z4986,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5513 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2582 u54 54),(R Z6562 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3689,Z7541,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R Z5100 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z5691,Z1837,Z1837⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6762,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3881,(R Z7792 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4316 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z2058,Z6104,Z2058,Z2058⟩,⟨(R u126 Z3208 126),Z6931,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4911 u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1362 u28 28),(R (R Z5403 u90 90) u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2344,(R Z6386 u108 108),Z2344,Z2344⟩,⟨Z3512,(R Z7178 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z646 u93 93),Z5029,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1656 u80 80),(R Z5546 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u99 Z2655 99),Z6628,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3759,(R Z7595 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z873,(R Z5122 u84 84),Z873,Z873⟩,⟨Z1871,(R Z5774 u114 114),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6810,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5320 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6150,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z7039,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4939 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z5433,Z1392,Z1392⟩,⟨(R u63 Z2417 63),Z6442,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3566,Z7266,Z3566,Z3566⟩⟩,⟨⟨(R Z699 u80 80),(R Z5060 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1718,(R Z5592 u114 114),Z1718,Z1718⟩,⟨Z2681,(R Z6698 u108 108),Z2681,Z2681⟩,⟨Z3805,(R Z7678 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z924,(R (R Z5144 u84 84) u117 117),Z924,Z924⟩,⟨(R Z1922 u117 117),Z5874,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6843 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4203,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,(R Z5185 u84 84),Z983,Z983⟩,⟨Z1971,(R Z5992 u28 28),Z1971,Z1971⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6887,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z292,Z4624,Z292,Z292⟩,⟨Z1193,(R (R Z5348 u90 90) u117 117),Z1193,Z1193⟩,⟨(R Z2188 u108 108),Z6224,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3373,Z7099,Z3373,Z3373⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4968 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1554,Z5486,Z1554,Z1554⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6518 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3617,Z7503,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5643 u117 117),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6737,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,⟨Z3863,(R (R Z7759 u28 28) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4271 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5218 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z6052,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),Z6909,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4695 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5375 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z6292,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3456,Z7143,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z561 12),Z4995,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u16 Z1614 16),(R (R Z5517 u93 93) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2613,Z6580,Z2613,Z2613⟩,⟨Z3708,Z7559,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5107 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1844,Z5725,Z1844,Z1844⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6775 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3885,(R Z7813 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4344,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5286 u114 114),Z1118,Z1118⟩,⟨Z2074,Z6118,Z2074,Z2074⟩,⟨(R u63 Z3229 63),Z6973,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4916 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1366 u28 28),(R Z5410 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2380 126),Z6400,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,Z7206,Z3522,Z3522⟩⟩,⟨⟨(R Z651 u93 93),Z5034,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5562 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z6672,Z2661,Z2661⟩,⟨Z3776,Z7607,Z3776,Z3776⟩⟩,⟨⟨Z879,(R Z5128 u84 84),Z879,Z879⟩,⟨Z1885,(R Z5819 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6816,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5325 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6160,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,Z7054,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R Z4944 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5441,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2434 107),Z6452,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,(R Z7288 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z703,(R Z5065 u84 84),Z703,Z703⟩,⟨Z1729,Z5609,Z1729,Z1729⟩,⟨(R u56 Z2685 56),Z6710,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3823,(R Z7701 u108 108),Z3823,Z3823⟩⟩,⟨⟨Z940,(R (R Z5151 u84 84) u114 114),Z940,Z940⟩,⟨Z1928,Z5910,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6852 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z996 u28 28),(R Z5195 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,Z6012,Z1977,Z1977⟩,⟨(R Z3092 u64 64),(R Z6891 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z296,(R Z4635 u117 117),Z296,Z296⟩,⟨Z1203,(R Z5355 u90 90),Z1203,Z1203⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6244,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3382,(R Z7108 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4973 u93 93) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 Z1566 63),Z5492,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2512 57),Z6530,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R Z7518 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5090 u84 84),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1829,Z5661,Z1829,Z1829⟩,⟨(R u56 Z2828 56),Z6747,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3873,(R (R Z7765 u28 28) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4288 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R Z5229 u93 93) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6068,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),Z6918,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4716 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5380 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z6358,Z2313,Z2313⟩,⟨Z3489,Z7158,Z3489,Z3489⟩⟩,⟨⟨Z609,(R Z5006 u114 114),Z609,Z609⟩,⟨Z1637,(R Z5525 u93 93),Z1637,Z1637⟩,⟨(R Z2637 u35 35),Z6592,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3733,Z7564,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1850 99),(R Z5738 u114 114),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2897 56),(R Z6796 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4051 u84 84),Z7846,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4356 u117 117),Z164,Z164⟩,⟨Z1124,(R Z5298 u114 114),Z1124,Z1124⟩,⟨(R Z2081 u120 120),Z6128,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6997 u28 28) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4923 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,(R Z5420 u93 93),Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z6408,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z7227,Z3534,Z3534⟩⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6680,Z2670,Z2670⟩,⟨Z3783,(R Z7628 u108 108),Z3783,Z3783⟩⟩,⟨⟨Z887,(R Z5133 u84 84),Z887,Z887⟩,⟨Z1895,(R Z5838 u114 114),Z1895,Z1895⟩,⟨(R u121 Z2952 121),(R Z6829 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4095⟩⟩,⟨⟨⟨Z247,Z4443,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5333 u90 90) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2138,Z6168,Z2138,Z2138⟩,⟨Z3326,(R Z7064 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z436,(R (R Z4948 u90 90) u117 117),Z436,Z436⟩,⟨Z1458,Z5452,Z1458,Z1458⟩,⟨Z2454,Z6476,Z2454,Z2454⟩,⟨Z3589,(R Z7333 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5069 u84 84) u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1743,(R Z5613 u117 117),Z1743,Z1743⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6717,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3829,(R Z7723 u108 108),Z3829,Z3829⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5165 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5956,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6859 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4149 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30637 ok30637)
