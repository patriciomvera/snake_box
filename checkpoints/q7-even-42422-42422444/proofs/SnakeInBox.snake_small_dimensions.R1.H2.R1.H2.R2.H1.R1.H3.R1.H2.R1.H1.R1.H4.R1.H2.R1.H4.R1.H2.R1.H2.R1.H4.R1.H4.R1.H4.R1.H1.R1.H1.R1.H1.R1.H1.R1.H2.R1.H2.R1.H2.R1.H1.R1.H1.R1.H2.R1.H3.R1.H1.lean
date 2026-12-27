import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31133 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123154362794036) (lf 15570599972) (lf 155653)) (node (lf 1368103) (lf 981879282807259180) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 9150593976835685220424) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 720660604922314760) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 5772050443) (lf 1071971072872398928) (lf 95118293049477)) (node (lf 3557187603) (lf 7114227764) (lf 3557187603) (lf 3557187603)) (node (lf 5973385285) (lf 1035953265466703958) (lf 5973385285) (lf 5973385285)) (node (lf 210014103650366) (lf 999917870841004040) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3691241495) (lf 85767678754844) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405487) (lf 1116992771199778870) (lf 106115691405487) (lf 106115691405487)) (node (lf 630813) (lf 1130534358286712852) (lf 630813) (lf 630813)) (node (lf 3375425) (lf 1044923084412551188) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 8486403099391829803072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 16846028880) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539315) (lf 114359276273686) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597587) (lf 918836583665713163) (lf 972878685722574886) (lf 1597587)) (node (lf 19864518664) (lf 9150611975841031946284) (lf 19864518664) (lf 19864518664)) (node (lf 7449747535) (lf 1035940071327055948) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 936838887815544840) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 123154362794070) (lf 1044953873959813188) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1035953265466703924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 1026943867457142880) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 7231817308207136849932) (lf 3383707) (lf 3383707))) (node (node (lf 5972959253) (lf 7379535384781250838556) (lf 5972959253) (lf 5972959253)) (node (lf 106115691389089) (lf 8043645209526441345082) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610177917086) (lf 1130534358420930582) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408201) (lf 93468420816916) (lf 3408201) (lf 3408201))) (node (node (lf 6509830173) (lf 1116987273641361452) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964745) (lf 105560230494272) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805324288167) (lf 134705745264708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473791) (lf 7969876227838769135638) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221666949) (lf 105558753935371) (lf 14899675230) (lf 13221666949)) (node (lf 24741897609229) (lf 1008908577555300404) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 136356019617974) (lf 13556596744) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14026940557) (lf 1035951066443415563) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 864791189650931766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 2007048) (lf 8120967257) (lf 8120967257)) (node (lf 3162395) (lf 972878683977744396) (lf 3162395) (lf 3162395))) (node (node (lf 120409073885339) (lf 900805693018800156) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 8265060181606887161914) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 1130522264463933472) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490135) (lf 7969885233938512265236) (lf 3490135) (lf 3490135))) (node (node (lf 1008911880453062800) (lf 8264979109117012951084) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8560262142083443769540) (lf 8486529200181396406336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080077512) (lf 882782497342062600) (lf 136355080077512) (lf 136355080077512)) (node (lf 900805696441352220) (lf 7231889373497756303386) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 106507) (lf 981894675969933323) (lf 15973810286) (lf 106507)) (node (lf 4228243499) (lf 981894675969933364) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 1117015860944044116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445854497302812360888) (lf 999903577189629960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 774704901304713244) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 8043699250522946633782) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1130485979237498892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 7010438369321756573716) (lf 3375413) (lf 3375413))) (node (node (lf 1946329101) (lf 1008892084881096732) (lf 1946329101) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 8412697184591615311930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 16845717546) (lf 15369789635) (lf 15369789635)) (node (lf 3359083) (lf 7969714098252183502870) (lf 3359083) (lf 3359083))) (node (node (lf 6778298403) (lf 8412616112101741101100) (lf 6778298403) (lf 6778298403)) (node (lf 8043708269824413548682) (lf 1026930672914825288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909359) (lf 999880487445102600) (lf 909359) (lf 909359)) (node (lf 900814492534374444) (lf 108862389141536) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1138821) (lf 7113965579) (lf 7674737337554715590692) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 94565114232876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 9150620998433449492552) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 738678302235164680) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 123154631229524) (lf 1071978769453793374) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 125351037157428) (lf 12282388627) (lf 12282388627)) (node (lf 12544182333624451366932) (lf 1117019159478976598) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17248821441) (lf 6124985642184786214924) (lf 17248821441) (lf 17248821441))) (node (node (lf 819742003734659206) (lf 1035913683047710748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309487) (lf 981884781439172662) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338139) (lf 1130494776001740822) (lf 6510338139) (lf 6510338139)) (node (lf 3522881) (lf 7305649324896429572116) (lf 3522881) (lf 3522881))) (node (node (lf 10805829783) (lf 1035913683316555804) (lf 10805829783) (lf 10805829783)) (node (lf 127007486173379) (lf 918839882871832640) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041038983332) (lf 2007272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424633) (lf 130851950936086) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 102263910203450) (lf 8781587019075087368230) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 900819985864507444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8412697194487219961932) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 882796790993436680) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 126450683002891) (lf 8191327255104513048646) (lf 1695879)) (node (lf 101717107957927) (lf 1117019159478976564) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1117015860944126048) (lf 6510288983) (lf 6510288983)) (node (lf 3326221) (lf 6051252709085342334988) (lf 3326221) (lf 3326221))) (node (node (lf 1261056275651919880) (lf 8043618171436002656284) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115624272032) (lf 9150449853951027707962) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510338081) (lf 1130512368456482842) (lf 6510338081) (lf 6510338081)) (node (lf 3195211) (lf 118757188632596) (lf 3195211) (lf 3195211))) (node (node (lf 106113677910173) (lf 819749695819005996) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852041) (lf 1026926274868330560) (lf 48933703852041) (lf 48933703852041)) (node (lf 8781695141208057757862) (lf 134705745281094) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 112159246352395) (lf 7969903249436533407766) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 73735) (lf 1026926274868150283) (lf 114362363281476) (lf 73735)) (node (lf 1351104630041640972) (lf 918839882200645684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448841) (lf 125351037157460) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161176) (lf 15972810760) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 8486367065097252634678) (lf 12886417590) (lf 12886417590)) (node (lf 15034163400) (lf 138001460477960) (lf 15034163400) (lf 15034163400)) (node (lf 3227943) (lf 8191246158425383026700) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 8486403079600620503068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 9150503897146556252218) (lf 14161600707) (lf 14161600707)) (node (lf 141302345375905) (lf 16845668388) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211615) (lf 1044949472692011028) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 7379562415175108132908) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766045382) (lf 9150620994035402981440) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1630363545429098538) (lf 693635708220506120) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85771235786780) (lf 7969759136447480545306) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 1155211) (lf 1035937874518523976) (lf 1071961177267748926) (lf 1155211)) (node (lf 7449600047) (lf 1117002666804314164) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 126450951569492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 972885277557686280) (lf 2056411) (lf 2056411))) (node (node (lf 3557007381) (lf 8043555121041219354652) (lf 3557007381) (lf 3557007381)) (node (lf 1126004372998078634) (lf 100061330178102) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331868826) (lf 16442818572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3506485) (lf 7969669061156398088212) (lf 3506485) (lf 3506485))) (node (node (lf 88521223348365) (lf 1116978477548601372) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 8412724206189379584058) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 1130534359763107882) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539307) (lf 7674584207470803320854) (lf 3539307) (lf 3539307))) (node (node (lf 3557072901) (lf 918828887621337132) (lf 3557072901) (lf 3557072901)) (node (lf 981897982089117834) (lf 981894675970048072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 738672804676943880) (lf 131407076245678) (lf 131407076245678)) (node (lf 1026915279751708683) (lf 999900283084193824) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1138823) (lf 864791193073483830) (lf 8191327236412815376420) (lf 1138823)) (node (lf 1035923583015338118) (lf 8486484153190006341676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 1008918473160163404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 882793492458504200) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 126450682986507) (lf 8781587032269226901566) (lf 7527046286980775231620)) (node (lf 169328347856932) (lf 1008926169741606964) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470535) (lf 9150593986731289870426) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 82472767504396) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 7527091322972686172188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144299262110) (lf 9150593966940080570422) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376054815) (lf 138001058545686) (lf 6376054815) (lf 6376054815)) (node (lf 3227973) (lf 1044925283435839508) (lf 3227973) (lf 3227973))) (node (node (lf 12819095707) (lf 837764092583641132) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 8486421113790339317824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13208400242012121219110) (lf 138003608961118) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539321) (lf 972878684648833046) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 1008908580172857402) (lf 12349423658) (lf 2483134469)) (node (lf 102815948431523) (lf 1008906378532012084) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 8412724216084984234060) (lf 14027448519) (lf 14027448519)) (node (lf 974935) (lf 11408850952) (lf 974935) (lf 974935))) (node (node (lf 7600842271574581133446) (lf 1008926172627337306) (lf 1071984267951456326) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 837769592020877366) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1117019159479009382) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 7231889365801174908940) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 7527136358968959959068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441873568) (lf 8043681238323460374586) (lf 140750441873568) (lf 140750441873568)) (node (lf 6510288977) (lf 1130494776672829472) (lf 6510288977) (lf 6510288977)) (node (lf 3391829) (lf 972878684514615316) (lf 3391829) (lf 3391829))) (node (node (lf 123705863938193) (lf 8412535047308448284716) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125765) (lf 8265123235300205346880) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835916005) (lf 1130534362313244752) (lf 136904835916005) (lf 136904835916005)) (node (lf 85770967089180) (lf 8191327228716233981974) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1237127) (lf 1116998268757737483) (lf 118760544075846) (lf 1237127)) (node (lf 130303739125901) (lf 1008911876090232884) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 1008926169741606996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775456473) (lf 111063023042568) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 1117018060974129252) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 900819986669961270) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 138002668584968) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457321) (lf 8781650055176219508748) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 8043699236229295472668) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1026922976333430842) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564843680) (lf 16443031590) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391845) (lf 1044957169273520148) (lf 3391845) (lf 3391845))) (node (node (lf 15235063971) (lf 8043645201829859950636) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 8265060189303468556360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 765693303332175880) (lf 15906676909) (lf 15906676909)) (node (lf 1026906483658555403) (lf 8781541976481743814682) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1155085) (lf 112159246434380) (lf 1071964475802632260) (lf 1155085)) (node (lf 12819226791) (lf 1008918473160097844) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 1026940568519524438) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 972886377069330440) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 774704904928591900) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 1035927976699134006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 745557) (lf 1130534357749841932) (lf 745557) (lf 745557)) (node (lf 3424567) (lf 6051225691885624573972) (lf 3424567) (lf 3424567))) (node (node (lf 87971467526284) (lf 8265123215508996046876) (lf 87971467526284) (lf 87971467526284)) (node (lf 1026932878649893058) (lf 9150611983537613340730) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 195719848542244) (lf 16845881406) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441009) (lf 828753600967917590) (lf 3441009) (lf 3441009))) (node (node (lf 125905692565667) (lf 9150503889449974857772) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 109958277021768) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696963152) (lf 101165136265224) (lf 24696963152) (lf 24696963152)) (node (lf 100064618266676) (lf 1044957170078826528) (lf 100064618266676) (lf 100064618266676))))) (node (node (node (node (lf 1204363) (lf 100064618528822) (lf 118758396592166) (lf 1204363)) (node (lf 2617548809) (lf 8486511174787770613804) (lf 2617548809) (lf 2617548809)) (node (lf 1695823) (lf 1117004865827668044) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 11006148616) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 136347495596043) (lf 7969885260326791331908) (lf 1302673)) (node (lf 1499191) (lf 1117012562409111604) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1035947768177016922) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 6051225687487578062860) (lf 3449251) (lf 3449251))) (node (node (lf 2214780937) (lf 8264961085922410414108) (lf 2214780937) (lf 2214780937)) (node (lf 21475369022) (lf 7379562422871689527354) (lf 21475369022) (lf 21475369022)) (node (lf 123160269373646) (lf 1130514567211335702) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227975) (lf 7674593213570546450452) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 94563771777068) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 981890277923520576) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726957799) (lf 1130517868430622782) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359103) (lf 7305766419586253045782) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 900825487650652224) (lf 13154844740) (lf 10000375941)) (node (lf 837765199746654346) (lf 900822184887795764) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 8486529206778466173004) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 972870983906312200) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 1117012562409111563) (lf 1044957173836922968) (lf 2214731785)) (node (lf 105015642742935) (lf 8486340043499488362550) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 137998775795720) (lf 5973385289) (lf 5973385289)) (node (lf 3326231) (lf 8191120057635816423436) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 8265006121918684200988) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 900822187169611834) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490649) (lf 1130511269347491872) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359063) (lf 7674728321559367811092) (lf 3359063) (lf 3359063))) (node (node (lf 1008894837821505680) (lf 7379535393577343860780) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119311039013061) (lf 9150566950839874437184) (lf 119311039013061) (lf 119311039013061)) (node (lf 136355080093924) (lf 693631310173929480) (lf 136355080093924) (lf 136355080093924)) (node (lf 819740903416971292) (lf 1071984264730230806) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 4899020805) (lf 109956934729735) (lf 118761215164496) (lf 4899020805)) (node (lf 129753983303820) (lf 1116998268757737524) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085556937) (lf 1117012562409111636) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956185273) (lf 15570763784) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403111059) (lf 1117019160754192486) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 8412616117599299239990) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107521051) (lf 138003608223752) (lf 6107521051) (lf 6107521051)) (node (lf 3391789) (lf 6124994653782087483412) (lf 3391789) (lf 3391789))) (node (node (lf 1946378253) (lf 918820093004709916) (lf 1946378253) (lf 1946378253)) (node (lf 55530505183301) (lf 981886979388653626) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1130514568285077542) (lf 7181475939) (lf 7181475939)) (node (lf 3359079) (lf 6125039690877872898070) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 7527172396562072010796) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 9150503904843137646664) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960551) (lf 882786895388639240) (lf 7449960551) (lf 7449960551)) (node (lf 94561490010123) (lf 7674593220167616217120) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 86321394720901) (lf 1035940071326973963) (lf 1071965575314260038) (lf 86321394720901)) (node (lf 1466419) (lf 119852807913524) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1026943867054456918) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 972888576092618760) (lf 7449862207) (lf 7449862207))) (node (node (lf 85771907383428) (lf 864776894657495068) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592311) (lf 1008906378532274230) (lf 4362592311) (lf 4362592311)) (node (lf 794701) (lf 1130494775867523092) (lf 794701) (lf 794701)) (node (lf 3440955) (lf 828750302298767380) (lf 3440955) (lf 3440955))) (node (node (lf 6375612447) (lf 9150566931048665137180) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649892996) (lf 900825484228100160) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 125909316706469) (lf 16845946950) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359091) (lf 93468555034646) (lf 3359091) (lf 3359091))) (node (node (lf 1026915284114751620) (lf 1026915279752036396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436448781) (lf 981894677043822664) (lf 5436448781) (lf 5436448781)) (node (lf 974947) (lf 936831191234035720) (lf 974947) (lf 974947)) (node (lf 9060384820) (lf 108862657576996) (lf 9060384820) (lf 9060384820)))))) (node (node (node (node (node (lf 548883) (lf 123154631229492) (lf 130852890460196) (lf 548883)) (node (lf 6912532515) (lf 1008900880974135340) (lf 6912532515) (lf 6912532515)) (node (lf 112713566560397) (lf 1026930673317609544) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 765696601867108360) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479093893) (lf 9328836692) (lf 127557845844056) (lf 112710479093893)) (node (lf 3959873587) (lf 136347495596084) (lf 3959873587) (lf 3959873587)) (node (lf 5973385237) (lf 125351439925334) (lf 5973385237) (lf 5973385237)) (node (lf 1720439936224313406) (lf 127557845057544) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 5838725143) (lf 981870486713958428) (lf 5838725143) (lf 5838725143)) (node (lf 106115691405471) (lf 8265123229802647207990) (lf 106115691405471) (lf 106115691405471)) (node (lf 12839366270349736509468) (lf 1130488178931875862) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3408193) (lf 6125057704176870785044) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 8486529180390187106332) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 900825485704495168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 16443441240) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3252619) (lf 118757322850326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 918836587893719098) (lf 127555698212902) (lf 1597603)) (node (lf 1400875) (lf 1035922479409578028) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 112157300277324) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 972867685371379720) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 125353386082390) (lf 7969930297422576746566) (lf 1695883)) (node (lf 11437512784544503578646) (lf 125351439925300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 9150612004428334268512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7305604284502109274124) (lf 3178765) (lf 3178765))) (node (node (lf 5972860937) (lf 7527109337371195686940) (lf 5972860937) (lf 5972860937)) (node (lf 141300197744825) (lf 8265006138411358617658) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1130494776270176282) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 7969759133148945661972) (lf 3424585) (lf 3424585))) (node (node (lf 53330676293661) (lf 6863008545114027376684) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 1116998268757901376) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608413863) (lf 1130534361507938372) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506559) (lf 1044942875756363798) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 105562176667712) (lf 1900728) (lf 13221798021)) (node (lf 1351104630041640972) (lf 102261695397940) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8781650092566125297862) (lf 1117004865827848268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 13959299080) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 123154362876000) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 864791189785149494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 2056200) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 1071957875780075532) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 900805693153017884) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 8412634134196832010298) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441489) (lf 1130525562998865952) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391835) (lf 8191246162823429537812) (lf 3391835) (lf 3391835))) (node (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 972891882211819716) (lf 1026926275271098432) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61030076801067) (lf 909804095508938760) (lf 61030076801067) (lf 61030076801067)) (node (lf 918820090991050763) (lf 7305676349792728727578) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 221195) (lf 1008916276754251848) (lf 891817192172601406) (lf 221195)) (node (lf 7449468971) (lf 1008916274136809524) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 1035953265466703956) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812229816) (lf 891820483057057800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7748434236364146507923) (lf 7379472334386467536924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 8265060179407863906358) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1103466580496564236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 7305586274501646270484) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397525) (lf 1026906483659014172) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713432342723) (lf 8486484160886587736122) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 1130512369530224682) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 8191075027137100775446) (lf 3391851) (lf 3391851))) (node (node (lf 55528357404707) (lf 8486403088396713525292) (lf 55528357404707) (lf 55528357404707)) (node (lf 927853687049044106) (lf 1035937872303784008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960551) (lf 127553281097736) (lf 7449960551) (lf 7449960551)) (node (lf 918828887084204043) (lf 118757993938976) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 1204357) (lf 9329000500) (lf 7969885242734605287460) (lf 1204357)) (node (lf 127005875298467) (lf 1116987273641639980) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323533) (lf 1117002666804592712) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 747685501624123400) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 125353386082388) (lf 130857454469230) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 126450683002932) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 136347495776342) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303889002688) (lf 81373255860236) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 86871553228934) (lf 85769020932124) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911309471) (lf 9150566945342316298294) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338135) (lf 1130496975025029142) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 9150620974244193681436) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 8043699256020504772672) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1892455) (lf 2056424) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 855785094336987158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 102263641784378) (lf 8191327237512327004198) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 100061195714612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8486484170782192386124) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 972868784883023880) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 7114244107) (lf 1044953874094030918) (lf 1433759)) (node (lf 101717107957911) (lf 136347495776308) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 1035953265735155812) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 6125039685380314759180) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323008520) (lf 8264979100320919928860) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 140750441922744) (lf 7527172404258653405242) (lf 140750441922744) (lf 140750441922744)) (node (lf 53332690018385) (lf 1130514567479771162) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260747) (lf 15570468884) (lf 3260747) (lf 3260747))) (node (node (lf 123705863954589) (lf 819749695953223724) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101460473106039095304) (lf 1035933474257289280) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9076843046387410583718) (lf 1130534361642156102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9060401163) (lf 8191291199919214952470) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 188423) (lf 1035933476472012864) (lf 118760409858116) (lf 188423)) (node (lf 164929764360204) (lf 105558753935412) (lf 164929764360204) (lf 164929764360204)) (node (lf 6510223437) (lf 126450683002964) (lf 6510223437) (lf 6510223437)) (node (lf 25233924184) (lf 104465953177608) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 864791191127326774) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644833497) (lf 134703462531080) (lf 16644833497) (lf 16644833497)) (node (lf 3309863) (lf 8781541968785162420236) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539944263818) (lf 900805694495195164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 102260353433658) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564909264) (lf 1130514568150859812) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244383) (lf 8191327227616722354196) (lf 3244383) (lf 3244383))) (node (node (lf 11208532131) (lf 7527136367765052981292) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766045380) (lf 1116998268758081600) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1630363545428901930) (lf 720657306387382280) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85770967367708) (lf 8781415875692177211418) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1269899) (lf 109960223342664) (lf 891820490707484740) (lf 1269899)) (node (lf 11745452199) (lf 112155823800372) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1117019159478976596) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 127556502716424) (lf 2056379) (lf 2056379))) (node (node (lf 5704491029) (lf 8264916049926136627228) (lf 5704491029) (lf 5704491029)) (node (lf 1126004372998078618) (lf 981884780365381686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021967331803290) (lf 16845471756) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522869) (lf 8191029990041315360788) (lf 3522869) (lf 3522869))) (node (node (lf 87971467575444) (lf 981870486714236956) (lf 87971467575444) (lf 87971467575444)) (node (lf 112713432342661) (lf 1008908578226700346) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 2007224) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7969732112650693017622) (lf 3285391) (lf 3285391))) (node (node (lf 6778429477) (lf 8043699245025388494892) (lf 6778429477) (lf 6778429477)) (node (lf 1679437) (lf 1008916274136924232) (lf 1679437) (lf 1679437)) (node (lf 16040706222) (lf 747680004065902600) (lf 16040706222) (lf 16040706222)) (node (lf 1035922479140667403) (lf 1071957877122252832) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 1204359) (lf 900819990092513334) (lf 1044953871812329508) (lf 1204359)) (node (lf 1035927981061849222) (lf 981879283881033772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697804) (lf 1026932871938080844) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056419) (lf 972865486348091400) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 7114227723) (lf 8191327250706466537534) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 1026940568519524404) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 8486529214475047567450) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7305586270103599759372) (lf 3252619) (lf 3252619))) (node (node (lf 2214780949) (lf 819740899725983772) (lf 2214780949) (lf 2214780949)) (node (lf 864796144030826654) (lf 9150611981338590085174) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 1130507970141470742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342661) (lf 91269397528596) (lf 3342661) (lf 3342661))) (node (node (lf 14966579355) (lf 864785690750517292) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 918839884214009920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400242012120989734) (lf 16443572408) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3187075) (lf 999900282413105174) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 1026922976333217803) (lf 118758665027626) (lf 4630618117)) (node (lf 102816082649251) (lf 1026920777309929524) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 8486511192379956658252) (lf 14966989007) (lf 14966989007)) (node (lf 974903) (lf 101166478606344) (lf 974903) (lf 974903))) (node (node (lf 1140957193) (lf 1026940568519524363) (lf 8191327260602071187536) (lf 1140957193)) (node (lf 101717107859607) (lf 8043618185729653817398) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 134700106678280) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 7305676342096147333132) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897477251082) (lf 864776895999770652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 8265042167208377647162) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 16442982432) (lf 6510288929) (lf 6510288929)) (node (lf 3473749) (lf 999900282278887444) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454621) (lf 819749697295401004) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147973) (lf 8412697187890150195264) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608659657) (lf 134705745428568) (lf 128108608659657) (lf 128108608659657)) (node (lf 85765396856843) (lf 1044953870872805398) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1368199) (lf 918844280247222283) (lf 122059079008326) (lf 1368199)) (node (lf 130303739076749) (lf 1026926274868150324) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858317001) (lf 1026940568519524436) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775456441) (lf 114361557975048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 900819986804178998) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 134704670638088) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 5682272796012252938260) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1035930175722389562) (lf 1613893) (lf 1613893)) (node (lf 1153045214162190496) (lf 16845684774) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424613) (lf 1071984264596013076) (lf 3424613) (lf 3424613))) (node (node (lf 11476983971) (lf 8265006130714777223212) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 8412634141893413404744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 9932275720) (lf 15906480301) (lf 15906480301)) (node (lf 85769020735499) (lf 90170691190816) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 42334217805837) (lf 112155958018059) (lf 936857586492899398) (lf 42334217805837)) (node (lf 16040452263) (lf 112157300195380) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1035947767908483158) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 999907975236206600) (lf 2105581) (lf 2105581))) (node (node (lf 85771907383428) (lf 9150359765465805717532) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 100062672355382) (lf 1564735) (lf 1564735)) (node (lf 745549) (lf 1103464382010146836) (lf 745549) (lf 745549)) (node (lf 3522871) (lf 6125012668180596998164) (lf 3522871) (lf 3522871))) (node (node (lf 1302559) (lf 8412697168098940895260) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 9150620990736868098106) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1603336999258325028) (lf 16443277380) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457393) (lf 7674593214670058078230) (lf 3457393) (lf 3457393))) (node (node (lf 125905692565637) (lf 94563772039212) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 1117002666804428872) (lf 5167996997) (lf 5167996997)) (node (lf 3014766) (lf 855766396733407240) (lf 3014766) (lf 3014766)) (node (lf 102263909990452) (lf 7010510435711887654948) (lf 102263909990452) (lf 102263909990452))))) (node (node (node (node (lf 1335435) (lf 1008906381149601846) (lf 15570616358) (lf 1335435)) (node (lf 19864535076) (lf 1008900881645305900) (lf 19864535076) (lf 19864535076)) (node (lf 5436465227) (lf 981896874993303628) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 101166075904008) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 136348770959444) (lf 1044943978355015748) (lf 1433745)) (node (lf 30239992635415) (lf 1026943867054456884) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 9150621008329054142554) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023))) (node (node (lf 5972959255) (lf 8486322014807327686684) (lf 5972959255) (lf 5972959255)) (node (lf 175926223028256) (lf 7527136375461634375738) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160269373598) (lf 1103500666028621846) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260743) (lf 7969741118750436147220) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 981879282806980652) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1008911876090396736) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 1130525565012131902) (lf 131407277777095) (lf 131407277777095)) (node (lf 3383707) (lf 7969849206241004863510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 900825487919087680) (lf 13289062470) (lf 11074117765)) (node (lf 837764100167843978) (lf 102260219002932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 1026932872340865100) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 1507336) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 1026943869403299936) (lf 1071984269562069086) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 837769593363054646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 137999044263944) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 12349177868) (lf 3408153) (lf 3408153))) (node (node (lf 120407194837147) (lf 8486367050803601473564) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570617411) (lf 9150485882748046737466) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 1130512368859136032) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408215) (lf 7969876226739257507860) (lf 3408215) (lf 3408215))) (node (node (lf 1008911880453079196) (lf 837764094328520748) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107132035269) (lf 8412724209487914467392) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 720652908340805640) (lf 128108541542600) (lf 128108541542600)) (node (lf 837755296490422283) (lf 6051252716781923729434) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 139273) (lf 109960223178824) (lf 122060286967896) (lf 139273)) (node (lf 1062944631225090188) (lf 918844280247222324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 1026943867054456916) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956054201) (lf 130854232637448) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 136348502524010) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 900819988146356278) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 16443572232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 6272568606372032331796) (lf 3440941) (lf 3440941))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1008908577555529786) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806339) (lf 1130525563401519142) (lf 6778806339) (lf 6778806339)) (node (lf 3408231) (lf 87970996813846) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 900814489111822380) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 109956934828104) (lf 120410416455883) (lf 120410416455883)) (node (lf 909419) (lf 891794094777597960) (lf 909419) (lf 909419)) (node (lf 819749693805658123) (lf 7969741125347505913888) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 95118293082253) (lf 112157300195339) (lf 1071967774337515594) (lf 95118293082253)) (node (lf 3691421747) (lf 123151745450036) (lf 3691421747) (lf 3691421747)) (node (lf 119860928987282) (lf 1035951066443415638) (lf 119860928987282) (lf 119860928987282)) (node (lf 210014640652382) (lf 972891874627551240) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10470203524) (lf 900805692213329948) (lf 10470203524) (lf 10470203524)) (node (lf 4228341815) (lf 1026920777310191670) (lf 4228341815) (lf 4228341815)) (node (lf 794653) (lf 16442884116) (lf 794653) (lf 794653)) (node (lf 3473723) (lf 7010483405318030360596) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 900825484362317888) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 16443326538) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391859) (lf 7969759134248457289750) (lf 3391859) (lf 3391859))) (node (node (lf 125355399856260) (lf 1035922479140995116) (lf 125355399856260) (lf 125355399856260)) (node (lf 5167947789) (lf 9150566955237920948296) (lf 5167947789) (lf 5167947789)) (node (lf 974899) (lf 972859988789870600) (lf 974899) (lf 974899)) (node (lf 5637570571) (lf 111061680865316) (lf 5637570571) (lf 5637570571)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726516) (lf 855785095276511268) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 1026915279752052780) (lf 6912598055) (lf 6912598055)) (node (lf 130305886871693) (lf 9150611991234194735176) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023669) (lf 10334978056) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 119852807913483) (lf 1071975470918910040) (lf 112711552835717)) (node (lf 12550856883) (lf 119852807929908) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1117018059967332438) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 1071975465952673800) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838921751) (lf 1008892084880834588) (lf 5838921751) (lf 5838921751)) (node (lf 106115691372719) (lf 8412697182392592056374) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1130491477466808342) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 90169885884436) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 1026906484061798428) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 9150485886046581620800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 16443490398) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375481) (lf 122055857782806) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7158066364012550996100) (lf 102263641767994) (lf 7969930279830390702118) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 9150620983040286703660) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1117004865827684428) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 11140382728) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 125351037157387) (lf 8191291226307494019142) (lf 1302663)) (node (lf 11437512780695877238806) (lf 1117018059967332404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401685) (lf 1035951066711900256) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 7453178237092054122508) (lf 3195149) (lf 3195149))) (node (node (lf 5972959241) (lf 837755298235498524) (lf 5972959241) (lf 5972959241)) (node (lf 141300197744801) (lf 8412580091001303466042) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510338137) (lf 1130496975293464602) (lf 6510338137) (lf 6510338137)) (node (lf 3457353) (lf 12349243412) (lf 3457353) (lf 3457353))) (node (node (lf 4362346513) (lf 7084369473998944649260) (lf 4362346513) (lf 4362346513)) (node (lf 44535120437257) (lf 981890277923536960) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394310) (lf 1130517868967493702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539327) (lf 7969885235038023893014) (lf 3539327) (lf 3539327)))) (node (node (node (lf 882795696851353733) (lf 105558888153099) (lf 15973417070) (lf 882795696851353733)) (node (lf 164929764409380) (lf 1116994970222805044) (lf 164929764409380) (lf 164929764409380)) (node (lf 1712209) (lf 119852807929940) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 14496235528) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 114359947894924) (lf 123152416636939) (lf 114359947894924) (lf 114359947894924)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 16443179016) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277083) (lf 7305766414088694906892) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 8043681221830785957916) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 8486421110491804434490) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 1130534359092019232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178845) (lf 1044943975133790228) (lf 3178845) (lf 3178845))) (node (node (lf 2617548835) (lf 8486340038001930223660) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249747652) (lf 9150611986836148224064) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61030076604459) (lf 127552744161288) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967351324) (lf 7453250302382673575962) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 352267) (lf 1026930675263766600) (lf 972881985465417790) (lf 352267)) (node (lf 4228243495) (lf 1026930672914726964) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 125351439925332) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9187586568371679461560) (lf 909834881834975240) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220629) (lf 7527046286976412385308) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 918834386655871030) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1130494775330652172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 7453160227091591118868) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397517) (lf 1035913683047972892) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 981886980462428218) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 1130514568553513002) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 1044923084546768918) (lf 3441003) (lf 3441003))) (node (node (lf 3557138469) (lf 900814490588217388) (lf 3557138469) (lf 3557138469)) (node (lf 981897982156300426) (lf 109958277005384) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 1071938082556772360) (lf 16040902862) (lf 16040902862)) (node (lf 94563637493771) (lf 15570567200) (lf 94563637493771) (lf 94563637493771))))) (node (node (node (node (lf 1335429) (lf 136348502523956) (lf 7969930278730879074340) (lf 1335429)) (node (lf 127005875364007) (lf 8265123224305089069100) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 112155958083660) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 10737680392) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 125351037141003) (lf 7969885257028256448574) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 7114244148) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 8412724223781565628506) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 6124994649384040972300) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 1116978477548339228) (lf 100065692762246) (lf 100065692762246)) (node (lf 864796144299327662) (lf 8412724203990356328502) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6376087639) (lf 16442900502) (lf 6376087639) (lf 6376087639)) (node (lf 3178821) (lf 7969732111551181389844) (lf 3178821) (lf 3178821))) (node (node (lf 14966595743) (lf 1116978477548781596) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 16443621486) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473785) (lf 891813891356016662) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 102260353220619) (lf 1044953871946547238) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 100061329932340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 981896876067078220) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 999890383049900040) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 136348502523990) (lf 8781623065464292442182) (lf 1695903)) (node (lf 105015777091751) (lf 7379535399074901999670) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 9150621013826612281444) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 7453205258689818394636) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 8412553052910864777244) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 900822185693216826) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690018337) (lf 1130525562596212762) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178833) (lf 891813891221798932) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454623) (lf 8043600165833586163756) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101460473106039078920) (lf 105560230510656) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9076870068535266164902) (lf 1130525565817438282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 774704906874748956) (lf 1044949472826228758) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 319495) (lf 105560230330379) (lf 130855037943876) (lf 319495)) (node (lf 95119232770189) (lf 105558888153140) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 7114244180) (lf 6510223433) (lf 6510223433)) (node (lf 141303956300009) (lf 107764488110088) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1812127763) (lf 1035953265466703883) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776136) (lf 138001997414408) (lf 16644776136) (lf 16644776136)) (node (lf 3408169) (lf 7674755338759085572108) (lf 3408169) (lf 3408169))) (node (node (lf 8043618172539877081226) (lf 9150485866255372320796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 981886979388637242) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 1130525563267301412) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 1044953870738587668) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 864785692092792876) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 918844280784126024) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 738671705165299720) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85771235803164) (lf 12349292570) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1400971) (lf 1117002667811340360) (lf 936856486981271620) (lf 1400971)) (node (lf 12819226795) (lf 112155958018100) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 136347495776340) (lf 5839167571) (lf 5839167571)) (node (lf 2105595) (lf 1071964470836232200) (lf 2105595) (lf 2105595))) (node (node (lf 5704687637) (lf 8412490002516081475612) (lf 5704687637) (lf 5704687637)) (node (lf 1126004372998013082) (lf 1008906378532257846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126020317460381850) (lf 1130511268005314572) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359031) (lf 1044917586854330388) (lf 3359031) (lf 3359031))) (node (node (lf 87971467575436) (lf 1026906483659030556) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907571875973) (lf 9150593969139103825978) (lf 125907571875973) (lf 125907571875973)) (node (lf 55531981545509) (lf 2056376) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375473) (lf 1044925283570057238) (lf 3375473) (lf 3375473))) (node (node (lf 55528894341157) (lf 8265060173910305767468) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1026930672914841672) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 765694402843820040) (lf 131407076245678) (lf 131407076245678)) (node (lf 94565113888779) (lf 1044942876427452448) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1335431) (lf 100064618512438) (lf 12349390886) (lf 1335431)) (node (lf 1035927981531652230) (lf 9150566939844758159404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062962225558880396) (lf 1035940071327039564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 999887084514967560) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 9329000532) (lf 1044953873557159998) (lf 1187979)) (node (lf 1387137825643986964) (lf 1035947767908483124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 1026940568922259546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 7453160222693544607756) (lf 3318163) (lf 3318163))) (node (node (lf 1543675913) (lf 819740899860201500) (lf 1543675913) (lf 1543675913)) (node (lf 860289795624386718) (lf 9150620988537844842550) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 1130511268676403222) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 900814488306352172) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 1130512370872401982) (lf 128108608643271) (lf 128108608643271)) (node (lf 3219847) (lf 127555698081814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 102261695397899) (lf 7969903260431649685546) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 100062672109620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1008918473831350348) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 882798990016725000) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 1044953874765119568) (lf 2214731789)) (node (lf 135802102669479) (lf 8264979114614571089974) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 137998641561608) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 864776896133988380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 8412616119798322495546) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 16845635616) (lf 6510223393) (lf 6510223393)) (node (lf 3490133) (lf 7969849205141493235732) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454609) (lf 9150404810258172526636) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035271) (lf 8486484164185122619456) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 1130534363252768862) (lf 136904835915977) (lf 136904835915977)) (node (lf 85771235524636) (lf 8781623039076013375510) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1630343) (lf 109960223162440) (lf 15570878534) (lf 1630343)) (node (lf 95119165653132) (lf 1035933474257109044) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085573325) (lf 1035947767908483156) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775325369) (lf 118759604551688) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 126450951569419) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8043681236124437119030) (lf 1531963) (lf 1531963)) (node (lf 6376087627) (lf 138003205521416) (lf 6376087627) (lf 6376087627)) (node (lf 3195179) (lf 5903633724897170210836) (lf 3195179) (lf 3195179))) (node (node (lf 2214830107) (lf 8412634117704157593628) (lf 2214830107) (lf 2214830107)) (node (lf 55530236715075) (lf 102261695610938) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859683) (lf 1130507971215212582) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 6272586621870053474326) (lf 3457381) (lf 3457381))) (node (node (lf 12013854883) (lf 8412580083304722071596) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 8486421118188385828936) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130307430383788) (lf 101165002031112) (lf 130307430383788) (lf 130307430383788)) (node (lf 85771235967004) (lf 7969732118148251156512) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 81000833945388945089052676) (lf 981896874993221643) (lf 972886383511928902) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 1117004865827602484) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 119853881704534) (lf 5839151123) (lf 5839151123)) (node (lf 2007277) (lf 127556636950536) (lf 2007277) (lf 2007277))) (node (node (lf 10470203538) (lf 819740897712701468) (lf 10470203538) (lf 10470203538)) (node (lf 35738356244535) (lf 1116992771199762486) (lf 35738356244535) (lf 35738356244535)) (node (lf 745501) (lf 1130485979774369812) (lf 745501) (lf 745501)) (node (lf 3359035) (lf 6051252713483388846100) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 8486484144393913319452) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 1116994970223198266) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 195719848296484) (lf 16845930564) (lf 195719848296484) (lf 195719848296484)) (node (lf 3482023) (lf 7969741119849947774998) (lf 3482023) (lf 3482023))) (node (node (lf 94569074278532) (lf 981879282807242796) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436448837) (lf 8265123239698251857992) (lf 5436448837) (lf 5436448837)) (node (lf 24696963152) (lf 882787994900283400) (lf 24696963152) (lf 24696963152)) (node (lf 105562176487476) (lf 12349374500) (lf 105562176487476) (lf 105562176487476))))) (node (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 130853024677926) (lf 1597579)) (node (lf 162730271342600) (lf 9150593961442522431532) (lf 162730271342600) (lf 162730271342600)) (node (lf 5436465223) (lf 1008918473160179788) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 882795691481792520) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 119855827861590) (lf 7969930296323065118788) (lf 1695889)) (node (lf 34638307581975) (lf 123152416636980) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1117012562409242714) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 6272586616372495335436) (lf 3514795) (lf 3514795))) (node (node (lf 5972877321) (lf 819740901202378780) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028256) (lf 864793388674187322) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 1130522263792844822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 8191102047635353419796) (lf 3293511) (lf 3293511))) (node (node (lf 4362346527) (lf 1008900880973856812) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852103) (lf 1026926274868314176) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777063) (lf 1130534361105285182) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408255) (lf 8191210135125922136086) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 918839882200645643) (lf 13960151120) (lf 13221601413)) (node (lf 837765199679471754) (lf 102260353220660) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 9150611993433217990732) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 13153894408) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 1026943869671735392) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 9150422830154240180278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 137999446966280) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424537) (lf 111060070252556) (lf 3424537) (lf 3424537))) (node (node (lf 102814874558611) (lf 9150449837458353291292) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644359235) (lf 918836584202731578) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 1130514567882424352) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424599) (lf 8191237155624174780436) (lf 3424599) (lf 3424599))) (node (node (lf 8265006124671624773776) (lf 837764094462738476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668906181) (lf 1008911876761583680) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 9395339272) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 837755301926486044) (lf 6125039693076896153626) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 598025) (lf 109956934729739) (lf 15571026008) (lf 598025)) (node (lf 129753983254668) (lf 109956800512052) (lf 129753983254668) (lf 129753983254668)) (node (lf 123709085556881) (lf 1035951066443415636) (lf 123709085556881) (lf 123709085556881)) (node (lf 136904835801273) (lf 891817184522125320) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 136347495776267) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814563866) (lf 9150485880549023481910) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12765570287405265141786) (lf 16846225416) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457325) (lf 82473304375316) (lf 3457325) (lf 3457325))) (node (node (lf 2214830101) (lf 85767679016988) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 1035930175722405946) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 1130534359494672422) (lf 7181492323) (lf 7181492323)) (node (lf 3424615) (lf 828750302432985110) (lf 3424615) (lf 3424615))) (node (node (lf 8338730055520019054755) (lf 900814489246040108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 981894675970031688) (lf 120410282221763) (lf 120410282221763)) (node (lf 909415) (lf 936830091722391560) (lf 909415) (lf 909415)) (node (lf 837764092583575563) (lf 7453250305681208459296) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 112710479126669) (lf 1117004865827602443) (lf 972891881070067792) (lf 112710479126669)) (node (lf 3959857203) (lf 125351037141044) (lf 3959857203) (lf 3959857203)) (node (lf 5973385299) (lf 123152416637014) (lf 5973385299) (lf 5973385299)) (node (lf 210014640652350) (lf 999913472794427400) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1237015) (lf 918820090991247388) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 1035927976699150390) (lf 4228309039) (lf 4228309039)) (node (lf 696397) (lf 16845537300) (lf 696397) (lf 696397)) (node (lf 3522875) (lf 7305631310497920057364) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 8486511165991677591580) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 8043681241621995257920) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 16845979722) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424627) (lf 12349259798) (lf 3424627) (lf 3424627))) (node (node (lf 1026915284114751620) (lf 94565114216492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323595) (lf 8412724213885960978504) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 999881586956746760) (lf 811091) (lf 811091)) (node (lf 9328820276) (lf 114360215797796) (lf 9328820276) (lf 9328820276)))))) (node (node (node (node (node (lf 1106053) (lf 7113965575) (lf 972878685588357156) (lf 1106053)) (node (lf 6912663591) (lf 1035922479141011500) (lf 6912663591) (lf 6912663591)) (node (lf 130306155323589) (lf 1035937872572366920) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 101165404733448) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 123154362794068) (lf 127558248497246) (lf 112711552966797)) (node (lf 12282388643) (lf 123151745466420) (lf 12282388643) (lf 12282388643)) (node (lf 5704818709) (lf 126450951569494) (lf 5704818709) (lf 5704818709)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546408279781031942) (lf 1026906483658752028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 8486484158687564480566) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 1130493676490096662) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473729) (lf 7010501419716539875348) (lf 3473729) (lf 3473729))) (node (node (lf 10805829787) (lf 9150611967044938924060) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 918839882737614912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 16846143582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408249) (lf 15570485270) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1089541) (lf 102260219002891) (lf 1044949473899970598) (lf 1089541)) (node (lf 58827831894059) (lf 1116987273641803820) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8265123241897275113548) (lf 7449731147) (lf 7449731147)) (node (lf 991351) (lf 101166210138120) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 126452897726550) (lf 1044949476047454278) (lf 1433735)) (node (lf 105015777091763) (lf 126450951569460) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 9150621011627589025888) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 8781343810401557757964) (lf 3244301) (lf 3244301))) (node (node (lf 1261056276323024916) (lf 837755298369716252) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 141300197695649) (lf 8486367067296275890234) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510338129) (lf 16845586458) (lf 6510338129) (lf 6510338129)) (node (lf 3162443) (lf 114359142055956) (lf 3162443) (lf 3162443))) (node (node (lf 6510092321) (lf 7379517379178834346028) (lf 6510092321) (lf 6510092321)) (node (lf 48933166948361) (lf 1008911876090413120) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394278) (lf 1130525565549002822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 100064618266635) (lf 8781541974282720559126) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1105927) (lf 1008911878707740736) (lf 108864805060676) (lf 1105927)) (node (lf 164929764409356) (lf 900825483422728244) (lf 164929764409356) (lf 164929764409356)) (node (lf 5436465225) (lf 123151745466452) (lf 5436465225) (lf 5436465225)) (node (lf 25233924214) (lf 1900552) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 123154631311456) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 16845832200) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211559) (lf 7453367388276404027404) (lf 3211559) (lf 3211559))) (node (node (lf 6862900449933387776138) (lf 8412616103305648078876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 918836585679126586) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441441) (lf 16443015204) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342685) (lf 7969903248337021779988) (lf 3342685) (lf 3342685))) (node (node (lf 2885984291) (lf 9150422824656682041388) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296258756) (lf 1035933474525855808) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1630363545429098570) (lf 675621309442588680) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85767544340491) (lf 7674611231267590848538) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 614411) (lf 1026930672914726923) (lf 127556101013566) (lf 614411)) (node (lf 7449468967) (lf 109958276907060) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 1117018059967332436) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854496202495295672) (lf 936856480001851400) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5704425491) (lf 774704903452196892) (lf 5704425491) (lf 5704425491)) (node (lf 102816351084699) (lf 9150503894947532996662) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021967331868874) (lf 1130496974353940492) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473717) (lf 7674521155976508391444) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 85769021194268) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 9150566947541339553850) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 90170020102166) (lf 3457387) (lf 3457387))) (node (node (lf 6778363941) (lf 9150485875051465343020) (lf 6778363941) (lf 6778363941)) (node (lf 981896882577490058) (lf 1117002666804412488) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902830) (lf 720658405899026440) (lf 16040902830) (lf 16040902830)) (node (lf 981879282806915083) (lf 972878685319921696) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 1597573) (lf 136347495333899) (lf 1044949473765752868) (lf 1597573)) (node (lf 819750800901554310) (lf 8412697176895033917484) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062963875027697860) (lf 981896874993287244) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 101165807435784) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 126452897726548) (lf 8191246185913173721150) (lf 7527046286980976582794)) (node (lf 837769598262853778) (lf 136347495612468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 1008926170412744794) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 6272568601973985820684) (lf 3195139) (lf 3195139))) (node (node (lf 100066162565254) (lf 7379517370382741323804) (lf 100066162565254) (lf 100066162565254)) (node (lf 864796144299327646) (lf 1008906379203444790) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6376054863) (lf 16845553686) (lf 6376054863) (lf 6376054863)) (node (lf 3195205) (lf 8191093040436098662420) (lf 3195205) (lf 3195205))) (node (node (lf 10671579287) (lf 819749693805723692) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 8412634137495366893632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208400242012121219142) (lf 16846274670) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506553) (lf 936849887629803542) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 981886982408585274) (lf 1044957170481479718) (lf 1409392645)) (node (lf 102816082665643) (lf 981884780365135924) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 9150566957436944203852) (lf 14027448523) (lf 14027448523)) (node (lf 974951) (lf 127554489204744) (lf 974951) (lf 974951))) (node (node (lf 1695919) (lf 1008926172358901850) (lf 1044957172628963398) (lf 1695919)) (node (lf 105015777091735) (lf 837769591886659638) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 1117018059967381604) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 8191102043237306908684) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 9150422815860589019164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441922720) (lf 900822185827434554) (lf 140750441922720) (lf 140750441922720)) (node (lf 53332689952801) (lf 1130534358689366042) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 936849887495585812) (lf 3342673) (lf 3342673))) (node (node (lf 106113677893777) (lf 8264961094718503436332) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614661) (lf 1116998268757917760) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 1130534361910591562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 774704900767711243) (lf 8781587010278994346006) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 581639) (lf 1116998269764829248) (lf 114362497499206) (lf 581639)) (node (lf 130303739125925) (lf 981890277923356724) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416017) (lf 136347495612500) (lf 5436416017) (lf 5436416017)) (node (lf 141303956299961) (lf 108863999754248) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3422773267) (lf 125351439925259) (lf 3422773267) (lf 3422773267)) (node (lf 16644513974) (lf 7527172402059630149686) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007624) (lf 138002265882632) (lf 136354476007624) (lf 136354476007624)) (node (lf 3424553) (lf 7969903243938975268876) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 918820091528314908) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1008908577555513402) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564909216) (lf 1130534359360454692) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375461) (lf 8781623037976501747732) (lf 3375461) (lf 3375461))) (node (node (lf 12013838499) (lf 864785692227010604) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 918844280918343752) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 747678904554258440) (lf 15906676941) (lf 15906676941)) (node (lf 981870490002604060) (lf 972878684917268506) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1663115) (lf 112155823800331) (lf 972885284000301124) (lf 1663115)) (node (lf 16040452267) (lf 981896874993221684) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1008926169741606998) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 936857579513495560) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 1026920777310175286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794715) (lf 1130512367516958732) (lf 794715) (lf 794715)) (node (lf 3408183) (lf 8781325800401094754324) (lf 3408183) (lf 3408183))) (node (node (lf 86321998758028) (lf 1035913683047989276) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311429) (lf 1026922976736215098) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542276) (lf 16443228222) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408241) (lf 91269531746326) (lf 3408241) (lf 3408241))) (node (node (lf 55528357404677) (lf 918828889097732140) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436448843) (lf 1035937872303800392) (lf 5436448843) (lf 5436448843)) (node (lf 131407076245678) (lf 10066509832) (lf 131407076245678) (lf 131407076245678)) (node (lf 1116987273641295883) (lf 8191327234213792120864) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 1597575) (lf 100064886947894) (lf 108862791794726) (lf 1597575)) (node (lf 8486322024707295297670) (lf 8412724198492798189612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963875027648652) (lf 112157300260940) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056371) (lf 127554086502408) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 136348502523988) (lf 7674737355146901635140) (lf 1187975)) (node (lf 169328347742228) (lf 119853881704500) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151126) (lf 9150612001129799385178) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 8781325796003048243212) (lf 3350935) (lf 3350935))) (node (node (lf 5972877333) (lf 8043600157037493141532) (lf 5972877333) (lf 5972877333)) (node (lf 1581121) (lf 1116992771199942710) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 1130512368188047382) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211591) (lf 7305658332095684329492) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 94563637559340) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 105558888316992) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 1130514569895690302) (lf 128108608643239) (lf 128108608643239)) (node (lf 3416479) (lf 1071957876451164182) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 1116994970222805003) (lf 12752191550) (lf 4630683653)) (node (lf 783720904639398026) (lf 1116992771199516724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 9150593979034708475980) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 909820588183601160) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 119853881704459) (lf 8781650092559614853200) (lf 5435957261)) (node (lf 135802102669463) (lf 8412553067204515938358) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 134700240912392) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 7674611223571009454092) (lf 3277079) (lf 3277079))) (node (node (lf 87421711769747) (lf 8043645193033766928412) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 8486403096093294919738) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 1130507970812559392) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539285) (lf 7305793440084505690132) (lf 3539285) (lf 3539285))) (node (node (lf 864779649745649808) (lf 7084387488397454164012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107668906183) (lf 981890278997311552) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 666609712007053320) (lf 136904835899593) (lf 136904835899593)) (node (lf 819740903148535836) (lf 1044957169407737878) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 73733) (lf 109956800512011) (lf 130855172161606) (lf 73733)) (node (lf 129753983303844) (lf 105560230330420) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085573321) (lf 119853881704532) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185305) (lf 122058139484168) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161191059) (lf 1117019159478976523) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 8265042165009354391606) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087579) (lf 134705073340424) (lf 6376087579) (lf 6376087579)) (node (lf 3375405) (lf 6051207677487115059220) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 8486421093999130017820) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 1116994970223018042) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1130511269750145062) (lf 6913040483) (lf 6913040483)) (node (lf 3539301) (lf 6051252714582900473878) (lf 3539301) (lf 3539301))) (node (node (lf 15235080355) (lf 9150449846254446313516) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 918844282260521032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 855765297221763080) (lf 1957999) (lf 1957999)) (node (lf 1116978477548142603) (lf 91270202834976) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 81000834017446539126980612) (lf 1026932871938015243) (lf 999907981276201030) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 5772050484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569923) (lf 1117012562409111638) (lf 14698569923) (lf 14698569923)) (node (lf 140754267570412) (lf 1071965570347876360) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10000416900) (lf 837755296490618908) (lf 10000416900) (lf 10000416900)) (node (lf 4362592315) (lf 981884780365398070) (lf 4362592315) (lf 4362592315)) (node (lf 794709) (lf 1103473178103300116) (lf 794709) (lf 794709)) (node (lf 3391803) (lf 6125039689778361270292) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 981870487788011548) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878448541828) (lf 7527172407557188288576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425541) (lf 16443293766) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539313) (lf 8191102048734865047574) (lf 3539313) (lf 3539313))) (node (node (lf 125355869642914) (lf 1008900880974118956) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 8412697192288196706376) (lf 44535388872717) (lf 44535388872717)) (node (lf 3014736) (lf 891795194289242120) (lf 3014736) (lf 3014736)) (node (lf 109960223064116) (lf 107763145932836) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 1335443) (lf 1116992771199516683) (lf 855785095410728998) (lf 1335443)) (node (lf 19864535048) (lf 1026915280154820652) (lf 19864535048) (lf 19864535048)) (node (lf 6376005711) (lf 1026932871938097228) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 891802890870751240) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 119852807929867) (lf 1044949475913236548) (lf 1302667)) (node (lf 65424633159703) (lf 1117015860944044084) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 8486529217773582450784) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 84671790792716) (lf 3547567) (lf 3547567))) (node (node (lf 2214764553) (lf 9150404801462079504412) (lf 2214764553) (lf 2214764553)) (node (lf 21475368992) (lf 864793388808405050) (lf 21475368992) (lf 21475368992)) (node (lf 123160269275294) (lf 1130525562327777302) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342663) (lf 1044926382947483668) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 94565113954348) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 1035933474257272896) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 1130525565414785092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441023) (lf 7674728322658879438870) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074183301) (lf 105562176651328) (lf 14497022040) (lf 11074183301)) (node (lf 1417261) (lf 981886979388424244) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1035940071595622476) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 13288128520) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 138000118136840) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 118756651761676) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603027) (lf 7527172387765978988572) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 8043699252721969889338) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1130517866417356832) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473751) (lf 7674737328758622568468) (lf 3473751) (lf 3473751))) (node (node (lf 1008911880453079184) (lf 8043618180232095678508) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668971721) (lf 9150593972437638709312) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 101164465094664) (lf 136355080093896) (lf 136355080093896)) (node (lf 864776894657298443) (lf 7231862351899992031258) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1138699) (lf 109960491614280) (lf 130856380121176) (lf 1138699)) (node (lf 3154468903) (lf 109956934729780) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 123152416637012) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445854497302812360920) (lf 972881979022753800) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013756563) (lf 136348770959466) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 918834385179476022) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 138004682096648) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 828744804740546580) (lf 3522861) (lf 3522861))) (node (node (lf 2214830093) (lf 981870486714220572) (lf 2214830093) (lf 2214830093)) (node (lf 97926090784102505085681668) (lf 8265123232001670463546) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 16443064362) (lf 15504023779) (lf 15504023779)) (node (lf 3457383) (lf 7305631311597431685142) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 8043681230626878980140) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 1008916274136907848) (lf 120410416439491) (lf 120410416439491)) (node (lf 909391) (lf 972858889278226440) (lf 909391) (lf 909391)) (node (lf 900814488306286599) (lf 12349341728) (lf 900814488306286599) (lf 900814488306286599)))) (node (node (node (lf 112711552868493) (lf 9060401236) (lf 999913478834339920) (lf 112711552868493)) (node (lf 3557187619) (lf 126450682986548) (lf 3557187619) (lf 3557187619)) (node (lf 5704933445) (lf 1117015860944044118) (lf 5704933445) (lf 5704933445)) (node (lf 210014640521278) (lf 127557308121096) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5838659603) (lf 85767544537116) (lf 5838659603) (lf 5838659603)) (node (lf 106115691405495) (lf 100062672371766) (lf 106115691405495) (lf 106115691405495)) (node (lf 696349) (lf 1103500665894404116) (lf 696349) (lf 696349)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1008892085552283676) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 8412616123096857378880) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474179749) (lf 16443375696) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506547) (lf 108861718052886) (lf 3506547) (lf 3506547))) (node (node (lf 125355869642884) (lf 1116987273641623596) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082829) (lf 1008916274808094792) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 127553415331848) (lf 811059) (lf 811059)) (node (lf 9060401204) (lf 118758262374436) (lf 9060401204) (lf 9060401204)))))))
set_option maxRecDepth 524288 in
private def p31133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47262f58d5ca38f0e6c1c145ef815a02ac2ce85ee9a87358c6a18d0e9a9319a433582f71565350e6a48187032602b405581191a8547163348425085234648818d169a9306440c381191a6d1cae00280930e561a3a38ac66b1a9235840368714821b014408651c380a2065c08551c181d603a451d51b780a203448db47118f061c428dfc1cd04b146f60688da4a3770cbc16951b980a246de0c4810a8e3f1bfc38f51b581a203da8d9d191226e46128d8c03b049a46be0e681f4a1cb024c22890e50d5546b66b082d71ae146ae036919ca353467c18f4d1d855a0cba65eccbd1a391b8e3cb86e2a34f0bdc18c519d8cd646728d2c7090c961c2c3c84d439a8619e42f58d448def1e5c37b513984fa44e28d1c65d05a50e2e02a8431067e0e2a8d0c03f01ed467e3c48704a33b074c135823ca3371e1c8c85199a32e2a04075890aa32f03a40768966a32b1b9c368c7750da13506179832e997b32f46828125197132f608e811b1979347668e8d41023233528c9c05101a20432690c5eb1a411a7634e8734a323189c32347438f2e1d0a8c7c3b508c5463608e811719691e263c58788a3171d043a687a28e631e5c398518984fa0a4a8c3c6310a1619fa8c2c27d05214566035866b22b1460e0c88314a2b308ec11c801f015644f28a5c18722b1358e0c7914a9a230a0c17d82da997710d42f547998f361e6489d451b8a3632ea362c04b1ace358c36281831a21453613a85ea9b4b01440ca914c805319a41f28da507d600a403a51818392163410442af832a0abc087c051021d458e025809322c6041a37ac79b0de945fe05683149b4b19a4037910307ca33bc1ff8da4a2fb0a448bdd1370c8d1b8e3718290a2af19ac30b860b0316455c16083148d4b1e543525179a18a1d3a8a8c60322a21d3a8bbc6c722eb1e5436a517383660cc28b8c43d22d105d60ba8153012601d435587930d4523be477890903da260a365c42f0d951a5e38f80930d2e1ac28b7c6af012545b604983830d5e45ae3c187188d9701a433486caa2d319a429051678b1a0e0a8b2c669084e10ac8afcd7d220635e28a5c06b2295456e8818da68d8b031c06691551a4907fe3628d6d22b607fc13880530cd619a41569157062a083c04f80ad0332064401181cb02da0fa469a8d2719d635246b08d871afa054c26d824111d11b1613880530d8a072c8af51638d6a1e0c357516182f605fc68f46c58d8a09c4029915fa2c2083a688c493020d1b16337827100d2457c12b8d8f0cd200340119163013202b40b98199011a02241f483eb029e358400f915500ca34446938d871afa033421684db0b8a0f543628130a2c709c4335831522c30ab46b64d1184e219ac8b08315055a0ae46885161832a343a8afc66b03a608f28acc16522b145763ca86c2a2b719bc335825904ba01b413687148ed7097438ac1cd04791a4e21c85208d1b1e4c38a4507883a013c0bf80930d561abc34686930e5a1c64228850707011cae3ca86ac8d8b1b143b5872aa2b319ac334814b80d6052a680cd0102a601a467851578cd6062c1908310a2ab064489e515381a204228a8c79b0ef107fe335806d03fd1b2e1ff83e48d2b1a54365514f8f3a1d8e3cb8762a29b0abc084514b8cd619a48a541ff84da08e20fbc1f7001a07fa8a5c0d9029934060a7815102a634046788039011145263348429084a451e6d591031b5d45163d087738be61a6e34d8772a287189c350867ca283015419f838ea27f003c01181f4a27b19ac33490c780d60532187c627218d0c3618780ab06191bce05683108d3f1a7c3795129a2521bd20ebc1d503ae187a34ec69d0f1d1a863508798a277189c33f5121a2421bd289cc293226f1e1c89ac7970dc51a663c486990e0a0c62350c6a10f0a1922899c63506fa1252898c63d0c421a1c1638662a25f00ec0fc512d8c6619fa376c79b0dd91b96372831b0d321c12895c79922531e6c3705127942e13dc4fc5125820a0a8a3bec77d0c051afe34e86bea24701742568dfaa2431e6c3c2511f8366154a88ec6990de20a8a39cc79b0e71446e33582eb05da0a2c11b51198f161b922b4c01f004215a288bc07d036205b288ac1af00fa05b2889c105092d44461368234a21f069418f510d84d608da234c67b0be21e643cd876c88c3118404e8468a21718cc17c82a0a213002c0108372a20f073c0e682eea20b0bac177806d039a09b411b50e3868e438a881c06f086e0d1c1f446678d0a199a880c0f1003e07ea177c66b05dd43fe1ce8e748e3701541c546b78e361dac35b50fd8b2a167c30f50fb814602a401250f9839e074430f50f780aa10dc1c550f580aa197c31d8392a1e7197426850f1888202c2877c0d708f53bae7a58eeb091e3d0a876c63b0cc9070601080f8837b025c05281bc8377070404c81baa1d7131433350e98c42199a873c53f0866119a872c7930e59438e037843707c115262a48676a1c314f433b451b999e136c66c45198a3602b428c50df831a14fc219851ca1bb18b42608648a1b7174c86cc6150c0e19da86bc26f047143560e98234a1a7191c2b890d18f0e1d463cb8750a19f174c33b50cd81ae03840b550cb88ae117c05850c98c4e16bc2eb90c78c8e19f43c290c58f361e62861c62b095e1922860c62d0c9142fe32485fb052142f614182f505b1085e0e9826b042d) (ReplayFast.packedGroup 6 0x36042eb843519dd024e05c8d7102fa00a46c08427018e3582014c029083a108420d81c30daa05ca016c66922bd00a60998029026a07fc6c78d7919ca018c00080491aa600b4049817f019745c46c3402d8d5a1e5439480cb1ac209b401640cb8cd2440c6be84d700c6171406583d5066e11246ba8d8b07662fe209ac0290173135c6b88d8f044e04d449080b8826b01b48ce8d53044602bc0164029826635e421f80290bc904ce26b86690c26182c1bd8135026607fc6c785af19ea354a099c1350266000433485211ae202e46c74135826645340998ab1000219a46828333018f018c02491cb01261ab43ca86c30446135c00086690cd646b44178135018e033468443339ae2358426d826f066504ce26b86c9235604cc0ff82278cd219ac8d686ab1b1d04ce36480af000219ac22081330bde33b48b041338876110436491ab015e0e7c26b8001009219a4335872d062a0a6415682b90d7204cc3628c75044e2d62099c39f00c6012404986af0f061c6435a8d031b2233c409946c59b0e124c68746b986f6359c6b28d0b06721b1424986b90e3e0e02396c43b015e018c0248d070d9246ac6b046c986f6135c33486130c16344c2d786c902fe363c6a98d870e5a163421c8c990b8a35f2364cd1319ca02bc0318001009219ac049872d0d5e1e0c3648d15062a363c14c91811aa53456689872d0446135c1bd860b0c2616bc334866b1aa646b46c7858d16c533966728d8e9a271104689817f1b0d344e3968d1304be354a689c0af087635f4678c0630092024c35787830e3233c2684c10b1a1d1cb6057802d1aa50cce03180490e5a0cca683d1cb06670ccc0494d058a4217ba681c38100060ce40838d188d57176c5b245ef82fa05fc6cd43338bde1abc3c187190d5a1e5436186910d560ccc6cb4d018f2a1ca21f2c06f07c9070e334841f0836070a67ac58d0bb63262678c5ef0d210cce0be84d700c6000c19c813505ae0cca677d14d1b1d33b615c831499d719a41f4c06f07d133961338d5289b32d1c2f18b4481e701bc334843907d20d04000851d07ca0b5c6c086cb21be1164096816d0cd635d46758d35073603ca26bc66909ae000434984d88d6305f403186b089b313646be4ce188822ac613985ea924300048b4472d84ca354a36ac6690002110429046b1819a0a748b144d789ae361a348c41b00920ce434846ab80921a461cf83828bdf162c2f345078cd601b411e80150cde19ac0368239047a02c40e685068a5f10ec2f545078182097226dc66b00da09bc11e80230cd210ec1f44427886a0f5e13785ea866719ac6b2806d233a09bc11e8d59039a08646a542298d62024a0bac7830d2105ce33491468267124c68c40cb8b8a0f5a000c001019635c40ff85ef1b1503ce0a989208197362c00085ef1b1e032c69a86791b0e065c08c8d0e8197063405cc6791b0d01663558092800302b405585eb000100a66c5859b1af100060658195000200a413382691aa900a66ae82651b39000605c80cb031206548e480ab013e19ac0148d5d1a8a36746da80011ad208f40e682191a9d00066a18d2f00c605cc024914901261ab43ca86d50d8602b404c809f0cd20b5c0e48229047e340409781330006000426d8daf22060f941f48dab07d60d040ba8da319e20e6c36585071b6100a605c80cb032a47246a186690052356c6cd8d2d00b2359c16b80f3084e10ac0e1d15b1b5903ce02c8d670392350c696806302e602b404f80490cd2024c35686af0f2a1e0c36a8719045a17146d6910307d2369c19983410b1a471c6cf40598156027c335823d039a08646a640298052354c055802d84321c52014cd431a4e10b405c81730092018c04986af0f061c6435687950e521b0c35587930d46032c0c48195015a027c33480f322060f941f483eb0666070c1a084450d9614bc016805919de054c014402d80c6355c672802d02a601d202cc063009216341c18059073605d4676452f809234c469d8d390b1a471a0e1c09f015a19a40658195031210b40b9804900c6024c35687950d861ca407983e90666440c35787830e32070c6988d3f1a760e7c8b341c38196062404f8669015a065421681730092018c04986ad0f2a1b0c39480f307ca0fac88186ab0f261cb433c8d991b2a14bc1cf845081e7018c2168173038619e46cb84db0b8a03ca0e1c6690cd6070c69b40b98196062405c8d34838734f416b85c509b62d92065cab10156027c3358d090196342c11e81cd0432341a065cab1015a02ac6908ab11a12097c8e48d1f238a350c681806302e602ac02480cb1a32136c2e286791a26455c68280b901261ab43ca86c30e5203ce1eb800302aa04c2065c1c31a86340c0318173015a027c024866922060fa468b8021001e0ccc1a0858d1a2a00b41cd83830e2e1c643ca87830d1e1abc0028093019602e40598cf51a0a33840b480f2a3932ac40cb8d0e838702ac04f866b0386072411e8d0a9563185c30580fd023247248ea82f3058a350c6938d3504320a740c68d8701562ac416b8714956319a43358ab11565475608c80fd015635c48ab8d348ef71e5c3bd8602956319ac2868ab0a3a30be45584d4985f235228e4c0ab015a47448e451d38cd219ac56282fb1641474608c8d31031a356c05580fd22ae19e46aa51cf867e0dca8e6c0ad015617aa8e5c2611ae1)) (q (ReplayFast.packedGroup 6 0x176c33e4379916a224446b86210cd20de446086768fd709b4189437980c201941bc88cd0ba223543f588798ed21b7c123437986f2174c43c43798fd60de46b0887886f31da436f837891831a1446050df8ade435e3938764a1ab0a546adc5ff0ae50de603080651ab50dc61b8800f06f13ea634d85f69e8f1da4772c6df048936d6060808c9b6300f4201834106e536be1ad856e89bb143426e489191221e1c3b188d485bb0bdc16e4dad80c2019412348d580ce019446a4dab810e05040b74da78d12152a6d1c5050cf5367e13d82f90545367630c85830b02010c1a183729b371d6436b48a98a0a44ea448cd871122128c4544d998df244648c448d591aa365e2ed85ca9b2b06cc1964d9185e60baa6c7c14109d1362e2b180249b0f189c3244d8184da0c426bec6230d8535a62b18561004923066b488c09af3467c18d4d75836206ac05848799aea21e245ac8b509e222426bac4fd112135c6179831a9ad313dc4484d6784fa0b7a6b1c1cd046d35862e788d5119a357603380651aad356e0f382489ab31e243b24d578ab217326aac26d05ca460a6a9c069017e02c26a7c00b03e90ec619f83b10e35353601e808a9a970f941f48341082d352601f81fa8197063406180ca9a8b188c0fd4d439a7e41441d390469a7f0e6c1d0904a9a7b063c06c81469a77174c20a4d39813a026c2f54d37816e00cc1fb80768297051c0a580e109cd34d605784629a6300e407b4d2d8a8e19da693c18b037d3486219851e9a3f347c08a81231f51347e772811d1e8d346615582b706970d2c1a4861e9a2f0d141b94d158622342c1894d13815606da687c18b036d342e14282ee9a130c0c0584275833209d2683c3350701341621e839284eb09d48784d03887a0e4267ec43d0e3533d600f80f699e309f416c4cef87ee01d2676c3750b9e104a672c02303f5337e218871a99bb0a4466cd13519ab1c0c18c4cd1817e06da129c2530ced333e1918676999b0cfc38d4cc98cba1332663c2750bd9330e29b8466997f441c0fa4cb9867e0e4a65ac01503e92d8e3a286e096b30cd41c14ab188620e4a3cdc57f06e91e5e0ca810e81f3007c07c47958182102404647938e120c6a1a2c3450686187a3c5c03b04a61034046478184ea0c4a3bfc2a10dda1b823bec0d102150b0e01c91b485770aec30882c28383003c0e040938846024a358c2650d611de631090f48eeb00fc88047678cd6441228dc0010a351d7601f81f487a70ea487f43878c4243aa097c063025d01de030807684570194115413180c604c21c1c04f07050e1603383d28703013c1c04209809e0e1a083c04f0709013602682088097012c08343d180ce0f4203ac06100e908b6032822c8ea71e2c3be474d8f161d7239ec78b0e791c8e3c587228de31e2c37846cf8f161b3a35ec78b0d791c9e3c587528db31e5c36c40598f260162385c7930e4d1c2638587088dfb1c2c37e46eb8e161baa36fc70b0dbd1b4e38586d28e831d343a047358e9a1cd23b0c7750ecd1d7e3ba875e8e4b1dd439247558eea1d523a2c79b0e891d663cd87608dff1e6c3ac468f8dfe1a3a397c6ff0e5d1c4e37f8712800b1e54002470f8f2a1c3a301c7810c051d1e3bf86028e8b1de430145038e8a140a347c7470a0500163478004818f10c4063492180da4432417c06d2221199e31086668f071884876476b8186439a1f0c06f07c102460348090811b01a404645838c46160a107c053041d0f8e03783e287cf01bc1f3421380a6084a108c053042108560298214847b01b411e423580da08d211bc06d046d08e603682388e5b01b486a423b80da08ea175c66b05d5197e310865e89d319a427444eb8cd213aa276c66909d9139e33484e6871b01541c6411180a20442045c069011502260348088811f01a4047410b80a2042a2c0c6230b01162631185888b0b188c2c245878c46161a330c6210cc1199631086648cc7188433142f18cd60bc2176c66b05d90ba633582e8829301ac0a4414780d6051a1c7c055071d0e4602a83908e530d1c87b421780a6085a38cc00119b11c560008cd48dbb000466846d580023332364c00119711b160008cb48d87173c33b46c1831201448a946b98812118a35ac68b0ced1abe37386ad8eea1b72355c40b0a911a5e8cb8a428bdf062408745078ba6095a26bc689219d109e0b4803901f510960c6853b03710e4e02a83928837063428f44198186118a1eac6a30f261b0219bc001198d0cce0f590d28213014c0c482b30211089e0e581fa83ff000466e41c380da435a0bec43d0b5d05d60008cce82e701b4337866b0ed608e20a6c001198504d60008cde8267000466440cb886602c205cc00502ea1a9a014ccbf000300a4334866b00d600040a680d31ac6343c08a8cfc805300a469340938092019c34b869080b71ddc016c70b0e120c7a014c05b012604d405c8d710266024c00080291af200b421280ca81e735248e94029812600a421184291afa03cc6c34133812604cc09ad1651b1d04ce0498d6108320f5a063c053076a168c1c840938052135c00086691b02024c0638d8f026635e40168431026a35842e28d8b076a01745fc413584da141a099c1ff1aa6363c33486130c1619bc335837b0b1a16bc64c8b63043204cc11185c5044a35f450886cb04b104ce6b0826d0e29031e04980b98052) (ReplayFast.packedGroup 6 0x86480881fb0b6e409c7f15243a47a41fc74050a9a47a069c83f80551d020e7c8544f5980a6014408e81251eb148f60d3844500aa001c00a8e2d24a60f2492185b703f648f2929c80109521ffa921c44500aa0f242db88bb1116127c451523d83d6014470c811d1ecd337613d8cdca46744d48f6c703063d42ce2d890b3089a398285dc05500a6405a85cc1eb208142ce2d885b7248520163f882071009429610c8e44a0832334815d17d052140460288f6b1c4604647ea4fdb82463c127d5cdef022e374a7bbc05300a238ac7ba81191fb53d8e02980511ec637ac0918ed89ec7014c08e81171b9d38b671688a1097e216a716c4a9095a218a434c88f040e20520d3d07f10d2014c0038015034e3854716902b043242e480881fb0b6e3eaa716ce2d00a23e12730c81b040e22fa716c869034e047470ac05500a23a046fe848f1ce5069e4349041114238b47b18e811cc2210c0528097034e06fc70a4e6180a237f41638819023639841908e149ec721a48208e2d00aa02a405380531ec60b1c40c805d040e216c453863b0b6a49527b1c8a110863ddc052809700a2069c0df8f629eef21a442188a1014a025c0df81a7023a3fba716c05100a640ac716811d1eed410683f90409f57014402a80a9012e119c8598fab214a0e84857c48f10b542264538207103141fe05480a50a3d40be72a811b1be121a605480a50a3e21a27dbcef91f6e37540288ff1822637c27dbc0511c1e3be677c8119023e3b7a77ccef9022a3d727c7c013000e03da73ec1151f1d21a681780a5012e41fc32e86551cfa06fc163923110d139f6817907f0cba3edc9188e7c9f6f3fc47db507fa05e48ca7f4c1191fd13fc608c8ff09f6f01447db4e6180a237f414e8e60a05f0294054851f20fe0144817908924a6495c40e91ed114d422605280a90a3e41fc0288fb7014a02a428f907f0026001c84490af058e48f407b81051bc221fc07687fea15f0294054851f012e004c00381bf1c2a044c07b8de0a1130454009800701ee3d42817c0a9014e0154029858b0bda40bc857858d217541fe32e83bf20fd41de83b858d2111495e05480a700aa014c31d92558bd616b2929c0a7014a014c02882bb0c7a0b048fd8285062149462ee867aa49f0be4896924d8632492e38487a4a49305040b55247a26a0a4a813c863034e20e2807c10510b521a60038015201e07ec91d8e7f00a601744098869040e409a423c84709ee20fa807c0531cfe409c10c900ea48b08647fa52439026081c4345241914248fe27b887ea47b206c27b8814a477015402992398abe16aa91bc055207548d6003801503f548ce83f92318152025c233522f801a083a916c28505d548ae0c7810a87c30d041f0522989c2431a913c1d7041d48961a7861ea1c7138c871404d84be0132911c12d079a13aa910cd750aa1487e3ac86e0a43b042c162521ba43603a40768962a437241c0758a7c8f8b48643d880ed0f89486607580e90ff143567848f0d091e3b5a558c66b0ced1cde34486768bfb0f1c55883ca8ae70d6c39b84890bfa18042b9917d05251cde39987370eaa1bac86a521786b648562ac856ea427484c3aa85710bf217fc32391370529484e373878d052a17ec32352118316451a907c76f0bed48360b6816b007202328fbc55f23ed482e2ed90df8ab2437c2e352098ab21d3c3ac85c6a40f17642ae85c6a40b174c0438258a4070d941b68024a4030be418d4091807a02428ffc7270ee147f631d91fb8d0e19828fcd135052933b60378069003a00246768410a3ef16cc2c051f583ce15d28f9c4490be147c6037806b09d547be19c872aa3db04147c951eb88b2154a8f4d0c50cf9479e07691e58526478e37587910c91478631191df8ba219da8eec62d21a547562b8917d8eaa1b9a76dc27b01d20a4a769c27b05253a1e034806b02dd1ee6034806b0f71220e0f2881784f645f23fecef502a63a1a3e7c2fb061d1f363c486468f9315642b847b9836605b216bc2d7003301a400c800900d61ed607b816e85af1ed416b87b909fe205a3dac7b501d603a43fe47b58f6a03b43e442d780de01ac16b84ff09e21ef43da87cf05060a4c27684eb0dc211ac3e685050e7218e408284a5092d0b5e00c800901e24754036806b10521ff414182930dc21bb44418639020a0a8c76d82d71da5476e31c9124a3b31bac39b51d78012006c0fa51d5813e006408851d3844a0b7c2e491cb8ec21bea8e4c009003607ea88ed11d0f3d471e23384128fe703bc3f951c58ea61e7a8dac26b03a608428d6c03d011907660ec81db0c3d467630f81db05dd460e0e58210a30306441728146a2e318bc33e5169880219da8b3c18d0161459621f8390a17f0c6c3818705226a1e2485f47998f321e128b0c57522bf4344323515b8ab215ca8abd147016201ac17751539ab217227a7c5f31ddf1a6c3c64d1f9a3e3bbc08a81231f6a17147bd4eef9e9e047476d85c51ddd3d3e79185c51e9d452616486629d271634749412f82f60334097514780da09b4058511184e2083a886c0df218d44160218024a203159487fc63f0c3d43de0c780d9022143d62e490f185e6088c17450ed86220b8c68a50eba2321c12873c2ff1ac30a1417448d7810e05c246ac5dd0be523362ab85709183164445ac6ff0e9d03ee343867681eb03ec00580f49123))) (q (q (ReplayFast.packedGroup 6 0x1aa40548097008e004c03080b5006608a4132825f08c6392c71983eb00ea053c0a991811c0d082602a8e4f00a237c424984290152029c38f82090b1616342f68e5a8007017402a80031f1e376a101c5430cee02a404b840b08c5000e133850503360a6c392805d00060e540288f8f1b8e124c6f188a31985000e133851b05361c9402e904f0cee150c0d28493000506960288df5072e37e2001c72500ba0a6c82782670a363d2433b8543034a1a2432d842902f2127445688430c4e19243c6869b10e2000c20b41a584063772001c8430f561274023819f034a1f2c001816722861ac470248718f56099c2148179053612740238871089217c40d280028a37141405480a500a2005c00986690d9233ac89e84930a362272827c013000e03dc6594cc38ce6330c2a848a38c4219743428e6b03fe21fc1ad835711461b0c4384f45872a01443648cb71bea0e5c6fc8dff0a8619747a24f4980ba014c7c78dce9e8b19dc661c0a9012e330a773c545246134fe2af85808e4b004c00380f70536413c8558ee70e4a378c7a4854502323c02392c2671e8a0a6c69f904f21563b9c2498353093a197489983ad0e4a1e3432588aca2670a6c69f865d072a17042bf80531e2642e610c8f049dcf1b141ca86a300a23b9c1f88df6a157413c1ca92311e4d413e7a2839f1ba53d1669f829b1f1e01547a28f518cba3cbe1ca84cc9e3b17742c7469d8d3a192a716c5dd05f245c269fcd3f072a0cdc14d923107e21a8c6fbc5430ced34fe69f8f8f1e5d34fe69f800700260e7c07b8dd49a7f01547c78f2c8a5714ac72783a720d514ae1d083991c990a6e133829b1e3a34fc722852b1ea214141ca848b209e38b2295c0550a0a01447378e711bee39d4295848d1142413e2a58659098622b269fc0551a7e42ac1d4904ea15701548284d3f87420e7c82c429b80a20a6c89983a11f060a6c89983a120ba099c899829b2172124c1ca90ab1a7d44ce02a80511efe099c14d90b9072a01546a19051091a42ac82a50b9853640fc1d0923685370e5402a805121720cdc7278df11caa33141cc8e4d07e20a6c2a48f18a17339141338e4700aa38fc1ca848b073238f4855c4450d460fc485590b3829a19da855c659115a17dc7f7ceef23213c7602a8f1d1fde0e84854c39f20f93fbe83a8f77875241ca7a8cf3f1d060e7473f4f43a1360e9c8554f3f87423cfa7a0c49311413cfe1cf90b49e7b45f42ba43f18152025c1f84f398f32464278ec0551c9e39541ce8e529e33046c7074f178026001c0784f0fa2f63b4a351c017000e188c1ba43f1880e118a02cc41d008e3c3c71a806504be016435185c10152025c00b80070b9e17442be808d07c638746e08e6504820fc403b4f0f814e005411b85d10b813c2e0a0922c84cf3e3c1334f09a3c64622771c017000e0dd42e783729987118c2e785c0867b07ac400429fa14e0ea4855426784ce01546ed829f1e7e3d1410180531e2e0e543cd82191e110cee1ca8017000e0dca14fc05504ce376c7a180511dc60a6c29b811d1e810a6e1ca923084cf0e5405480971ba60e7c1d082671e9a3d246618f5084cf374c1ca826724620e6c1cf8f3905363cdc785429b80a6086478c4267872a374c1cd83a1073e014c133829b1e323ddc79c429b8a6e3cec029879b1fdd099e0298f1d1e7a1e6c10c8f0e80071634133916f22d60824001833d0676458c14f829b0c8a1d143c250878abe160a836c5c10b7e157c2c34fb78aae15ba2d6d135052d16a62d6860d0b513e1e0528097037d3dde3cd82191e153d7e1cd906c8f37005c003879a9e6f15fc91a4efd80aa01447af81151df93806313867a9b93174c04384169b771b8c3c34db9a272192a6dbcdb91b9636dc0a98dc89b7336e46dd81571c0136e60ad81511b713c7e0f685749e2b029404b81bf02051ea603080670f5236fc2018e509e23069c727481b889a206a402cf77100a197402b80a5012e004c0038e2f837e223e07b810291171b948c448059116201408a8119014a015c04b81bf0026001c07b8f00911720140528057012e06fc0288f6500a2004c003811f01ee3bb2402c0511bfe029402b8097037e385c0098007022603dc6f147a780a237fa1bfc46d2265080e02a8203073e0e9479b420380aa376c1cb8dd8820701447db4057820601447bb80570cba194402982c104f202a405284c90a3e16dc2da82030026001c07b8887100203b479942038406081627b87f8840713dc44590b9111d040e02b81031eee13242da886909ee39820d3c39f074a41aa081cf7700ae1974081805300a2004c0038f71022a03dc78a410380a6389a02bd0271eee069c843865500a23e1c009800701ee015408180571e8a045473a410380a63c7c08a8e2e80af004c00380f7002a015c91d81fb1c8e045410c8f1080af1074009800701ee011c8448805020a040c07f87a7102a2074076820504060dfc6f180bb00ae1caa843d07f210d409e31e82c723f5403e8ef81fa9eef069c222805500a248f48548f772262403c1e4881320fe216c0828fb0a01f3ddc89890a9247a069c02980512486204c81390b3201e3dd2921c5b7204f490c91e8053000e00540fd9011a03208647ff4fef9e3608647864f77814a025c0df9243215248f40d3844500aa3ddc1e4902720fe3fba7bbc0a5012e06fc00380151eee) (ReplayFast.packedGroup 6 0x477e22685f0a3b318bc92851ab8ab233128d2c63b0b4946062ee8bc6a2f717746345163a2320a5a891c1052245450e284850b188944e68d2831e8b5b16b43c351338a1a493a855c5592156485a897d0c5230d43ce1798f38a1af003c0fd50bb802a029c11e40fb8c4203ea859cd6722524612855d0d70b991e663cc8648a09f0df42c750178bb603227fdc2f716e13eb60e685869f3f1164262854a9ed30da42c34f518bb6450a7a4c043082d0dae1b584169e8b1a848c34f439b2e176c79fc7610f4219f279bcd7921813cbe1b781f30b0d3c763c491909a5718cc17c8d2a9e3317748b84efd830e02c2773c36f082d1fde00187f68f83000c3e04e7da3b20a5a728c00310a9390622685f69b8b074c135823c9a5f12c4259849f17e534ae10380b899df18bc78e40938176024a2f3c4450bcd1eae05b8cee89bb11cc26e41d583aa1eaa694c0d92455349617c912c9a4706643c043878d0a0e1a26dc0630cd2019c69591031a52019469291ab1a46136c69786130c16371228dc0a500aa1b5433480a90a36148438c44cf8326133a396c26b0e5938ce20282511bb7376c70e808c9c4f441c8974e1d801a003c70dc237015e0f8a708c14109d5381e0a08df989d218741774ddd80c601946b34ddb8136027411b802307c537667fd82191c8137162c685af06f10ec621e83b09b8318441744dbf83da09226acc7ed0ba2233a6a1c1b30aa134b60e5820e90cf1314433835d10ad332614282bc998b07ac2b84cc38c6219ea65ac8091243228c3b189078ede23062ed85f29147019c0328d969143079c466421d843a2334438c7510d99206e00f800b03f51eae15482128f53072c10947a79ab219223cdc5f71dde192a3c5c61d05811c96060808e809b072402646b989e213fc27e89508d633be472a46a39df237c477c8f188bcf0e7c38f43d38bba176c603429f853e39fc1e98e82853f3cfc14f45e58aea150e8ff85f2899f038491443f18c3e0d1419dc5670049032631380c885430bbc18a426783a62482132c265202d080e10188e103d623b2101c1e503ce241a0d2c5e5015e179a05cc5dd0cfa1e7c378874d054217fc2c840598aae23342ee88c0806f129425484af18c100c60188887094e21fa018c4b309462282001c051000600dc101803107423e0a018c0511bdd000e01b803104060e54001805921e61e9a02cc3950152025c233839f00a23e02001c0370006016405c854500a2047c7ad40b980a200dc3648059196e080c0188df7072a0fc47a2405980a200dc6f78395040600dc02c805100a60e7c7d68f730f3608647b4405980a206941cd839f1f3d00de0018115017200dc00180310406044c02c8f2e838b05940454059872a19741338058817300dc0188f5101720e5401b8003038a045473f82679dce385a0e2c11300050326350867a8173000c0898203073e0e5401b80310172071406490f31c2d032600b800701920dcc0a686a30cee10346de41c58172080c1cf83950d4600dc01881c5029a151c19d82671b8a1c9420681b30a85099e351865d216615ec2e041c5873e0e546648e168173080c01b80b9006103261938f8681730e5466483950d460e7c7718017015201c405c8ceb000e0dcc0648e170a8e45a2064c39509a2196c33b40b9888a0e5400b800706e63b8c209405783ea161a023c47b0c3d00de00181150006045c72240358c1e18741624031800600c401a8115022e395201ac031040601446f883a11f2100c600180e50206080c1ca8051006237c41cf8ee71cf900c600180e50206080c1ca80a5012e045401a80310926395c29d81bf00ae133a01ac00301ca040c10183951c9a0e5c7738e528063000c08a8cc501ca040c19b8395006a3c542a38030806b014c00181151c4e0e5407281031dce394c1338e1b038a00d400b8007008e00dc1b940478006039408181b30f9603a43ff4037800604541f587a9019203940818203014a025c02381b9029e00dc20684011b7e394405b8075067202e2133c003022a0e543cd8e58806f014c00181151c4e33140728103066e01443588676806b014c00181151c4e33140728103066e0e54052809700a200bc01b80351b7e393470d82670f1619dc7298547037e1ac619282bb1c960a7440d429b853a2062133c0a9012e1ae2101c2030006014402a8267022a3e32133c29b04061ac479b82668e4b029404b8007036e06e4045840d0e6d1ac602a905485370a6c1018055072a1ac47a18ee70e3d1ac6101805505361c947a886b08e4b01541ca8ee71a851c7e84d83a5214d1ac635883a9074e425a358d099074a428a2a1cd2d1f0d0a6e10180030536039477e426780aa099a14dc203023e000a133d0bb04cb08647fc4209800e32d2101c0551c7d060e32e8e7480633b8c33b4003872a02a404b800308ce017439280550062393c72683971ca500c6392805d006202d602a8e7500b339ac1cb8e7e80630a6c001839521e5000e02e87250536099c02a8f49000602d471f904f072a014428d82031bb237d47088183092615146968e67084e228c7358dc1016e01640188e1d0afa1702101c2030a8a3e3c6e54203872e390a05ac00300ba1c9414d80551c9e393470783970a8a394a001cf4900ba1c9414d8267072a01540bc8003066e33147278e4d08520e5c19a8e53041202d41018dbe816b)) (q (ReplayFast.packedGroup 6 0x8cc05843f18c464d8c1f890fb00a6015405385eb0b5d30066008d2f098200dc6274c01a7064b1c600538b80ae0da42639387021a1a8a9c4c4ef18b14e1e2e78fad00ae0da41b78367050a4ad48738f31027204f413393570c7e4de42df925ea6f34de49b65383988e31842558bde9f5b1a2c9a74f3180d6006c9864c019802128463f46a39f22395408a8f3080af4d3c2e786a324a61a2c02b928b270601a40418fad21ce19049c39363002603dc16781f50b0e186c986816502054e1e2e7928b270601a4041936326d91a8e2e780570d454e1608582ba8d474d3c34584c70b9e4a2c034808300fa3eb4873938726da4da400f938505d2043407b8323064a1a8a9c3c0a924ca119c20753858d16439c00f828b021a03dc1748323064a1ac27d6cfad014e08cc9b653838c32187423d8587027a1d9a02bc023001e158402b53818aba17642e4537f8872147a9bec4a914bd4dee285850915094dd602a809701524dd29bcc0a7046d4dde986816b02de00340d7808ca6eb11941e25373a6ce0bac0c5816aa6e30bac176806d26d14dbe035806d05d94db69b4802526d704f4986536985160a34012536782d605bc05f81bea5174a2c20a536586322ef29b1c6230cd60a2c2b1861ea6c3176c70051718aba178c87a91708ccb16c4332535f835e0cba9aec5dd08d14d6e99682f326b3493433e535785fe0a1490e535583ca0a42661c50d19851af62c086bd0b114b7686292dca6a716ac2d3843f0e354d46055819922354a5657592952595494e2e79252a69f188c2e78ab0a69b49ac17c924ca69731442798c10a693176c9a3cf4f23214d16371879ca65b18f4142932ca687176c318867ca6831b6c3828319063e0bcc0cd82e902e2088c0388246a67f173c69f5163a2c61b6a99ec5db0b8e17e433e533b8db61c14122824b044601c41748d7102e14ce612293378d5a4cd63838318a42703940cd816aa2c307b48b0848724254cce0f292b6a66313f461a497f92fe13dc27d896692ff317c27f897ea65f381c70d85cf25414cb617582e9027204f4133921ca6574c9c994c4f709de315a993d2e318bd0fc6335802505160fc2960d0e705fe4b02992c1ed2637189c98d5323a26a1cea990c34107cd4c7e5db8a13192a2c2498ec1ed19b94c6e8c890d30f0e17fc371516183da458478f93198bf640aa98bc5ad0c954c56074819f0dc94c4e50a92b916154c4631f85670c3d4c3e13382e8a6171864307930aa61b0bbc175826d046d4c2e10585aea1a34344322530981ca3b4a968c55d25a14c1e966915aa60b475414b5303850a0c24174530185f2430479b87850a52431489652ff98aa13cc60a52fd8bc6481c8a79170a5f7188433582850c7a187a7d6cfad046d4be657584ef15d94bde4fa84ef13ed4bd60f28244a5e711cc4f94961a5e613bc27a8960a5e7314427d895ea5e31a6432342f1850a0bc2977c1ed25db0be466e515fa2be4852975c473189d4ba6903914f25b925c627f8970985313c427e8c28a5cf184410785aea5cb03b49464fad8ac63eb2971c4f109ee323a4b8c4f109ee25c2970c04306e94b7e18f849d0336153296ec5e30c5e19ea96dc1e721a5309e27884fd09ee309a96cd21f05214b5e11190e6a5ab0a1487382ff0c7a0b1c13382bca5a70c2c8a352d186fa12ac968491989ee2462968c6490f1a1d7c2c74d71833635c2897c2eb0c920bcc89787849b1716242c1836f1b154b3e95b8af2a59b45f414b52cba49a49aa950d2a107b6050470384e90c3218743b382eb0b0e09b4201836f046e05b43da801524211af630d876682571c1435e812aa593132432f52c7894612dc5f5447f8ab209ec31992b70dce1b843aa874508fe456a962c1ed25234a448604dbb83da09ec6dd86488f6b01f43da52c3a1d60a5a960c26719914afe0cd831ea57b43c433e52bb8c52191a95cc1ed256f09ec1485225869a489270ec4a3096631e270dce1b1c3a376c0a087b4a56b0a1417f82ea9c37007c0108e1aa567000c409495392a64acc4a784f912c14ace27d85011821254e27e84f709fe254a958c03b01154abe4b4850118314ab65c3850112654aae8be8294a55310bc2a552a78bc6329a372c2f90dc94a96060808aa54711142a552a188f20514274529f83d6233294ec42f07c54406335828522014a6e1a3843707c54a660578312a52f44ec3c9c7930f494a5617c8aeaa52711bc2368c70a52309ec6dd4ea380c2018c7538ea32456018c0308379236a163474d528f8c7616ba946c5ad0c914a2e1f4842f082d4a260568312a50f00841f452858eca1c9c90a486d800621b241cc00310713cde17c8f36a507000c4355281a0da162293fc01f004208f405783e8a4bb02ac056925c9acf04b46b3527d8042003c07b527b89de2e6a93cc3691b91116e22d80b0a4ef03b41495265802e499293ac6210d0a19da939d1a90c9149c60cd816ca4df129c624526d8eb21db2935c63305f219f2934c0e5025a05ba933c13902d9499605483e8a4c711142f85261a25233c2890c2f723224484678525f83b607342c1525d847a008c1f447a78c521e9c903525b9e3a1e7a92cc4a3096e2fc292bc4b3096e2ffa92ad12b0cf9494e1b491f6a4a3063c06c8148a4870be451a523d8186119a372c6e51da548ae2d8855f234934fe2d88d3ea4531d8c8fdc76f0be1) (q (ReplayFast.packedGroup 6 0x198c2db84c8a7431a6c383539f8972298a9cdc0dd02194e2e2ee9346a54317cc3b792a10ed94dde21c83e4a6e710bc1f2536d879a103a964c3cd06a6103a950c763218a45c294ac3f10f131e2466ec4f709de29e23c4ca7b09e22a421f8c78907e21a1c9a78cdd02824cbc94a930d26ee33d60068cf4a52b050430e828d09da10e41f1800f209b03dc9c94cdd8f124e2c1f84bf582824132458d3930f0300f40b743f180ae22c41f88141265e4a842828c91100a1af42cc87eb0c3a0a34276843907c6003c1a08bf5272516660a0805725420a1466e92fa87e322c42cc83f10f02309a91dcb990bb64a527d6d2030b0136c62ed926a8b33166445881a50bb641822ccd3290b311e0602b863b2476157c2e7937924a61af42c18581064604e41b3936d26e6072c3c085a687e3015c31d855f0c4619ac14292fb07e23eb409e92c91b6219cc330932d08f60ab41a585aaa593157c97d863b1b3a19cc964534584ce471e15682e887e30a14798855f0b9e4de42c0836707e122c68e39345028222c29c6c7eb0c3a4d8e9bf84eca68b471c61347eb85de1fac17553318c5e2fba8e3c057269e19648e385b1034a176c82251c78b32471c27c84f7182d3a1e006801f1d0d471e2cc80570b624d3c32c84f7238d47e600f802308f5471e0d28c69220f1774822504d8c3a337623c930d001a3a1a5fad1a10b09221e2ae92e90ea60f345fa459980ae1664343934f110e4b54613932f0a0a413427e8cdd13d9413657691c704f64d147004cdd98222b8c13d8e0103ca03b48fc879c97eb11ac27645998b322fd466e4fad850a18f4986802326c5337661388b1a65e32449cf8889a73606fa443d33118bd166602b8bf519ba221c44485990a0a201435e8889269e176c45846bd8b9e1af41b4836f0646441a458c5cf100a16dc19188af8b6206949c693a30c3a1204276904d07ba0dbc9b4488989e24d3c4589379115e441c2ed93a8910f33745fa888711122e6c2ed8fad0b3214149c68285249e2bb29c6c5db21ea17ca7d6c05726f2441c2d88fad197e06948014cdd80ae173c9a78bf518be2ef497185990a0a33749278b0e99bb4a84142863d261a4e3466e85b7274631f42508bfe97eb015c0a08bf527171a1c9a78c2697eb05045fa8c269b6334fc1b2847a99bb175c2ee8ca50b62082c2d34bf580ae173c0a09379269e01ac9d084f125c622bc5d885db27164ea42c0858306ce077c6d88bf526d20ba458182f319b92fd60a0806b26f222bc9c585cf269e4ea42c0836917ea12e49d353a98b6219640d29044a74f01ac0a09379115e4e2c9a793a30282173c09e92fb0b020d9c23d53a38b62195c0d2905ea743050462f8b9b0bb617cc3b690c524d64be414293a121eb1dbc3b68763218a19ec34085f921e94e861428c5f0bb6050462884d50be6496e3b7876d0ec643146cb90f12679015e92d80570f124e6627b9398a73f3244906939b813a147a9ccc4f914d5496e02b878914e329ec27e8a708f13015c3c490dda7464e7a700c5db0c6619ea3c4d39927364cbc28280571c02050495a84f709f2305c56f93610f3e1e2486e4e01a4b64e640a0939b256a015c27e8c3515c609ec316932f0a0a176c700879d0f3e44d43c482930906192292dd39918be4cbc28285db24b638029cdd39b2742015c9d1c4f727454e96189911aa74713e460c53a1a736015c9cfcc6109fa30da9cec43907c54e6e9cc8057265e14149cd84f709f2305c31385db1c021e7c3d087890d36192429885f4a73705049ce84fd186a2e342ed8e01249e1e949cd8ae2a73b317c5cd85db1c02493c3d28aed27371c241428d9106314cbe0a0932f09d54e6602b8c26a72f09cc10753958ce616229a5c55f0b0930762518c1c984f309c9a5539382d605bc05f808ca723176c2f8538f801a008c1b9534ba69613e42778c0ea71b4a843b38582a1ff188c2af90fe97bf2f3427c8bdea717158c2b0936ca20f4a842e785810b060d9c883936ca70f29ec8ef8a5ca2a7454c3234ee78b9e020c77353838c6619f29bcc5cf001e020c1b7928aa6e746bc0fa935185160ba205cc633017112c658884b115b91a7634e8488a543186c2b1930c8c8313dc32051c783ca27da7d6c1e525ed3a1e07b93729b832bb425b8ad68d6313dc2788bb080af015c0a085991922173c28f80a301520f6c21e84410d6213b41b3836906de183c30c861d08f20094177826724be16bc2df4c91813e4d42358c43307b6103a2ccc5cf25423842191c06900de025405191c680af015c2cc8322802301ac00893708c8313c4648459986de1664320930d027a03da320c28d01ed16661b78cf486473eb402b836f06d20d9c9a785cf1d0e16646d88323064e0c946e086408647173c02b836706de3a1c2cc8db1270e3eb49a786b106460ba430d828b03ea160a6d8d25f26f1190674385cf269e4d8c9b69379012e02a493284670826040c0b2832505d9166674393871f5a146402b836f06d20d9c9a785770afe4e2c193832302d605c49c1813900fa36c4204938d0c2219042cc859f05d2110c6979378a71b15dc1f885bea717015c2bb8e87270e3eb41b4836f06ce4d3c60086b1064a16fc1f8861105d604f49c543f1a6c64db4009847b07e14d8e00f847b26c54e0e0298267258f4da417446b186d23004263816b21ee1ac2697c01503ba) (ReplayFast.packedGroup 6 0x141421e8441279a4c2c9534cc389ee179244dc61d27691d4e36c87028bcb1a0c63085e51506226c57a87532569226e63693890ab2050444d82eb05da18741118d8f0a0a327a44dc141112e226c1798303060213e460c911501620f6c2768c4f08d64f843cf9186993f176c700914f0b9117963418c6127121a0c5418ba318da15644ff8141191e2bd414285e4991f07b495c827b0c664f0437087450a0a11ac6c74c7d994613dc6334c79a50a4ef2581c4f1160531be2778c44935f12042419306918f09ec243475382824e22341c8c70ea6015c62d868318f231bc4d74c79918e1d4c02b8a1698df1d4c02b88c70d064b545868ca1153618cc563c5db04f6015c0a09115194222ec63c93b108da183c30c861d05d60bbc179830304ce451c33e83db0f3a38443bd843d088215742d78c9e942f13c464646838ea6015c4638bbb142e32345638683161931468f4876c8d07231c3a980571942176c63c932d0a1a18c4179924d0d052b1e463875300ae2eec5fa8ca0942f1d4c02b88c71776285c650814118f2316c5638285265a0bbc17985db0c62088c33e879d0f4a1b643848247063a01c49384ac7918e1d4c02b8b0d158e31e25fac2f90bb64b2a563c057153609ec2368639028222f45fa911b1b1e039425281050a0a0a4c9918496918f2b1c46389af8d0e188402b85d51561231e3a989af118e4c9a57cc05d0441231e3a989af18be26bc3a98ac725aa2c3c0a08633222a2a7413d88c3118e31f49d8846d0c32187417582ef05e60c0c133914707b638442828275087a44b4947879d279e3292563c753135e286c54e8bbd276e323c0f68c7d0c6214349e08b0f265a0bcc33f87a50e124d92506c285261e3322501c5430f9126be8a18ac725aa15643a98a03141a26bc4ce4a0d8ea62b1c96a8559141a2be4543827b03da4752506c75322862b1c96a8a030c6214349f2875322862b1c96a8a0303ce330a501ca91141a31bc58181ed0c6209ec62884878ab211b43a2874f0dc2456c2438294935f280c9eb89ae99872a1c9b393de958f450c613875322861564563932d05e64f8c661934325b2280c318850d0cfe4f9c3ce52d983da176c96e86810cfa13542fd92d926794d0e9269342a6d7007c9b553e78ea233129f1c9d317622e9c52881ed0c624f7e28693d2a6874d0c5434cc3952228349f181ed0bb64b72563c559158e330c4ce8a0d140626bc2ed847324d64f843cf4cc3a7be176c9f381ed25ba49ac6618af8a5bb15643ce87a10ea21b643b1869b22b6092c2e392dd0be94f9e5189133150d4f7e5488b0327be4c72563cbb1174e294456393d78c6211cc28693d6a7c74d0c63753df85f22c0a5b1c63916c64ada967c4f1141949de31c827b16c53e9608284ad06fa3e928a1c1410c42015c9db868715624ed42ea861d222a3cc417582ef261a0bcc1818301044600549f180b0910f09ec93b475380ae1d4c9d68753259e4b54343862100ae05049da8ab10c3218742ea8f3105d61d9c177930d222a0bcc18182671a5e0f6c7088505088210f494793c909ee19fc53e8c6515de318c3cf827b110d1d4e3a99329259e4f7c3a984f725aa4be497b91430c664f960f693d28ea74f7c96792d50d0e188402b8141276a2ac423586190c3a3cc4175876705de4c34179830304ce13dc2ea93e5222a31345798d2f0c62461c13d83db0f3e1d4c7088557088210f49478c68a7cb0504177826704460bac18182f3261a1d9c79886210d0e2ac42ea91151a5e4f8e1ed8e1127bb14149ee53e184f618e43a953df99ba4b3c02b8141276a187417582ef261a0054111830305e618843438ab10282175488a914707b6384428284f715024f762ed93cca7b704b40b553d784f64f5a9eac9a903d64f529ecc1e727a54f5e8e28e00a7ab18cc9e9c5db0cf64f468bc87c8a79f155c3bd53cda77a453c34053cb822a3e0a967d3b7259e13bc27b914326524f2c3188c44a5bb01c41a983cd25b94f2e2ed867b0f421e9434d87090bea14d418e82f305f24cb49e353c98c6218cc57d53c789ee4be29e2c4ef278713dc4fa53c19a4a44ae89592b6a6cf18c43198a2ca23705ac9b380ab0316446a9dfc5db1e7f3cfc9dec5590b914eee2ed85c8a2c707b48b18248a77307ac8be46df8dbe1f228cec66b233a4c329dbcbf52769386e0a08e1b09d54ed60a08d8f09da32449bf53b383da3c7c12486df8dbe1d5a9d8c14109da363c1ed8c910a3d4ebe202816ca75b13dc2778c52a757066c02d52cf89ee4b3a8bed2b722fa1f229d4c27b274f07b49d1d02b0f91016e02d85f690e321c411053878bee4cee9d08318a65f47fc2fb52dd888a1042967c4ef17314a5627b8a809d0f325450985750e4e4cea2c8c55d0c6e176410385908bcb3a1c986445b973e27342ec81e70bc9114e229845aa3ab4754148504d93fa07b49674d3197f2284c457c0ed03da15ca401c1eb04f6410235ec66b261a0bbc00f86bc90030d2c1c946bd804611ec0ec4599801a007c82643f182d634c40b6405790024a540a083f100ae1fe4540932f0b32141435e85db0b6216dc9c38a7f25ba1db2400d29502820fc427b8057153a2004401932f0b3214149a786bd0bb622ba9c6c5db210916660a0932f19224e8c2cc938ca7474cbc02b86870282324428f80a3015e027421c911b241a13b4190860f0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x265c53c850d0c724f621e8c057050a09e422e840509e20f4266ec685098a45221e8c55923aa0f4466e8a01135a44bc23691e688ff07b423f8ad4a3ab0f448ea51879452434c523517d89e215648be8a01135a461c4ef517da3aa33760f6917d15aa0d6c0768cdca3ab15645428a2f14c2461e236863922a2485a22ec559050a09e48a7923b230e475422e89cd13e626a48f3d3e10bb61e7c93551d58ab248ec8c381ed0ab245f43e48ae90e9e18c42398744a30f29dc5258a2b26ce176c2399157a38a49aa827c5d9209d1ad623986b4a29f015c202c6850cd649d414286110c3a05046c784ed080a05b429d9148a2871d448fd512f89e2274288dcbb521eb17642f94e879d0e2eda869c2f9249e4e1c28292a2a17f176c82fc1eb140541362ed8a029e8f27d42ed868183ce280a2ccc59926190d561aa85250f6a1a047a384fd18853d1e0a082ef04460bac17993dd1c351a063da8c6d189e18c40a082eb05de0bcc11193be86ab0d54340487982723242340c879117a1a047a2cc6d1c3b13c464e4c798c62156454185db0cf61e743cf876327c24ef496b8af490f31a046368bcb09e23274513805702820bac98682ef05e608cc11188a9035605b40389337048d1a06340887918eb13c4457ca1518ee18c42ed8a9903da4b7433e82f305d2088c7a393bc90f3015c0a082eb05de0bcc111826d1152145c1858e11079a355c3b087a111221cce318863316011a0662789ff0c62143c62c850d03ce0cca287c05702820bac177822304da22a428b81ab1c2205b41e6807110f2355a1aac05706aa06cc96a88bd158e143c34084f1189a2bcc318850d08e6041424b873b226a4134540468197f2284c62b88af152d143e26a850f03662b1c34285db0e660d6c90b8c790e9e1d4411190c50ede0ba42f882f3088a1a042828d428e672b545f489df0c6629840f688c68a1f27d457593a914f10d5602b8d2f06aa13c426a8ba113fa313428684730a1e079c62686310e662bcc99682f30cfe1e743cf87a10ea21cf434d8575092a0e5c2fb4733a7822a02287c4f117ca38742ee8dbb18d113562ed85f30bb643d426a925a86ab015c697835518ea284c5db8c5708da143c5fc835b1d0e039424487330eaa47d2743ca131d0e07b454b450f9c3a17746dd8c9886ab015c697835500ae0f442ed850f0a86485a385c76f0be5143e5be8be90c624d349ad8ad48a07492c33e43d18bb638721aac3eb0a46053c2818c450e16176c70e8bdd0be61dbc87a925b0ea2143c90a835507a1387634284c51f3e2b1c0c685210882417a6ddc63b16c534be0a0889b05d631be184830b115130be02b81b307e12d8e34284c5161716d432f4ac78d0a13148f548bd82820bac180830311533cc402b8141261a445c00a80b107b61454708489ba6d6015c0a087eb03560fc23dac7b509e213cc60c47b598b213f461746b58ab22d8a350c35b17b11a0e58592772625149602b866b0baa49d222ec46f25e5076e23792ea8193117422a80b080af1a8406480570a4a1a0c6518c5b0c4e076c13c91e71535076e064852500ae316c2788c8d028213f4618868319464dac3b3930d05de003413387b50d6a050417781db05d60bcc31388bd061622a469746b58192149402b8c5b09e2323454d84fd18621a0c651862719422c3456386b48d43032402b85250d06328c70e8c5a8bcb13dc63245258192015c292889b275914962f284f70192015c29293ad18920504313912e8a4b387493740c998de03242928c5f11364b8a292c6a10bca31bc0648285133a28c4316852499872c249628a1298df179426080c9050a1794661862718de13dc5798dbb13f933760f692ab22b5330e63786a18d421792637ccdd11360322465d3190ae10cee2b2833a8667176c96e867a8193232c0648333143607b498d85e4866715642f288cb0c4e0cca465c0c9153a03244ce88cb0c4e1492465c0c90d062a7a3ccc631020a34948c58496819313bc06445258ab24b6a0bec6270f3103260be85e50a4a032499486a18c4e31ba064c8cb26d64dec54b86a121ce4ad4133813926ae18fc54a85e301911a8654b88cb0c4e28bc3508e008a4b17940a082eb05de1494179862709ee31bc626850b1e7114960a092b5044613dc5158a771502142c661417d8bca189c0be8525278607b486993289197129c2598c448a4b17940a082eb05e6149427b88cb0c4e3d144f948cb894e12cc4f945258282189c0f684f71196129c2998525252e2e5a465c8cb174231be2ac8332919742fc909928c82fb232c66e8141276a0bac307861906120c2c0a082ef04ce088c9868015001a0bac179936b09ee4e645408a770f6a142c8ab93cd07b6175c2f184eb02fa29fa465c5e50d6a13dc46584a718dd1ad6341866b02824ed417582ef0fd6181c648818b09d6386c0b684050d69434e2ac90d2a05740ac8ad51158bee14d418f4cc38ab2327a5b1c1ed04f62d8a465c4ef278e4c045cc48a98c920f6c3c28e11218a22a22f2c68300ae31f434185e5198632a450e8a9f119607b414291149197232c3418cc3153e17943208683143a07b46548141256a4456588827b0c66121c63f48cb8d0617943208cc30d062efc9b58ca90ab22a7c50e88cb0bca050464782eb05de1d9c9868b1105e60c2c1118267001a076c27e8c370f6a34bc1ed84ed1c22) (ReplayFast.packedGroup 6 0x2af263ac13b09d93136378879e96c7035406b861e951f0b2433047338c4e1cca4d7c09d015a06fa45ec5b10c7616aa188c18b062122be8c282f724c122a6418850b1055226e895926a8f570bdc78c46bd80a2029418882ba8d6b01ec0b6468388f213a2292c2d3270911761808d0888b701ec12c44558a4a2e8a202c4bb08b90cce6c78e1108ee0f8a0edc5db08d1044608881db00ae127434481b30a9e21e42a984550a42050445e816d0c12102c55841db822212740ed840506661ad422d850f1e890cce9a4833289ab10f41e443338222076c24e8405050a0ccc26a88af09e227fa26ac49d080a0a1402b86210d0a18f499686bd05e60c2c26a914f08b22b1c7cf819b02ca148421c841106a648543ab870909e20c6c4e844d589aa27d2199c1db08b60cca287c4bb0d05101614280570282101488b82ef261a0bac22a801525a50cce142833318ea0a14287445d895e2e5a199c3330a1e22ba199ca83189e07b4318850d066510160a082ef261a101411988a888b704440ed82851a5e116c22e9149227511763d5845d03da26ba3d5c4d51e8d116e0ed828500ae19ac69786210c7a1af4342932d06160bcc9b58459158e3e7c5b1819b02c60594290843908220d4c1b1847b0c3e15542b787570ea21c9c384876f08b63a1c18d84f11741116e22d934109e2446a22dd34108b51e6689984b9094a2fca292c4a5175d076e0ed852502211ad676089fc8a4b149425d84af13e5149625d85250ab21a0e2578c4c8a4b12bc53b8ae903da477223fc47f096e128c4ee447f93e612ac4ed447da4b22f942558c4c865b2de42558b9683b704440ed8e1b0ab20cb44eb89a1136a0be413d863311221e743bd847d13fd0cb624e80570cd6149419686730ce211fc870889b0c3a363a196c5250cd60cb4697861d0c123db41fe86768a4b386c2ac85250d061ad223fc057028210143f5861d1b1e15043d5440580ae32440d5854c865b127402b854b10f20cb463b8a8f09e21ad2196ce1b02821fac13c87990d6a07b4240902a83b7076c088832d13fa282420284a113c90cb62ac832d08fe453c4cb89f313524f5c4fa447f8ab2015c3428cdd158e3e7c30881ab0a0a1484057831305d2088c23f855909e2327c4d6447f993e26a2196c0571136184466e914f22ad076e088832d03b64524202c05719ba1844697912f0809076e19680570d0a12740ed847f04f24e9c8c384a1145a434c526447f865a076c697845d09e212e423f445d89e229842508a8483b7015c342862108b233745638f9f0c2206ac28281db1a5e059429080af08720c4c20882e906a6088c772855909e2327c517432d80ae1a1424e845d22b609e49d3832ca2b7117469784d524753b960f6915b1dca1d5a8abc997277226a28a7c4b9094a27728a4c4b9094a2fc289dcc4d095a2f92899cc4f095a2f9a63bcc59094a31da889cf3d052141f65eb84f317f13f3e1cd81288fc3000c3f045cd844617327b6c14109d93cc63178c889c372c5c5e582f91c352a3e52c8a8f146e44cc54c45cd879a173270dca2715562c5c98e8bca83b7015c33587eb192206ac0ed4cc38b821692617c35126d104be2ac85c6822304446988f3100ae044434481b3025e19ac70d8f6d0c3a182433b85d5185e330a7b6ce1b117a330e2788cc29a63015c647c68903660bfc19748bd828222f42cc4111825e323c1428f310222330c7b684f11a613db62788a808223182408843d589e213f457041118cd604442ea83d50ced3cc61aa812e8223190c0884e1d89e213f46164cc399862a5a70dca811a6327f49628af2991f323c0978e1b1c3a34c2760c4f11425387632587870ec6176c7a890f12779386e1aa8a81264a27f2698c4f1152e45845094c8f80ae04bc0a082eb05e60bbc9868233002a4dac7988d870f0a431489d85051c22386c1ed8d7507e1322e34d88c098f30be418c46a188de11b45d243558bb63d3c6c341db83b605b2171c35d0d4104be1aa82e30c1219ac09785d50cee1ed41eac0570d120a1430e81411b1e13b428b85150a8201bc1f1816d274a003c04d808c83b719dc2058550825f0a1430482790c3a015c335812f03661a2433b83d503b630bc70e873309e2285463b81ed090d30be0a093af09d9076e02b81b3189e31b43d58c5903b6143463c47ab851a1d1e0a083f087ab1a245418aab151e28dc2ac846d0c721d143a3874f0e82485c53484591a861414889412f850a09e43cc86b502221a0c2ac8c8b193a2c5c8998bca82230a1414686090c3a015c0a7866b05aa05046c784ed0a2e01bc1ee8111274a029c9b482cd07e2009c04185410a7614fc760916920fa3e447e7906f0f560f5409746b593fe31b457a8ba30d6a1564647479994b22a0c5558a8f146e15642ed846d0c62455a341c4f118ee11b434146b5989e27fc6368af50d6a3162292ca9909e22a0a171c2e30a490f4602e8e22865b292c8698a2a85c7015c3428285051a0f443cc81b3185e2b1c171814121ee0cb40fb8f6d080a13c46984f6d989a27f45408af303da04147b5865d1ed91e661e8828508ba1e648a7912f89e22edc58482f9263d1e66142861d14ae2a3451a840508da363c282879888bb2e844fe8a8125de2bca202c4f1152d0f4602b8285051a09e41e881b3185e2b1c0a0917d080a4e9c4fa89f30a1a4f52202ca771456)) (q (ReplayFast.packedGroup 6 0x491a771c5152552139a730c4e909da10e41a0845d26e1232e2fc88ca83fb010c0fe4e2f841607d270ac61909d213b41a7939c913b471433f47498a2604c48ae8748908f176c8a187c8905717742a188cc903311241ac85f123fe15ba402c3070651200691485c68e3f010c7b0452d8d0a131432f44a98c664474896445582ce052215ac1d50726200401182b504251006211833907010f161928676867b047c08c8edc85b70b6c38142cd82323daa14dd021053a41920dec0f71bf500c601881bd0c86132a0dec33d037a48fa05ac299059d00c605a833d00a23e3c018829b059a12a435142cd915a198c3438f148537014426086a280633e3c05480a50a3e0cf402a8051006249042858e151f620454775403180620cf414d82cd0a16127c4028896859b0a6c19e84b510fd0a6e7c78051037a1ffc456887f01da3ba46fd80a5012e014c0df80ed06420b1c79a829b1e3506f619e850b100a10020d1c1410c3a0baa05ac3c5100a2274307907f037a13a40968d8f067a18f473081a30a5a02d432182cd08aa344437b8703229d06f61e280a7014a02d431e8313100a068c19e852d037a3c5c3e284a910323bea1e2c1a30062068c93b88ac83471c7c40281a307891c7e05a81a3059a0cf405380a50e3e22b431e83131cc20be441590650ca64252415c0b5014a025c00980070caa38ba166c33d109e20142858842834702d442382cd113a0b34771860f0a0a13a40968eef067a068c19e85050c4a19243c386f70a16183c7a081b910553d0630782f710571f2c6c7882a9ddf18949394ee3859a0cf428587fe9033210c17c8818859b02d404b80a5037e190c05480510a3e3b8c1668e579f263fa472b4ee3814a02d43218053002605f41798524915341a42c690628ca3050417541a18006216a05ac0b50062068216dc6f70371068605480a50a3e068405a864300a2004c00380f709963ec474081151e9508160778ed2837309f416d41a1840a0cf405a86250e3e0684454827d098219448f241a18e3e22742828205016a18943078d8f0f960cf4052809700a6004c00380f10372130407481a11b964a3410c8ef68e3f142c19e465181da21fa102c205067902d619e80b5101a1ffc2858804880313dc44b40b5816a0f1644b84f7067902d6307833d0a36029404b80170026001c00a880520fe1a1c7c386510caa227405a80f7020606e427380fb078a100489743c580aa0f141fe9374816b181419e80551e823bbc9188ee3016a1c7c2f38f898736427a44ec33d0a16142444e4f878c7a18ec0298013000e142c43f908901ee12d40768f1a9e83142c42d4eef8a3619da730c50b1031385e7778646919349ac626910a918704540898e16917f014c028861b0c1a0b023a2c27d0e8922f62ee8fa691770144776433d867a02a405385ea90c7157c02a805311790cf67c388c31192201400188631f1222fc2ee805500a20cf445d85b71f723d04858433d8006218c7c488bf0bba451478c82f31fc2398419e80589fc3014c02882c705753e2602a80530b6a16a27c3cf8700a601542d4800310c616d446488c3a68e176c4614f87917e3f847c488c90c52191c3c6869b1f0d3e2602a8051100a177482b8f411f113f8645f80530bba40727c3c05500a24a5c71f8f7f1f0e04647f052978b1a17ca93bc031112e127c46440598c5e01626a1c0871a7525c63448d4292c325c44b04f2f8ba63cba91dc5d124753f6e10c8fdaa46748cc8c4527186fa0174738526fa212327a92fcae509fa2bca92dc22f05d9495e58484f115e512f692b8be5097a317a92cc07b04b9495617b9358a48b01a403784149a2b01ac03784ec802301ac036809f014234540084ff19fe22e2c27e8b989e63047c0898dee97bf189c7984bd1836605c256bcbdf09ee13f45e845ab8c7e16aa258cad7096148ee2b181f10b05487e06b816ea427497c11e51fb830e431a80fc17102da034c8d04e4ba03e086472551eb804a04f49b851e983161faa8f3c2f724aa4612608c4c118210ade15b861ea3bb0894122432d865a128c25b8b7a9fe313c42798b869df33be47078ff11ba9475690f85c8a29307948a451d180d601b4177518785ee45227b0c06f1ec140ce0cc82ea9d7f40cc75f82411ffd268e17c82f71345274e4e684f713a545f627b84f9170d1a0e09f8682a2d3147c27551618322431a6a7c01f1a9d3d861a080249dff0f9c2b083410b0d37ee6fd8eff1bbe04647744dfb9c2637ec08f8f609c27044c08a8e12a2b709b411e4dc18b8a08aa56bcdc1097a2b5a617c61d0c3630ba798c6311e61455e1388210871b10f41c64137826e05ac0c480e29b3f18cc6cf514f85ee0c6a8a4c31921d6461289dc3dd081d44ce23c813f225e4e74276512f89ce13a41f1813f21f52b5e5688ad709662b72684cd091e6922be11288aea257183c9a94c778c7e3b9430f483198ee20c288dc2f715594386275847aa1a7079410d502b83ca4612803cba305ee2d5a7a3c2c11e8b037430f4ee5850e3b9235ec053014e1af23cac03d0f293b9614480249d8309cc108483196520bec5664825a042401c10c8e5488ab2094418849f1055101620284549d0f021c2094e1b85ee4742258c4b115e934be25b8b2e9a133e6c08a8e5e99bb40549228e3a851f0a3c1a24c9f808203da648cb1d05f62b0263bc2f905ee) (ReplayFast.packedGroup 6 0x155430c89950fbe0b1c4e4930513c243fc4f189e50bb217cc3b787710eee44d43b1874d0e120a4c14b827f240e4e04887831f063217ec14081e9033a0984211858ea60b07ac98241d7857e0b0413881d6a6cf155c9b353c38b6216d44f053c189f6239a389c2830ef50d7e019835f0e2601d29dfc1ed276f1d4489a92dd0ae10c56290814106294ed607480ed1265444e13e9112a76316747754f79808249f41ba4895912a3de29d7c34b0e3503e600680f89a27026c68953a994b60d7452e531da63a03ac0748a7e811f02fc0474e019c0245e68bc9214a74b1a2455853a18bb64ef201cc16d007205aa9c4c03f007605ba211c0670845472e2e491cb05b14a9601c92a4a6ff00e40454ac39c362b0a7ebc44900b5135e302860b09ad3f4e71d903d074a40e2450cfd31c1a08647eb45438bba150c4505375889617c29b5ca931336228454a536786ba15ba9b2c19f01d248ca72cc05d1cb14cee99d85f2a6b7099c9535343863a13069d085f2896b12d44af80e914f112d607580ed120500de01b84b509761304623516780de10e48b34c7f8ce60caa25ac037096a31fa9a0c459082d12d601b84b5189d1a8e35193411dbe048c6f85341823a045c6ea4e818c1e187415f459386fa164a6cac6891b29397e7408e850cf2397a99ece0f074a39c299bc63d266334a415f532f8ba6118a875c05321d537b68178deca65b17442c3532989fa2d02931c5db24c54c9e17c86998d324642991c353079a350a985c22523892b8e57184fd15d931866c78f6d20664dfa4c0c98109fe13ec63052e38ba6015a320c64127123182743c5d31d0d4b5e30d860d05791156069845487ff0ffc6da800f253944161ff808e8807100c8d650eb83963f9a84ec4a709662e5a2a2c54509a12d6623184d708cd075e0eb8210883b10741cb8b588d6f134c290440180961adc2004ffb876a337a6e0c28726164c4215bc28901ba0ada131c2631b813d1606d8f449fcf0d148824f5d81b2042a76ac07b02e13a4618c90eb26a9383e7078e69073e4272707c397073639ea55cc4bb0982316a4dbcffb178926965ce82f716a108a611482f905ee2ae24d1c9a3134a0bec4db4ded9fce383c08e8f5c9ba3047409181251da923866e881171bd922567b382411d21202e40588e701da2382405c0e901d6265a3eac7d5112a03bc40542278c46089a965c04306ed328e01e862306824b2a24fd2d90c42328c96b849f094e2a0a96bcca30c424c8c96b4ca38c46188497192d7094607ac65152e38c46188424f84a725c54c8e2518a9ea63f0bbc0c882e8a63b259407689088a3b14747dd80b0a2370be488d531b8c624cc298cc39f072e39aa0fec375004607f28f7c00d00460dd28b4c4ff0a023052414c3af0b01208e41484fd10453bce7798d249f77028c04f806f00d645a2778c06900da19cc12d4ea984823c123fec7fd1de1055e7548fbb02ae3bd2211c42323dd4c4e311930f8ba21cda755c5cf06460da49224d0b80da01ac6854e3182ae3aaa6dece311b7a090470c53078146027c28f4d8b8b9e362a2d6c1eb0b5a4642980c5cf0b0149362af924c92574c0449584f712494c0627d84ff169d3f86010847709da3f8427352998d16147c31e9298a5e72e6c27d8932930325a427b8980a5df13ec27b8962a5d74bac27a84f112494bae49484ff1699482e20b841306a60f3490552c7a5d608c496352eb804a05149b8514f87b614542734d5b8cd619a45b2450385ee140c8a742db85ee0b6c8a746e39ab61b8a971c1eb18cd205e316881699cb010c6728374a5b3120c96c52dd8bfe0a4296cd2d914ee188c62486212636313a96dc6230c42170296cc623189207ac53b52d78c46316c0f58a7aa5a7050495a509587fe030484a51518366153a386d1510add1a36346870ca597100c1bb52a9878e0f2495484091a994b164b480ed12194aae0768aa8a55303041e452a78c7e0b1216fc27d044a0b7a833d3d11121408e0f591b29f2b408c7ca829d20cd454e2ae85d922a54a8e8ca90d2a52f1bfc370527785ea0c6236fc6df23b9493610785aea48f079c3e44f47857a0b040ca8f470215402611882ee9c4338841d09008a48309c41569226a47f07ac98d52318ba2160a914c4490bed48069978574a067064c819501b9c8e406c10c900084ff09fc1495057883a108482b51ff807636d24e1c9c303d62642868d217096e43428e2c2fb05060b6289bc62d0c8d1106220914c8b13173c2c44e9b8bba18bc2344ac982b6054474d4229964e0bec564417782ee02f4114512f84de08f288ec43107213bce92592009d13152c061854e82a7054c74447f38fe620a20a9cef302a63bda70bc1e503ce2a92519ce170bed26c688e8a3303ca26c288ec1eb03ce263a817d02f024a04647c84de99bd2049408c8f829bd344746f742cd9bd20494166511d823639126f4ce23023637a21f0c43909c60f82885c4ab0c56191489b9354a16315fc0fe5095885e118a83fc3af07153fa604c80ad08c53f860c981469e63065c087433d867a3cc46e94fb980ca018c74e428f8046008414747138e261aa2617cc2f05d13ec634285529f4f157c2d88582841f074c135820e9f0f18ec7a5c2150156043a7a0c437068e0e4a79ac3f904953c5e9268f189df7385427684e90b0a3bbe1a0939c9dd709cc10a4ee981da))) (q (q (ReplayFast.packedGroup 6 0x428e2e99340a1331ae44a75097a076123c7be50738aa606342a54fe19a0a0f0a7dcc62922a53eb601d81fa8457072412f822a950f14345434fa987da171a7cfc50109fa25024add2af09fe13f44ad4f999f32129425d8b009f332ba42578af48b7b16f48414ea99d523a2a7c3c51509d53ace03280611d653d968ca82208f271e4c78c4f4f891612347cc4f11832610e489e802119d53c06308861b0b4d3b8604385d325153a6e27889789d1307ac8894e6fa75e16ba733ce67273e29ea733c4bf26f9398e2d990869c27375c08e8ee09c1f37440908dc78236371a6d7c06904a9358e18d919f232135068da825499c3153c0c48c10997348ec7d64829876a20a2608ce89036e153a19dd2c501d603a454140e381c60cea482c4f7120924ae49c82f712552aae78088c31ec92a9e13e8aa383d64e8a54ec27d274524e697984ff09ee24e254bc19f24652a3625d8c1095030bdc78b4a739c2a161a533c2fb2259295e1ee8fe0948718f47c3490b803e242a404c619101104462b5811087af1a248a8401d88760f5a004c01d001128d63428f9e933f01847dc490b801644ca404c4772255004608b8e12801300240084799852a1e62403c28726211e8e394838b08251e2e05f8d4c838b02fc0e2426f84de358a3a0c60f0f151cf639e8e0f07420e741cc8e668e7b1cf43a083a7074639ba3a0d0970752398a39ed0a321311cbe78890728e57173c22c872386d2103a38cc27104291a6617a85688cff078c02b45a58ad616e224bc1cd225d125631d922b2472421c1398d2c87571ab412540c580f603121bfc3cb19720f220bbc5b523f902f605e92951539044e8da82e881cf157c91c8ce10b49037610581dc817b4f1c0738aab017a141406e84450d0a044c51a817714ae1a642fb876d218a350489641779a4a3ea43d0411386fe2a9c0738aab0c761a1405e80dd0a6e197c2d88aa3088a36ec53386212262295c02e85f70ee21ddc36787090442469c0f38a43133e2ac42e98a7306b20dc471e40dd81ce2aac1bf8aa71b76299c34c8fb1093a2a04546805d01ba0eac2fb40dd81ce2aac546863106fe2a9c6dd8a6700ba037405e850502261d043d1867f05e605dc52b8d950e32197451a81051bfd05de17981768227039c555837f154e36ec533844914e62a343188a8108da12743428621017a141424a849706f60e5c0828a35022619ec33f85d705e648ac551871914ae0bdc5218ab10ba6044238cc2c71b29044e0738aab151a041451a8a8108da12741bf8aa70d321e743d287510e621c2424480e50226235c4cf831f23ea295c9668aa286ff1a640738aab017a14148ec879f0e7a1c642228fb1093a13145408a8d06fe299a38cc0bd0a0a3a6a34cc0bd0a762a3434c8a6700ba12b4722469981ce2aac05e85051b762a9c2efc5dd228a47622b4c28323b5114631882f7234e492c33f40dd817a065c08580db029a03745468631017a065c5408a8d08a215a408780e7155602f40cb8a81151a1a1431e90ff0216197c55384a5004216dc682927114cd15a623680fd017a141424e8f31092e43fc3a08aa70f464762228c0bd032e043c5518a8d01ce2aac05e8197150211b407e86210a0a18f4085861f094a15a42aa84971b761cec53387511b5d111e7a7864683df03949ed40e7817a141479c82f301ce295c0bbd24305ee290c1428a8109fe13c44858651152d039e05e85051e720bcc344832f03664f1a05ec0bd267a29ca05ec0e70d0a2aac313868914ae191c3c687910d361c242fb844525be039c3448a570d0a2aac313844724e6039c3448a570d0a2aac31386470f221c248d38a4303de28d414282f305d61e3434d85f70da24d1c2f085df07d6148c4038809017a05dc3978451278e04f409c805d05a64e14100821e888f039c3448a570d0a1a6455541ef81ce1a2452b8685264e2aaa073c0e703de1274223879b1555144680f825c888f07bc2628a67151a2a0424e80e7088e01741d5c4fd14e61dc439183ad07560d4c1ad837d15464cfc553444781ce17da0f7c1ef14ae45449e341ef81ce07ba18ec5dd0ee507be9d5854e81cf039c54041e38ba62ac2073c4450a9613f45398a8d278611b431884450aa2066c24e8807101206cc52b91a9155618842628a67088e113c38c899f279e173c551835b0222290c17b831d26861c0c38085e10ea21cc486285750ade122433f81ef03c6156c07385110e554f3e31084f1152e4f3633486768e33174c33b86690e32143454b51a9a352430a9e3ca81278713fc485533d89fa2a02851d33d21454b362d89026a4df3a24231854a9fd7176c2ee8cb09cb73fac7cb81191cb5450e2e783dd06ce1052628c43508cd27860a093928fbf176c8a192148ee731442f84295898612bc25d8bda833b1dcc14a86e70ebe1d540ce89a7132a27948d589e10fbe16444f147df9f4e4d2c2e7926e8ee70a543738755132a1dcc9e181eb0f9227923b9c2950dce1d7c0ce89a713c616444f244238c421a1c5584295932a067498489a6850309f414a419d833a18f407a89db132a188407284f1029a277c5b180f7001a27942ed85f30ede44d48c48293137209e413fc141261907a696688cc833b26540ce89e101ca1554982419d81ca067430d86130c3243fc2b189e313ca17640f442618ee61b9a0f4ccdd1d8241120cec61b0c26) (ReplayFast.packedGroup 6 0x133427f87c1014e06cc01840a780a2004c00381bc814b081c05c4015800e00540bd81f4802f005c01840978b9e1c8a02ac0530201005e093801700aa1f14072804b036605e202ac015000e07d4009809701ee014c02581b300a9025e00a800703ea004c3d680f10f6207947824017816a012c0a386890a36014c028817b002e1cdc30486051f1e0b1419080559142014419e4017802e174c05483e30ba2012c34480b502f6029c052805500a6004c80d85b90c7e025c0d9832f05e60bfc2f585af0c320fc486384e70a0a3ce440688d1115a236c0f5863120cd025e2e88053203616e431f85d30096029404b8013000e022c12a9357217505ee28d8007002a35148074147816a012c344851b00a6001c00a814702f619dc2e8881082f7014c003801503ea33720a3c05300a2182430282c0816b02d409387b7009606cc16786bc824f0e04167812702f60e1c0038013029e03c490c8f05000e012c009814f01e2146c04b8053028e022c2e987371966086467b41478096004c0a780a500a601442128147050a0bfc95387fe884b012c0538015256a100611e8254870f012c28d93128703210c0bdc127002a001c6a2804b0a364c3c0fd417980a60144003801503ea0cf44504127829e1f140a780530026001c00a81f501e2040678990b91ba502d605a805105a205e40808127115905e600980070a76223a080c49d21820e540288101024f04147be41018f1e1afc3c3873100a221fc1c0810102f648da080c1011f2605e409343818096014407280eb1df206cc3e5417b8a46012c0288013000e0e04799817b1cad0e06214838085a3012c00380510d46004c0bd8dec8413131489841039ca2000c42d804b012e01540288013000e03dc3fb803102061a8c07681b3084a1fe20fcc86910fe2054025805300a2004c00381051eea3d8c0bd805300a204147ac8dea82f706cc078404b870e144c8d18209009504c69e58f288097012c4328e448097082443280511bde014c712874b014a08243f08097036e058c0a781f90a260e1c02a8e3f1c0a123c0258299040e0b442da88a6809703340bd80551c7e000c02584010d6637648ae813109a649923f0c0511ec61f84091811d04323b5a3f0c0511f55082600a81f9000e07ec2898209070d1d2e0fc8513070e014400a87e10e96383c42547e180a601443aecde911411d2e6a482098b6e0b4a0fcc0310006015402881f9041237bc8578e3e841339140fcc1f9070e146c00a82090e9604544328f291a921ad4169474b80a23e0a104c1f9023a0494091838700a200544328edd1eb635243a582d283f301446f481f91c1a3d6c08e8fe283f307e43f08097014e029400a81b704121d740b48865046e36f2432c05310ca0474808486580a601447b3886384323dba0fcc7e100060144003801503f221940f38e191ece04747ff45e99b7a3afc08e8894841308241c387e1012e029c28d80a900a2005c003801505a6218c93a85cf011a0f8c11b85e92506347c6de4513802a001c289805303ea406a289c38700a2144c169874b1fca3e3c19e474b8a36029404b86b5037d144e0299235203511c680e82191c910e0627885130e9645ac683838108e21222427c7512429212e0288dd11bce045c6e5483987de437a40ec64305a51ffe2dc901a8c5318a42ec84468fe342347ce4741810e174c12e46b58ba249d21c3c3870d6a01540288013000e1d0407b86a31df23c5429d87f1101a22b407687f99dbe3cb42498f328fe3001c00980f70ff21fc40768f248fe30144003801301ee3be40cd80530fe11fe60288007002603dc3518ef90336127479b47418d6a014c0288013000e1d043fc80f70d463be424e819b10fe430c3c8870906360bcc15d8815252204146f882191ee11fc63f887ff0576430c1798d788e830e1c44b429b85363e4235ecf8f02050e1e0298051070e1d0445f92fb0d790e1e40e83870d6a000c9a685db10d520761c392b28feb18ec3314781898a00c21c3c3870b6a029c05485ed0f02441c40e47818d6a029c052831305f240da1c3c387014e029418980030f02204a35ac8390d6a014c00380150fea213c1c385b7102307ec66e4387870e00c23fac8bd10961ad40298051257633743c3878503be44d486287f510220aec1798f188feb4adc3fa48bd917a1ad482148bd800e00542d981fb0d6a210e0298cdc8f03014c0288f948d6b00c435a878105a520fe8468f9a8f0320e405480a700aa01446dd84c5109617b42ee8843215a3ed424985de8d6b20e405480a700aa01444218781109e36ec35a884b0bda122c24688bc8f03210c251883e8d6b20e46dd85df1095063e0d786b4808301043c040d99a7a036487b818f26ad179e2f38e7f1f12429a2f3c5e7263239d277ecff50cba3ffa152c20105493a661b49300952316dc9ca85b70cbe18342c247fd9f5217c20adc5630396160a0a8c1510ff9055e0358efc82a3055c0ad81511d312a1e9bd8a871521424e1ba83730b9e421a5ecc4fd17b13a9627e8bce8d1b0cb45d784a1174500ce1fb8033072e0cd420e868d06c110ae03080671d49041e21581069d6b019403080671d69423e19a9150a0a7123c2469052a11b423c249848d2119423e847848f21254546027842b22d911ce2398b989f1b122c7c651338cd2187c895c47908ee0092071c61901c5)) (q (ReplayFast.packedGroup 6 0x13dc5c64f51982e13cc62b4f4586b61222707ce0f09313cde07580ed11f53cce689874a8b9b077c1a985cc9c1f3f3c244433d81560cf209bc10d021e036c09b415d82ba0c7a025d1f100951eb62b087ac9a2b1a2488f490b8042242a2b0c5611c1d10ae031842a951f0b1c99b47e19a2a1f823fbc685151d1d269b787f682ff05fc3a444958b621252796c19925313a8e751899e901b4dbc40641478c6a051a2e6c1a30b9a350a78ac4bb095e2d2a76fc60f1025101631386431f32143c76f84049e03020c0224e49822a3eca4aec95d09ea3112718ce3109fe13c448b4e3195d613d44894b0d95de13dc5864d8b85ee3d426bccb4d09de2d3a581d2f909ee2c0a62dd3ad18b524d65cb84ff126911ce2398b9692b335e44bb84f312b135e627a8c2d8a0230b263bc1b31c922f4251ec2fb147903560a0924907e2007c06a930c983b13f460e4c5d8ce6095a0eec23103b92b8e35c897d98ee140427a8c0e92cb259427b84ff12f9259662e84fb12c9255e571916912ad23f66bc88ff09fa23f26bcc4ff0a0229aa6a4cd4912ce13f44ac4d4989fe140460b4c778d72352484c4ac98c3a18449138f0082a7054c5648e311f7930a66148c1309e6314a5ddcbbb09ee2e724aac9551b1530c663b8d791861362e6c5896295c745a44b24a71a73229c256fcadf15c52c3e58784f715e52b7e27c84f715bd2bb695684ff09fa24c248cc91915da13ec489495589fe13f44aa4f13801e0222488c91115be1404489491189fe13f4488497ba5de25ec62d4dbd8e4a36f24efc9d909e6277a784c2cf1b293b96313867c9dbf0be44484e93825a01c40b64e8d829a1cda737caeb09e62b7a48cc4ff123139860d980569caf22542a64e5189fa13cc4fa4e4981a605b2712d3c5259e4bda707c367260138368da825694f700ec01f8170920b157c91c833f26a5172e48288ff09f629ea16fc22505be488c2e54c33850a09fa60ac84b09cd210e14291708783305461984fd18b90ee61b484590e56440c1e043b18cd247821d7d34b075e0ee41d8461381ae327a1d8d0870ce64d2c2a983b10aa10ebe84386732696154c2a783af01cd08462e8884283af02bc1c941958c1a186c30986190c46075c068810b015606541084d4d813635321d8c3b101cd314669c8c50983b12cc60e4e09813a0dfa108c56304224b5a5d3c09b0115129e5a584a7169d0b0684e8ba709462e6a15fc61b0c1a0b0415f815b22ad38166c38de98f22376638491a69b7b02441e5495789fa255a60ac4f709f2305269dcd3b1e15362e2808c129af313f462d4d75850a0bfc95a90e724a24d6a6b8c309061602c26b4c51f032613b26a9c2571f5a09625afc4f109ee2d7a6a4c4f312bd148629085509a7b10c49d7490589fe241269dcd712491347e27f84f112e5341e69482c499ef082c2d54cb985e63c2a63bc4f909ee304a5e6c307016125ee97784ff12f5058e0b18f9f179930be8c8878d1916252e4a584ff17c92cce5ff84f917ad23068c8878d0d3623046014b318ea246aa487c90f09fe2b4256ac08702d902a625d80a88953041428684a894c72ccc27c8b2a927f1a240d9832e91b713c45f3442988522f82468c79d112122fe0d08be0917b2b442788ad49177446c55f911b05f62c620ecc1d9047522b692882c4914f1d3c3ac93bc912b027405681b6859b0b3444a8fd5023a3d5a44bc1e503ce299244ac2cd1c11223e13e93a6806300c40b7488b859e029a434c0e510d121fe11285d9270221b693685f290d73bf48004869a57e235a432ca6309f2296a409c6190c3a39ba0c8c09f015602b40c8818b067a204c205816c90b702242084157820a3e82001c00302ad215600191329097000c89540e38006038a421c0031971205600191669027000c910481180063f9a38fc0030e3d203600192c68fff000c63b47f9800635a228ec0030a391fde0018c2e8fc3000c73047cb800647aa3e2c0031ec11176001845c8193000c06447c180063b92229c00308a51ede00193688f63000c9b847ad8006362a3c7c00324051e0600192108eb7000c8a3474b8006354a391c0031ae9032e00180ca84eb000c13a40b1800602c235fc0032195009600180248d7b1d8c3ad46b383be1d0228dc1ed25860c7a289c19f063d13060f18110885313fc4a3416389fe058a212c19f01d2222a1c3c1df0f910e0627f89428297052c275433d800602b47f4922085c713fc4a642d1899a0f5a0fcc6ef23b506f62e980fa8347174c043825a834313c45fb417b965a13c459841798182118a0b1c4fd127d040e0d18f6c80ab2f9c1718c0480a7130418f40518462021c0288343069a34ea028c00323d60094172921e8097000c7038d8f046244aa018d1fb02e1005e0c38163036d0056156820e8027007c11891fa800f3d14085400380a605e408180030096005c16380310026001c07b80151ec6014425281f90b6a2152028c031002e216c6dd9088802b001c025801301ee05e4018801500a237ec0d987c500a9014e00a8053203505e608180030096005c1638013000e1e0432e88550fee068440980f701da041445d410382060b440184103802e1e0408140158096005c3438014828f157482741279d263a32078c50521e502d683a90210b1a4212053c68922e5005e00b886d002e029a054c0ed1e11029e72884bb0096) (q (ReplayFast.packedGroup 6 0xf469c83731a2e0cfc15485ae81b3442405381b3127e0fc41538c9f22aa05c401e8d1681230a844f7855f0c4602442e8825704ba4cb401e938f06e608f41a191008123254c15080f50c4627bc06c86430d12024433781c3099a1c9444140dd850e03720e1c63f04ce08e40e181d9015e204a048c2a113de157c06c80f50b0e4e3c048823b11c9036631f828505fe439c95a826701b24a9a50dc2ff22b50afe15f858293df190c2df84cd20b9239632184cd11073afc4058f288fc3212c09f83d8875f16cc1d742a185424d2492f462d86da0d943e542a18c46220c2e882a1080a053439b8c26854323f44728883076227bc2e884050c860a843f0862d0c8e1e1c37b8f0f01ca05ac0968d110c8e1e14862878d0d36305c9b085db0be23d8c29393288fc3095c6e28a1a8543174492c83b11de205041509281271e010442587e094370c9c66e49ef8cd217443118737080926764ce8fec910723f43168883269227ba4feca1b09e24d244fe4a1ba692284a4f4cfd513d125f64fe84f714350a864858fbb02823854996836d06ca1e3c025880d0f6e08c40cc8301054123f69a480bc91cb244420288fd0c5a09ec3238787226a254c34488e51a9a14044be93550cd247844f44d4d91ca10144a986890c5a191c3c391350c4635342e893cd12f923964a9862d0c8e1e1c89a88fd04f61014102862309fa1ae49aa8669261e23927bacf7509fe403a1d5c3ab0dcd428631691e32665427629385f09a9b23fc47393331225110e2a684430e4522b645682ea847b09746a6823ca1330f5c1df8970a11b192c3c6869b09b2189c3c88709088e469c9a4918089b313642f950898c961e347f2c69b1fc941b68da91c6a09f16fc2c250058d124f32725ce4b200940862808924a03b4d246a440478b9e011a80cc453082d40463fc88549b5f01b46d7422ba2ee08aa392c08f0e4a154a132c2651c7d403e47384fd11c9229e45387c8a01b0d9c2c4500ba7124e4a7f6c9f709f227a27f4c9ff09fe23ca071c61b01c53f9e90386bd0b212c067f38b010c6a2c527f3c6370c7232227a6c98d09f632a261ec0c90825135663684ff1319011e023858686ff13541bf4055987a0152354d37f254a02747a64047868a011a347c0750d1e1aa2615d2ff09e213f46154fe59c3617ca7f1c5f116b7111409744b39fc613fc27a89f4894f129c25184b316b53d5e7ab8b869fc7239c27888e8969f13dc5b44b23964613dc58e417f89fa2d3a066c0cd02fd3f5627889ea846f02ac11b931e9f9f17744ab4aab984a13f462741539556054c6f14fbda0e606dc2a94fb589e213fc4b54fb3815e4a22776c3c10bc6305a45ac5570b1e22d42b84e9b9c3613dc2ed8eec9c37176c8bd4ac395860bec70d8b1e987b3ecc61e8c6692d33a6c62c84f512d13c4e5728f129923324417b82f9155d30f61ab835b18793ece1ac835b18313ea634286629e9b0e4c1e14eed8bba329218ec62f06390f669b184e886a30f641a84e499c92230a73cc5c103fd392673c83749b6f3d347248e8282a305446db4aab9556047c08c8eec9187230c7d483a7074639fa7d4ce6b0752427a7d1c02106e93e867f68e6b02323e8a0c8c199032106562af81949187428485a83a51d05054e4618dfe82a3054410c81529f1f11243cd4f779eee3e823fac6870fe914ae2958f8e9f4341d48548e549f3f44441974f9da03242947ff4f9b9c4640341cf900a8b3f44742cf8ffa83fb15fc0fe4f5fa07640e41cd8e3a9cf30cfc14f4e65869643ec9d7459f8b3e0d2a729d2090f91171671c8e850b8a39e271ace351cda17147324acb8866153a3b9cd9724da2b2a397c5db0ee5069e39781a71ebe394a7bbcf771ca60e747274f7787423dda7ccc4610e793e3e7c7906e9d3713fc74d41a7834e0e5c7264f93815e45fa7c7ce55073641d27c3c6cd04413a9625184b71d493dd6473850113d133468398cd09eb305047b68f8710961c8c01c4f519ea2240c27888fe9ea313fc27a8a789e2724cc27a8b98825f1d443b19215259204ba737cd1f18a613d44b14c79989213fc4b64b9b827e00925c6c62b25a11c7e3a092051b923a1c0e6806d00860d0438f87cb0d0649fa1aecb8d06ba2e6a62dc45924f10f561ea8e6e986b38747a849ef93de13f44fe4c17982e13f461a48f191e213fc4fe4c3589ee30d2572c4ff15c917362ac915f0b9a1f2250bca17170e13e45cd4a1789ee13f45c649ed98b64eb450b44ab965a12ac5a5490989fe24224cec4f709fa27b24cbc99709ee2672579c4f91679290651d84f714812b9627889369597176c8f946a19e261042239c6a108e51c362ac870c8d27138c0c986928b13173c8368588923b2e2427e8b96880b247432184051f312aee3168882880b247431686470f0a4314202491d86aa31e4565891d13663dd405e491d86aa02f41aa8c79123a2aec7ac8af2923b0d5463c8acb0c961e443848ae50a262472572c35518f2192c3c39135017a2bcc27e80ed161e495c57282930282021c13c87eb035605b263ccf8f0c5a19143c8870918f13e3e1aa862d0c8a1e1c89a80bd110e2e827c4c1eb256d3dd632587910e121e34368831f03ca088408f93169ee311143cd4f6f8afe37223a3c90b0e8d3d8e59e844b169d3d866e487c51d0d3d6e0f581e713253d660768db8982f305c27c8c5e9eaf) (ReplayFast.packedGroup 6 0x1abe0f291dd0d5e40aa7bfcbf323221e3434d85f31c43176c5f84e1f9f3638841d4839d1c3d0c1e30e860f060d0f4625683d09ef738647fc83a11ffd3da60f981f100493d6e164863d05a528c651884f714553d5e05f92b08e230fdc2d2c3970d4e1c448b58335083a0d842c585a483f33ba40fc4f4f9eb6294c0f289d49e471a1c1974e5793f2079453e4dfb80d201bc2094b11962213dc57a4def8b9e3da26f3c6891af937462c892971da5372e82d90531f0a122c7bf4dc782463f6c431c11d1db100466fd8dd110c600440908de690c737446e38dca84cb09942478f6710c637ba3f8cf4f0fe138e69d78d3d1ead384e7918e39022a3dea6f9d22525390e466818391223a395a684cd091c26048c08b8df29e573cac6db8117024637fa7eac20f04a93f3e8f482ea9f47002c7d14fa98bba014a11bc9af2479052611b81492619341e31e8fa8809f01240278e4e831306246834f638bba4c72330c5b10cc13d5e21e85509e9308c406e4f21834a04d2402c5d104b90e268da915705d10a068948280865348ec01281f30f5901fe402832914360c1403f435187120d422b1c5d10ac607c42c34f0f8cd206f277fc50508d12f665ec8be69de3142c9ae4ea9968a3722752c63d0d0a19821a4cd031e820e3c1a484e69d273d0488e9141081d1af627f8c668b931af42e442df9b0e1e1c3b186f705bd34861ee8d2085bf405c2ed850505bd2a1e54391d89cc70a1499882ea9ca30d9c1b787c09a4311dc89d8d2109cd03be63580ef1315383663684f7195138160f581e7132912de61387892656174c04381eb096e482a6c5c5590bb620624f4c7df2646200203fc07f016123ae4f489f709fe23aa6a6c1eb017935260f381eb132d266e0f581e7133534e67548f209a5f1b9c37086ad0dea092c74981b8951f0a1417f8a8f256931fe2ed8c0a9437096412e81cd14350aee15d8c7f065237140b282589a0f34a41ec4c3586b629aa619c5db22f219f254fca9f09ee2a0a5dfcba309ee2efa3d1c7290f4610524f4c4f727811ac635889e898572e8427b8bbc982b176c05e406d80da01a412c4b93a2b6371415e4b8d8bb63f8a5adc79d0d1b44d437b868c968f020c7a44b45810e235c3fec7fd02d90dae041836a9597021c80f49ef827a0bba4f4d27b1731248e2d783b70b4d220e2ed88910e5e2d6c3ce4825a50e431a409c71b19be10f44b847fd81a6327a3bed27d193e4a2a392c02321ad1a368c481ef037118b6129901e867b064c19e450f83ee0d7a1bac08506e9138611780b089b344d47c444b7888a211a06ec56701b90646339819080a301b402844ab872a1a32253c17101a645821afc8fd247e00f41af84fd06a911f623e84a3a47e23f223ec03d12a9110e6aa816c885b40cc28f436d8bb61ff21afd34918750d569a48c64854317748f940cd885a03320ecc3f501760d7a06ccc31247e29c2048c00d042500f606c855f01224cb42e88e630542188c12e803d03b2095a15fc4ab094634ba11ccb3d09fe248a048c0d9047216cc0488643052b0b4c82142398122036432182950c961e3434d82a10c46157c169835504720afc1b642398cd20a5431f82851e8e08e41058c3286db110c313836c88872de47c78b8686db13f452480a916350d561aa8c348617027469c8812858339444f442bf86aa38142fb8b4708922ce213fc7c518290366048827f0c86036434584e084ff0364287809100ae09fc74d830f05820bdc253427fa11213dc27e8c171eae362c5a041dd850a341c17540d989a2024406c908909fa423206cc50f01220a843118643001209fc2e88ab101b24cb41698e0d032a2b2c2a3882481b3143c15082850122002423e827f01b2174477f8623156206940ee801f0c5a0c2c18486bf057e151c2a0844307663a0c8419013055a086481642bf8a1e0a84048800908fa09fc0ee801f0c5a04f4185864302d61df42e882d3057e0ef481f41dd8ba20a141b6878f0ff238340ee427f850a27bc485827f001a03dc4f0447d8122189c3238785218a12dc26c847d065a224475282f7095512de28784b70122189c3238785218a1e1c3b182a1050a002406c84d908fa45c461544d98122190c266888281b3050470a82ef265a08c406c8041109512de04886270c8e1e14862878d0d3612dc5a2908909fa136439287ab0bba2e245c98b8d16ed2d1632186270c8e1e3434d84b70a1e0a841428b4513dd12de25b85f2968b0a140a0827f1c2a4e3c8274acb82d605c409e80810ff127be3258785218a1e1c3b18c2b22e230d2472cacb0aa5220e2df879985a6420a392cb451c0a2e4225bce1b096e0f4a379c0af0de5143e7e79346860f082c16240918e4a143c1508307060a0bcc80e80910f721afc4b885051e711c9680e893f0a1f4d2460b44e18762309a268d3490a1d02463218799012108f62e886231d1908e61aa8d4881b313b477784e881230a8431189ef0abe024406c85d104ae0974996808103b318fc9c7837306860cfc8808dc5225e16ba06cc0910c860a844f780d925020764230934b09a23e742d1873d15ad076633780a7036624fc15382ff060e43fc86683f1218e138416840d993de0244150863f0c46190c06c81d909a240fa0ecc0910c460a844f7863f01b2190c884855f09a2327c38a81d902e20c9c61393cd0af641720ecc63f235a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ec3be81a3002605ba22dc5d10c46352c9e685410d063da412e41b981ae26bc22d80870c4606e4345867f219e0ec46759379004200c607b80308373035c4d7845b09ea15840dc445b9d0e030c22d41b99d56119406b89af03720fa227ac5b7247a3dbc3a044659ed21d020dcc0d7135e106c34140d7810e11940dc874103e607c42bf8d431b9210bc27a81af035202c4902822f0a1205bc06b802101ed035e04384650e8207cc0f881b90afe350c6e4842f09ea06a490281af016208bc284816f0366009477080d707b114264129143173513d6565874088cf19ac92e913c8373119404385d103720972232c06f012a028c3dc845a8373158419481b911ae034c56a41b9a40a06a40d780870ac20ca463b81f3247617440dc80af08b61f841f4445b9d0e350c1b484668373188c0b99213078a1f2a077cb7b037203bc52f419784620442077c2f301de2dcc0cb8bc91e160be458a41b9832e2f2418c8701218a32c45ef889082ab1c2443440ef9552065c5e482f70632461c38186f719e2088c0ef80ef17da068c5128225196103be0cb8bc905ee2aa44c580ef231248cc37086f502aa06e2229c2f70607021c8d38703226a1bdc8c492690371065e5bd830313ba2dcc37c81a508a602640568139035224fc6538ad518821194225819688a70c0c3018f0908b50dae2e9845306d63d820cbc9dd16e60c0c09c82ed0c06085c49f8ca705d6187458a8feb2052424414e8faf032e363c85b85091935116e18189dd16e6329c2778c9b0ca2050430e83d8860727745b9866b0df2180c58a82f306020c0c3198b01195a188c2e88cb11fd622443d0869b09ea262c39b8ca708b6088c7a188d923be302246cc3cd11b22cbc9ba8c4088b727745b9866b0c461be42e88737194e236422d80b117b62cc430e82ef02822b4a5edc43909de381c64d4b3193ba2dcc7b68ad2965f114c7434b018c062c5431982f3155232c44488b310f39277663586f913ba174431184f1193640145974a5f97d6326a4eeccad0c0632c46358aa913ba2c042ac87450e9e46aa4eec46d19110eae99981e507551be65bd8aa917b628945f686f90dc21bd45ed8689144a32c44ee8a5f16e51be637c8cad0c064ae458a4bed98d613f46204be983ca34bc9aa4bdb97d2329a301caa918d6180c3448b2f89ee329a301cbdb165e2dcc8c486eb04fa31ac5f58c9b0cd232245ef846d0c0613f46208d7d195a15646584beb89e231aa5f4c4f718d52f6e9558c6a979f19a46be44f589f613d4653900519352cbe5978b7b931613fc6354b2f85fe24fc65384fb13164b4c569c4ef19351be6554868919624d3c5b9827d14be1be488c935494bf09f411282d914430bcc49f49dda69e044465648a79a9a485c702462d829a18b22b9c0ed0ae518b631681f6907f15fc1b842738b3a09cc8c1426584ca3e723f8c7f1107d226e53a81e513e10dfe2628a3508b20dfa2decc01098e16f242fca7b03e9217642e8e1703d6268242ece1714412166321900d007919960cc875a8cc318ec3324529845e08c49bc80c91ec1142e93091888227199408944d98a1602da1c0c63b0cc108162af85b10c764d4c69680af04e61c6c91540b7816e297a0f7c20725464cca05bc3811efe21744ee80b717e2015c10240b78a522dec0d989dd0d0e02dc5f785dd09b22fb45f8855d03de2cbc96a934f15a62f3c2798be9249203946e841ef84fa21640f791d290bb3dfc05b8bef0bba13645f6885d1e421ad242ec52916f63dfc34384d917da0ec45f484ef17d5216611291d523111bfe3118ab08a5302dc5f785dd0a52226c56986ff165e0a145f880b725422fba385c28520da0772294c70b0dfe2cbc33584d917da07944ee85d117e202dc5f7931b27023ee43b4876117e61c243d0831f0cf649d42948bea8e171bfc59780b72636088c9ac82f305f2358456946ff816e4c6c17b8e210cfa37643d244d989b21c2c59744d9816e2fbc2ab8bf10bc607ac2b888a70e9e1d5c11186ff0e121b4c375859115a6439c5bd841f852e0fbe110811f063d02de42c8b2f09b22dec52f80b717da3dfc0f586870c42107c7c285d703c62fc45e78e5307de211a42cca5f016e2fb4385c1eb04fa4e8c5f844d9816e2fb426c8b2f14be17d60f5918689b317d456980b717da3e142eb8a5f24d613643ce45f58bea0bcc7c285d7267517d614280b717da3e142eb82e917e2088c43693a0883f277452f80b717da3e142eb83f9a77e1c2a05bc0b70b622fcc7f78f8505fb175c2f942058d5e2cba05bca5f016e18fc2af862310be08144ee85d1246248ec2c081df03e60bf45e78e5117b621547f142fd816e0fac1fc8bf3259a2dec17e9187165d0bf631f86230cd60bf21fcc0b70c7e188c8d981ff165e0bf61428d16840b02dc11f8f9b030b18fc2af856126020dbc9a98e2f212502de7c285d710ba2164569820513ba297c0f293330dce1b84356869b218a092c319867d0cf617d417e8185083e0fe429380b721c9250e2fa83ef0b8d08165698fed0b622fcc89b8787226a08140ef92b714bd08165698fed0b622fcc89b8787226a00f452f8bdb040a1d044a14fed8ba22b4c2af8f852462160491d81df14be205c5f9863b272e24127f1c4f117d13e6e5e784fd17b50e061c08bda9f0b2fc49a48bf30bb6297c2f9876f0ea246ac5f685b120c1) (ReplayFast.packedGroup 6 0x18840898e250cd21b0c893867f05ce25f44cb827d1a924e8a073c11301b202e478780d7096e27b206cc0b9133a055456f8c270cd2036434391e11862039c60b4155984e19a406c868723c230c460b8a8f02fe2a9c53840d9a1ba0d0c3c3913502aa03640bf4155984e044c96984a315be30c401e81df102e29c205cc1130172055486e8c2705ea0d0c3c290c506363c2c1798c170c4e224218dc15502fe02e40aa834306361e1a1a1d0dd0c8e192c3158a8d183a13e4623433f82de088c6b3431ba26a437406cca71230a077c01e80d885eb055405c840521b9055605c833f02260d0c27b83450c822efc0aa8af5153e0bd45ab814106e636aa0aac0b9068a0d0c27b833f177e055454f831b068209f40aa81eb274631b21a2c34301720cfc0aa84f706aa48fc525434381720cfc0aa83450946044c5df8b1106862c445df8641022605046d58a9f06e72b54072819b0dc90d1605c833f02aa0d145df837316da0c6c54f4373977e044c2298a9e868b02e419f8373068a4d245de437382260a1434590db18c20d769a4932a868b02e419f8155068a48fc52043459bd246420aac11300262eec63e834506ba0dcc5b4815515350dce089801313da05047858ad505e6066c6b141558226004c55c864b1b7205543c8435d8226004c2028c7c868b13dc1a2435586aa14d4298913886ab1e6c299805a868b044c009835518f90c6e86e8641022605046d58f0b15aa0394179819b06361c0c89a81eb052d0d0e1a08a9f05eb0bd4181434196ae13dc5b6433f81720ccc089805705ce274c17b830f0bb625f2199c9ff09ee287212dc79d03361a3205cc0b913a6265c089899d00ae0b9c12d81df1a92449c2e78fa715021192147c65d20a1096e0898057230e0b9a05cc25b022602e47dd85d300261d04392881b051e00949c48b4714f604ec06181be851f044c05c87410513073490240e7a77229c205cc113066630c42e880e715be0a2469f83c1040e02e417985290206305c1e68fe68513039c56f83331862158c334811323c23eec3108289067e1e3c147800f06860d141a0827f0c9a18ec3278f2d09da43dc1098f94867f0cfc089428981ce2b7c0898289067f1a0c28285ca8513039c1998c310ac6044c7dd878f05120a3e29383728513184430e86690c420d047b6828e81cf0ccc61881131f76188431e835d02fe0fc430d82890a4e0cfc0738a70867f19a48f085d11a7e160477681a50b6e196432b8ad708c2420483883a32109039e7dd8563004a19a48f0827f0f1e0cfc2828ad708c215e40ef857f230a1b8486291d901ce0f022bcc5d10b06196432b8f768a4f02040f9880487e3188431e85630a4e04fc2bc83f12021158e2b1923b0b6e4e3a2bcc1f103e64042293c63d0c42149c0f893891c2a2152293c6210c7a174433483f114e6345c2db923b10963bea1f8c08110090d760a0828505de242c70a8231202207cc020932c866715e4336850514e2180c1ae833316450d760f591851d121b9c1ae869b0a4d0cce089868302820ccc1f84603822607ac30185f502fe3c2c1799067182d19b653881eb0c064f4c60b417f8cda05fc5a0466d89ee2bca301c1eb119515e656f857914e1172e9278a168a4f149c2fb457983d63e2497686e70eaa15d48be835c8a530bec17c8b22866726bc199425b8226309c71286b1002627b412d852905e60be4581828505d24cac11193a10eca1c9c8d587888a534cac645933484b71ac47128113184e13d417b801313da021c2e9932b0bb61424111825b03be280a284c5591e7e17ec8e544978e82125c90244f596be35e2232ca1909ee27ea041c08306de1052173c9bb09ee2702089c4f5022625ec173897e8227044c4a985cf08ca26044b0866901f513d62ed897e8227044c27a8405130113d649c81131232172c17c89530b9e4bb478b81df1f4e2592089c113130211969a4897e88b707dc8004113822625ec4bf85db05cf280c0f585ca8227258433489530b9e03ec49c8eab022615840ad89651e2e0bcc49585cb050a0bac1738145065223aa0adc5cf0c7a18843348d3f24a6157c1b78e510c3e21540ad8808822718844b0866912a6173c33b80fb127218f42d886570cb2259478b82f312560a140898cc887df0a5c38486d307dd0c4e0f2831285cf079417383138ede1dc43bb91350d9e1c2420f42e7a1ea25fa0e9d3bf0e061dbc88a41b9949613dc52841738c76197a069cf37128203a452e406b8ba20534311867680a313fc5f1403189fe2f9a009c6230026053486740138026235c56a80d3006246840d14031806219b400988d715aa034c03580870c461d047b483672286350c91282e724ba4432018c66d0026235c56a80d300d6035c311860f0c1a3cbc90280310f5a4cb4326836906ce009411881d30b7e1ffc6aa840510620b2c7254031a40a004c46b8ad501a601ac0438f6906ce450c6a1803124ba431a018c01311ae2b54069806b1ed2158432680872286481406b81390a521a2a009c0870ba2188c0dc80130046008400791431ec215243358030802706e42e88623002605342a44013810e174420981b91dce37ec22d8437087210ec1ed80af18b637240d5862301ae004c3a0857f0af248140b9871f24fe1b0c35a831300a2151c16987ff053e0f4c8454013810e174420981b91dce37ec22d83db1ed2)) (q (ReplayFast.packedGroup 6 0x1fcc3de42c3850a22b215fc32d05ee0afa15dc55d0b92163a14dc62f26b10a562f19044850335c41784263845e0daa081c5db0ba6040a09bd193273604da106c0eb01d228aa0e1c16d007203040e1414583320c520a1c22f06020bb2042c6230b9e4e9495a90e705fe05140a1822f010a20341b38d20810b173c007836f010a3cbc19490190abe16fa0fec5cf0cd2188c00980570e6e10140fac28518de3c2a0f0c2072029068e043833f034507662e88d3f1f4e125402191ce81ff0bdc2ed863126b1033e17c9358809f0ecc8a04005800a0762019c52300050016002803303d60462002c1f503fa08341ca81f5006618ac51984470842191c3c382d3208616e41de83b70b1638ec81c903b009e00ac2b6833507061c5c0f581e703c21f6400280ff08ea3df43bd8d29019e3f32106c5c1052907f616984af207d04660f38998806700cc08c82d31fbe38ec08e81231efa46dc792411980660b4c0928e3a806700cc2dc8294806707d432587910e1207647a7831f0b160b4c821903f0b820ef41db83bf207240ec81e8e3b00663aec08f81191e4a0b0c7be41d983ee07620fac1f710ba07661698ff4838f0b948ad41c388164cbc6da41b9838e098a0d7cd690a310626271937682ef134c1f441558862463a083d16b020d044e0d98087168a428a081c559010e482c22289e881af44fc6a7847a806f0c4c2f94003822600dc11f80570006035c59181030bb617cc1898a4081af05dc0aa818901ad05de01b817705ee05fe8a480bc82ef00dc11285db05ee05dc2fd935882ab000c61540e783ca461a06bc003037102a60f287870f2244d41f74083850a050478582ef05e6088c99c4003800600dc0738643047e044c02b834302fe1e1c89a902b14e1000e00180e7022600dc11f805723221e1c89a81d911f9000e07391910f1a1a6c0e180a902aa035c089866924a6020c1ed8037047e157c311863f0e520bf46e085af03ea217c1069389035e000a041c037047e044c89f855f24a6173c311863f1f7619a404187c103ea1ffc0e5880903fa103c6288d3d1b81070e08980a90cd205542af92530b9e188c06b863f1f7600dc11f80570b0e0dbc728812d90aa070c06e40d781ce128c09680d705022c3206bc0e702aa044c0548037047e015c321925305760a6c06b8a3109620b7a14dc03701ce2aec14d42bb825a039c08187cf161d04b607384a302aa00dc09692530bb602f458784bd214104b62ed812c8537044c01b823f00ae290417d8283017a0a2611281768503044c01b823f00ae0b9c17d80e71dca1e7409686f72615076601b923f20560b9a0aace9b268e039e0738a9f01ce29c4054866901f6173c0aa80e7006e02f40ec84f700fe2a6a0ecc07f14f905560738113006e08fc02b8a4081cf02a43348113006e08fc073862302aa076434386c300ae05fa0ecc037047e044c02b834082ab039c0aa8e0d03131abc01b4155815219a431180370d0e1b0c3578c1681cf039c0aa41778bb60b648e586fd0bf20a6a0aac113025a00dc11f80570d5e0b9a096c5e51941039e01b81ed047e044c073805706822a7470640e7822600dc11f805701ce04b40aa803703da4ee436f80d682ab00dc0f68103161e055427b8ca50c764ccc37391130eaa1b4434d835306b615c410d85f30bee2ffc2aa82010bae11142da892307950556081803703da044c0a78c5f26660eac37391130eaa1b4434d8571044217dc2ad844d03b104b601b81ed058e4efc3b7812d0dce1d543e4857502aa31a462f81771c822f920aac4f706b632940bb8bfe8207044c01b823f00ae040a096c113006e08fc02b9185120e040e5aa84f716d5039e01b80d983da20aa06bcaaf09ee2ad2054c0a906ba190405cc14d01f502a661380370226173c971932b13da13d403fc1e70dbd00de07380370c8202e408980d90152035c0814037822600dc05c92d301b202a404385d301ae01fc3048605240a1d0450d85111b8a206c0d4921c80ff044c01b80b925a619a406c80a9010e174c9e6818900fe186430d860d0e8243e45c9920480ff044c05c80a901b2174c0438037279a06247dd92d3092e035c073807f015e02b41ed8b2f0b7a1e8c31f8cc280ff044c05c80a901b2174c0438037279a0624096815500fd0626193851080ff3eec2e9807f25a619a40d483c503120aec1ec41558ba64f34334808709ca2b540b783c5064e46dc740412d9f7602a406c8113025a183c30e84790e82036405481131a8619a41448810825b139c63a851e806f00dc05c811301b202a406b80e70c82040e25189ec806f3eec073810309462c443198e0d05020d0417d803702aa04b468886fd05371e94448403781ce00da140c0e70226050401b815581ce2c447dd811301b202a404380b915aa063c0b780e50d820a6c06592050e82088c11781df06822a7c14091c4819720540658e86820702e408980d90152035c0738c7d161a189c55c86450f0e1e1437b90c502aa0b9c0a08ad501b2044c0548dab028202e40d786c10536141489682f305da040c117881485cf2d3c5a8429b8172044c0d481af0cd2036405485d301ce13a4275860721b20f6c26583c5064e02c414d826b240905568e28223240902a64cb811301ce0ccc8c88785218a1e3434d862700ae0b9c05489f712fa176c84e936081cf039c06c80b90d0e) (ReplayFast.packedGroup 6 0x84c3d48215001a026c0458507011107462db865f2552183474c8dbd0ba248c44148e092561073e18a91310c9a077c3ba81f710361c9401d81fb021a073c0e8864f1eae0042327c1e12262043418a86211e1e11ec7958653052a1b1430f464d862a19343278657862a03d4299464fa2620434087800b013202e4044464d8d0e44c416f83150c9a1e2c3ae464d87960c5429981c10d51192e36281bc8203040410b8213042a125c283800d174d191610b81d50e320ba2320c2fb01490a5698e820d052a486a098c12302610836106891301da23d2312ce1f01a515a62b488a08c07263c17d89908afb15f42dd45359dea3c3408d8ed6879702dc3018315226201741e58529040e44c43048213003e043429a80e51f5518267158121022e382c2f78dea8a5328b407489148797180c0f091310a5228b410380b700ba0f2c3038dcf1bae085c0ea82e91479181e18a80f48a5302dc02e8603062a078489880f51bbe12e45748637040e0f2c2948dcf042e075417482fb1695181634391e10b22320a301c0b7062a0174545896f01d202dc07a8c4b0b9312e46ef45699f3a0484080444b83662b1a18ac5690d0e172418a852715150c562e485690c06112c2db85b5190207ac18a8c210206321a18ad13115fa18cc18a444b8c0615a434386210cbe182c312863b219e30843028c8103d60c5664385db108e0c542258c7a8c0b1ad400146038ad21a1c89886030cbe18ec57e8a0726661b9c34d85f7088a345400146038b9215a489885b70b6a320457e8a0704f64e9c64345e584f60e0a2f1cc2109fa312a2e4c5c9000504662b381191511159e0f585668b9317242e5c14d24e917262e481b31a2a1a1c89881370ba6173c2058bd118ee03dc0068f9f03ee1d722e4c6872262053400181b307ae345447292750386118c79185bd8136051214fc29f2282230a2c7c719065d16160d980028b0726ac4018a048adb49f43fe85fc8887110c12a42d7a6de0b5a2b4c5dd0c5e0c54001432b89fa29da0f0c1e1065615b226bc81b234112860f2858083c30cac26b84a10bba07842b4858184c20a5a2b4d131065615a44d8457983d620aa2b4c6870cc6182c89881bd0006029c48844d78d0e198c30591310006029c6f389108657128434387f52262081c19590148943000c053856903c21a1c87487f52262135c2db84a115e23b4c7f286e68943128427f896e894313fc4a481a5131212849c644d7814e15a434386630c4a1fd489885810af2255c27f84d7123625bc4c488ef118d16063fa8c630ad21fd48988af104f6029c343866312ae135c63493a713f515e63fa84ff130515a62b487f514fd15a63fa8569121107860f087f50ad24c7214ac20700b107862c086870cc618442bc913121d21fd40a781e12762085c38c82e9052a1a5c17d90368b03160434390e9226215a42c193b1052a259a2c1c1e10af10cae38c832a8b0315e434386630b02129408281e114863e422c0c0ed0006029c07589008af315b407685690ada44c407489128adb44c451584ff226223d42b4c0a70005159e0f28a048ac73ed44ae45338a663e722adc80b020114d67c181151c8914ce6e38faa8a631f2405e452984f61dfc7694187830e059444a45278c762c2a28fc4c50d0a16dc32f8f5b21d114663a889068173174c05c4511858e0cda1e2c3c51e3113d691f81a08783157c1e044d985f64e0a25ec75103d61b8a25bd21b06b20d6c4a780e914d50dfe2db837e8963183474c4461889a18c477843278c0e11820c3c187064d119e334846686ff36ec1bf43518aca0d4224bc7a91fa91256060910488eb159c67b40478c46011a232d2452031118630a8ede84ff47c413f4447855241b21f4c5b12695081633584c11afa06820ecc5b1040a15840ec913e87b30f640d0890f0026269c0f285cf07d22afc8c38aad0cd6101456e8429a4ea000a1f4c013134e07942e7862307d22b748d98003274a2ab21f4c68700264d3c4d38aad0d5e2b6a1eccacf09fa2b420d0c3e916fe29940d08ad9118230145478b3504fa0f621f8c569016d06860d08be114ca09ec0fc80b683432f840d083e916fe0bcc27f894709b224fc5fe41a1885200cc5fe81a105e60fc2210c14102d90fc61f4893f16fd06865f0803317fa0fa45bf81b314ca44b43ce91350d1a2cd4984924903410fa61f48ad917ea300a1f4c3e908520fc400186850c422f84142866b09e213f45fb8bd31e16433c63743e987e20fa460243f1966a300c1f7c0ff016d0fa631386470f0a4314142842907d20bcc4488c0287d3194445f43d994ca2f84774890718050f2e19087191c1638ac090811b1b9e46f46f543c58aae17743ce879f0f421d443a6869b1f6e33bc1cb85f0878318ec2d889050b090d9617d828882bf0d948fb415d82ba07b4125815f02c20a5a0afd1350e06057c18f415d83da1b6c35691190e0e057414b43b3a68a07721c1c1e51eca4d521b9ce3b0cba391a1b5c05d06cf07ac11093b70d990d760f593bf1f0d0d561ac81eb1e7a3e221a2c205210d0d0e16590148683336c6d4839b1b410cfe4d080ed13fd0cce73e848886532f5c59589d90d5e296a171c2e317cd0c9e0b28f3286374ed447c43159a2a0f5c2228efe860314142ef42fd8cd649d402b41738b6205ca17ac4c500050b9e6dd800285bf17bc3cb832e85b3))) (q (q (ReplayFast.packedGroup 6 0x1bf46ee883705fe207c3198f4283c3078400186890762004c45c84f310f907863f788dd101e018403281e503c21b5c12441e180ce01940e8c7591b2d073e03080651aba366c6df41c3927e000a0e0c06500ce365c46e41799bba203a0abc4f1113105466cc8ddc82971f5c27f889882631ecc27f87fa82030c145e640fba37e097207cc0250f6e4022057cd1d0661022e3888d3680e7072c7d640458006022c0228687015e06cc68a88e500e605e45e84073811602bc34381b311ca44c4039811b1a2a0f5c022862124fa204c0e8873708c6070c2de832e815f022c0229131015e043c2f78f31013202b4231854c815f022c02280730d0e44c4057817306e203e4069820d096e12b40ab40f9808a022c07a816301f201ca057c08b015e340c88e8da681f301742568dde815f01cc04580af03a203d431080110a9203e42be8f2a81f303d404580af002206d402291310a6634d410a40af81ea022c0229131015e4e3c10980450a6620fc79540af8116011439e816281231174175408b8d0e44c408d808b015e024440d80f881231a1c0458dbb2262163c048868700e644c408d826481f3468400840af808a1a1c045855308be053498985b7015e36ec2fe91ad2262046c008856d01e902be045927d0d0e44c408d801081231a1c045855308be053489881e11b76011431080f9012205540578725203502be343808b0aa641fc07c814d262644fc548408b9b76078434391310c42022c2db865f0c16478405780f9012244fc80d40af8d0e078404585b7064244c4039811b1b760f2429f87f11b9606942db867920c1022e057808a81f336ec34380fa815f06cc898868700e6046c6dd81c101f21dd41098265203605447fd8da6811707848988687023636ec310808b029a024405780fb82a20e4c22b8da6815f1c942994091842a02bc15a408b836a06cc898868700e6046c6dd804501f64ac4045809104c903ee6dd91310202125c343807302360994343913103c20c8416b81ad00e6046c6dd80450e4a4b2c0e883c301f61afc12781a504ed04060d991310d0e01cc08d8dbb03ee040486a820d263a486c0828207043a048c7b54101936204140638edc808b44c434380730006046c022817306fe173c6be8e9303a101160a581e1008a44c434380730006046c00883211a1206d405c82950a66083c08081311b7619141098603001a02242f441318262073c1e88a288297052c07a41cf820a3d9a0a5d1310d0e01cc001811b01720a54022844b036632f41668de7026326c489188971329031e40581e7243502e600185d30b95011605c91310d0e01cc001811b052a07ec09880451b7628d45638459036a0a740638f411a0a003c1b1885a818f03d40e790d4808b031c09881fb00060a54898868703c201cc08d8621055e074410b854f0e6e0c840d686ab080e0ff4132820f01ea01143a4814b1b96073c86a8d3903d61434507421780060abc09891310d0e046c3b58216855f031c09881fb00060a54898868700e6046c07a829d0c4a435214ec1eb040613fc72b40c78262000c3438729018e369c2a9843d19fa06d466686a0818f04c4001829522621a1c08d911d19be18ec0e0865f018e14ca098c0030c42112c68a81311026053493e873708162f42098c687226201cc001811b052a07ec22581b31a2a18840e8873708162f4409882cc83f744c4343800303f6046e2f7811a83f7000c2e7868706fe01cc0b981fa852b01cc343913103ee353c0b9837f0b9e04340fdce931bce074638a86c9091e1b520e7d21b041a4ee48cc4151887a34142da8778826307944d891230339046e798854e820344c409b81b3002101ce03986870c76197c2da80b700ba040408d860700e61a1c31d865f0b620c54898813103ee07ac6e6820d0bca202a098c0b922620c5403986870c76197c080811b0b6a02dc0988559277214a4982413195fe0d54611411b8c0e040403986870c76197c2da80b70b620c544b6805d01d21a1c31d865f0b6216d405b8ddf09723122080c31501ea040403986870c76197c2da80b700ba172453b4101862a04044804073823644c418a81fb00e6077c0a88207103604343d48775039e04c430441cf823644c418a81fb00e6077c0a88207103604343d487751b9e218c78d4151945a14a40f48afa823707442f14073862a03d48988315039e074408d890114da01cc080c0eb14ed01ce4808e8b00e604044cc411ba262078418a81cf03a207ec0a8811b06420a5414e896d15f6307c07482071db63a2c37380730ebe281424b8cf90c090a7614e880312290a762ab80e926090a564b78a8b15fa308464080e903d63a2c76b8f0700e60a7450384971e05046e89881e1062a073c0fd8151023625bc5458c8101d207ac29a411b83a2046c1958a6c823744c40f08315039e07ec0a8811b0a5203a4401896c823714d42b381eb092e2bec1038ef71e36046c76c4151855e43dc8c9810d0bde007c005802104261ec40a88927120224544b7896d040e07ac17d8ff283f71a1c89882df03f5085e07a801083f70c541e585b701ea3caa0e8c3cb0d0e07442db84b10cbd074689881d103ee0c543ba81df052a192a0e8d131039e07440fd91930bde15a20fdd131039e195c0e8c21704261ea424b801f021a17a450385831331073e1e583150d0e44c40e881cf042e) (ReplayFast.packedGroup 6 0x91c3f6874300ce012c3e981650171017e00b8921119e46443c3808500be0de49c5801680bf005c49088cf007a21ec00e8317080a018c03291910f0e1bdc16e8835050a1b64311805f0c7e157c6d687ed03e607c442a84f3116d035678e876480530aa49a2401d802e00743238627002d007600e80290f0e04c400b84a3119e03540a5c14d2626000a098c7631145021644984f1116e1bdc00b808509fe07f43e940d5802e128c3c386f702e21fa43ed80d5007a1f643f28ddd09fe13c43ee87af03fa1f9a06ac787226a077c95b87d880531e1c3b1801d00523574098814b25a603520a5c78700521d8c6ae86f7010904c600e8029026248fc00b408582ae02f2014c921196a1e1c01486230e86059c0b88d590fda021446290050295021600b864300be13e4277887b010a22da0b8c7870db236b20b3c6f702af377441a40299242233a00ec06700ca00743c387631b2e213200ec0170c8e18ac42240178052055c00b801d09fe1f920abc01700c2019412386ad0e0e144a00bc01d002e018403287af0f8e1ecc0f282430db644640a8c0ed052d052e0318067017322dc26e88aa8053005c01487bf09fe2102025c4ff1125007600b801d12421f4c280887a803b02e40a58017803a1b5c3ac80170381007600b801d1b5a1fba00ec01700c60184032815702a2050446e804b1d3a10ac00e85db1d4d012e00b81570052054446e88a30ec21e84001885100be020403d804b0a0a145428b8d250162207c117930282a3005c0a888b882cb021c02f8141222e2b54215899f03560f6c2704157802e20dc0bc86fb0ec2055c43e801311a6357446e4157802e13f444c415182ae005e00b8002827719ac30f82eb244a038423d41278c7a1c2a06ac89309e222da00bc02900c6019c0328017029a49d406a8251024e3f140b28fdd027640d40928e36824f053493a82510c421a1486786b500c6019494d812726ee4c841f2937307ce059c056854b0042059408584c51f863f040a88f54824f1884342814d219e4a6c93a82510d6a018c032890b024e138c777851702163d547e1806500c63f040a88dbb098a06947e48fcb091e386c27e887282a3018c03290951f8e0e5c7018853023a219c7e441278d0a053431090cf02ce05940a8812682cf1a142a78551098a425206ac6210d0a053486786b500c2019406a899f1d6a4a6c75981670282138c75c8d291d1e124c42288a5105a22ac17b85db0a11059e75a929b1d661a14030806526ee4c849b98eb11d6e152c1cb84c510ce214a06ac06100ce3af4031806101aa3a7a0a8d373253a11dc274413b8d0a05340a840d5829a188434290cf01aa05049bb9373024f05442a540d581aa04ec27284e31b0234a43108685029a433c00e8dc5024e3b8c0a8c4c5042d049e94d806107c60d3c947837902a2059c0b881271d2d05c603084931d9619e4762416790e613f444041519d5e3b442c68ec881ab497493f90c6802f1a14033806100ca005c26d915919ce35948a586cb1e22154200bc0290d0a0354262815102ce3ec42a581b102e2005c213842b24fa4e720b8c4c51f6206c434290730a9636ec0b881752726003c7f0417580c2061c745817521c60f0a0bac06700c23b3c7668ec709060fd44374171898a019c03088b1235a0f847458ecf022e3d7474a4167a4ea03540a88167196a066c0e184fd0a7e018c0ba884105b6209a0b3c45f098a1a142a7920d02e2059c0c4806700c23b3c75681251b8505c626281710f2a47fc54885d482a332d41f586850c4249d42e781cf02a213040de41cf839e1f9206ac0d5196906f6033806100ca074206ac0d50d0a1884033806100ca06f40f081fb041a13040e8c8cf0fd2091c0e886d6841b0184032887710de1f8c429835b276507ee031806107d613f427983710fca223442b888503da0d640a08fbf1c4e3a820f0c68500c635f40b9837903f613f40f0888110ae224c0a0834906fa17640d28fd083f7018403287e310f6091c6cd938083c301942798861113e22dc1be86350bb20aea0dec685037903563428cb501aa06f60f084fd02a303b40a887dd104235f40de41e180c601943f2882703ca42ca0dec06100ca03b48b1815110650356342862100c2019406a819b0a7605d427e81c31afa130442481bd0fd1070e0308065107a1f8c0dec2470ea60c7a0bad275196a1a143f281cf10de13cc44281411c22381c2ea929b003a38cc75140d5996a03543f281cf10de13cc3a3888481ab0b5427e84f103c235f426080d48053000c34481c30c42011426281fb037a00a43f287d901da13c40a887dd09fa1f8c260820c8053019c03282170cd619a426d802902ea49fc23342178c421ad4867821710ae224c446886f1aba0d64942421780ce019427e885310ee42ac43d41bd8006070c10b814d03f609240de84fd0439092627f87ae843b13fc3e142178006070c0fd87fb0fca1f1c0748151104e19ac28081bd10dd07ee02284c5042e215c3fd823f0d12019c03281fb039e21bc3b98892839f35f444981cf1119085e65a84ff047e018403280ed22c603b4278815109fa08343dd87d10f8619ac6f3420d836607ec106883301ab0354459420d83661a246be81e083f7019426d91590051078641080d510e9070e44c81c309fe1f5a0e1c8dd101e070c179806700ca07844698d5d0ed2)) (q (ReplayFast.packedGroup 6 0x57c95a80e11cca4e940e2415f8c7e157c12180010c460a1433580671a2e174430f8d9d0c86069c2d181c505a6057a0e2c4c71f31069e01e91b10c7e157c12180011a16188c14281f110aa2b8c0ee863f050a2154335861f05ca05bc93e90ee825b18fc2af8001050a342c311866b048600f40f8885500ce174430f82ef05d24c7c0708e6504b211540e2812c82bf069c6fb852a825b0bcc31f90c9055a0ae477c400189a223f48c88787226a00048c281e52322057c10680010006096c00987910e1204b427891a7139904b61068067025a3dc4676412d82be0834001825b002608e409686691401096e0a68de68473057c1068013000204b433489d101fe284a096c20d0b9e157c47e91910f0e44d4000918503be161c728815f00ce004c1b786230c7e1e4438491a7025a2742000c20d0b9e157c00081df0b0e0d4c47e815f002646443c38731047226ec4de846d01da122211cc00103ca23f2000c8fd02be08340099191047200044dd4239a3221e1c89a81508003000c3c686d10152088458e80011bcd083610688fd23221e1c89a803d03be46140a88b3c841b23f48c88787226a00f40ef918500ce13f47c78b2c82bf23f48c88787226a057c01e81df230a08e427e902082bf019c47e91910f221c24321815f041a30040f2847f047a0cb415f8318841b23f410685cf0c4646443c887090006097c12d814d0e6e469c499425fa6922d5212dd1910f0e44d40749188841b23f48c88787226a08348c485cf0f1a1a6c12d87d524c637ea12dc15f03be13fc8c884f1041a1e44384825b0b9e157c0af81df0b0e0dbc0338623029a394400182732626097c2b142738b9e157c0af81df0b0e394400188fd04fa0dbc03386232626097c259910b1289097e31f812c84b7096c8d38ae484b7173c2af858706de188c72888fd23221e1c89a91890c7e215406e822322424ed2106c5cf0abe057c0ef858706a613fc493846d0d3a4d2434b415f91fa46443c39135230a18fc2af815f04860a4413c8623041a07c414b82d910aa4baa106c15f0abe090c47e91910f0e44d48c2862325d646443c39135230a18fc3b18291052e17fc13c82d910aa037434b82232775057e47e91910f0e44d48c28291052e09e40af92eb05b2173c2af858706de019c311863f0cd204b20afc8fd23221e1c89a918500ce0a5c14885ff030a173c3c6869b0ec615fc34b93910bb611149b685c680cf057c12d855f00ce08342d9925311fa18fc12f866b050a43fc132913f1a9e11ec3b3814115d9099614282ff0765097e8c88787226a077c8c282651e2a097a132d185163a13f458d425fa3221e1c89a81df1a9e0a448d085fb25ca077c8c282972382000c49281b320160846694815282bf23f48c88787226a157c03381df230a494c0af8d0b1045057e26885b30ba207fc2af815f00ce07c4121820d0c461ffc108884b21de0adc0ff864305a636dc98984ca84b7083418b881c84930a14685880d00462152123c69b182a17ca121c1f31e5e00f2120c1b31d5108b60ef823f236608b40d9934910be38740e690e716a908b69a48958843f1abc497421d85f628e200bc017211d085e00b916e841b16cc82141598c7e157c142866b0c463d1a03ac63f050a4b6c2d185c1042e056431f92c10012170403a803d0b120dbc2cb88590cd60a1431f92db0c3e082c01280e104160a149864159a3ae056203ac5c1043a18fc960820d0c7e4b042d1903b040208b4179807514b20c649c38705073e1b3c10f422d8c7e2832106c20d050a35b4002862319ba15fc7e9859f1ebd0836821859d208a07262ed8a2682b335b46a790eb1ebd01d603a81e50416168c7fa90b11ebd01d60ac80750b1616fc8214075a02a0a14077863f00ea0af20acd015000a0a1414c82d503ca3fd4821857f0b7e162c31f82bd0612056412f804d03921b1c8ba822d0bb6411465d820c82b33fd481891b1235e0b9475d93891f9a056449e407585e6079418c8703226a1c1c34d86d9053209141258297009a058401786c70d4a48a42fb844f00e9085e10b821d94d2279c31f92c103ca3fd482185b1170a31fc99d904505e609cc664421791fa18fc960919126921e343c886d10e12085c17983191705085e31f8cc90402434c4f2420d8b36069a0fdd3a906b230d20f0c65d034d074614790548307060c73841cf897215ca0e1c05d075a12f439041a38346314a0e0c6470f0e44d48c289290a022cfa0dec5d10dfd068e27f8972831348fc64a417582ea25e2089c7b5022625a20bcc22325e905d627f8c5882e3240c27f8a7882cf324c6dd8c8c82cb0bd402241578a5a000a098c3731c89035677486e90d761cec39a8e0e8173351c1208d5e810b0d1c1a785ae80cf37bc01e402d98a600b45a6827d00cd00b6629802d247e3162016cc5303d602140168aeb04f6000c6dd904118a900b60f58a8f17320d9c0018dbb18aa23340f4811f005a1d5a042cc5306d62f72033c1eb2746315a032ccff1966047467940638bb62632030c0e50345017e65c93588097224400ec25b0a05005e00b892110f613f4449401780be005c00e80d51ab9007600b801d062e190c031806100ca46443c386d90dee091c16e87ed106a174c02588c50d1613bc27d88b70fa605040438ce31561012e00b801d00c601948c887870dee0b7441a80610db2) (q (ReplayFast.packedGroup 6 0x4ee452d81fb04ca14140ed83ed1c0107ee2ed81fb21bd099652d83cd079e2984273846b03f61c3212cc2590ba2068401885d3151e0b1c0b180a71666298c553886484b300c45479027058e19cc12c83810b9e15ec1e981a5065241c41fd83f307ea3b0c83d83ff2101096601882c7034207dc7028ff4806300c412c81a123221e1c3a8876304ca14c405e8627242a29740fd84ff11f617344534265806213d412cc2590062000c47e856b23221e1c89a8265007a077c40b91b3052e0714072826f03664d240b58b39028241f2137d1910f221c249a48b83167234ec83e426584b200c400188fd0c46173c00982650d124f349a48bf909e22f92132d191269227940548b8284b330bc018ca6917b200c44a6826f167609645c28265016e302c3188bf50bb6017c56e426f8062253412c8b8505ee0c0c8a489e684cb236c5fd425f8eca1e7c95e93a084b30b8c0018a6904b22cec60586af13ce08f413e8aa30341096e31982fb0d1a234212ccc8f15ba096431982f30cd61a24534825b13ce47840d081eb20ce302a12dcbe7191e2b740d98a69075601c4278816d02822fea12ccd95191e0b3a121c43908350906394924c83c320bc3968034836b13343cc41ad83c2179a064c1b5035a032461e88151b4d08e6253816c845710d420c420d800216fa0eecde51bae19e46f041c587b228a20c2d1350e0649da019c5e3006632040c28013038900ce01980ef247e2a2a019cc4b1516061427e8c210ba600cc5ae866b085100ce0198bab030a0bdc181842512dd074e115804c838b07144b74185951600cc5d58a07030a320499280ef03ba1a140e98c7a83bb06146408a0703da00cc5d5918716ba05744b7932501de188426085e2830b281c0c28a0700062a2c0198bab03ca4bb457e863d03ba02dc0f8c5b70a59077602e82210da61ddc2f985db190d06160f880ee8067321c54580330d0e06140f281eb140e01ac6404185830a2a2c019804505224e8c3738c810d36077463d84c5189602dc27f84fd00ba0e0c9c8896f1842281c222824083bb00cc34384f909de30845e78c72830b2a2c019827b04fa2bf45478b5c80672a2c0198c8103d603bc0198c8123221e1c3a881dc806703bc5458185140e00cc11e8c7a83e3061454541dd8f92321a0e2c4ff1895061662581e523221e1c89a918509e213f427f8b5d18e630840fe896e825b457c2ac836c81af035c0bc8ba3027604b45cf8185008e2e720c2ca4b02f248fc5d14179825a2e7c1738179000505f632c865b1d0505e60bc8b9d0d0a05f45bc86210276078c5d08d8b170d05f65258b1d04fa000c0bc8b9d03d64e8c5d04179827604b45cf85b103fe1ad209dc17902762e744e6812d173e079c525845b277e16d43668af916f105e609d8b9d139a2e8c9928a4a827704b45cf80d7027600045d1413b939a292c09d8b1d0d5e2e8209dc0d7025a2e7c2d89043000f157c142866b0b62188c31f80290b56169c21f914d000e4a9a096c5dd02762e740bc8ba3025a162c0d28003026a1ad2096c9cd02fa2c742f9812d0edd05f65d080d7050a4a820bcd349174104ee2ee85f30ede1d4494f8a4a81af04ec5bc8179173e035c5d18621030a2e742ab80030d0a05f42ee8819170e078c2a189cc830b05e45cf8ac1040e06145c38179173e04ec5bc82a10ee21d3456086370bba164c5cb41858b9e035c5d1814d085105f60bc8b9f1582190458e40d782f2035c5cf417982f210145d1417980061a140bc8b9d0c422e84560863302762de42ac85db10322e1c0be8681139905f62e981e31922220a0bcc00302bf16c431d87f682b31a14001413b880a2e8c09d85b715822e5c31c8159000636ec2968b9f0c2218340528e9905e632440af87a10cf614345cc865115d9057e3af8591174105662ed8ba082772e7409d84a3174504ee09d82e7173d04ee5ce8ac11006292a096d1352056292a06bc629174101d689a92eb096640ac7a840078b4e473400340678c56126a000c63f23221e1c89a86230abe23f4000866b050a187c096823f00ce00f40ef829701ca035c80e814127122782033c63f000204b403385cf09a219ac311855f050a187c03a858710b20dbc09d80dd02b211e442a83231bf609fc03485371d7d0566142847b01c20bba09dc8fd025a46443c386d902f101d60338001025a08fc0c280750b9e19ac311855f0c7e0a1430f913f1a9e475c2bf847b03fa056442a803b0f4610541ed84e50276099c13785ae827719ac31f828105e20ab4185412d808e04b409d41598cd618fc006820b039a0c2c0448417082a10bc2728280825b019c0c2863f000204b432182d300e904ee02388fd0c7e000409691910f221c243c39135007a077c09d829701ca3dd469d82c08277272c27e89cc80eb190c03a8158825b099496040478c7e157c12180011a16188c142815f10aa1744268866b23221e44384812d0026000c6f3804702fa342c33582850c3e04ec17582e9058603848d890eb0829011e00982850cd6188c30f91910f221c2402380e1245a05f6179856302fa0c3c28681a709fe0c6449b41a78bb6315a0afc1f11e9104b631f855f00020a1468582430c46019c47e803d03be07c442a812d0446057c8c887870ec644d414885ff277641f20afc63f0abe090c0008623050a00f40f8866b00ce345c2e8861f0c86) (ReplayFast.packedGroup 6 0x35ac6c485c1007e35cc1de802a807f162c310803f1aee107438e8695059e0a64026403f876e00ae6c186230246135c67d402780ca188c310802b03ee07348d8823f1a8a009c021803f1afe33046748d7319f634dc1fb83a51b1216940188d7702460edc6c1402b802a005e0598cc0802b188c31080150b72362200ac58b00ca19d46c48d7f1982168c2ce80bb1aee36341cf808300ee33a40158257041e35ac00a82b31ade34341348181002e024c0848d72805701942c58cc11b12168c6bb859d1b1a35fc03b8ce90106351c82b86230c4221741af8d6b07d600ac0248d73194635ec34882670e2e357c8ba81b88093012405d8621083a45ac16782ad056617846b78d0d0302085a015ccc1005601946bf8d77073e00c42c5808b077a35cc19a841d0e2e1c3c0f38360811701946bf8cc11aee0e7c018858b0786328c6bd869106721c5c6809349070901de6c48d7f0176020c6a3802b073e00c431186710c4219d4038825d000a21741af83eb1bf6105c1de8d8300ee02e4135820f00060324057407780ee1a9c25781068107188c3108083044e01cc0fb8d73004e33a411f808a8213328c6bd40838086089a032c109022a01940848457000501966c18cc100ca020c059cd4704323542041c065021202cc6608d89010605640928d3282b3030c3c0408384e20eec33a82571a8e049431186210cea34cc0c5874b01062172084c6230c4217046c440b38166042408ac3bf1b11042605992db1b2619c431091bb0c421512059c0651a8e330408a8d7702b202cc1dd8d888167034c08a81591b060f1c6b983950b1635bc10c8d6b1aa216746c681251a660424059842719f6127c96c853f09163612084c269002e06040918d0d19f603440844159822a188c31081590b8236ca0acccc100620e846bb41159b12188c31083b50b8103f62ed8c6c816702cc67440d39b12188c31085b880cb034c0ac8065076a3622032c15b1b12056431183bf103606848d080fd022a01920d0c62309ae33ec31086231ad6206c0ac83bf0ce20b4c0d08da523720cba0d0c1231a35058e29f800282b705643118ccb19b60efc40d8cd302b632dc0b18cb325b2122c8e18cd682c7188c26b415b8c46123c96c84d71965056601892db0682188c21887250e35034e02186230cea07dc3928d4506ee102407d40b78bb62dd2041c46506bd01462ed8caa806300c400186850106188402880b701a61cdc9e68511026e1b2408288bc81a7056406981fb17c5034e028803103b6056c0699189016e09f437086ed02f6243c9668163034105ee31882fb2249058e0ed815b01a6462437387552356252a0adc00300621a140418621033a4f340bd4051816e056c0fc84a508da076c076815b00a200c40018083033a058c14b83330dce0d4c3aa8d3f034246ac59c41f98006020c018819d1659056e028815b03b6058c8c3415b9076076c13e8051006207e40b18205016e2de431884f109fa2df45bb815b0342121c5c1420580a2076c01885b103422a9c5c141f983b609f416a88bb157e02dc0fc8b7882c7020c01881df03d63e9c0d0405182b22e0402882f702c62cda0fdc4ff129101460ac8b8117c6076c0018083006203b40288949033a2cdc28581590062020c001819d166e13f45ea830313c60894603405182b201420e2c27b052644d40e241db816e29740fd846d03b628a43198003010600c4523819d14721a64377869f0dee1c4c3d290bd24d6170c05e41fb83b628a401880030d0a020c3108423043a28e414184a9279a29820edc1db148e00c400180830c42144439b41db8062000c05b8083033a28e4228850d14c219a493a41c585f233520cec66b24e905662ee858b010600c431081591e4219da0acc159006100762ee862f0039058e3358083085200c2041c1c5033a020c52381630ce600c43108205017a23ec2ed819f00a5071604181fa82c7020c0ce8a4714720fbc05e408382c606842e7819d01062ddc339866f23c213f409d40838cde058c0d0867323c2071427e89db0cde058c0d081c509fa13cc2e7867323c2079404141c58ce619bc0b181a123c200c42e78bd70bb62fd40e28329050a4a845ea80070701058e0ed819d02c627240f68b830bb64e9c3e482790bf609f4393825f1631058e0ed816313ca176c137401d85ee00743d5416383da076c2b58031277e07dc22d870306ba0c7c0928efc8107067401889db02c605e45ee8be5115e4bb4596808315a1076608281d883b7096485f81da84b3174c85f8bd683b336c46268d9e833b06740ec85d317ae076e27e8be483b3067412c81db04ca068456d89e503de09ec9998c070dc21bb401880b703b2041431c82a5078109960ed819d04b200c40f5826515b627949df92b90a860eac366876f0dce301c038821b0be617dc3aa82010bae111466285750aaa0d4c9478729082109962b585d483b702f40cec5db033a0964132807f154e265451485d30506076a132c19d04b2071426c82fb0f3e1bc41f8419d84b209940e286330342173c2ed819d147217cc3b690c50cfa0bcc0b186730cde4784730832e833b09940d085cf0ce619bc8f08259038a00c44839135266626e44ec92b70a02077c471819d1cc249244ef42658bb60964132905f1451099613285db0ba609be7028a0284cb076c13d81fb94b613f452e41db8c66))))) (q (q (q (ReplayFast.packedGroup 6 0x73c14b80310dce13143aa81f71ffe120478f407580b2036462a406b805e2c1202cc00300ea280403a8059135a0be413d91db0dde3ba44fa405980d601d450780430d0a18f40668a1101a600c4296899b03ee07a402c83671dfa03947ed40d3802a17742ab802b078a206417b89eb098226fa066c06b00ea283c064c0431b7602e61b5803080eb01ac05c803100ea0dac01740b9808601ac03a84c51a0e36ec01780b905e60bdc09390bf16c902e6021806b00ea00bc6dd8f17217e326203ac0750167010c18b802b026e13146dd82c901661114817805a8167010c342854b1f6214140cd8ef30bbe2c1a03ac01500861a14015831700ea02cc86784c101e60c3409940b380ea00c405982f915c2362c58440b3806202cc5708b0915ee1124318872e816702cc0ec80cc8167311427e8c1a80eb325458281d918e101ae02180030d0a01ac2b5802f135a27d407681c4809b0e5402183d50b9e4d3c2b08ab3068a21fc583402f808618f40178003009a07c4018807500ba27d425c813080eb010c001804d0d6a0cdc03a865d03fd01d6015801300861ad43428173034a04d40d385db1c390136001802f141e30a401580430d0a114c0458b60805f000c02185230c7a01340f880310056053c0f2805d04421b3436986d1226a1ddc38382972452443c076802e809b010c291823f0c7a013401884c502ce14b40fb85dd016607947ff81210b01013611f804318e212b40fb81e510d5010e03a8043005646443c3878d0f2244d4368870901720134009803d03be03245db841f01790136021804d0086189c06991910f1a1a6c3c38763020e04240968a6e8213034c05e41078086189c06980b923221e1c3b187510056173405e40d380860624064d349008502ee5d98bb71642176c142825e817302e405d402fa26a1b641258297005e1a3a05dc04323221e1c89a80c9230a4d240218075080a46443c887090f0e1b645db8a1316ca0c64122828521e102e606480432692079450940758086128c03a80b9008646443c3913501764d24509902b0179033670e8c568173032403a804323221e1c89a80bb000602e49a485cf142600f4999822d161102ee021802b002600f40ef80c9236602ea064c8fd008502ee02185d1000602e600a87372692356a03ac043009b4d2464a40498c660bec533817b1a2219f406682a280871ed400a802b0086325c00985cf009219ac02b8737177232742ed8a150be60c4c54c4049942a32745b386af1531010e024802b009a010c5b38a15153209f49d38c9c80871dbc0158043010e0442021c075008619cc9058c9c80eb11149c88c9c80cb06a4933404d82063272024c0771531010e00a802b09824d3c64b403f889200c2016c35b006100ae01f802d009a00ac0018031008625cc4af872b24a612ec1e689750f4e25da021c02d0056013401884ff00ea494c9c58c54805b3d440159325005a23a48c8878d0d361e1c4af86b90ba62e344bb402d805603a42d6402b80ca010c2b5804d0056067c0168031000605d46dd899b063e1c0c3a891350ae24b749b5404380860134015819f02ea00c40018523016614b431e8048808700ac0cf804d0062000c0ba8dbb262a0be402140b38b6e3ea40b3402b805a05d4474804d0062000c6dd89750c5e00ac49b89030bba0fe40678973122e024e2db863d0a5900b60268031000605d46dd84c5005600b449b89750c5e1774049892905ee140c18e819b088a3ec2049c175005a000c342808b12a213f44af402d8056000c02680311b7613140168a4f152a067c31785dd0f26140c17982f9147e28bc31e8d07088e0b0a016c02b00060134018802d0a3e39ba032c02b1e2500b62b584ff00590136026802b00ca130c6c387910e1213fc28980d680cb01944b4407589fe314a026c065072a240c4bc8627098619243c38731009a257c94691e503be00fc300848906a60d6c2c4897280cb01d40498975005601941ca800312d612b41c8837d20ea01740c1409380ea01940b880030d0a05cc1b5897280eb03d40b880e900ca000c342802b00ba377c25c80d7033e4d9418f8b4d0e063f5c89a8c0f052e022c0f289f480cb01740b8804d01ea375432e8de280871e4c54a402b8006010c03a8f51005612cc35792ea8087024c03a86890056010c032896923221e1486287870ec619ac14290e71aea35f411193a122e2324a049cf510056010c032896923221e1c89a862708fa077c14881c104f2439c0e68d4f029101d603a8c2d12ed01d600a80930b9e4e94015806512d2464403a878681273d44015806512d2284c9928c94811700540f1402b8296068c00a800300ca25a48c887870ea200ac041c5d31d1901de0f593b680cb000c021820900620b1c07a805d096a3752026c0e901da257a021c04302ea01940a5804c80cb00540268627000612cc7a88e31007e09ec2e787cd274a1e7c975836509b2069c27f8976809b128c0d1404989fe2baa021c04502ca00c424e8f510ac6010c0168e3101da11b444386e91a3e1cd47a24043802a000c7a8804312be2bac13d8edb0dc21bb4280817b181e2d342e793a4808700547a886871c6200fc443827b0b9e1b8455886ed02f64baa01fc6b9181e14044af402b88fa0e1c4ac40278206044200bc3a3006100560138623002a005c06980650c4235fc6608d5f1aa2) (ReplayFast.packedGroup 6 0xc202ac003008708f449f815300aa02bc05380430f72044c1af80c508660402089c1b30d1205d2062c153018a145402a80af0225046e3dc811a8203117c08d40c58366031449f87b902020154057888a82a70154057893f014e1ee44b8845f08ae046e08082ce815f13140224055815e029c022865d03fe24fc0578045036600c4021837102a61a240ba8055014e0b1c32a865d00f6046c7c98747203606247cf40af80aa029c0d98689059e02bc73c80bb0b82406a02ac68903662f4463b80f7001a01540578f9e80ab029c02a80450d1206cc0ba865d2035015602181b30d1205d41af83710f7205b419e8c770b8201540858fa080bf06b40d181a900be2f120d4c1a918f906b600384f118cd06a665785db062e06a47848b1305e618cc8a2889083532f146478b71195e06cc55285db035214146428631127e19ec1798b5a835325c449f844503660bcc346876f2721069e92480068343176c18c93590e061c1c2fc87630d36250a02fc1a100be068e35e898680bf3214657863117ea176c02f8b1283430c5c4db81a1062e26dc18c41a1995e1c0486288910c6232120c8c5d3019905f62cb85a100d5054e3428551072a05f40c885e719fa49f40a9417d872a470c010817c832319741ca81ad19fa49f477c4189a3f204220c1c73d078600c20beccfd035905ee668855282f3000c0c18ba902f629340c48b8902fa07ac03b86cd02f207dc110845b1fea00c477e865d07520e9c7bd8ffd07163fda0bcc17d0d0a022c0bc417b949a060c001817d1b7605ea0c1c91d149a24d42e78bad02fa004c17e89cf0d5e2c7a0bec935149a2ebc0c88787226a24740be8ba90026273c06b84f1000e07f48158b1e82fb2ebc313817d0062060c06b419182fa00c45d784ab1b0d01868c2918903be01820becbaf02fa24720c4c4fd01ad05f60be8ba924a64e2c019417d82fa466a0bcc1eb163e408c8c28baf0dce1d5474480d702f2000a0c1d0d117590606785800682fb01dc526417b9752035c019855701da4c120bcc35b253e00c46dd8032802b00541244175802a18b20b8c0151a79059e00a8e3882b700546f94159802a40120a5c0152449052600a90fc828f00545644137802a1302099c0150cfd04b600a8d18825300549d74127802a4e92091c0151b81046e00a8b58822b00543ff4109802a4902083c015219d03ce00a8b6281b300548ce40d5802a201a069c0151561033600a8736819300541a540bb802a094a041c0150a9101d600a867680d7005430f405da382249407688f680870054041402f8c8617040188643059e3962015c4e70a7206ba003c0bb000e00ac5da806b176200bc03a8030805700bc0188007017601ac5d884bf008600ac06481730cc201740be40c9805e1324035c0cd0192010c3428007017600ac0358ac5005e00c42a58173176a2e9468180d28193033405d800701922ed4021868500d62b140178031174a4474069c11b1f49033601780310176001c0648bb500d62b1431b849d174a11cc082837d09321cfc3af8147176d032602180bb005601ac0af402b802a00bc01880bb000e2ecc021817906b603240358ac50c6600ac224844d17162ec434284c116420bec6198bb6819302ec0038bb30176001c0218179005e00c425c800701760d6c0e18a4e817700bc021802b00d6011409b803101762bac0648c44817713f405d40c980ba04146f8865d1bfd02ee0218045093a01ac00180c915c229bc6078c1b04f603b40828ee90d7602ec09440c9802a010c022802b093a00bc343806b00620324260934f15262c146298c71279209ec94980ed020a035476940c983661a1c198893f002a06cc7c98239029a333c0c8840b0a4101ae021806b058e1a1c198806b0b0a00aa05dc02f01670174018406b816601ac0038bb5008600bc0188179149e12e42ee80ed00ba2e941be818322ca0e3c93e8de48167001c017803100ba01ac5da8a4f008605e45d280ed06fa375493e838f1c9d01d62308ba480d70054021800702f201ac5d9802f0062157c2d88a4f0c7a017407681ff1bc62d8c8d08c9f07d101ae0178007149e00c402181eb039e05e2017c04302ca000c0038043005e16dc26283b91fe100be0218003098a01140038a4f1b762ed4017806b1a0e200c562406b8086000c2628045000e2e940178043098a01140038a4f1b762ed42ab863103d60b242ee85df198a22d43a7872709221d1405d402f800e010c0b28bb2800f00bc021806b1526001c18b800302be00bc5428a7908da01d401884ad000e28bc0828639152a0df424c918b1c5901d600180b3000f01d401785db00d62a4c0648a95008616c42f987770e12469c51f866b00061a148f080071d490326017807500d62a4c021863d0bb217cc3b8876d0e9a4314064814715090326021803103e22a1a03ac02f017901ae0018015005e01ac517804300ea17cc3bb8709234e28fc3b690c50ede1d8c0158685098229bc05e85591086206454a8dbb006101d60178c1480d700bc5fa80bc80b31114026c077241d00be02180030d0a01d401780591b7600c4064806b0b620132064c2f90192336444340c997ea315a02cc075005e016462a8d2b15d5016603a805903ca0322026c059009a495a064c0ed005e0a5c373869b25da2354583407580b208fc021856b03da000c064807501da)) (q (ReplayFast.packedGroup 6 0x90612e84fd03f207940e74239836605ac6948010840b13bc279820480c730540314031872e00c2113c39d0061087e1cd8030841b0e7c0184201874200c20fac3a5006107ce1d3803083db12e401841e9873200c20f3c3a90061078e256803083930df401841c589a611ea0e1c4d3218d001e2758006835313b400341a787b6001a0c8c4df000d06261ef800682ff0f7400341618a2a001a0acc517000d05060a08006828f11dc003413f88f2001a097c669000d049e3858e628203185c0a3407f802a012403f805f03f213f4081821a80ff01fc07dc21b09fa07e203fc0130029018e02481fd03f2018c0ff807f09fa017c10d85cf0057000c278802a80c7495417b85fb051100ae0ac8006802b0124001802b00be094c09f855f00c6095c334810103223cbc07d84ff03522fd499d816105e60bdc31f8015034d03ee1138bf52676076417980fb04790406031810109fe073c2f9876f0db244d400c81f88203000c015805f04a6018c2e782010be6062410f8313024e06a2015c049209a079c12f82530006174c02485db005617cc22c812f0edd00ae02485db0ab215ac2e0802b079a21b42e3402b8062094c00182570cd206442e98049209a07ac2b5817f01a604040078477229e139c015853d1c910406018856b020211143ef835b03f105fe018856b14ae040422287df06b606bc11c80ff044d018e03184ff000104fe0778003027e1cac1e68049049221b4903413f8b7e09240d280f504963d4a09dca5517822c9c5538bc682230a7c01840fd84fa09ec0da40cf851a27ba038c13f000d018689a86f700c1012609d80fd03da05fc0f480cf038613dc141807103e60be40a783190e061c1438086f70de2431402440cf82fe07a4319807103e6071407e800703da050427e820d0222017c69580cf249e03bc2eb850524a6363c2758df90c1e09020bfc1c5039203f400381ed00e207cc27e820d03ea070c17b807102fe07ca0e2c1ed038a02f403881f303860bdc18184fd041907160f181e900e203f400380bd03da07cc0e284fd01ca36ac10641e383c603f4003814103da0a1478582ef061208c40018f5909fa08341ed8ad5222e1e0207ec4f103d9000600080fc80bf000402f40b7800202da10fc001043d018e000806284c7000419f425f80023fa2077c00101dd0976000889a84b300045554257800225a2129c00112b5092e000833a849300047f54245800220c211ec001200d08e60008c4e845b0004594422780022e8a112c001183108860008ae6843b00044f8421b800229d210bc001184908360008c42841300045ca4205800230da100c00111e507fe0008a5883fb000452241fb800228da0fcc001150507ce0008bca83db000463641e980022c5a0f1c00111bd076e0008acc83b3000457a41cf800227fa0e6c00113ad07260008a26838700045ba41c180022d220dcc001138d06d60008abc835f00045ab41ad800226d20d4c0011279069e000892e834700045054195800226820c4c00112190586000891e80e3000426a80550002000c09d81b300e22dd405e827d144e05841798be882c3000c49f813b80021352038c001027632a43358a27017a05846f38c430a0226347308d31162e0eac27980710842001a0b0c00109aa000409d8ca90d1219ac06685d502a70004088934f00bd04ee000852300ae3d32082d25b016103c600085db162d034600081c8815313a400340678d06001a028c5dd00a1011e335828500d500f607284f1034d00be10782130e324d42000c003005e46443c3913511fa00049a481e5232e0a5a000c02f00024d24478401983ca0a5c0b0824a8003006411e8019005e1014000803d09fe4d249c58988807b386c9a3402f8032019c0218405008e1344054801900ce190c02182d3034a00bc01e81f3066e47842a380f101ee03440a9800709e2386c72d40f182d634a477c40a98c860b4c81f4067803200bc01e81df23221e3434d80670bee11140548405000246443c6869b0bee4e2c9a487870db23cd461f40a992e214145108f3880cf02a40178019007a077c9a480f123221e1439c878d0d361b449a3821b271617dc2eb8201144611142d9897109a2000450485a90a0a26cc082837b00cd03c6202938b0002288a054c02f003200f40ef803123221e343688af8805f46443c391350032004c017800701e24d2405e9333205613c4054925716aa34c409d40f18032004c4fe802f803219a40178de7080900be00c802f01e2134492986691bce077c0d286270c860b4c8228e1b25ca3052078c02f0032173c1b492530cd2161c6f38019034a190c1698195208a3c9470d80ed182900be00c8643041a0064334864309a2379c0da401980324d242518985094613fc6324019803200bc00191910f0e44d40218d3103124d2425180bd2056287a017c0190c8600bc00180430a1e1164167897101e2365200cc643000a23f40d491910f0e1bdc89a8061031206b40d485d30346021c3a0872500324b8494541ad81ca1acc14b41a3894606b40d141a9894606a40d68007269213cc61d41ad8c4e10148c887910e124bc48d382f31e1606220d4c4a303474d245e1418989464d245b741538026242a089d389197d04062e9841306ea103a07dc63f0029006600c808702de04e409e80870ba6481407d8262818b47246d740a786ae) (ReplayFast.packedGroup 6 0xfe17b819b0d1a1e7401f889080fb13f4025c5db00da0004002801303f206bc11e82590c62012a000c00100db035c00980868003004c000807d00da039c041406d850a012403682590bb6089431884f126b205046c84083835e13f40e0407d802603ea03dc4fd043500be016856e8027012401780130206017a017c049005e001c03081cd01fe068a030c0490d5e018a017c007045a07f401781b9016e00da017c0130162017a003c02f000d0006000804900c2001c017804900f62fd427e822080f7001c017808680c3035c5fa81d8800301ec041806101ae076431980490002096c0cd850280c301ec07e8083048a0184042807d1d2206b203ec0fd048a01f4042c1cd05120122030c245010601ec04281db00c2021e27e820880c318cc030879d11220122042c245010601ec04284fd06060882042c0ed030a4622041c22d036a01f65fa804880f701ec0fe8007005e03ea03dc1ff03f63054319925480e303840e24025828e0092037c1b11da901962ac80650be220043b783f3109d01961fa883880af354c0e58c5c8087079c72740418f8201aa01fc631042d00e610e821b0d5e0702004c007005e010c0208007005e002414285988013001c0208113001200bc16582411fe9002602080571a62222a003c00709e20022017c6730082054a002c041000a087401780070ce6054a017c04109e2073a002c02f01de010403281cd00de00141658039022600fc1458cdd04ce4444176403f85d60bcc82193870b6600fa037c285008201940e6804900db068417984f300cf0504175402f808201940e6802f035a0a142c58f1705e60bac1748139027a46d4292402f8b16019414c8207005e0d0a032c00300821a240a9821d09e601c201cc4f30281002602081cf0cd6000c06680d703f20c4c00085f2800f0504335803900de025404f80a10146002400380cd0a3900e602080390c32186c30680d8807301940208039000e06a430e82eb05de1d9c220804104ce19ac0668005008202bc1248471200500e603280670cd6033403a804100da02a443c854102da00e403d82ef010a1edc04d817f011901ee6ed911702fe1d6c3d8406d80ca019c020861d028e0bbc3b3930d07c608cc0cb91170e46017c0b684030b0d019e33580cd008202b40b080a9000e18741e6843708760bac3f58049261a0bcc09192fd01dd01960208056808701f40a040418086050427984f10092010402f80270449010e032866b0082017c02185d3010e2b54041816f082e104c1a98c9f079a033c1118049250a355a021c07d0082017c03f8043000e02a41e6861d05de012411185591aae1d943938cc480870194021800900ce05b403d81b100d901ee17682eb045e187439181610151019e03280430012020403d806702c202440ac81048123019402180090102019c03d806c80cf019c054814701f101b6032804300da058433280ca80db025c032c0c10122174c099868b00da0192048c04100be01242ac80c10282034c95a873301ca0bcc048800703521414235861d113a0bbc1118f3f00fe09ec078409181ca0bcc060814101a6050c0c792b500920f34037929b0a5e4bf422e80ef031210e404880670c1e186407c922f0b5d0396069804901820504175861d035202a404883cd0a0a4ba407740d38182050434580d301ca0bb417582510c3a05b40d482430151039606081410cd60bcc065825105c205b47e7818b01ca222400340e580920f3497e80ef0c7e052c4d783e281970bcc024814105de1874308861b050a06a405483cd2536021469192fd04e216bc07740c18082017c10280b182060122048c143256a06a4054929b0a5e4e7421c80230aca4b9c2164065810e01940a08ad50286063c06580b1034e001a020c041002601f2042c2ef05da0664876404181220024335814100824784345815902c2150401c816d00f602c41179303019e0bbc17680f90c3a184422082710352021412482cb2089024633580430182050402092b523c24c1c0488439035218740a3813f05d63da407c83250102110a048c041008605040a1818f260e02c4048845d0836019430e861b051a0a2c1768039049a06a43e2932c8183010c0098204808305040038067015201bc30c834d0ba203e47b480410b0d02be0a0861d05de0bac13691d10c1e015c3b3826702c21c8c2f583af064d001e0a08006812f022c33580870ba605040b78ad50a82020c05486131b9101f627984f1044901c603892b502820052038c88b002900ee038803b04960116022849d016604c203cc0b31c7501c6057824b00770534072803b00861a240d98bd10aa203041eb80cd0662102c04691ff001a01c4163865d1f3e406a038c1b3007603940b582d12132084201dc0e5036605ac344803b013602749af833100e20b1c0a2407183661a2419882cf008603940d9816b0d122f4401d935f06620534066807d00f202740c987b91a620ac415384cf00d6025c35b8070812f1fe42ea403b81ca06cc0b5823917a224fc01d84cd1a523be434980430a6e064c0808161059e34c413181c30016023404b805f0092018c44780ed035d040607281b302d624fc01d8d2902363be201dc1b30d120cc4057823903661ee413a804317a21a24163865d0caa0534066803b20361c640848271020218640b391a4807707dc01d85cf0119))) (q (q (ReplayFast.packedGroup 6 0x8d40158105000a03d415482ab0b9e07dc299402b81ea004404785e90ab500860028183015200aa002c003000a03fc03c401385ee04e2006ce771cba19e47394009807203ac06b4005804200340018103000a02bc0fb83b502d6065c81f801319ba00240d287190916054a010c021032240fa010c00d032e447481d400d832e40f402180990006040c057800d0011004e00281f702323fd2006c0f90a0a152a004c00503ee3fd44d8924f0271001604c8005001202b408740098012001487b800d032e0434087802101b602ac1c982eb0bda40dc088814480131e5c002c005032e00340048167198e40fc02b83930222425c01940098012065c0d24009832e002400983930042003c07b86a280af410c66e80af0e49004e004809d015a004c0678dec802710f42188100801300340cb8009066e000c07c80a30c220ba4082824f19b9002680a800902ca0514180801280133e2c45490630012419202ac5d3082d00160cb8043207a4474002817d0b7615fc0068cdc80871114021400d80ae0264107800d01e205b4051807318b9003602b809900d2084c38c80e11dd63d2c0068055207640fc06f90370bba051206fd06902ee3e5a02bc099041e125c078816d014619cc02b400581be00120cbc0f10082028a0c8c2011c75062e0cd813282fb040c0014177891e0592088d015208a163481d404380860442070c213042a008c0eb404f81f2153a021c17701c2013c021907482ef05dc00b81e71c9905de83781f51ca9054e83c867920c50386113820d1ca9037e06f8e4f03e641aa06fc1e904023932035c0e101be01aa080c0f90a95026e00b81e71c6902660b58002808303e4001401f8082026c08081308037003400f80f70036026408580108203087c0c5409b83d207cc71f40419c7a411c100904a8037008c04e871b0186006c088801b020211d4046401b800605f404e809b0186060c8f7857b0afe003400d801f0ff24e3c05f814d0132008c07c81b10826054c0bb8023003600340c8819701e601020cbc215011a33720bec0c3032e060a031c2a902f900c6001903d00c606740548030833b018c793819d207a1b740bf819f030603e493e838d0a95067e07c80fd002b3de42bb8014833b03e40b98f790306152c93e8cfc833310f430e8128832f02d48f740a781ae00b405380d080c7018c721403980720c6a09dc039027505ee01c817a800307c40004195833a0002098c1310001064e01c86f2831f00e4687418b83a200020b9c173000106262938000830f00e40c3418586e600020bfc0391eb505e601c823682db1984000416b9a0e00020b3c0391f65059601c8ac282c300e47de415f807222520aec0390621056677e800082af1ad40004153807230420a5c03919c1051e01c8d12828b00e411441438072268a09ec039134904e601c8f4e82673ec4000412b8a5a0002091c039135d04765638000823736ec0004113a51e0002084c0391b01041693a80008207199c00041018f06000207fc4c5000103f632f800081f7196400040f98d0a0002079c63d000103c631d800081df00e45e140e9807224ea073c0391635035e01c80d681cb00e449840d980722922069c0391721034601c8b8e819f00e40df40cd807206da065c0390375032601c8a54818300e452940b780722f0205ac5b1000102c62da8000815f16dc00040a98cba0002051c6630001028601c8992813f00e44ea40958072272a049c0391649018e00080950126018a04bc093000102560008f27207a197404b8063012a0acc82c811d1f010256000903d0cba025204bcf27043200042db84d71ff902568128125023a3f648db8f72812718f40ab409185ce000203dc0030072000406b807b000240f432e84c50061023601c82c8810f01244b14085850a020e17584f1028101fe01c817880fb00e4693407ba7563ec2036c001207a39fc32e8e7a80c700e4164903c80c3012447f405f881a01d202ac0230f6e08c41744049800600de01b8039009100de01b8039262a035a01bc0010072006406b805515de057c5788f170bba324402f80371351017e00086850379015600080390032035c342815d0bea26a4557808b1221012e01c80d714fa486c9198b50803300e400c804981ae067c01c80d7063e091c38340198072012c06b819f003201244aa4019800200e406b819f00061a149b2831f0e061b6489a8077003227e40458b508097000400180930072012c06b819f01d2078c059812b063d00ee00080b30076375432e8dde80970004001804b00aa024c53b80f5016603a46e94055800200e406b8ae905f202940af8032809714040018c0d18f200e4000868501ae29dc0cf80e9152e2d2c045851b13e5012603b91ec808b00b4744403f8c5e18c401940398002059401c403b8166378a01cc045000100c60598e7e805700ac01c909e805700ac73580311ce900e6853821f1cfd00ae0fa820d213500560798c9e8027405405a9077091a3e32004c48f0065001e000863b019207140a440059caa41bc10f907480030004002819500c600040fc807b000e0052002c07f0003005400280550001001600480050092004c0688061016d004e00080130d5e2a9c0e7805f09fa00ac2e78038802712840dc4005800200ec0014001802a01240368001000a004c025807d0436070401f80ed2465) (ReplayFast.packedGroup 6 0x4f200dc4f309e2304a00ac00302ae386c7904009829e0022000c0150002006c00b8015003e009400580f5005207b4794401b802a004400488ec802b005400d80170045006e010800d003600542ee862f002200d44d891e7156e0a6c1798037052209e404140378bba098201ac021002a003478b82f305ee03b401281f7001a00d40f28085138500d614b8159226a38643818125063d0086010802f802a177400680ed004a002c00b858b005e077c0f680b300e63a147ce8cf51d8100be2c0800c804300542ee800d027203b42c0401b8bba0044006827b040e232400d81ef013d006e00681ef0082003405285dd04f6081c4648299002a050c9a784fd01290056012800b002a035a008c579001b0034008801b002e0244550401b8042006a008c0250016005400840278b76009200ac015000500860108011093a009405a80af1cce07b400a8a7e80431274012800d002229f40f6800301622a8400ac62f0bba2354029876d0336013c8628da2801b003460a806100224cec17b8a3b017a009c0328a6a801b0044012800d001630542f9876f0eda1ddc0018751218a1c2418f819b0266013c222850508d200542fc8189005d00460108091019200440508021002e150c0604017815e0092008c011004a02bc05a80c90bba02f42ae85f30ee21d3400b8cee8023030406b80bd002200b428c9214802302f406080d7004a003405885db019217cc3b7875126ce004406c40318006002c37391350d361c0c2fb831f088a062a015c4fd01a500a6000880a804b00640798097000603e402b80fc8043035c010807e804707b400d4021894a006e0598130802f072403f4015807e19ea002c17f0009003e0ea8004801b03ec002400b81520012003c007001e003405880b506e2002c00a8e3d03ce412200ac0050016003405480b1016a001c1b8904a8017001400680a90162002c00a81f51c890056005800d0162003c059806c80170034058800f002e00c4242807a800f0534003800d016203d4000800b000a003405480b1000e000c07d800f02c2006c0bd8147002a02d402a8ce50801007e02488e6802b001400680b101f603d4000808b0015001e00c8005001a02c405a801f1f4602a407880152372001a00fc005001a02a4058800f03061ca42088169011a001400680a9001e060c00f812d000d007e002800f001a02c407d80a919fa1c6c2a58122801f001400680b50162003c05480c302aa0dc400f401380c20134043400f8026001400680b1088a02d4054819b001e07dc0108fff03e63862007c00d016a07dc058800f086211140cd8021199a3fda010c05b0271003e00680b1029a03c400780150041003e002800d016202a400f8005001a02c40bc800f0356023405a80a91f46042c0034021800a02c4054801e8027001400680fb00230534083400f800a00340588179011a1dac07d80a9029603d4003400d80060034078812b00ad0036078802a8017202c0394007801a002c05a800703ee02c4079861d001e34241628307002207842f480b31c32004c4e1401180520012007c005000e02d40fb82ad0a650036002800d000e02d40fb80630a65002e00280b5001a03ec003802303ee02c40798069030e02fc02f800b1e0201d4071840b0042168c2cd800f01aa0524023811504760a9c1a882770e46000a007c02101e600d40cc854b00f9002e00280bf030e02d40fb80fb01e6032c0448011031e0334005800f058a06348398063092a4382011c005016202d41b8800d000e008c00181b103ee00940aa801e804b02c405a83710042168c2994023816a07dc05880f302be1064008837102520082003c005016203ec05a8039000e057c20c800d01e60dc40108037028e066c0ae80231a1207b401290591bbe07d479d4039801a041a012c05d01d60bdc01c402380c202e4025400d8e2a46343644007800a000c11f80b1016a162c0798371000e01ac011866b050a065403180d502920b14010844502b6009400681c704a205ba006c29901660032012c1ed03c631240268a768047000c05880b506e201ac003806f047e03cc01280430046186c2ca82c50042064c20c406b8162166c11580208087001405a820b00c619bc6a9402382264a6c0aa8022804b06ac07981091b8a0b1430b8105049e14ca011c0b1016a0dc405980b10b160a6400681ed11c201ec00b809b03a638a2006ce130b8a074c7154007800a000c012816f00f2050430c80f30c2a01ac30e80b1016a0dc40d580fb00e2010c00380230e4a08ac0b18255038e02cc0ee8e5f001a045c0f48df480f300140798615000600940b7861d016202d407d84cf0a9649bc1158171032634241b880b300f2397c006867903d239b2012c00500061854082861d016a03ec0d580c5016202ec0c3808104a20bbc06e808f027e0092047c3710336010c222822b0832058c0c980790a1a016c03f40798166077472f81171bf9010e2a58021087a1ada01bc2850251006604680048013001404684ff0031000600280f502fe08fc0048003000200dc0214001800201ce0598dd2808707dc1018f04806f13fc01b40098012010c8cc823f000601cc08d921b018e02cc438924680e7001407c817f000205cc02bc0b30309010e7b180530242047c098402b808203f2008c00501ea0a1415482ab050e185c00880cb028e)) (q (ReplayFast.packedGroup 4 0x52003c01b004e00940058013000e0024006800309e213f4099844501da04bc0068005270e00c42fb82f323120a4c14b831304f2019c4e180111685004e001801b004a002c0138007001200140278505249e2bbc0598025001604cc2228005270e0bcc09e818109e6006470c8c130026395a00dc025001600340138007000601640994019808205d2009c04101150046020810680130024008921b01ea00ea008c00903da021a004c0270082000c012800b001a001c2a98445002607ac0169200800b010401280050012035c0008011005a02c400c813702750066012800501ae004401680b1000213fc0744011800a00340f585750eae1bac0a880d68013001406b8011005a003400c81eb008a001c00480e709fe03942ba87570dd600f414b4019804e004601280d7000202c40154005800202dc06b8025001602c40f680b3000a029c1b88e68800b000405b80b10016010405980d703da003407687150076135c08381391c450006020800501ae00bc0088001001a03b43178019020e13f4068401981ae19ac097809301de11bc8c4855d0e8a1b82004c4fd01ad00160178019000a002400680010022006c2c58f1705e60bdc093892c8037162c0d280510036010409a81068037006c00f84fd1e2e007417981811685007e78b82f30302) (q (ReplayFast.packedGroup 2 0x4cc22284fd009a30e2002c0070012000c002800d01fe00040cd92330022135c67a81691f3a46d400783891a823afc4e24011800e000c07f8f288017001c00680ed094a000c07f80f51e51002600b8007800e00340598003004a02d40008023001227ec1c181e504fa38645a9857d032900260038025016a) (ReplayFast.packedGroup 1 0x380910002000c0028007001203fc06b8c63001a013403b84450e064afc0994005800200cc0038009000603fc00084a5001a03b40058005023a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31133 : (runProg 6 (evenMask 217) (s31133,get4 s31133 0) p31133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h24 h28 h30 h46 h52 h56 h63 h64 h68 h76 h84 h88 h90 h94 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s31133 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4286 u90 90),(R (R (R Z7520 u24 24) u52 52) u88 88),(R u1 Z5 1)⟩,⟨Z917,(R Z5277 u107 107),Z917,Z917⟩,⟨Z1956,Z5691,Z1956,Z1956⟩,⟨(R u57 Z2947 57),(R Z6764 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R (R Z4555 u106 106) u107 107),(R Z7762 u28 28),Z290⟩,⟨(R u57 Z1245 57),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2147 46),(R Z5802 u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6878 u68 68),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4943 u90 90) u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1581,(R Z5479 u107 107),Z1581,Z1581⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6168,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3614,(R Z7080 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z5593,Z1787,Z1787⟩,⟨Z2607,(R (R Z6516 u24 24) u88 88),Z2607,Z2607⟩,⟨Z3841,(R (R Z7243 u24 24) u88 88),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4379,(R Z7593 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z5301,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z5720 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6801 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4594 u107 107),(R Z7813 u52 52),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5403 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,(R Z5839 u117 117),Z2244,Z2244⟩,⟨Z3341,Z6924,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z559 12),Z4967,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1638,Z5513,Z1638,Z1638⟩,⟨(R (R Z2453 u107 107) u127 127),Z6232,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3653,(R (R Z7107 u24 24) u88 88),Z3653,Z3653⟩⟩,⟨⟨(R u12 Z771 12),(R Z5206 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1827,(R (R Z5613 u106 106) u117 117),Z1827,Z1827⟩,⟨Z2648,(R Z6622 u52 52),Z2648,Z2648⟩,⟨Z3884,Z7268,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4431 u106 106),(R (R (R Z7694 u24 24) u28 28) u88 88),(R u65 Z70 65)⟩,⟨Z1082,(R Z5333 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R (R Z6833 u24 24) u68 68) u88 88),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4655,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,(R Z5433 u106 106),Z1391,Z1391⟩,⟨(R u12 Z2261 12),(R (R (R Z5986 u24 24) u68 68) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3441,(R Z6997 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z635,(R Z4992 u106 106),Z635,Z635⟩,⟨(R u65 Z1692 65),Z5535,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z6336,Z2490,Z2490⟩,⟨Z3722,Z7154,Z3722,Z3722⟩⟩,⟨⟨(R Z810 u76 76),Z5228,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1865,Z5638,Z1865,Z1865⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6723 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z4074,Z7335,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4483,(R (R (R Z7732 u24 24) u52 52) u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5355 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),(R Z5772 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3119,(R Z6853 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z431 65),(R Z4921 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z5456,Z1484,Z1484⟩,⟨Z2334,Z6036,Z2334,Z2334⟩,⟨Z3563,Z7044,Z3563,Z3563⟩⟩,⟨⟨(R u46 Z670 46),(R Z5014 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1735,Z5560,Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R (R Z6452 u24 24) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3801,Z7198,Z3801,Z3801⟩⟩,⟨⟨(R u20 Z868 20),Z5252,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1919,(R Z5666 u106 106),Z1919,Z1919⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6745 u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z4206,(R (R Z7437 u24 24) u88 88),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4299 u90 90) u117 117),Z7547,(R u65 Z20 65)⟩,⟨Z943,(R (R Z5281 u107 107) u117 117),Z943,Z943⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R Z6779 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R Z4564 u106 106),(R Z7767 u28 28),Z294⟩,⟨(R u121 Z1277 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u58 58),(R Z5809 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3306 126),Z6888,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4947 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1590,(R Z5484 u117 117),Z1590,Z1590⟩,⟨(R u63 Z2404 63),Z6184,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3619,Z7088,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z736 71),(R Z5047 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1803,(R Z5599 u107 107),Z1803,Z1803⟩,⟨Z2612,(R (R (R Z6526 u24 24) u52 52) u88 88),Z2612,Z2612⟩,⟨Z3860,(R (R Z7247 u24 24) u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4384 u106 106),Z7626,(R u1 Z36 1)⟩,⟨Z1044,(R Z5315 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5726,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z6810 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4603 u107 107),Z7827,(R u71 Z329 71)⟩,⟨Z1369,(R Z5410 u90 90),Z1369,Z1369⟩,⟨(R u12 Z2249 12),(R Z5848 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3380,Z6932,Z3380,Z3380⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4971,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5519,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u46 Z2458 46),Z6268,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3663,(R (R Z7124 u24 24) u88 88),Z3663,Z3663⟩⟩,⟨⟨Z787,(R Z5212 u106 106),Z787,Z787⟩,⟨Z1836,(R Z5619 u107 107),Z1836,Z1836⟩,⟨Z2662,(R Z6646 u52 52),Z2662,Z2662⟩,⟨Z3931,Z7279,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4447,(R (R Z7707 u24 24) u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5341 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),(R (R Z5755 u106 106) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z6838 u24 24) u68 68) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5438,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5996 u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3501,Z7019,Z3501,Z3501⟩⟩,⟨⟨Z647,Z4997,Z647,Z647⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2500,(R (R Z6360 u24 24) u88 88),Z2500,Z2500⟩,⟨Z3752,(R Z7165 u52 52),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),Z5235,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1869 u68 68),Z5645,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6732 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4084 u106 106),Z7339,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4494,(R Z7740 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5361 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),(R (R Z5779 u106 106) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6859 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4929,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1495 u94 94),(R (R Z5464 u106 106) u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2344 u110 110),(R (R Z6058 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3569,Z7049,Z3569,Z3569⟩⟩,⟨⟨Z689,(R Z5019 u106 106),Z689,Z689⟩,⟨Z1750,Z5566,Z1750,Z1750⟩,⟨(R Z2556 u117 117),Z6492,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3809,Z7210,Z3809,Z3809⟩⟩,⟨⟨(R u20 Z878 20),(R Z5258 u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1923 u117 117),(R Z5672 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6750 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4231,(R Z7450 u28 28),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4318,Z7561,(R u65 Z24 65)⟩,⟨(R Z966 u84 84),Z5287,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1972 u110 110),(R Z5710 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2957 121),(R Z6785 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R Z4571 u106 106),Z7790,Z298⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5390 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2200,Z5821,Z2200,Z2200⟩,⟨Z3321,(R (R Z6906 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z545 u107 107),Z4955,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1603 u127 127),Z5492,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2420 63),(R Z6196 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3635,(R Z7093 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z745 71),(R Z5194 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),Z5603,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2635 u52 52),(R Z6560 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3864,(R Z7253 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4394,(R (R (R Z7633 u24 24) u28 28) u88 88),(R u1 Z41 1)⟩,⟨Z1054,(R Z5320 u90 90),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z5732,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z6818 u24 24) u68 68) u88 88),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4624,(R Z7832 u52 52),(R u71 Z333 71)⟩,⟨Z1374,(R Z5422 u107 107),Z1374,Z1374⟩,⟨Z2253,(R Z5864 u117 117),Z2253,Z2253⟩,⟨Z3390,Z6974,Z3390,Z3390⟩⟩,⟨⟨Z621,Z4980,Z621,Z621⟩,⟨(R (R Z1658 u88 88) u94 94),Z5524,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u46 Z2465 46),Z6300,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3708,(R Z7133 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z799,Z5216,Z799,Z799⟩,⟨Z1846,Z5625,Z1846,Z1846⟩,⟨Z2694,Z6688,Z2694,Z2694⟩,⟨(R Z4058 u90 90),Z7287,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4463,(R (R Z7714 u24 24) u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z5345 u90 90),Z1112,Z1112⟩,⟨Z2052,(R Z5761 u106 106),Z2052,Z2052⟩,⟨Z3105,(R (R Z6842 u28 28) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5444 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6012 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3512,Z7035,Z3512,Z3512⟩⟩,⟨⟨Z653,Z5004,Z653,Z653⟩,⟨Z1706,(R Z5545 u106 106),Z1706,Z1706⟩,⟨(R Z2504 u110 110),(R (R Z6406 u24 24) u88 88),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3776,(R Z7170 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z847 65),Z5239,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5656,Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R Z6736 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4099,Z7382,Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z247,(R Z4518 u107 107),(R Z7747 u28 28),Z247⟩,⟨(R u71 Z1172 71),(R Z5366 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z5790 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z6865 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4933 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1499,(R Z5468 u106 106),Z1499,Z1499⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6100,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3575,Z7054,Z3575,Z3575⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5029,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1759 u106 106),Z5575,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6500 u24 24) u88 88),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3828,(R Z7217 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z897,Z5266,Z897,Z897⟩,⟨Z1928,(R (R Z5676 u107 107) u117 117),Z1928,Z1928⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6754 u28 28) u68 68),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4254 u90 90),(R Z7486 u52 52),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4334 u107 107),(R (R Z7584 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),Z5293,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1977,(R Z5715 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4583 u106 106),Z7799,(R u71 Z320 71)⟩,⟨Z1341,(R Z5395 u90 90),Z1341,Z1341⟩,⟨Z2213,(R Z5828 u117 117),Z2213,Z2213⟩,⟨Z3333,Z6918,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z551 12),Z4959,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5509,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6212,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3645,Z7102,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5199 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z5609 u106 106),Z1820,Z1820⟩,⟨Z2644,Z6584,Z2644,Z2644⟩,⟨Z3880,Z7258,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4422,(R (R (R Z7689 u24 24) u28 28) u88 88),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R Z5328 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),Z5738,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z6825 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4643,(R Z7849 u52 52),(R u7 Z339 7)⟩,⟨Z1384,Z5426,Z1384,Z1384⟩,⟨(R u12 Z2257 12),(R Z5964 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3430,Z6979,Z3430,Z3430⟩⟩,⟨⟨Z628,Z4984,Z628,Z628⟩,⟨(R u1 Z1672 1),(R Z5528 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2486,Z6320,Z2486,Z2486⟩,⟨Z3716,Z7147,Z3716,Z3716⟩⟩,⟨⟨(R Z806 u76 76),Z5223,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1855,Z5630,Z1855,Z1855⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6715 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4064,(R Z7292 u52 52),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4477 u107 107),(R (R Z7723 u24 24) u88 88),(R u20 Z157 20)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5350 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2067,(R Z5766 u106 106),Z2067,Z2067⟩,⟨Z3115,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z424 65),Z4704,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5448,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),(R Z6020 u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3528,Z7040,Z3528,Z3528⟩⟩,⟨⟨(R u46 Z661 46),(R Z5008 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1724,(R Z5551 u107 107),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3784,Z7189,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),Z5247,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z5661,Z1898,Z1898⟩,⟨(R u56 Z2826 56),(R Z6740 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z4191 u90 90),Z7418,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨Z284,Z4535,(R Z7753 u28 28),Z284⟩,⟨Z1235,(R (R Z5374 u90 90) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5796 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),(R Z6870 u68 68),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4939 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u63 Z1560 63),(R Z5474 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6120,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3593,(R Z7072 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z714 7),Z5034,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u106 106),(R Z5588 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2596,(R (R Z6508 u24 24) u88 88),Z2596,Z2596⟩,⟨Z3833,(R (R Z7227 u24 24) u88 88),Z3833,Z3833⟩⟩,⟨⟨(R Z913 u84 84),(R Z5271 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u46 Z1939 46),(R Z5683 u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2939 57),(R Z6759 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4274 u90 90) u106 106),(R (R Z7515 u24 24) u88 88),(R (R Z4274 u90 90) u106 106),(R (R Z4274 u90 90) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4288 u90 90),(R (R Z7521 u24 24) u88 88),(R u1 Z16 1)⟩,⟨(R u20 Z921 20),(R Z5278 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1957,(R Z5694 u117 117),Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6767 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z291,(R (R Z4556 u106 106) u107 107),(R (R Z7764 u28 28) u52 52),Z291⟩,⟨(R u57 Z1248 57),(R (R Z5380 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2149 46),(R (R Z5803 u107 107) u117 117),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6879 u52 52) u68 68),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4944 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1582,Z5481,Z1582,Z1582⟩,⟨(R u46 Z2370 46),Z6172,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3615,Z7082,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),Z5042,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5594 u117 117),Z1788,Z1788⟩,⟨Z2608,(R (R Z6518 u24 24) u88 88),Z2608,Z2608⟩,⟨Z3854,(R (R Z7244 u24 24) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4380,(R (R Z7595 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z1023,(R Z5303 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z5721 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6802 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4598 u107 107),Z7823,(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R Z5404 u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z5841,Z2245,Z2245⟩,⟨Z3372,Z6925,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z561 12),Z4968,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1639,Z5514,Z1639,Z1639⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,⟨Z3654,Z7114,Z3654,Z3654⟩⟩,⟨⟨Z774,Z5208,Z774,Z774⟩,⟨Z1829,(R Z5615 u106 106),Z1829,Z1829⟩,⟨Z2649,Z6628,Z2649,Z2649⟩,⟨Z3885,(R Z7270 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4434 u107 107),(R (R (R (R Z7695 u24 24) u28 28) u52 52) u88 88),(R u65 Z71 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5336 u90 90) u117 117),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2024,(R Z5748 u117 117),Z2024,Z2024⟩,⟨Z3071,(R (R (R Z6834 u24 24) u68 68) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),(R Z4658 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,(R Z5434 u107 107),Z1392,Z1392⟩,⟨(R u12 Z2262 12),(R (R (R Z5988 u24 24) u68 68) u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3443,(R Z7000 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z641,(R Z4993 u107 107),Z641,Z641⟩,⟨(R u65 Z1694 65),Z5536,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2497,Z6340,Z2497,Z2497⟩,⟨Z3735,Z7155,Z3735,Z3735⟩⟩,⟨⟨Z811,Z5229,Z811,Z811⟩,⟨(R Z1866 u68 68),(R Z5639 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2732,(R Z6725 u68 68),Z2732,Z2732⟩,⟨Z4079,Z7336,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4486,(R Z7734 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5356 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),(R Z5774 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3120,(R Z6856 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z436,Z4925,Z436,Z436⟩,⟨Z1485,Z5457,Z1485,Z1485⟩,⟨Z2336,Z6038,Z2336,Z2336⟩,⟨Z3564,Z7046,Z3564,Z3564⟩⟩,⟨⟨Z679,(R Z5015 u106 106),Z679,Z679⟩,⟨Z1739,Z5561,Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z6468,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,Z7199,Z3803,Z3803⟩⟩,⟨⟨Z871,Z5253,Z871,Z871⟩,⟨(R Z1920 u117 117),(R Z5667 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2836 63),(R (R Z6746 u52 52) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4211,(R (R Z7440 u24 24) u88 88),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4300 u90 90) u117 117),Z7548,(R u65 Z21 65)⟩,⟨Z958,(R Z5283 u107 107),Z958,Z958⟩,⟨Z1966,(R Z5703 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2954 121),(R Z6780 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,(R Z4566 u106 106),(R (R Z7768 u28 28) u52 52),Z295⟩,⟨(R u121 Z1279 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R (R Z5812 u107 107) u117 117),Z2194,Z2194⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6890 u24 24) u88 88),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4948 u90 90) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1591,Z5486,Z1591,Z1591⟩,⟨(R u63 Z2407 63),Z6188,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z739 71),Z5049,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),Z5600,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2613,(R (R (R Z6528 u24 24) u52 52) u88 88),Z2613,Z2613⟩,⟨Z3861,(R Z7248 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4386 u107 107),Z7627,(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5317 u90 90) u106 106),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5727,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z6814 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4607 u107 107) u117 117),(R Z7828 u52 52),(R u71 Z330 71)⟩,⟨Z1370,(R (R Z5413 u90 90) u117 117),Z1370,Z1370⟩,⟨Z2250,(R Z5853 u117 117),Z2250,Z2250⟩,⟨Z3382,Z6933,Z3382,Z3382⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4972,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5521,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2459,Z6272,Z2459,Z2459⟩,⟨Z3666,(R (R (R Z7126 u24 24) u52 52) u88 88),Z3666,Z3666⟩⟩,⟨⟨Z788,(R Z5213 u107 107),Z788,Z788⟩,⟨(R Z1843 u52 52),(R Z5620 u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2663,Z6652,Z2663,Z2663⟩,⟨(R Z3939 u107 107),Z7284,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4450,(R (R Z7708 u24 24) u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5342 u90 90) u106 106),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2044 56),(R (R Z5756 u106 106) u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6839 u28 28) u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4668,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5439 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6002 u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3505,Z7021,Z3505,Z3505⟩⟩,⟨⟨Z649,(R Z4998 u117 117),Z649,Z649⟩,⟨(R u65 Z1701 65),(R (R Z5542 u106 106) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u110 110),Z6380,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3753,Z7167,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z840 65),Z5236,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u68 68),(R Z5648 u117 117),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6733 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4086 u107 107),Z7342,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4498 u117 117),(R Z7741 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5363 u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5781 u106 106),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6861 u52 52) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4930,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1496 u94 94),(R Z5465 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2345 u110 110),(R (R Z6060 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3570,Z7050,Z3570,Z3570⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5021 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1751,(R Z5568 u117 117),Z1751,Z1751⟩,⟨Z2560,(R (R (R Z6494 u24 24) u28 28) u88 88),Z2560,Z2560⟩,⟨Z3823,Z7211,Z3823,Z3823⟩⟩,⟨⟨(R u20 Z879 20),Z5260,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1924,(R Z5673 u107 107),Z1924,Z1924⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6751 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4235,(R Z7452 u28 28),Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R Z7562 u52 52),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z5288 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u110 110),(R Z5711 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2958 121),(R Z6789 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4575 u106 106) u117 117),Z7791,(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5391 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z5823,Z2207,Z2207⟩,⟨Z3322,Z6910,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z547 12),(R Z4956 u106 106),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1604 u127 127),Z5497,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2423,Z6200,Z2423,Z2423⟩,⟨Z3641,(R (R Z7096 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z746 71),(R Z5195 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R Z5604 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2638 u52 52),(R (R Z6562 u28 28) u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3866,(R Z7254 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4399,(R (R Z7639 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1060,(R Z5321 u90 90),Z1060,Z1060⟩,⟨(R u71 Z2012 71),Z5733,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6819 u28 28) u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4627,Z7843,(R u7 Z335 7)⟩,⟨Z1375,Z5423,Z1375,Z1375⟩,⟨Z2254,(R Z5958 u68 68),Z2254,Z2254⟩,⟨Z3424,Z6975,Z3424,Z3424⟩⟩,⟨⟨Z623,(R Z4981 u106 106),Z623,Z623⟩,⟨Z1659,Z5525,Z1659,Z1659⟩,⟨(R u46 Z2467 46),(R (R Z6306 u24 24) u88 88),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3712,(R Z7134 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z800,(R Z5218 u117 117),Z800,Z800⟩,⟨Z1847,Z5626,Z1847,Z1847⟩,⟨Z2695,(R Z6694 u52 52),Z2695,Z2695⟩,⟨(R Z4059 u90 90),(R Z7288 u52 52),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4471,(R (R Z7715 u24 24) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5346 u90 90),Z1121,Z1121⟩,⟨Z2057,(R Z5762 u106 106),Z2057,Z2057⟩,⟨Z3106,(R (R Z6843 u28 28) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5445 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z6014 u68 68),Z2295,Z2295⟩,⟨Z3515,Z7037,Z3515,Z3515⟩⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨Z1712,(R Z5546 u106 106),Z1712,Z1712⟩,⟨(R Z2506 u110 110),(R (R Z6408 u24 24) u88 88),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3778,(R Z7172 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z849 65),Z5240,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5657,Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R (R (R Z6737 u24 24) u68 68) u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4107 u117 117),(R (R Z7400 u24 24) u88 88),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z267,(R Z4519 u107 107),(R Z7749 u28 28),Z267⟩,⟨(R u71 Z1174 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5791 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R Z6866 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4935,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1553,(R (R Z5469 u106 106) u117 117),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6102,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3579,Z7055,Z3579,Z3579⟩⟩,⟨⟨Z705,Z5030,Z705,Z705⟩,⟨(R Z1760 u106 106),Z5579,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6502 u24 24) u88 88),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3829,Z7222,Z3829,Z3829⟩⟩,⟨⟨Z909,(R (R Z5268 u106 106) u107 107),Z909,Z909⟩,⟨(R u46 Z1929 46),(R Z5678 u107 107),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6755 u68 68),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4260 u90 90),Z7492,(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4342,(R (R (R Z7586 u24 24) u52 52) u88 88),(R u65 Z29 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5294 u117 117),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5717 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4584 u106 106),(R Z7801 u52 52),(R u71 Z321 71)⟩,⟨Z1355,(R Z5397 u90 90),Z1355,Z1355⟩,⟨Z2214,Z5830,Z2214,Z2214⟩,⟨Z3335,Z6919,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z553 12),Z4961,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5510,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6218,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3647,Z7103,Z3647,Z3647⟩⟩,⟨⟨Z758,(R Z5200 u90 90),Z758,Z758⟩,⟨Z1822,(R Z5610 u106 106),Z1822,Z1822⟩,⟨Z2645,Z6592,Z2645,Z2645⟩,⟨Z3881,Z7261,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4424,(R (R (R Z7690 u24 24) u28 28) u88 88),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R (R Z5330 u90 90) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5739 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R (R (R (R Z6829 u24 24) u28 28) u68 68) u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4650,(R Z7852 u52 52),(R u7 Z341 7)⟩,⟨Z1388,(R Z5427 u117 117),Z1388,Z1388⟩,⟨(R u12 Z2258 12),(R Z5968 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3433,(R (R (R Z6982 u24 24) u28 28) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z629,Z4986,Z629,Z629⟩,⟨(R u1 Z1674 1),Z5530,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z6324,Z2487,Z2487⟩,⟨Z3718,Z7148,Z3718,Z3718⟩⟩,⟨⟨(R Z807 u76 76),(R Z5225 u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1856,Z5632,Z1856,Z1856⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6716 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4067,Z7293,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4478 u107 107),(R (R Z7727 u24 24) u88 88),(R u20 (R u12 Z158 12) 20)⟩,⟨(R Z1127 u94 94),(R Z5352 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2069,(R Z5768 u106 106),Z2069,Z2069⟩,⟨Z3116,(R (R Z6847 u28 28) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z427 65),(R Z4714 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5450 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,(R (R Z6022 u52 52) u68 68),Z2310,Z2310⟩,⟨Z3530,Z7041,Z3530,Z3530⟩⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨Z1726,(R Z5552 u107 107),Z1726,Z1726⟩,⟨(R u57 Z2515 57),Z6440,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3786,(R (R Z7191 u24 24) u88 88),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),(R Z5248 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R (R Z5663 u106 106) u107 107),Z1899,Z1899⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6741 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z4195,Z7419,Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z287,(R Z4539 u117 117),(R Z7758 u28 28),Z287⟩,⟨(R u57 Z1239 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5797 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6874 u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4940 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u63 Z1566 63),(R Z5475 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6126 u24 24) u88 88),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3594,Z7073,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5589 u107 107),Z1765,Z1765⟩,⟨Z2598,(R (R Z6510 u24 24) u88 88),Z2598,Z2598⟩,⟨Z3835,Z7234,Z3835,Z3835⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5272 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u46 Z1942 46),Z5685,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2941 57),(R Z6760 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4275 u90 90) u106 106),(R (R Z7516 u24 24) u88 88),(R (R Z4275 u90 90) u106 106),(R (R Z4275 u90 90) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4294 u90 90),(R Z7522 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z924 20),(R Z5279 u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨(R u121 Z2949 121),(R (R (R Z6768 u24 24) u68 68) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R Z4559 u106 106),(R Z7765 u28 28),Z292⟩,⟨(R u121 Z1274 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z5805 u107 107),Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z6880 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4945 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1584,Z5482,Z1584,Z1584⟩,⟨Z2401,Z6176,Z2401,Z2401⟩,⟨Z3616,(R (R Z7084 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R Z5043 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,Z5596,Z1790,Z1790⟩,⟨Z2610,(R (R Z6522 u24 24) u88 88),Z2610,Z2610⟩,⟨Z3858,(R (R Z7245 u24 24) u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4382 u106 106),Z7623,(R u65 Z34 65)⟩,⟨Z1032,Z5305,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5723 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R (R (R Z6807 u24 24) u68 68) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),(R Z4599 u107 107),Z7824,(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R Z5406 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2246 12),(R Z5843 u117 117),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z6926,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z564 12),(R Z4969 u106 106),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1642,Z5515,Z1642,Z1642⟩,⟨(R u46 Z2455 46),Z6248,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3656,(R (R (R Z7118 u24 24) u28 28) u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u12 Z775 12),Z5209,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1831,(R Z5617 u107 107),Z1831,Z1831⟩,⟨Z2660,Z6636,Z2660,Z2660⟩,⟨Z3886,Z7274,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4435 u107 107),(R (R (R Z7696 u24 24) u28 28) u88 88),(R Z87 u68 68)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5338 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2030,(R (R Z5753 u106 106) u107 107),Z2030,Z2030⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z6835 u24 24) u68 68) u88 88),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4659 u117 117),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨Z2285,(R (R Z5990 u28 28) u68 68),Z2285,Z2285⟩,⟨Z3446,Z7002,Z3446,Z3446⟩⟩,⟨⟨Z644,Z4994,Z644,Z644⟩,⟨(R u65 Z1695 65),Z5537,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z6348,Z2498,Z2498⟩,⟨Z3742,(R Z7156 u52 52),Z3742,Z3742⟩⟩,⟨⟨(R u1 Z814 1),Z5230,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1867 u68 68),Z5641,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2735,(R (R Z6729 u52 52) u68 68),Z2735,Z2735⟩,⟨(R Z4082 u106 106),Z7337,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4490,(R Z7737 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5357 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R (R Z5775 u106 106) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3121,(R Z6857 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z440,Z4926,Z440,Z440⟩,⟨Z1487,(R Z5460 u117 117),Z1487,Z1487⟩,⟨Z2339,Z6052,Z2339,Z2339⟩,⟨Z3566,Z7047,Z3566,Z3566⟩⟩,⟨⟨Z680,(R Z5016 u106 106),Z680,Z680⟩,⟨Z1741,(R Z5562 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6472,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R Z7200 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u20 Z875 20),(R Z5254 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1921 u117 117),(R (R Z5668 u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6747 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4215 u106 106),(R (R (R Z7442 u24 24) u52 52) u88 88),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4306 u90 90),Z7557,(R u65 Z22 65)⟩,⟨Z961,Z5285,Z961,Z961⟩,⟨Z1969,(R (R Z5708 u106 106) u107 107),Z1969,Z1969⟩,⟨(R u121 Z2955 121),(R (R (R Z6782 u24 24) u68 68) u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R Z4567 u106 106),Z7778,Z296⟩,⟨(R u121 Z1280 121),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5817,Z2196,Z2196⟩,⟨Z3318,Z6904,Z3318,Z3318⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4950 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1601 u127 127),Z5488,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u63 Z2413 63),(R (R Z6190 u24 24) u88 88),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3632,Z7091,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z740 71),(R Z5052 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z5601,Z1814,Z1814⟩,⟨Z2632,(R (R Z6530 u24 24) u88 88),Z2632,Z2632⟩,⟨Z3862,(R Z7250 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4387 u107 107),(R Z7628 u52 52),(R u1 Z39 1)⟩,⟨Z1049,(R (R Z5318 u90 90) u107 107),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5728 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6815 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4614 u107 107),Z7829,(R u71 Z331 71)⟩,⟨Z1372,Z5419,Z1372,Z1372⟩,⟨(R u12 Z2251 12),Z5855,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3384,Z6940,Z3384,Z3384⟩⟩,⟨⟨Z599,Z4973,Z599,Z599⟩,⟨(R Z1655 u94 94),(R Z5522 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2461,Z6284,Z2461,Z2461⟩,⟨Z3689,(R Z7130 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z794,Z5214,Z794,Z794⟩,⟨(R Z1844 u52 52),(R (R Z5621 u107 107) u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2664,Z6664,Z2664,Z2664⟩,⟨Z4054,(R Z7285 u52 52),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4455 u117 117),(R (R Z7711 u24 24) u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5343 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u56 Z2047 56),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3102,(R (R Z6840 u28 28) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z398 1),Z4675,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5441,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6004 u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3509,Z7022,Z3509,Z3509⟩⟩,⟨⟨Z651,Z5000,Z651,Z651⟩,⟨(R u65 Z1703 65),(R Z5543 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u110 110),Z6392,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3763,(R Z7168 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z843 65),(R Z5237 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5653 u106 106),Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6734 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4088 u107 107),(R (R (R Z7343 u24 24) u28 28) u88 88),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4506,(R Z7743 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R (R Z5784 u106 106) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3195 126),(R Z6862 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4931,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1497 u94 94),(R Z5466 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2346 u110 110),Z6072,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3572,(R Z7051 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5023 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1754,Z5570,Z1754,Z1754⟩,⟨Z2570,(R (R (R Z6496 u24 24) u28 28) u88 88),Z2570,Z2570⟩,⟨Z3826,(R Z7213 u52 52),Z3826,Z3826⟩⟩,⟨⟨Z882,Z5261,Z882,Z882⟩,⟨Z1925,(R Z5674 u107 107),Z1925,Z1925⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6752 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4239 u117 117),(R Z7466 u52 52),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4330 u106 106),(R (R (R Z7578 u24 24) u28 28) u88 88),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),Z5290,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1975 u110 110),(R Z5712 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2959 121),(R Z6790 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4576 u106 106) u117 117),(R Z7792 u52 52),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5392 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,(R Z5824 u117 117),Z2210,Z2210⟩,⟨Z3326,Z6911,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z548 12),(R Z4957 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1605 u127 127),Z5501,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2429,Z6204,Z2429,Z2429⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R Z5196 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨Z2642,Z6576,Z2642,Z2642⟩,⟨Z3868,(R (R Z7255 u28 28) u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4407 u117 117),Z7674,(R u1 Z43 1)⟩,⟨Z1070,(R (R Z5323 u90 90) u117 117),Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R Z5734 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R Z6821 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4631,(R Z7844 u52 52),(R u7 Z336 7)⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨(R u12 Z2255 12),(R Z5960 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z4982 u107 107),Z625,Z625⟩,⟨(R u1 Z1663 1),Z5526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2469 46),(R (R Z6308 u24 24) u88 88),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3713,Z7141,Z3713,Z3713⟩⟩,⟨⟨Z804,Z5220,Z804,Z804⟩,⟨Z1850,Z5627,Z1850,Z1850⟩,⟨Z2700,Z6708,Z2700,Z2700⟩,⟨(R Z4060 u90 90),Z7289,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4474 u106 106),(R (R (R Z7716 u24 24) u52 52) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5347 u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2058,(R Z5763 u106 106),Z2058,Z2058⟩,⟨Z3107,(R (R Z6844 u28 28) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z421 65),(R Z4695 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5446,Z1447,Z1447⟩,⟨(R u46 Z2297 46),(R Z6016 u68 68),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩,⟨⟨(R u46 Z656 46),Z5006,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1715,(R (R Z5547 u106 106) u117 117),Z1715,Z1715⟩,⟨Z2507,Z6416,Z2507,Z2507⟩,⟨Z3780,Z7176,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z851 65),Z5241,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z5658,Z1895,Z1895⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6738 u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4108 u117 117),Z7407,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨Z269,Z4523,(R Z7750 u28 28),Z269⟩,⟨(R u71 Z1175 71),(R Z5371 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R (R Z5792 u107 107) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3204 126),(R (R Z6867 u52 52) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4937 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1554,(R Z5471 u106 106),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6104,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3589,Z7068,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),Z5031,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u106 106),(R Z5582 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6504 u24 24) u88 88),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3830,Z7223,Z3830,Z3830⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5269 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u46 Z1935 46),Z5680,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6756 u68 68),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨(R Z4262 u90 90),(R (R (R Z7512 u24 24) u28 28) u88 88),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4350,(R (R Z7587 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5296,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5718 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6798 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4590 u107 107),Z7808,(R u71 Z322 71)⟩,⟨Z1358,(R (R Z5399 u90 90) u117 117),Z1358,Z1358⟩,⟨Z2242,(R Z5833 u117 117),Z2242,Z2242⟩,⟨Z3337,Z6920,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z555 12),(R Z4962 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5511 u106 106),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6220,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3649,Z7104,Z3649,Z3649⟩⟩,⟨⟨(R u12 Z764 12),(R Z5201 u90 90),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1823,(R Z5611 u106 106),Z1823,Z1823⟩,⟨Z2646,Z6600,Z2646,Z2646⟩,⟨Z3882,Z7262,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4427,(R (R (R Z7692 u24 24) u28 28) u88 88),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),(R (R Z5331 u90 90) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),Z5741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),(R (R (R Z6831 u24 24) u68 68) u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4652,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z5429,Z1389,Z1389⟩,⟨Z2259,(R Z5972 u68 68),Z2259,Z2259⟩,⟨Z3434,(R (R Z6986 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z631,Z4989,Z631,Z631⟩,⟨(R u1 Z1675 1),(R Z5532 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,Z6328,Z2488,Z2488⟩,⟨Z3719,Z7149,Z3719,Z3719⟩⟩,⟨⟨Z808,(R Z5226 u107 107),Z808,Z808⟩,⟨Z1858,(R Z5634 u117 117),Z1858,Z1858⟩,⟨(R Z2716 u84 84),(R (R (R Z6720 u24 24) u68 68) u88 88),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4068,Z7294,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4479 u107 107),(R (R (R Z7728 u24 24) u52 52) u88 88),(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5353 u90 90) u106 106),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2071,(R Z5769 u106 106),Z2071,Z2071⟩,⟨Z3117,(R Z6849 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z428 65),(R Z4715 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5452,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R (R Z6024 u52 52) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3531,(R (R Z7042 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5012 u106 106) u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1729,(R Z5554 u107 107),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6448,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3787,(R Z7192 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z859,(R Z5249 u107 107),Z859,Z859⟩,⟨Z1902,(R Z5664 u106 106),Z1902,Z1902⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6743 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z4199,Z7428,Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z288,Z4547,(R Z7759 u28 28),Z288⟩,⟨(R u57 Z1242 57),(R (R Z5376 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2137 46),(R (R Z5798 u107 107) u117 117),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6875 u68 68),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R Z4941 u90 90),Z493,Z493⟩,⟨(R u63 Z1571 63),(R Z5476 u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6128 u24 24) u88 88),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3596,Z7075,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),Z5037,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z5590,Z1773,Z1773⟩,⟨Z2599,(R (R Z6512 u24 24) u88 88),Z2599,Z2599⟩,⟨Z3837,(R (R (R Z7238 u24 24) u28 28) u88 88),Z3837,Z3837⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5273 u106 106) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1953,Z5687,Z1953,Z1953⟩,⟨(R u57 Z2945 57),(R Z6761 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4276 u90 90) u106 106),(R (R Z7517 u24 24) u88 88),(R (R Z4276 u90 90) u106 106),(R (R Z4276 u90 90) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4297 u90 90) u117 117),(R Z7527 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R Z5280 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1962,(R Z5698 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2952 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R Z4562 u106 106),(R (R Z7766 u28 28) u52 52),Z293⟩,⟨(R u121 Z1276 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2154 46),(R (R Z5807 u107 107) u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3303 126),Z6887,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z519,(R Z4946 u90 90),Z519,Z519⟩,⟨Z1585,Z5483,Z1585,Z1585⟩,⟨Z2402,Z6180,Z2402,Z2402⟩,⟨Z3617,Z7086,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z733 71),Z5045,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,(R Z5598 u106 106),Z1791,Z1791⟩,⟨Z2611,(R (R Z6524 u24 24) u88 88),Z2611,Z2611⟩,⟨Z3859,(R (R (R Z7246 u24 24) u52 52) u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z35,(R Z4383 u106 106),(R Z7625 u52 52),Z35⟩,⟨Z1038,(R Z5308 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5725,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6808 u28 28) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R Z7825 u52 52),(R u71 Z328 71)⟩,⟨Z1368,(R (R Z5408 u90 90) u117 117),Z1368,Z1368⟩,⟨Z2248,Z5845,Z2248,Z2248⟩,⟨Z3375,Z6931,Z3375,Z3375⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4970 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1651,Z5516,Z1651,Z1651⟩,⟨(R u46 Z2456 46),(R (R Z6252 u24 24) u88 88),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3661,(R (R Z7123 u24 24) u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z777 12),Z5210,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1833,(R Z5618 u107 107),Z1833,Z1833⟩,⟨Z2661,Z6644,Z2661,Z2661⟩,⟨Z3915,Z7277,Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z88,Z4442,(R (R Z7705 u24 24) u88 88),Z88⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5340 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2036 56),(R (R Z5754 u106 106) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z6837 u24 24) u52 52) u68 68) u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4660 u117 117),Z387,Z387⟩,⟨Z1427,Z5436,Z1427,Z1427⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5992 u28 28) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3500,Z7010,Z3500,Z3500⟩⟩,⟨⟨Z646,Z4996,Z646,Z646⟩,⟨(R u65 Z1698 65),(R Z5538 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2499,(R (R Z6358 u24 24) u88 88),Z2499,Z2499⟩,⟨Z3749,Z7159,Z3749,Z3749⟩⟩,⟨⟨(R u1 Z817 1),Z5233,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1868 u68 68),(R Z5643 u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6731 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4083 u106 106),Z7338,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4491,(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),(R Z5777 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3123,(R Z6858 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u12 Z444 12),(R Z4927 u106 106),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨(R Z2342 u110 110),Z6056,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3568,Z7048,Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R Z5017 u106 106) u117 117),Z683,Z683⟩,⟨Z1744,Z5564,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R (R Z7204 u24 24) u88 88),Z3806,Z3806⟩⟩,⟨⟨(R u20 Z877 20),Z5256,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1922 u117 117),(R Z5670 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6749 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4223,(R Z7449 u28 28),Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4307 u90 90),(R Z7559 u52 52),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5286,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1971 u110 110),(R Z5709 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R Z4570 u106 106),Z7779,Z297⟩,⟨(R Z1282 u90 90),(R (R Z5388 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,(R Z5819 u117 117),Z2198,Z2198⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4954,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1602 u127 127),(R Z5490 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u63 Z2418 63),(R (R Z6192 u24 24) u88 88),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3633,Z7092,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z742 71),(R Z5193 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),Z5602,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2634 u52 52),(R (R Z6532 u24 24) u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3863,(R Z7252 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4390,(R Z7630 u52 52),(R u1 Z40 1)⟩,⟨Z1051,(R Z5319 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z5730,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6816 u52 52) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4622,(R Z7830 u52 52),(R u71 Z332 71)⟩,⟨Z1373,(R Z5421 u106 106),Z1373,Z1373⟩,⟨(R u12 Z2252 12),(R Z5858 u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩,⟨⟨Z620,Z4977,Z620,Z620⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5523 u107 107),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2463,Z6292,Z2463,Z2463⟩,⟨Z3696,(R Z7132 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z798,Z5215,Z798,Z798⟩,⟨Z1845,(R Z5623 u107 107),Z1845,Z1845⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,⟨Z4055,Z7286,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4462,(R (R Z7713 u24 24) u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R Z5344 u90 90),Z1109,Z1109⟩,⟨(R u56 Z2049 56),(R (R Z5759 u106 106) u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3104,(R (R Z6841 u28 28) u68 68),Z3104,Z3104⟩⟩,⟨⟨(R u1 Z404 1),(R Z4679 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5443,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6008 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3510,Z7023,Z3510,Z3510⟩⟩,⟨⟨Z652,(R Z5002 u106 106),Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5544 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u110 110),Z6400,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3775,Z7169,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z845 65),(R Z5238 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5654 u107 107),Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6735 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4092,(R Z7358 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4515 u106 106),(R Z7744 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5365 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5789 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),(R Z6864 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨(R Z1498 u94 94),(R Z5467 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6076,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3574,Z7052,Z3574,Z3574⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5024 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1757,(R Z5573 u117 117),Z1757,Z1757⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6498 u24 24) u88 88),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3827,(R (R Z7216 u24 24) u88 88),Z3827,Z3827⟩⟩,⟨⟨Z883,(R Z5264 u117 117),Z883,Z883⟩,⟨(R u46 Z1926 46),(R Z5675 u107 107),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6753 u24 24) u68 68) u88 88),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4247,Z7483,Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4332 u106 106),(R (R Z7581 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z969,Z5292,Z969,Z969⟩,⟨(R Z1976 u110 110),(R (R Z5713 u106 106) u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2960 121),(R (R Z6791 u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4582 u106 106),Z7798,(R u71 Z319 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5393 u90 90) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2212,Z5826,Z2212,Z2212⟩,⟨Z3328,Z6916,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z550 12),Z4958,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1606,(R Z5504 u117 117),Z1606,Z1606⟩,⟨Z2431,Z6208,Z2431,Z2431⟩,⟨Z3644,Z7100,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5198 u90 90) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R (R Z5608 u106 106) u107 107),Z1819,Z1819⟩,⟨Z2643,Z6580,Z2643,Z2643⟩,⟨Z3875,(R Z7256 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4415,(R (R (R Z7688 u24 24) u28 28) u88 88),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R Z5325 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),Z5736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z6823 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4635 u117 117),Z7847,(R u7 Z338 7)⟩,⟨Z1377,Z5425,Z1377,Z1377⟩,⟨Z2256,(R Z5962 u68 68),Z2256,Z2256⟩,⟨Z3427,Z6977,Z3427,Z3427⟩⟩,⟨⟨Z626,Z4983,Z626,Z626⟩,⟨(R u1 Z1666 1),Z5527,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z6316,Z2485,Z2485⟩,⟨Z3715,Z7145,Z3715,Z3715⟩⟩,⟨⟨(R Z805 u76 76),Z5222,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1852,(R Z5628 u117 117),Z1852,Z1852⟩,⟨Z2706,(R Z6713 u68 68),Z2706,Z2706⟩,⟨Z4062,(R Z7290 u52 52),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4475 u106 106),(R (R Z7717 u24 24) u88 88),(R u20 (R u12 Z155 12) 20)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5348 u90 90) u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2061,(R (R Z5764 u106 106) u117 117),Z2061,Z2061⟩,⟨Z3114,(R (R Z6845 u28 28) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z422 65),Z4703,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5447,Z1461,Z1461⟩,⟨(R u46 Z2299 46),(R Z6018 u68 68),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3527,Z7039,Z3527,Z3527⟩⟩,⟨⟨Z657,Z5007,Z657,Z657⟩,⟨Z1723,(R Z5549 u106 106),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6420,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3783,Z7188,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z853 65),Z5245,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5659 u117 117),Z1897,Z1897⟩,⟨Z2825,(R Z6739 u68 68),Z2825,Z2825⟩,⟨Z4115,(R (R Z7412 u24 24) u88 88),Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z270,Z4531,(R Z7751 u28 28),Z270⟩,⟨(R Z1177 u88 88),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2126 121),(R Z5794 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6868 u68 68),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4938 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u63 Z1557 63),(R Z5473 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6118,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),(R Z5032 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u106 106),Z5587,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2589,(R (R Z6506 u24 24) u88 88),Z2589,Z2589⟩,⟨Z3832,Z7224,Z3832,Z3832⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5270 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,Z5681,Z1937,Z1937⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z6757 u68 68),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4266 u90 90),(R (R Z7514 u24 24) u88 88),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4363,(R Z7588 u28 28),(R u65 Z31 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5299 u117 117),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5719 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z6799 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4591 u107 107),(R Z7810 u52 52),(R u71 Z324 71)⟩,⟨Z1361,(R Z5401 u90 90),Z1361,Z1361⟩,⟨Z2243,Z5838,Z2243,Z2243⟩,⟨Z3339,(R (R Z6921 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z557 12),Z4964,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5512 u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6224,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3651,(R Z7105 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5204 u90 90) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1825,(R Z5612 u106 106),Z1825,Z1825⟩,⟨Z2647,Z6620,Z2647,Z2647⟩,⟨Z3883,Z7267,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4430 u106 106),(R (R (R Z7693 u24 24) u28 28) u88 88),(R u65 Z69 65)⟩,⟨Z1076,(R Z5332 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5743 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R (R (R Z6832 u24 24) u68 68) u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,Z5431,Z1390,Z1390⟩,⟨(R u12 Z2260 12),(R Z5984 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3437,(R (R Z6988 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z632,Z4991,Z632,Z632⟩,⟨(R u65 Z1689 65),Z5534,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6332,Z2489,Z2489⟩,⟨Z3721,Z7153,Z3721,Z3721⟩⟩,⟨⟨(R Z809 u76 76),Z5227,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1861,Z5636,Z1861,Z1861⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6721 u28 28) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4071,Z7312,Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z194,(R Z4480 u107 107),(R (R Z7729 u24 24) u88 88),Z194⟩,⟨(R u7 Z1141 7),(R (R Z5354 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R (R Z5770 u106 106) u117 117),Z2074,Z2074⟩,⟨Z3118,(R Z6852 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5454 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,(R Z6028 u68 68),Z2332,Z2332⟩,⟨Z3534,(R Z7043 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u46 Z667 46),(R Z5013 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1734,Z5559,Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R (R Z6450 u24 24) u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3789,Z7195,Z3789,Z3789⟩⟩,⟨⟨Z864,Z5250,Z864,Z864⟩,⟨Z1908,(R Z5665 u106 106),Z1908,Z1908⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6744 u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z4205,(R (R (R Z7434 u24 24) u28 28) u88 88),Z4205,Z4205⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4554 u106 106) u107 107),(R Z7760 u28 28),Z289⟩,⟨(R u57 Z1244 57),(R (R Z5377 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2141 46),(R Z5800 u107 107),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6876 u52 52) u68 68),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4942 u90 90) u106 106),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1580,(R (R Z5477 u107 107) u117 117),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6154,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3613,Z7078,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,Z5592,Z1779,Z1779⟩,⟨Z2602,(R (R Z6514 u24 24) u88 88),Z2602,Z2602⟩,⟨Z3840,(R (R Z7241 u24 24) u88 88),Z3840,Z3840⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5275 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1954,(R Z5689 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R (R Z6762 u52 52) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4278 u90 90) u107 107),(R (R Z7518 u24 24) u88 88),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31133 ok31133)
