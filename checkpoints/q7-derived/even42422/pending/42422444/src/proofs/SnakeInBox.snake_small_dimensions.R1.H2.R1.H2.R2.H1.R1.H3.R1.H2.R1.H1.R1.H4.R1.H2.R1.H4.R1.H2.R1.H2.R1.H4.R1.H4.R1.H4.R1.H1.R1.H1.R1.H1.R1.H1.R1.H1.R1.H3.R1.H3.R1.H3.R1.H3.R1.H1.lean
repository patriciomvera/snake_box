import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s18420 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136355146301546) (lf 286725) (lf 286725)) (lf 8707709976289488486540) (lf 120410684874907) (lf 3457325)) (node (node (lf 11879456909) (lf 8191291207615796346916) (lf 11879456909) (lf 11879456909)) (lf 12685107357) (lf 9003074085041039229092) (lf 3391845)) (node (lf 981871590655615122) (lf 7047028805) (lf 1941677) (lf 126455380754476)) (node (lf 15101075617) (lf 14027399313) (lf 140753999085790) (lf 128654404042796))) (node (node (node (lf 565253) (lf 5682263784414951669772) (lf 565253) (lf 565253)) (lf 12819243183) (lf 12913153249393756454942) (lf 3440955)) (node (node (lf 14161207443) (lf 8560262142076933308496) (lf 14161207443) (lf 14161207443)) (lf 35738356162593) (lf 127008828350631) (lf 3391859)) (node (lf 88521223348365) (lf 12175328519692063694914) (lf 2007251) (lf 126456722931776)) (node (lf 3020202019) (lf 1744981) (lf 3260675) (lf 8412724209487914467392))) (node (node (node (lf 1206988890464952324) (lf 828747003226963980) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 97318457409680) (lf 12986944728738600517712) (lf 3293511)) (node (lf 954848892909928580) (lf 5570601027) (lf 136904835916005) (lf 3473789)) (node (lf 6375858207) (lf 15839395980) (lf 206716307046488) (lf 1884262)) (node (lf 126455515504802) (lf 6375923735) (lf 3211535) (lf 123158724870216))) (node (node (node (lf 1433745) (lf 720657308803399700) (lf 1433745) (lf 1433745)) (lf 34638576050203) (lf 15504023779) (lf 3359063)) (node (lf 118759605141652) (lf 127007486189767) (lf 131407411962059) (lf 105563585773596)) (node (lf 53330676293649) (lf 13893198023) (lf 2105589) (lf 9150485875051465343020)) (node (lf 26941055131685) (lf 14564368585) (lf 3178785) (lf 8634085152666482901082)))) (node (node (node (node (lf 1161964990027153412) (lf 1103509461450686476) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 3288719403) (lf 120410617757850) (lf 3309873)) (node (node (lf 14027202705) (lf 936857586492899398) (lf 14027202705) (lf 14027202705)) (lf 864795044787617948) (lf 61029942616135) (lf 3309929)) (node (lf 18143888236565) (lf 119311039013063) (lf 1648378493358686254) (lf 105565599039546)) (node (lf 2617548835) (lf 1728595) (lf 135255903944894) (lf 105565599039546))) (node (node (node (lf 4630683653) (lf 6272559594774731063308) (lf 4630683653) (lf 4630683653)) (lf 16040452267) (lf 15101321423) (lf 3375425)) (node (lf 1220629) (lf 106115691389105) (lf 135805189808295) (lf 3375481)) (node (lf 846763051944411276) (lf 14698504387) (lf 2023603) (lf 1638472)) (node (lf 125905692565667) (lf 51133264076821) (lf 3449251) (lf 125357211287616))) (node (node (node (lf 11611021453) (lf 720652910756888588) (lf 11611021453) (lf 11611021453)) (lf 12550824083) (lf 123710025179297) (lf 3260747)) (node (lf 12416376981) (lf 15235342531) (lf 1117020816129425608) (lf 102265050841116)) (node (lf 14966595743) (lf 6376005711) (lf 136904835801273) (lf 7084387488397454164012)) (node (lf 10994520702001000833058) (lf 5973385289) (lf 3326223) (lf 9150566961834990714964))) (node (node (node (lf 1695919) (lf 828750302701420570) (lf 1695919) (lf 1695919)) (lf 105016045559979) (lf 15772475619) (lf 3359067)) (node (lf 50031738740763) (lf 126457260597442) (lf 1071986469458690218) (lf 123155772080156)) (node (lf 10805829789) (lf 16040714439) (lf 2007229) (lf 8634031084182186917932)) (node (lf 26941055082509) (lf 16711950553) (lf 3260709) (lf 126458467762266)))) (node (node (node (node (lf 1335443) (lf 1103509462792863776) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 6241869853) (lf 3473717)) (node (node (lf 5570207763) (lf 936857579513495620) (lf 5570207763) (lf 5570207763)) (lf 4362592287) (lf 128108608643271) (lf 3162479)) (node (lf 18143888187405) (lf 118761216090310) (lf 16040943791) (lf 125356808634426)) (node (lf 11476967587) (lf 680003) (lf 17249018081) (lf 125356808634426))) (node (node (node (lf 90169886736517) (lf 666609715228344332) (lf 90169886736517) (lf 90169886736517)) (lf 1450033) (lf 1008928926708908190) (lf 3522881)) (node (lf 5704425477) (lf 106115288670369) (lf 9076870068535266164902) (lf 3506553)) (node (lf 2214846487) (lf 15906513099) (lf 1108019663920054450) (lf 1736788)) (node (lf 125355399856260) (lf 12544200349672429731860) (lf 3211529) (lf 136352327729216))) (node (node (node (lf 774704907479523460) (lf 8560081960708442816524) (lf 774704907479523460) (lf 774704907479523460)) (lf 20669825044) (lf 1153045214564909264) (lf 3211601)) (node (lf 14563942549) (lf 55531042054213) (lf 136355080077512) (lf 1277980)) (node (lf 12819095703) (lf 7449731147) (lf 9445854496202495295672) (lf 7822284272944942678060)) (node (lf 102815948431523) (lf 8120901705) (lf 3195163) (lf 9150593983432754987092))) (node (node (node (lf 2214731789) (lf 8191093047033168429088) (lf 2214731789) (lf 2214731789)) (lf 105015911211163) (lf 59930430972003) (lf 3178845)) (node (lf 102815008792731) (lf 4899528773) (lf 7315742821) (lf 128653330300956)) (node (lf 15100813471) (lf 53331750412361) (lf 17249001663) (lf 8634058105779951190060)) (node (lf 11068532857727317475340) (lf 51133398212635) (lf 3260711) (lf 125359358771296)))) (node (node (node (node (lf 1089541) (lf 134705745166440) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 12839366271999406669852) (lf 3408183)) (node (node (lf 12013707411) (lf 1044949469739221060) (lf 12013707411) (lf 12013707411)) (lf 12819325103) (lf 135805324288199) (lf 3309935)) (node (lf 88521223397525) (lf 1663051) (lf 811091) (lf 109964048269376)) (node (lf 12013887651) (lf 14295916691) (lf 3187075) (lf 8265096213702441074752))) (node (node (node (lf 17717329924) (lf 7969660049559096819724) (lf 17717329924) (lf 17717329924)) (lf 106114751783085) (lf 53332690018385) (lf 3342661)) (node (lf 10537312389) (lf 9445602264933595480224) (lf 66527500755017) (lf 3375485)) (node (lf 4228112411) (lf 15839396042) (lf 2040055) (lf 1835104)) (node (lf 11678310562) (lf 134154915848340) (lf 3326217) (lf 8634031099575349706824))) (node (node (node (lf 647199) (lf 828747003763834900) (lf 647199) (lf 647199)) (lf 20804255766) (lf 1859683) (lf 3375445)) (node (lf 118757994446996) (lf 1630279) (lf 109412288176133265261609034) (lf 102265050841116)) (node (lf 1318945) (lf 14027448523) (lf 1007725) (lf 8633941012189639344172)) (node (lf 1053937981860438178) (lf 66526963769417) (lf 3326235) (lf 128657088397396))) (node (node (node (lf 663569) (lf 8560081973902582349860) (lf 663569) (lf 663569)) (lf 846779546229620890) (lf 13134568226422340206660) (lf 3408225)) (node (lf 120409073885339) (lf 7047028807) (lf 1941739) (lf 109962706092076)) (node (lf 106113677893777) (lf 14027448521) (lf 16577847519) (lf 123156845821996)) (node (lf 103915728511141) (lf 104576584825608357357961242) (lf 3195179) (lf 136354475212896))))) (node (node (node (node (node (lf 548869) (lf 1103463281961631756) (lf 548869) (lf 548869)) (lf 8707709974640019669132) (lf 122060489244874) (lf 3178801)) (node (node (lf 14026940557) (lf 1044936279760633894) (lf 14026940557) (lf 14026940557)) (lf 12953559213) (lf 1099008066820260004) (lf 3457381)) (node (lf 981886983952629915) (lf 5973352521) (lf 1957999) (lf 128654404042796)) (node (lf 123708011454609) (lf 15101206673) (lf 140753999085758) (lf 9150638997438796218412))) (node (node (node (lf 1409392645) (lf 5903624713299868942348) (lf 1409392645) (lf 1409392645)) (lf 16040468655) (lf 123710025195727) (lf 3473723)) (node (lf 12013756563) (lf 175926223028272) (lf 135805726941383) (lf 3424627)) (node (lf 720662262378037388) (lf 13893198019) (lf 2007219) (lf 128655746220096)) (node (lf 6778298403) (lf 51132995625029) (lf 3318163) (lf 8486511185782886891584))) (node (node (node (lf 1206988891270258692) (lf 693631312992616460) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 105564995960976) (lf 12986944728738600517664) (lf 3342663)) (node (lf 1237015) (lf 5033746499) (lf 128108608659657) (lf 3506557)) (node (lf 10805829787) (lf 1695823) (lf 25233924200) (lf 1917034)) (node (lf 1400875) (lf 1540282755513466950) (lf 3244303) (lf 9150593976835685220424))) (node (node (node (lf 1695889) (lf 7305631310497920057364) (lf 1695889) (lf 1695889)) (lf 1414197357364863018) (lf 15772459235) (lf 3408215)) (node (lf 1269787) (lf 127007486173379) (lf 131407411962027) (lf 8412670146501176623132)) (node (lf 10625612834976808796176) (lf 14966972619) (lf 2105581) (lf 8043735273822407524396)) (node (lf 26941055131661) (lf 16711885013) (lf 3211553) (lf 123159932829786)))) (node (node (node (node (lf 1204357) (lf 1103500666028621846) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 999919527894007962) (lf 3375413)) (node (node (lf 936845490254913676) (lf 1044943977549987910) (lf 936845490254913676) (lf 936845490254913676)) (lf 1564735) (lf 61029942616103) (lf 3342697)) (node (lf 18143888236557) (lf 128107132035271) (lf 13503516619794991923246) (lf 116560715481146)) (node (lf 2885984291) (lf 696403) (lf 2105593) (lf 116560715481146))) (node (node (node (lf 4630814725) (lf 6493920523659648335884) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 15101321375) (lf 3408193)) (node (lf 1946329107) (lf 106115691389089) (lf 9076870068535266394310) (lf 3408249)) (node (lf 846764701413179532) (lf 15772246211) (lf 1859795) (lf 136352864600136)) (node (lf 94569074278532) (lf 48933972254741) (lf 3547567) (lf 8634112159970596012096))) (node (node (node (lf 10537246853) (lf 7305631306099873546252) (lf 10537246853) (lf 10537246853)) (lf 102266595197074) (lf 123710025113761) (lf 3293515)) (node (lf 12416458903) (lf 14161633475) (lf 136355080093924) (lf 116558702215196)) (node (lf 10671579287) (lf 7449747535) (lf 9445854497302812360920) (lf 7822257251347178405932)) (node (lf 10994736874783114616866) (lf 8120901717) (lf 3227925) (lf 8412724220483030745172))) (node (node (node (lf 113261375897744) (lf 720660607338283034) (lf 113261375897744) (lf 113261375897744)) (lf 105016045559963) (lf 15772442819) (lf 3391835)) (node (lf 10404224882845128286226) (lf 126457663258823) (lf 1071986469458493610) (lf 8634103132980131954716)) (node (lf 106113677910173) (lf 16040845519) (lf 1941693) (lf 116559775957036)) (node (lf 59926672416805) (lf 16711885001) (lf 3162407) (lf 128657491050586)))) (node (node (node (node (lf 1597587) (lf 1103500666968145956) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 6510321749) (lf 3506485)) (node (node (lf 1812127763) (lf 972886377069330500) (lf 1812127763) (lf 1812127763)) (lf 12953575611) (lf 128108608643239) (lf 3244399)) (node (lf 51129505521685) (lf 127557309112518) (lf 16040911055) (lf 128655343566906)) (node (lf 11476983971) (lf 679955) (lf 17249018049) (lf 126456320278586))) (node (node (node (lf 17716871172) (lf 7305577262904345001996) (lf 17716871172) (lf 17716871172)) (lf 11215908654132681342992) (lf 1843297) (lf 3547567)) (node (lf 10182981046450943836164) (lf 141300197695665) (lf 9076870067985174806694) (lf 3539321)) (node (lf 4228128799) (lf 14027415693) (lf 2040053) (lf 128657491050586)) (node (lf 125355869642884) (lf 134154915848402) (lf 3227913) (lf 8043735289215570313288))) (node (node (node (lf 253969) (lf 972878683977744396) (lf 253969) (lf 253969)) (lf 20669825044) (lf 1153045214564909216) (lf 3244369)) (node (lf 14564139157) (lf 11953868501719538221060) (lf 1925227) (lf 8412490002516081475612)) (node (lf 14966579351) (lf 6375989319) (lf 1007723) (lf 8265006130714777223212)) (node (lf 129205167038635) (lf 53332287332425) (lf 3244315) (lf 8634103163766457532500))) (node (node (node (lf 3288473613) (lf 1044936279357980704) (lf 3288473613) (lf 3288473613)) (lf 855787295844221098) (lf 59930162520101) (lf 3277151)) (node (lf 120407194837147) (lf 57729796874311) (lf 7315742765) (lf 136349911810076)) (node (lf 10805813393) (lf 53331750363153) (lf 17248936159) (lf 119858310889516)) (node (lf 97318390292645) (lf 52232909840411) (lf 3309863) (lf 126458870415456)))) (node (node (node (node (lf 106501) (lf 127555697860712) (lf 106501) (lf 106501)) (lf 7449600047) (lf 1826911) (lf 3522871)) (node (node (lf 14161191059) (lf 1044953867785797700) (lf 14161191059) (lf 14161191059)) (lf 12819325087) (lf 128108608413863) (lf 3342703)) (node (lf 88521223397517) (lf 1486237360290619458) (lf 203417839222866) (lf 116561118134336)) (node (lf 15235113123) (lf 14698569923) (lf 3195139) (lf 8412670166292385923136))) (node (node (node (lf 17717329936) (lf 8191020978444014092300) (lf 17717329936) (lf 17717329936)) (lf 106114751766673) (lf 53332690018337) (lf 3162439)) (node (lf 14295474325) (lf 9445602263833815416992) (lf 66527500738633) (lf 3391869)) (node (lf 6375596059) (lf 13960298636) (lf 16712130791) (lf 128658162139236)) (node (lf 126455515504802) (lf 6376071239) (lf 3195149) (lf 116561655005256))) (node (node (node (lf 647215) (lf 693635711039127572) (lf 647215) (lf 647215)) (lf 16711688377) (lf 6913040483) (lf 3391829)) (node (lf 972878685320429716) (lf 6912811079) (lf 109412288176133265261609002) (lf 7822284264148849655836)) (node (lf 53330676293663) (lf 14027448519) (lf 1007709) (lf 105564659515436)) (node (lf 1053944579064430763) (lf 123709622493385) (lf 3440925) (lf 9150639019429028773972))) (node (node (node (lf 3288604689) (lf 101166076166180) (lf 3288604689) (lf 3288604689)) (lf 855786745484361882) (lf 13134568226422340206628) (lf 3440993)) (node (lf 120409073901723) (lf 57729796874309) (lf 15906726061) (lf 116559775957036)) (node (lf 123705863938193) (lf 15101206735) (lf 16577847487) (lf 8634103141776224976940)) (node (lf 130304007577765) (lf 104576584816600607743361050) (lf 3244331) (lf 128658162139236))))) (node (node (node (node (node (lf 286739) (lf 666609718919331852) (lf 286739) (lf 286739)) (lf 8707709976289488437388) (lf 122060489244826) (lf 3211569)) (node (node (lf 11879587985) (lf 8560081977201117233194) (lf 11879587985) (lf 11879587985)) (lf 12953559197) (lf 1099008067021611172) (lf 3506533)) (node (lf 981886983952621714) (lf 7047094345) (lf 13503516619794991923246) (lf 1409068)) (node (lf 8265006124671624773776) (lf 123709085524113) (lf 140753998954686) (lf 136350985551916))) (node (node (node (lf 2483134469) (lf 6051198665889813790732) (lf 2483134469) (lf 2483134469)) (lf 11745452199) (lf 15101321435) (lf 3506491)) (node (lf 14161240211) (lf 175926223028256) (lf 135805726941351) (lf 3539315)) (node (lf 846764701413228692) (lf 14698537163) (lf 2023651) (lf 1572928)) (node (lf 6778363941) (lf 51132995624981) (lf 3326211) (lf 8634085138372831739968))) (node (node (node (lf 95118293082253) (lf 7305604284502109274124) (lf 95118293082253) (lf 95118293082253)) (lf 105564995944592) (lf 12986944727638820388896) (lf 3195211)) (node (lf 253975) (lf 13624729795) (lf 136904835915977) (lf 3539325)) (node (lf 10805829783) (lf 5436465227) (lf 25233924184) (lf 136355146301546)) (node (lf 32438747504683) (lf 1777753) (lf 3260687) (lf 8265123246295321624660))) (node (node (node (lf 1433759) (lf 1044936278552674324) (lf 1433759) (lf 1433759)) (lf 1414197357364863002) (lf 15369789635) (lf 3424599)) (node (lf 50029859676187) (lf 113263121064130) (lf 131407411765419) (lf 119857237147676)) (node (lf 10625756950164884652048) (lf 16040714443) (lf 2105533) (lf 8265096202707324796972)) (node (lf 24741897609229) (lf 136904298930377) (lf 3244321) (lf 9150593986731289870426)))) (node (node (node (node (lf 1335429) (lf 1103509462121775126) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 6510321755) (lf 3391797)) (node (node (lf 1204243) (lf 1044949475108126800) (lf 1204243) (lf 1204243)) (lf 4362592315) (lf 57731273252903) (lf 3391851)) (node (lf 51129505521691) (lf 128107668906183) (lf 16040943847) (lf 119859250413626)) (node (lf 2886000675) (lf 6107603027) (lf 2105569) (lf 119859250413626))) (node (node (node (lf 10000375941) (lf 828743704692031500) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 14967070927) (lf 3440961)) (node (lf 5704425491) (lf 106115691323553) (lf 9076870068535266394278) (lf 3424633)) (node (lf 1302559) (lf 15772377291) (lf 1859763) (lf 123159530176596)) (node (lf 125355869642914) (lf 51132995510293) (lf 3383707) (lf 128655746220096))) (node (node (node (lf 11610988677) (lf 8560027917512914272268) (lf 11610988677) (lf 11610988677)) (lf 2523172) (lf 141302345441489) (lf 3342667)) (node (lf 14563942551) (lf 15235375299) (lf 128108541542600) (lf 123155772080156)) (node (lf 12819095707) (lf 5302214727) (lf 9445854497302812229816) (lf 8264979109117012951084)) (node (lf 10994736881380318601250) (lf 6510288969) (lf 3277077) (lf 8634085149367948017748))) (node (node (node (lf 1187857) (lf 7305631313796454940698) (lf 1187857) (lf 1187857)) (lf 105015911276715) (lf 15772442787) (lf 3440987)) (node (lf 10404368998033204142098) (lf 126457663250626) (lf 1062978719843958954) (lf 125354795368476)) (node (lf 123705863954589) (lf 8781650092566125297862) (lf 140753864851644) (lf 9150539918246993887276)) (node (lf 59926672416781) (lf 1117015867454554312) (lf 3211559) (lf 9150639022727563657306)))) (node (node (node (node (lf 1597603) (lf 134704671424600) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 6510321693) (lf 3522869)) (node (node (lf 10134659219) (lf 1044943972181000260) (lf 10134659219) (lf 10134659219)) (lf 12953575599) (lf 131407277777095) (lf 3260783)) (node (lf 10478164982626875818004) (lf 127557845983430) (lf 16040911023) (lf 1523770)) (node (lf 12013854883) (lf 14698586323) (lf 17248821441) (lf 7822320312737077985344))) (node (node (node (lf 145140366835716) (lf 7453151215494289850380) (lf 145140366835716) (lf 145140366835716)) (lf 1369121227842879504) (lf 53332690051153) (lf 3195205)) (node (lf 10537312403) (lf 9445602264933595545776) (lf 1908841) (lf 3187075)) (node (lf 6375612447) (lf 15906463885) (lf 2007269) (lf 1785946)) (node (lf 1368103) (lf 1098997070630109332) (lf 3260681) (lf 8265096218100487585864))) (node (node (node (lf 385041) (lf 1044936278015803404) (lf 385041) (lf 385041)) (lf 4228177943) (lf 1153045214564843680) (lf 3293521)) (node (lf 14564139169) (lf 11953940559313576148996) (lf 59930565173291) (lf 8633850931400998748188)) (node (lf 14966841503) (lf 7449731143) (lf 1007707) (lf 8412580083304722071596)) (node (lf 102816082649251) (lf 66526963769429) (lf 3277083) (lf 125358553464916))) (node (node (node (lf 270353) (lf 8560262115688654241824) (lf 270353) (lf 270353)) (lf 855787295844221082) (lf 59930430971941) (lf 3318163)) (node (lf 102814874558611) (lf 5436416071) (lf 7315693613) (lf 102266124582956)) (node (lf 12953329821) (lf 12396644407632502259728) (lf 17248936127) (lf 9150566939844758159404)) (node (lf 130304007577771) (lf 50033349713947) (lf 3326247) (lf 128657893703776)))) (node (node (node (node (lf 172037) (lf 134705744511044) (lf 172037) (lf 172037)) (lf 11879702699) (lf 6510338139) (lf 3359035)) (node (node (lf 10403111059) (lf 8560226107782356140102) (lf 10403111059) (lf 10403111059)) (lf 864796144299262110) (lf 131407143526599) (lf 3482023)) (node (lf 86322065875085) (lf 1486246156383641666) (lf 2023669) (lf 123158187999296)) (node (lf 8338730055520019054755) (lf 14698569875) (lf 3227907) (lf 116561118134336))) (node (node (node (lf 1155085) (lf 8559955859918876213260) (lf 1155085) (lf 1155085)) (lf 864788446912544912) (lf 53332689952801) (lf 3211591)) (node (lf 14295408773) (lf 4765294659) (lf 1621353597059760200) (lf 3416479)) (node (lf 4228112407) (lf 129756332376204) (lf 2023655) (lf 1867876)) (node (lf 15436406946) (lf 6376071191) (lf 3244301) (lf 9150539933640156676168))) (node (node (node (lf 1216014783430770704) (lf 7305604288900155785236) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16644571321) (lf 7181475939) (lf 3490133)) (node (lf 118759605059732) (lf 12027736546106405347394) (lf 109412288176133265261412394) (lf 8265006121918684200988)) (node (lf 53328528777233) (lf 14966989007) (lf 893021) (lf 7822320301741961707564)) (node (lf 1053944579064422562) (lf 136904298930389) (lf 3490077) (lf 136353669906516))) (node (node (node (lf 5436219409) (lf 891813892295540772) (lf 5436219409) (lf 5436219409)) (lf 12953559227) (lf 13134568224772871192612) (lf 3490145)) (node (lf 120409073868947) (lf 5436416069) (lf 1941733) (lf 123156845821996)) (node (lf 123708011454621) (lf 123709085573321) (lf 16577716415) (lf 125355869110316)) (node (lf 6936768500368374268044) (lf 122610245066955) (lf 3260715) (lf 136354743648356))))) (node (node (node (node (node (lf 548899) (lf 1103500665357533196) (lf 548899) (lf 548899)) (lf 1433647) (lf 122060489179290) (lf 3244337)) (node (node (lf 14027071633) (lf 1044939579503476798) (lf 14027071633) (lf 14027071633)) (lf 12684992669) (lf 1892455) (lf 3539301)) (node (lf 1286173) (lf 7047159881) (lf 1648378493627121710) (lf 136350985551916)) (node (lf 1335331) (lf 1008921229322158224) (lf 140753462083774) (lf 8265006138411358617658))) (node (node (node (lf 2483200005) (lf 6124985642184786214924) (lf 2483200005) (lf 2483200005)) (lf 12819226795) (lf 123710025195679) (lf 3350935)) (node (lf 7748434236364146507923) (lf 175926222913568) (lf 131407143297191) (lf 3252619)) (node (lf 846764701413228684) (lf 15772278987) (lf 2023635) (lf 123158724870216)) (node (lf 10773348923200854310916) (lf 51133264076869) (lf 3350935) (lf 123158187999296))) (node (node (node (lf 10537279629) (lf 828750301761896460) (lf 10537279629) (lf 10537279629)) (lf 12550824099) (lf 123710025179345) (lf 3244363)) (node (lf 10604437650) (lf 14161600707) (lf 136904835899593) (lf 3383707)) (node (lf 12819112095) (lf 5436465223) (lf 206716307046488) (lf 2031736)) (node (lf 58827831877675) (lf 6510288981) (lf 3293455) (lf 119860995244116))) (node (node (node (lf 1695903) (lf 1044936278686892054) (lf 1695903) (lf 1695903)) (lf 1414197357163397146) (lf 15369789603) (lf 3490135)) (node (lf 50031738724379) (lf 1035941177416278210) (lf 1071986469458690250) (lf 8412724189696705167388)) (node (lf 10625756967207516225552) (lf 14966972615) (lf 2007277) (lf 8412670155297269645356)) (node (lf 59926403964965) (lf 15101272265) (lf 3277089) (lf 125358956118106)))) (node (node (node (node (lf 1597573) (lf 1103500666699710496) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 6241869909) (lf 3424565)) (node (node (lf 1543675923) (lf 8560262132181328658494) (lf 1543675923) (lf 1543675923)) (lf 4362592303) (lf 61029808136231) (lf 3457387)) (node (lf 15944730714125) (lf 128107668971721) (lf 16040943823) (lf 123157785346106)) (node (lf 11208532131) (lf 745555) (lf 2105537) (lf 123157785346106))) (node (node (node (lf 11074183301) (lf 7010429357724455305228) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 14967070879) (lf 3506497)) (node (lf 5704491029) (lf 106115557171377) (lf 8781695141208057757862) (lf 3449251)) (node (lf 2214846491) (lf 1053962173398212802) (lf 1728691) (lf 128657088397396)) (node (lf 1026915284114751620) (lf 12544200349672429731908) (lf 3178761) (lf 9150639008433912496192))) (node (node (node (lf 11611119757) (lf 8560054939110678544396) (lf 11611119757) (lf 11611119757)) (lf 2523156) (lf 123709622460577) (lf 3178833)) (node (lf 14564139159) (lf 46734143692867) (lf 136355080093896) (lf 128653330300956)) (node (lf 14966579355) (lf 6375989323) (lf 9187586568371679461560) (lf 102266124582956)) (node (lf 129204361732267) (lf 8120967257) (lf 3162395) (lf 123159530176596))) (node (node (node (lf 139277) (lf 7674584212968361459744) (lf 139277) (lf 139277)) (lf 105015911276699) (lf 1876069) (lf 3490139)) (node (lf 10404369013426501148690) (lf 1646665) (lf 1941613) (lf 126454307012636)) (node (lf 12953329823) (lf 1712209) (lf 17249001695) (lf 8265123224305089069100)) (node (lf 59926403915789) (lf 1794139) (lf 3227943) (lf 136354072559706)))) (node (node (node (node (lf 106663500726404) (lf 118759604838488) (lf 106663500726404) (lf 106663500726404)) (lf 4228243495) (lf 6241820701) (lf 3359031)) (node (node (lf 10403094675) (lf 972891874627551300) (lf 10403094675) (lf 10403094675)) (lf 12953575583) (lf 131407277777063) (lf 3285391)) (node (lf 10478164982626875768844) (lf 127557846040777) (lf 1076488969238724782) (lf 136351925076026)) (node (lf 15235080355) (lf 14295916739) (lf 3162371) (lf 8265042170506912530496))) (node (node (node (lf 145140366835716) (lf 7674512144379207122956) (lf 145140366835716) (lf 145140366835716)) (lf 1369129474381430800) (lf 53332690051105) (lf 3227973)) (node (lf 14295408787) (lf 9445602264933595545760) (lf 66527500755045) (lf 3219847)) (node (lf 2080595991) (lf 15906513037) (lf 2007253) (lf 125359358771296)) (node (lf 1324114368627269666) (lf 134154714497172) (lf 3293449) (lf 8412670170690432434248))) (node (node (node (lf 647185) (lf 8560262104693537964044) (lf 647185) (lf 647185)) (lf 20804255782) (lf 1153045214162190496) (lf 3342673)) (node (lf 101165808402580) (lf 11953940565910847266820) (lf 61030076604459) (lf 94568469331996)) (node (lf 8191210140627843104918) (lf 7449862223) (lf 1007675) (lf 8486367059599694495788)) (node (lf 837765199746654370) (lf 66526426865737) (lf 3293467) (lf 126458065109076))) (node (node (node (lf 401425) (lf 8560054952304818077732) (lf 401425) (lf 401425)) (lf 855787295844155546) (lf 57731139018789) (lf 3375457)) (node (lf 120407060603027) (lf 5973286983) (lf 15906726117) (lf 105564659515436)) (node (lf 15100813469) (lf 1513254010252492816) (lf 17248805055) (lf 8634085127377715462188)) (node (lf 103915460059301) (lf 104576584825608357357961290) (lf 3162411) (lf 9150639026026098540640)))) (node (node (node (node (lf 303109) (lf 5534689831825006821388) (lf 303109) (lf 303109)) (lf 11879702695) (lf 6510338127) (lf 3391803)) (node (node (lf 12013723795) (lf 8560262136579375169606) (lf 12013723795) (lf 12013723795)) (lf 1581121) (lf 131407143526567) (lf 3359091)) (node (lf 103914386186389) (lf 1486246157188972619) (lf 2007267) (lf 125357211287616)) (node (lf 1351717) (lf 981901281160872082) (lf 3252619) (lf 119859653066816))) (node (node (node (lf 9887652997286160605188) (lf 8781316788803793485836) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 105564995961004) (lf 53332555735073) (lf 3227975)) (node (lf 117108525670533) (lf 5033730115) (lf 13282196222757368004680) (lf 3441021)) (node (lf 6375596055) (lf 15839346828) (lf 2039929) (lf 136354743648356)) (node (lf 15436464295) (lf 5973270551) (lf 3162383) (lf 9150566955237920948296))) (node (node (node (lf 1302673) (lf 828750302298767380) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 7181492323) (lf 3539285)) (node (lf 118759605141654) (lf 113812943986883) (lf 109412288167125515646877738) (lf 8412580074508629049372)) (node (lf 53330676293661) (lf 16040730831) (lf 208915397443676) (lf 8633977040986658373676)) (node (lf 1417261) (lf 15101272277) (lf 3522845) (lf 8412724223781565628506))) (node (node (node (lf 10805715085) (lf 1044936279626416164) (lf 10805715085) (lf 10805715085)) (lf 12685107373) (lf 1099008067021611234) (lf 3514795)) (node (lf 837756402579759250) (lf 5973286981) (lf 15906676909) (lf 125355869110316)) (node (lf 15100813457) (lf 15101206729) (lf 16040845503) (lf 126455380754476)) (node (lf 8707655931444491223180) (lf 122610245001371) (lf 3309867) (lf 128658296356966))))))
set_option maxRecDepth 524288 in
private def p18420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbaa2dec5cb0b7926664ae837492f3006c019496d86b60b921d5c3ab0165181603d86049227244c14e495b816616862e685a0924b06342fb81cd04be0a7248dc5a50c15244e11785808d8f08bc0ffc36900d507f60ff856b03f91b1627c856c8d8713e43a1460584121812360c25f053e0a7235fc03f0b7a24c401946bd89f6080235bc55f0c620a9235ac6170c151abe10481e10316181630281ca8d4f152426746a5924a0b72351c13112351a7603c89788d3708344894699868e25b226ec55309b9137e2a984de89b7154c26d44d98aa613621fbc55507ed098e2ab826287f715541fd43f98aaa0fe21c2c5550709099e2ab826684cb155c13246978d5e1a8a332c6af0cc91a4635e86a48b3b1a9c2ce45cb8d4e172a33fc6b512b5165e35a85968c671ad434846318c6618c230ac6330c29177e31985de8cfb19fc33e466f8cfe19ba333c67f0ccd197633f865c8bbb19fc2ee468f8d3a1a3a341c69d0d05169636385a48c4f189c34d468b8c4e1a2a32bc6270cad18e631386388ceb19d434c46898cea1a22339c6970ce5179e34b85e68c6b1adc31a455f8d8a157a35dc6c30abd1a9635d855e8d3f1b042af46718d7e157a28dc6a50a35169634f851a883319c420c40098b4a00222d0c5a1001116762ce80088b2f165c004494d80ea25324bec35b12f925162aa89448aa314cc2a8454f8a66153a463c087118d120629a84808a9714cc2a5447f8a6a11fa242c5350909120e29a8482877314dc1dc43b58a6e0ed21dbc537076d1536299854c919f0b1446749978b1a15b24cac22f1265264e27e856c929b2534019499188d6005a300c69d0c0116ce2d986a70c0e244a457c20d00f60a8411945f38b2a0a0c45745d78bae17ca326c6270c99173e35a85ce8bf300440dc45c5828a01aa1fac5f903990fc61fa83f1117101762e2805c931f0f9c22b498d8112262e1ad806a931302244c3c35d00d5261611182428b9b1a5c2e649838c7616ba4bec30b09360baa2e0c05d12fa17024b0c2c312c12606044897e8c7b18f4322c6b70c8925fe10e806a8b7f01742df86b50b5e00dc000890c92fb1adc322831a810302044bdc21f00d525e617e837492ef018c0348240835f11bc0d74975803601022e3c05d0b8e25ce33a86990a1125c603b834d0b3d25be1a282c312db0bd416e45c380ba170c4b5c931006d25a6227838692cf000c01a45c98b9201724b2c1df0481258e02f80650481258626b832092bf01940dc495d9262194a2cfc2f90b3d256e2df805c921b24340db46a18d7a1a8428d4959803e00ca4abc9310c0d0146028803a92ab00844a9c3010069244e15082368b37002402e89130b3517fe33a85fe8c6f1a9c31b46438c4e190a2ebc6750bad25462e0805c929f24fc153494d8bca058a4a5c06f007e00d44a4c9310b79251e13081c8928b10341c7841d07f1187e35e861e928702141214941843e090a49fc6ad0c5924f610f81b89277150c49cc55f0d561af435d4937809e04aa49ac21f120d237e46f84428cd71af433546ad8d5e1ab232dc5c700b9187635e865a8b5b0a8c2d6861c824301fc090493386be01aa016c05f005917e602e89130bf117de35a85f68bdf1a9c2f745e58bca24c635385b2925f1b1c30e492d849a24ae48085428c0b17e430282348b771adc2dd46038c0608d245cc51b0abe22e434f49298d6e17e22f5c17d0575169e03981e90469168e321805d0b4e17222ccc5eb0be616642d185af0c82247231fc5c300b9167e02e85bf0b8616642cf85af0c7e247648e8036924f1a9c31f49258be619d43204923831a06da490c5bb0c0b1adc302491f86b201aa304c5a30c11247600182dc82430484016491b803e01d448cc03300a3017402885ae922f08ac0dc45d58d2e1752488c9110bd5245635a85ea8ba31adc2e8463b8d6a18ea489c6b70b81244635a85ae921f168c2f9468d8d7a1a32486c5f300ba168c2e341b3844e076a0d6c1ad001a06ca485c2330c07017430180518d6a16fa016c02d00a124261158907831e06e235cc00f002a06aa30dc6b90abd0ece29b83b28b5716ac30d48fb91f61872482c195032e14c2473c28511cd240e023834091e723cc30e49018d56183635e860c8b531ab42d4862d054518a616d83c28b5b16b431448ff854a096431486178d8e185a47ec15f0549183e30782a50b5218b247dc6c70c1523e612788d18abe234430746a38d46146a47bc5390b0523d6337867f0c4919a6363866891e71b1c35446618d8e1982478c27504ee091c0ec48ef8d5e183a476c04702f6049a475c19b11d308a40ec48e782f2011c09348e58a3e22f2471c22703ad238627c832d0671237e35686af0cf523761e488db87160eba46cc27504f2064446bc22703b107de0c881f703ad23561b082c5065d15462c8855091a7163c24cc2830ad9124624884990a61234635786be919f0d8417248cd86c60cba465c36b00d523260a484308a9f14ec2a748c7889623161ae83869187140429088c1850e15b245fc521117b0a142b648bb8abe19a445cc6c70d7122de11481da916b064c0eb48b38d561a0635e868091631484457c5010ad922b625381c0870b10341fc437d86fa0e1403548ab814a0402454c3cf07961f3a453c3970732005a452c4f30e85228e2ab828d04c507060c9822503811e5e1e783d10f2d) (ReplayFast.packedGroup 6 0x12ba56dc5870b0a14f455e44af861212ba56cc06100be077400880fe95af14e42c24ad589e21bb2569c4f10fe12ade27887d4902b097440a4aa3879e27221d5c15f07550dd603c837487eb04e41fa404186de2ada012c0250081224e551889294fb04ec53e4a6789e2299a500c1771401289e1108a26928f084c4a3469b80f61a6a4b0c34d12c1252e00d894a955f0d14557447d89e211f22a6c25b0a99280e2098a02830b05240c2497580de25d20fbc22703ed2a7e2c58a9e91d7138c47548f78b1623da45ac22511692b462478a88959f03e42034acd86d608a40354acb8a5209ca564c17d08a92ace07c8ab2958f19a41fd4ac5843e06fa561c18f03792b0603b8a88957f025407048af83c222ba55ec3650452139428b4a8993062a2255dc58d0b092ae601780c0956f0bd44484ab584f207cc46c46bf80361afa559c39508092ac60a789fc955f0afc18d4aad892a0b9a35fc06f0d7d2a2e24b81be803b007403b80329507123c54143af881e0e341d746798c3a19e4222444d83122a2a1d5c3ab088907de13481f6835706ac2414071889a15b201fc071007d2aae1788898912b113c06e489191220bf4180889c91232244182889493bf04141ff833c87870f0c33389de955311fc159c52b076d01060f48040855f0acc1574aa7838e228a552c61504a5227e0af84449127227c44983071129227e17f8301113d2a8e17882f905ee226a550c18d1219248e1088922953f14e42a5492b9256093a54ec40f148121b629e84b288f71174278847a909713442678461090512c63068252895f12c429284ae908b2114436810f10952116088810910892a6e19684e695330e541db4a978a02013c1a045bd8b7a02ca54ac4130885260e003800113052a3e1408a8e95270e2c31449bd857a26f2548c91b04991a0e341824c926f0a1c49b4a8f81f20492546c8ef0cf508f60f9823c9517082c4864a898b3206da47fc137027223fa0cec52b0a5e0672543c27f04e92a160c48a83843206da1bac375150325ac32946378c6e191a173c36905cd07d611281f5048129fe140856c94fb0fcc0774a7b827e196a53cc0a1018d29de08e89fc94eb00bc2414a73927e151a0c1c18307061152538c287024e04ac04b810494df05b422a4a6d8d3e1a3c26c4a6b84fa15b2534c53d0b0112662ca849894cf0b4423cc45d08f127b616889ec94cb0cb419f44c388c2130a531c2870a02013c1004a6188c211fa2a6c59307c6153252fc53907d21532261c4c308fd2976145858294b7157c30a8a5494b30dfc22b4a578cba0eba52ac1a50499217e218858690b3217c42c810b1059294e127861514a31acc2a24a4f87b60eca526c47b0d071a0c3084a4b815204a2524c3510b8d2346468824c948f14d44c94a458d5618341264a4388ba11ea520c38d076113760e384dc947f093c30a865e947b0e542044a3b8d1e188a4e0c34d1381273e4e784da8b5709642d585429473155c34842638aae098a30cc61f0c3128de12c85450b5716ac3594a35803600d44a489748d6b1ad412c49f182ee049a497c9f1075d07be306869103de094a131c4f3038e186c4978262833306640cd85308ac315942b08247146714c40cd82789463082432d4a2f831e06ea516c34f0cfd28ae10b81410c7d28a60a6827101fd289e0428a25828e01aa511c085144305240354a1f843a287a0d7c1df035d287e0f98a1d8322075a011c8550046219250dc8b30a8511f622e847c80ff021c03f88368d5f135c357495d92ba0dda1d5c67d0d7500a601483aa9433089c0354a1791aa285627c84e89427023c0498820942316342c04a0f89fa120a506c209031607840e54a0b86aa122416e4a098296027406349f386c227ca503c14d04e2089c14e424584e2238a11fc24500c208fa316c8ef0c59281650282ba8aa30fa42a84a05933e115a501c38b078e0ec2500c3e908a527fe2c9856c93fb025c07f49fb876627e6295847e93ef0e541d949f584b615324f9c2c505cd27c632e86ba93df0e541da49ed8c3a1a0423c8519075d27ae07c812893d323bc12749e1879627841d849e782fa0ada4f2c32d0805278e07c840493c319744efc6b10a8927763558544817f02fc1db49db88ce119400b49d987aa0ec4054812b068205641b7844493af149c20149d584fe15b249fc93f054905b60bd816d00d5274e05d83b493a30f2c4e449cf8d1e1a7a4e6c1d309d1272e0698124927324e42a049c992721512356c9450cda1ab42a249c788ba137a4e2c07f00d5270e00581aa8b77239c035403f82c616ec01f41b1805e06c20c2c0870309270616182f91305254e010807712a526fe23484e6937b0084178898385ba260c01a49bb844626e61af8516936f140419f49b5844209024d9c0970286046407f410381fe040c05284028d4f0c3c353499181120902251c46d1321127624e84a30a610b2616482c70a610fd6109826107e926c611082a9135926be1ad82e6935b022412149ab82a201aa157c2af0ad926a627c84ec934f118c23f49a5844609024a1c2211285268e1f780ee830b112c0c249a182aa0a72075c2610426173c2fb80eb000a0732075c261027203aa4cfc22102aa2622465c1551195265627d8202812b025406345e382a226522ddc5bb0bc526761b382ec9337082c2458504919708bc46545cb86ce)) (q (ReplayFast.packedGroup 6 0x15dc3e687650f8a1a1e22e8b80875b0ca43da83ad07aa104c14087c101f2038c356868709ea13c43b8468796c20f1e591877086370d4418d43ad8f6a0ca414087c101f2038c12380f50f02104c1c583a996ce22e422e88bb0fd90ca619487cf078e0eb42a983a8875b1ddc0d283cb14890ea622e83cb071627721d3c3ad074e0ea434343c7848e1fe2194c0f50f021d543da84130d2e0f541948a45034a2d8c4e8432987aa0a0407c8a5314a2290c05486310a5e0494094840902b2012c19483c705491a5e12388010f6a104c2a9845d0d2e19c23aac0f50f5e13d43aa87588f5f1ed43d783d508261ef23d7c7b50826091c3d7838b0aa613c4590c45d11711f4627a84f10ed11ed612387dd01ea1e0459087d10f692c8607c8a430a5e2dd42044a4381f22c82459c5411166290a5accb5900d52d2e5c18778949b293454f4247969603d43f88b4b0fea2d2c1238b8496e70a040088b72970b1de422e855317071f8c5c0c1a5071e2a425bfc04b02552dd607c828106522dd45b84b7d94aa1dca525c1a514952dee07181248f031e0427984f10ef92de62098b1c89b7117426d4b77881a1f9a519ca3311ad0f1e14583c696eb02e402581288fa3104c3e84b4b8b1614cc53f84ef01ea091c39e8b4b16a706943824b4b91d22344209840d16961f1a123c58b0a6629fc14080f916a62c8429782470812278c13b8335085e0a64093817300d52d965a886a096c715542a98770928b06943418a4291d315542a987ea848f091c13688e8917722ec4a240c98192032c0924b2196a60a0413c8275044e0a6c5904b53885a0c942034aff86f22bfa526c24d096a293251ec0f914792c960d2877295bf296c3af4a75871e22e24e5c8d704f2004400a839f033123a647488f691e30fac46cc4c7153d217e2c7885e8fcb14f42c147e18cd20fe23e8c40d0f8d1f0e06a89ca8f6b22a43da47c1852623c23decb610f591ed65b087d8870b0e341c245778aaa154c3f045718fb213cc3b5456189fa012c1a043cd8826103c3f243c7850209d41238b7484931f941c687d081eb2d4c27e828101ea03e41e3857704ea14bc2968249081215840258a7502510f1e27e8b24835706ac1e383cf079907565b88272835707543e081aa83ab1f441e887b481eb13f45b280f483570f243e140f583562d4c27e8281161203d402585290ae2075413940f589fa2c2407a804b16c62dd21e6c3cd0f79075656f81d516e903d6140852b0a5e0e7c24180f511b106ae00a800f08ca06aa5b5c36306ca2c6a5b2cb6f167613f4140852b0a5e2dac5b24b7585022dc400b8b7381ea235a5b8c2470492005a478c2750a5223c25b3c5550aa61fb25b2c48316ca2362584cb09067d2d9605d8a0916a6162c27e852716d22d9c5b2833e96df0e5459d48f18b1e0a4c47882770adf08a42c1456181f22d4c194856f0ac2005a5b6c5630b052dae297852b050213f45a984830aee2364139814f15be01a421848eb84e623ac2984b698b1e0a4c2c24b6789fa02ec1db839716a6163c1978a0906b20d045b2c11b16192d8e29a824708ce14c25b0c55313912d7e3f584f30ee52d7605d8b5b87c20ee25acc17905712d461c48b5096af0da41724b5580ca055447844c389fa130a5a9c53509fa29fa5a8cb01076d2d3e5888482969b038c1fd4b4b87c62d12590cb2100d5292e338869f11de180412881f1007a292a597c555165d2d2631582a6968f057c4f48116965707a41294b1b8b162c6a56dc27d15b6163c59547818ff613d43c04b4581760ee24f4c9e90bb5045620a8114968713d452d4b418dd613d436a4b3f871e0fda37ec1a50df92cf652a8774967702ec1db4b39834a1c1a46bc27911ae09d2258c3c5015212c259bc52d04e52cd645985408da713c427986d28eab13c43aa4b3381520eda56fcadf03b12c763b1840d0ec916a62d48542943713c450d847894cf08c458e4a5789ea1a42342c2d114ce295c34246f7834a1bda56fc46715bd2cc620784130fc12cbe1c6892e93bb1a844ee475589e61d52596c3c110752cae1498aca8d0f1a1c23e4b2981f60a6c20285270b092c9e1e787ca964b0a0407c84050a5614bc46c848295db067c5764a3f947e280a591c1a5148b29142a243ad8a8a1aac340860d08fa0eb41294b21808e05cc0934b1f807a045a58ec159054d2c6e29c8580963314842b64b1786ca01aa58ac3d5154b02bc5294687954a1a1a589c3d514a5240612789010a812c460cf824c81fb0e7407e840495972b2c2c24b0f89e21a42586c25d01ad29b62a9845d09e229b2585c3cf0fc112c6258854496130cbc1ac8340960f0a0c4ff4b058b162b5a425c84b09092c0e1ea89d90a8d2c06054824e8d2f0e2c34b4aff870201aa57ec5330b2215b257dc231054d253e4a78544938f13c44e3416982d201aa4ecc6ab0d62187433e89d895f316345344af78b1e160257ac55711f11f061eb87c095e7246c1274adb85262b6a578c15f022d29862608a6095df1bc405787d895db23bc12944b189621aaa316c24f0c5a0a9a4f0c38b13c12bae27887a08cef19a433b4ae984a623bc3364ae78a3a15b2572cabf01bd2b8e11d820495b7163c56d49ff8a6627fa570c26711f6093256fc1910905237616888dc8cf30f1c057815f0cf2280a4f0c0af13c12b7610e8242822b057c08a44af861e) (ReplayFast.packedGroup 6 0x1f6e2c587da87e315541f847ed825e23fa3f5c21112491a9624786a5150519c617e8021006907be2f885b5006600040db41ed8ce215640f681ef169119c634886710c5623bc59582a68fc308ec11c806a8f6716343d947db8a7216041178ad68f9f14f428a85828f9b26ec2c347c9815e093a3e3c58d14bd1f1604389328f830f7c1da47bf927e150a3dec32508051ee61118a228f6b0a5c14a806a8f67109422a444382be10542214045808a2b8a3b6c76d04811ec62938529014d1196232847e8f5f17442d840d79412035a3cac28502fa04aa3c2c39507320412091c14702450fee1e583fa8547078415147838aca04aa3bdc28d04c91dd63a884130ea51dc6209844488fb03dc23e476d843a088c2744765829a04123b0c1c715c11d7600889c28eb3135c0e546ad87be0ee234fc28b0c1f183c126469784ba0372343c0f30809186e05085308afb03cc20443eb8132026c298417387d6152a0b4c17302d115de0c683f489bf05b4035804514e111f61ce840487cb088c2c140f1823603c41e28b4501ea16341e281770c02114c23e84df084a186c1f244df87960f443ae447d87960f443dc43fb87a21e521f2c3cb07a21eca166c3310ad903c608d83c501ea0f9407882cd0b1a1db41e4869e87cb1e0408d80f1100203d41e282cd09be0dfc3ee858d05020f9429785230d0615b423e81a5066e0e3c207817708a6049c095841b01c602a457483f887cb03d41e282cd0aa6137c1bf837b07061f742c68281148615bc1fd824708fa038c34b838f081e106c1f244df81ea07c62c683c503e10fee13a8a1904f10b362be84de81e303d42c6811b078a2a7c1668a0101e20fec26682990a2a23da26fc0f50ade15dc14c83fa878f070c1e344c581f210221e3c31909bd046e1e3811b098a15dc2bec52f076515de07a858d050215bc13983fb0452160c26cc527076513161e3829b053203d41fdc58d048e0f362288457085205b21e3c11b07be03d21d4c45d09b10e9e25d87288237046c1d383cd0f0215dc1e383a9081e0fea1e6c3cd023615f42788553164613122bec3a70aef14bc34180f4879b0f3408d43fb96461da21d3ca430f02046c47483cd098a0e9c1fd87ea898b1dcc1fdc40f13910e9e47481a5074e27221e6cb230ed5046e08d84c50a5e15dc07a868316ce15f41e687830fda103c52d43cd8afa2d9c22e83cd071e0fea1e6c38b079915f65b3876d0fb61a1c3e444c58afa03d41408afd09de14bc34182cd0fb21fac2aa840f071a13122bec57d01ea0a0457e84ef0a5e1a0c356838d081e1ade22e855311711ab63b9845d034a0fa45264683884a278a2bec57d0ed61f1c30dc45d0aa62e022bec0f505022bf429780f908120cd44f844c5925e0b4456f447d8eea1efc0d282d108f903c614080f116a90f963f0861a859b05dc166439f8a7616441f284c50a950b362c883e514b1046e08d82cd073e103c3ee439f94861fba166ca4301ea2dcc14085330a72272c1cf828101ea163429985390d060a6416685308adf0a0414d80f104e90fee400878514aa117448d43cd92362cf2166c0f1148603d416683cc83e305dc22b411b948603d42c6828103e215bc1c7811b02fa1f0414982b7057203c4139821d048e2b2422b842900d6011c069812a8237290c29c8b670aee186c334856f01ea1634140857d01c603c41fc83fb08360c6408d8697853209cc11485868afb290c29c8b670aee03d42c6828104ea0a2c14c829b0afa1a5a0f8c0f50b1a1adc356857703e21db459782d10d3f1d840bb860186fe263a0f8c5550aee186c334869f0c020e3c07a858d034a07c407183f907f6106c18c8585053203c408d41f1948603d42c6828104ea09e447689cb05320a6c0e18a190ace091c0f88429007a16041b2833c8d5b0a0407a85330f022dcc52189cb073e03c42c6868305320e3c07185550c3619a435646b794862d7c3f585530abe18545be46ad87f60c6408d46978d2e091c0ac84548d2f1adc3d842cd859a046a341c8eb0b0515be29c87ee879b046c5b5832e873f03c42c682810a4e0e7c165811b04930a642b7827282371634123833b0236011c22a842900d5091e1c1837b00d503d6123869701ea091c39d80f50f0209241e68553048e2ddc551424996de09221e6c0f5048e0f321d4ca510c2a09340d28b631391091e123852f16760922123c2470fea11742a982490eca2d2c123c247079e0ea228cc0a907710ea61d4824701ea10342aa878113910ea612482470eca2d7c1d4855b0ee6069405d851908ba2a441c483b688fb1a0c23e451996162c8a1d4c3a916c62a8a1d4c3cf1645091e35682470752038c3ac43a9881a15541f7857714ea15dc28c83a88eb3091c356840d0aaa15dc140827903861d6422e8a748eb315dc52587828d5b1d6407c86ac8eb3092412387590fdd1d9607c8759850209d429b8395156615f4519475589e222ca356c2470fdd15de27a84f10f05092612485770d2f03d43f845778aee092407a87d508261a5c3bd85530d591a5e2bb80f504921f541ea84130d2d1ab63c089d08d2f1fec2a984f3139115de12480f5079b091c3fe43ad80fa0dda194c51306d9092619483ad05021f0407c869704920f2c1c5857713ba11743bb8b3109ea2722124c577048e03d43fb8249079a1e04590469785020ca43e080f9075a))) (q (q (ReplayFast.packedGroup 6 0x2e4a56bc14702aa208c56b883a96c72854165449f832620a40c78825172e129c24f8b6310652e5e00a8adb17232e444194b95894e2b6a1a2c215107e0824415849f06892e4e0a880c69717280441445c5810a1712345c82508ee1a2a4b9c30110611b1e246848b10661b1c41f45c7890e0894414821f105608b441f820712e628c203ec21f105608b441f820700fa0d2c2e34b3d84c203ba37cc1fd03c21be224fc4a71066125c41e806d003e0be401b85af0b6e127c304882b0c3708245ac449f811220dc24f8347069620cc253883e893f0214411806d00be200c5c58833167a084c10a882f107e127c252861b103e2e461e08b8f8afe20ea30dc0c7013e186a59ec6a3167a19fa5c5c089106e007c24d883d060a2d7c243819f0b5e16dc48a86891496209c24d883d060a11dc25e4a4b831608440db4345811220dc1a28089106e02144118b8b104e01845258833171e06ea525c085104604c4044883700da0bd41e08a4b107616bc498867f16fa08545c4882e971f005403182ec868b0d141a38b8d906a27c44194b8b84221a8c12a8349069620bc41d8b898afe20fa360c20903c208cc36081c8970f0f045b3463b826a18ec4114b8585de01b401d4909921220925c1c4d303b92e0617a82f7106e111c41c4b7d842618fa5b9c0cb10592606105821110562604414414980fe0d1c1a28349069620cc41a883b107e05244f84911922200ea31dc2f5105601f400f80370b5e18ec413820b11ae20fc1b58365107620d45168859827e04ec42c463b85ea20ac03e801f006e16dc30485af0c762dcc2438b77107e0dac41d83c10776207c066883896ef20ac03e820f038208d45bac1e110512dce4b7883506ca2cae595883e96df0aa44164b67818e207a5b1c8cb16590ac6158882c96bf01e401b4b5983c208d25aac8d7104e2d2e0c78b2b090e06f2595c2f516552d26483882485e70bbc17988cf106508f6031822704792d160988b3d825e216642c881e92d7123c1aa89270bde0b74003c0071505235e03e8219089b0bd452c426d8416061c000818d1052089c0ec81df046a25ac30341f78416243432d844d0c06061c0c68675104a077c414850503ee091447184d304da235a56fc48b15bd2c861b0848b143220a449189150b5e19564a988308a9f122c02c812d106e0eb441983610caa2cf4417854f143220a44918b210be92cf60a0813910760ffc4104655858a0d8419784d306ee266c33a86548a9f20dc1d6883306c212d41058b3d104204bc09b8823103e27c406580cd02fe153c41c89ef11521d1a59ec48b00b20ffc41d813f026a207c411809d167a28a441489230bea189c2844b3d80c205a259ac3450b7d052625388270292200c2bf882f166a2cc259dc8cf10692cd60638a79013e1272598c255103d2cae1a38b2b041e0d1c2844b2f903e194e571882c875b122417983470ca60b7449383ac8ca70bcc1a38b2f075b194c1d64b2f800601f4179896a965718cc32783ac9643195c1d64b0b905a2ba606782f710712b8e0658823025e216650488208223044442c4a8184c207322f4c0791502270a2e6c5cd0bd1259e4b38698946b01bc51a4ae19386135c328c6510c8a0c7256fc2190b7d2056299881495b70da41764ad786ae1a8a2a5c3e90a952b460b884528d97104c20a86ca93f3028c07f43fd815e0ff2479c54511e6228a460c9f9149d224628088c08a5b14a429684aa908f12d417c8890908b211442343ab882a0eaa23bc82508ee20c252dc53d08d2296a125c0150026092a567c4fd08fd0ace1598a0e8db71e6420a86da80e72cd403946e3882a104c3714ab3850e2aca564c175017624da560c3250846100a4bac4670352283a055c0ab049d25264a48974957f0c9c27348c987fe232239bc6fd0e6d2ace3f08b58956305f42294aa38faa12dc3eb4a7582fe115a133c1c704cd29c627d846909d1220e441886704aa221a532c4690a1a13a21fec41711f10b2e16583fd065d10262048ab1080529762818a5c94bf06944964a5b8a1a12aa3dcc36b0f7121a61968ace908314f428684ac846708cc4ac46378a6e15b216ac2bf063a18dc16a4111822221a4420448589fa121204dc097013610123e2c2290f890446088884094b30d54568486b8452077242ec35b05d516b6451828d0b5921262c787b50b09210e20b8690821f210c08781091091210e421811110d5211e419886302162172420c84702122102434c10f10d129463a38a4d8e7a12dc3a04a4b803e00d20ebc285024d06660cc81d692af053413881028467255c11940df81be054c55f4a4384aa209a519c209046d288e2c884568903118426084809403064c11281b893e30d8416282ec8d17122c54285f50d1612f22d1c5a305ba001c48649e386ae142a4e8c32d081127362128404939708b40df49c3868a0dda4c7c4f913fd23d647a83f8927f082c560492f8286021c48f4925828603fa48dc501047d23fe16288d5142e11a417641db844a01aa0cdc1db03ae066c273480188d2200213ac0f90a5e09d2476c35503121a92475c61f04c922ee2938adb080517961f089ee82c701d40b185e5006922e61f089f69167155c2d24257851a095a400c4fb13991fe602789b6875313c41d444db89e2136a23cc595159101ce2788478804b01cc01247f789f229923f7c5911401) (ReplayFast.packedGroup 6 0x20fc5c78827042220a410c883f09ca20d42698217105e08ec138882104be082c4158439144e208c02d808d00260fcc53e85d30bb224c4326832100060b0c4198b5705de00d211dc827041620ac00282070872085c417806b042220a400888e304760a7221cc827043220fc1b2883506d220cc161836b10760844414820b1056085c4178207011a004428781d903ba07cc12f8271104a20840c48a7d0ba6007c2ce4187843220fc002835f1301059e1a4807902cd005600a82ed13e22b6c174834306ce20d441f883b030e209c0c9882909ae19041868839106210e415f86510d3919060c98829042a063c412883b00f220f400f816f027e050440f8b93105d061e1b3883b0686061c320883d0c4f122c10c81b70bea189c5cb464185de0c3441c8831087200841ba42f3861625b20e8c011000a2d9c1a58079090e19040e888270326126c414883d042a196c33f86750c9e141426b883505e60dda0e8c64104320d2c03c8187000a196c2ff8255105a20bc11082a9053a097c11f81df03a207244144641827e04c409e883b104620bc1b38a268c6b0d2c1aa88370bc3263441945b180f2054210dc34b043618fa2d6c5af0cfe167e416855f905e04f440f813308ef032c411414b843a052a21dc223126500d603a8034826b10ec0a08135105e208c5b7894288770d5410a843b08ee123c0f74477842a0d5403c85c90c8619fc2d782f512cd10ee03c85c90c8619fc2d782f5090e259a16bc34706c6079c41a896f0c8219d45008829042a0b2e26b850a842708543ac41e7890e079c0f7cac5104d079e002848f107e0dac0abc22300d503ee0f08602800b03ec0028837025b0bf441840fb800a20dc0ab882701f60d242af40fb81f6208c002883700f2055c4138831025a085c4178155107619c421e8998825b20c4002883700f204b40b3c63f126219c20a9c63f12620546338883081f7055c07d882680bf0d4c0f38832800b055c413812d000a20f402f882f028e05440aa8823103e20ec03a815302ce20cc0f3882d136220ac418820b004224620f3c357069e20fc16b883482cf017c0f341538616019e1e0883280bf001441e8157104e04b4033805f00ca085c165881f02a6051441d882300ea07bc4158213087617840b3443b825a28b433f883506ae0d4c41f883306160b5e1628aac84270a7c4d641ef8596207c0a2882300ea054c41d8005107a04b4033805f054207bc0b3c167086610ec1c3830f107107be165881f028a208c03a81531076055c4138217025a17842f3867f03de0d4c243821310650b2e0ab8a42829707cc4c8400582ae209c0028075104603ee0a28147029500160028157104e04b407d8833091a0be42d1821703cf079c41740fb85ae03ec41a82cb1076001423b84bf92aa20c223bc157104e04b4033805f0b5e16d449885cf145a179c5158211041620bc0a38151029a208c40f8821070e284c1f9843301de16b40b342d782ae209c165883b000a0bbc1848839007624c4515882f02a20ef440f40fb82ae209c1658005025a233c1778831007600842d785b10b6e173c31a868915be20fc16b8211041620a441584e501f626ea16bc12d123103ee2438831061220e417788d501f6064423b84bf07960b5a07dc3ef025a01940ee81d904be03ec410840501de14bc0498a8702a2207a002c9730b3e20fc02b82cb10760d4c41980050c0f16bc01d42cb82ae0b2c41345c384aa20ba2cfc157104e0d5c2afc83b0597054c0aa814b966220ba002c9150b9e016c0ab88270596121c49181b71052061c002814b103e0954417815510760d3c1de8835119e0c2441c414b825a019c032814b02a6208441d834f106a0b14272849f83ba0cbc12f89a28597055c41382cb105e084c41d815316610b2e0aa883b04270d3c4f8883482df0c140b741e782a20554596881e832b083c11b4157832a055c0a2882300ea052c4108151105e017c03280330b5e16dc2fb8609037228040c3818f10522094457894712ca20aa0cac065003e2d220b4c49b0375055e40f815702d105be1a485c282d301940dc8823028e20bc0a1882100ce01944028195031e064c412882904f609840b8816902de1c3c3648709082a045c2ef85dd0abe18bc0f386f515f607f20abc075059620fc4af818f03262094414801f006616dc304849f105e055c457883d042620aa252c30f12d10b2e03281b91402063c4148825042a2b5c5008829042a01940dc818f104a06fc0ab86a3107a0d5424d88328427019c02f8065092e2694121851703820a0c4ca41578b3e055c41f8075105e04b40338065100624d4412801f139606e45008033090e12942538187105216bc49889051066084c5be85f713820d4c41a883b0596053c2698a811041167e0ab883f00ca20ac244c82f0542083403a8907104a007c11981df03c220a40c988ad03820764419848709ca270441a415780ea20bc032815710561a6c303890712622564412415780ea055c410814f133620ec1ab89350d4620920cbc1f30481055e4cd812d02ae20cc24483550b3d055e0ac80c301c6055c4cd80670a06200c4af8015032e063c0c9882505da12a4351890506a22d8c41a499b80ca0854414819303711b1e0358a19040e08ac1108829104e20ac0c686c7036e17d4313899b09ae2c8441a4b9784320d0c2844b938022)) (q (ReplayFast.packedGroup 6 0xcbc41a400b800e01a4050809f0026200c005882703b220cc13482ec83b3002c413807706aa20b40978003002206f424385d8835f1a6c417415d80760bbc172400b80ee000c009800b002205741a583550b1220dc419848712da0bcc1778831107a254c34585b70c121a2411a81af0979057603b812f000618fc0038069002605744198b0b12d5057617682e5090e04e617785be825f001c0348061013a2084050809f0006004c0298059027604bc09c883b104620bc4658a27045620fc415882702ba20cc52c88d705de2e041c3883682bb001440186c7107a124417640078142027c0098005100617e4413800700d601b40ec883f04da20d411d88330642208c04385c51056057417682e505de153c248883c82bb0014003806b0642208c03f81d9107e1714415834b00da057441785f9104e0b9c0fb432183b220fc21c809d104204bc173826d106a076441f8005000e01ac03685f9104e000c04680130022017432d85d50cea2a84285882909a6127a173c23b106609b441a848713e108ee0ec883f000a001c035806d0bf2209c04e88210006123c1aa823a84db076441f8005000e01ac03685f9104e0274410800306a209b4419848f04770b9c411812f04750b9e036844d00fd09b60ec883f06a20014003806b00da057441785f9104e027441080a1013e000c009880305da0b94243853d05de14c42348a490a1204bc34988230bde17140db826d105508ee58585a283b30014003806b00da057441785f9104e027441080a1013e000c04680130022200c2bd857f0a6220ec09d81d9106a0d3c1f9805d0b9217543268a7d04be08ec0ee88291542121c28b423b89a611a432841d989c217c2003c5f9104e07640038829013a208405082e710660d9c1b083691076102c41a883f02760fcc26b823b0e650b9e17388370bf2209c0ec800710520d0c04e882100060c8441f836b06ca20ec41a813b07e60b0c2e04321831a0d0c04e882100062a0c24785f51542190c09d869910760b0c1b1883485cf076400388290686018c0ae882f0bf2209c04e882100060d6c2f1835d106620fc41d848f02762a820ecc079106e0d6c1ae8833107601d441180cd077620e2003c653068617e4413809d1042000c02e865b0c7e17242ea890f124e19340ec883f05ce0d841ac8833106e123c003869885cf02744108003068617e4413805d0baa172432681d9107e18fc493808d002220d411d81dd04be29f441d83671066123c1618b0b05b908ee41a883f0686000c2e4864d0cb619d4269823b07e620ec1b38833091e141211dc343063d07661a1808d00220da41b58365106620ec41a83f314fa0b0c11d415d813a208404f8003011a0044145813902ba0dd417385d503b20d0c1b4836b06ca1724419883b106a19341f98a7d05860984210832083b30b9c2ea815d06ea0274410828b0bf2209c050809f0022200c1f88487093a20cc1fa81d910510fd609c8003011a004c0c682611542248c077834d0bda0fbc41a8929065e134c0e641d98a1a07621f8c2e70baa05741ba809d104204e414585f9104e028404f808d00260044254864907e220d427281d9119a20a41f78b3c87e3004c0ae864906ea02744108003027217e4413809f014212a432d85ff05ce1754145808d0022200c27181d9105215e40c68261128e14c41fa80ef08b213cc1f844e39006134c2bc853109c615da324c15d06ea02744108003027217e44138013013e028425485c90c9a0b9c2ea828b011a004441d8649106a0fcc53e826110520764269865186420b0c2da4649904213942f8c405065d139626984e50aef15dc41444a9895220ec1a985b595b620ca254c80315b620cc324834d10690b9e009809f014205742da809d104204e400185f9104e0dd402e8005068601ac254883b0be20a2c008880305ce20cc1a688350c92121c491882909ca0762324c5170c8313842bc853085cf200c17344a990060d4c41982e7893a2e141734375800a01b403c806b06be20da0aec09d104204e414585f9104e027c001808d0022001441f837500da01e4035883706b60d741ac8833107620d424783f3077620e40ae86950c92278c4b0842189a60764414415d80f220dc1ae883b06b220d41f980570baa19cc076842102ba03344114375907e0dd404e8821000604e42fc88270b121724326865b0cea004c320883b0952123c2458833107a27c41798835106e0fcc55788308953000c4f184d3095119062c48013133a20cc41685f9104e123c04e8821000604e42ecc63f1262249c574891c8b130d541a88b8c86eb14f41ba44a9813a208409c828b0bf2209c04f800300220764414843915410dd641f809d104204e414585f9104e028404f8003011a004c00888030a6211a40ec8829031a09841ba81cd09ae20d421c805d0baa03bc1f788cd0b1110e6009800506960d5441b883315fe25b21bac003011a17f449485d512a203bc1aa835107de20cc46a883483b3077454381d884d31284254853084770c8412f8b828007081c00881b9000501560098b9480070154103808d0026002c4138219042e082c108883f105e20ac4148187106e10e451388230476097c5b8827104d220840018ab5104a15fc28b801f107610f41ba839d065e20d44ac87af14f90dd602d8803093a20cc17a83748007209c10b882f0432) (ReplayFast.packedGroup 6 0x20d41b180ee80cf002c41f800500bb019c4bf806b1052017449189150b5e12fa033c219000a01a41a1806702d220cc4c6836706c220dc41d8835060a2cd4313813b02820634410882f105209c450f8189104905a617c8a8880cf09b4033400b800a088c0358005001620dc1b2883506d220cc4b786430b720c1403c803a82bb24d44124139802e0b14418883505f6270a097c21d032d03ee41988270006001446b883f06d603be5c3883a818b08c441f836b107601e41a1818f0326209441482090c7603ea061c82b00ee0da41b0883f106a06ec0c78193104a1abc41440a7802a05a2052c0a5106227c401085e9106902961778305107a126c2e540a380ee24c401d40a188c6120a008c0a5014220ac41e882d014603bc413820b00ee030c24384951066031441c801115120bc44184011802220ec00380a6818b20f424a8833090e0294050882b105a028c07788270416208c03b80c5007624fc2db80110c1208dc41d82a104d1030e050882b107a20b4051882300ee04bc3538839007616dc30480c3061620cc34d882f0afe0eec41d40c3899e096c06c871901860a8435a824e825f0bbc06284cf0a9220e2077c0611515029641e882d06be029441c830f0a920e1c2678447092a20ec41980cf8782029e067881e814b20f441680a11056028c411807706be0014062803b0b6e1824035822f035d028e0978839010e01dc1af80a501de20a42d785f7014e209c11680a2825f021c1af84a481df00ec062c2ff1061029e00289151246121c065881f04aa20bc11782ab0a2e134c3f540a5800a1f12051c005092e076c5178517105220942698a0c8143200c1118075905a02244d682af0a020902033c077105601e441b800500ba263441980751046207c1df883901aa20b202fc2b11045017603a882316e6207c03b882b043e02844134057820a208202ac2f91415014e0028afe80230d4c419830b00bd002e044843a800f001400382231311001e411882b0596209c2bf882f0542001c02b805b0912241c41e8825092e08cc0e08b74800f08b411785c3104d000e4018013001620cc029882101460294001834306aa0d4c1a6883f107620d41ff8641065d000e02e883b000601e403b8067106e20ac034823a8007001c40f80c500aa209c053882f001620cc02e883b01de015441380531042000c0088aa1121a20a40c48271048a281c4128a1f03be0a7c485882a81df123c5c440a7800e207c52180558bf2015410f882b00ee001c40f822b105e04f42e3409f86c62322033c00500da01e4035835d106d0176003881f0016019a029c05d107e014c4138007103e002c41983c1059620ea02ec053104e001c40f8137001620cc001848f06aa027c12a805d105d028611085c2813f002c4198007103e001404f806d00f201ac41b835d1659027e005883306aa014c4138007103e04dc001865b121e2a0c046c0011231014e0298055802206f2029c011122e121c4178053107a124c24b800b106620fc1aa8007103e04dc001808d0026004404f882b00ee06e450089510cb601a441485d10cea098407783ef142a0cbc0504053800e002c07184b500a608b42fc40538f6214b4255852b014d002e0978487000e207c001801300aa209c12a882f105a002c029813f026204dc41d882310420d9c1558a07105206340db89150b5e0572005c055104e004c003881f04aa20bc001812f090e002c02e8005105a04e441582a9131a20dc03c8aa1105224342df818905de209411e82e48273002c09784870006004c03b819506d204e4172419580ee002c0978487000e207c12a882f03ee20fa02ec221044e20ac4148077154101560058007103e004449e8a01037220ac414822b00ee20bc09e805d14620a343048a328017015402b800a80ab001c40f8195106e0d2c1a4883f10760154173c82705970954134c57f105d06560098343000e207c172830910720ef441d823b105606540a480d8832b16dc30485af122a015c1a1812f000a01ac1348827094e08ac0ed883f105e20a40ca828d00b909a60978487000e207c0028255124620bc50c88288477001c40f8005047504be009812f05d908ee4cf8089105e25ec52141d980f20dda097c35b106e01e4003881f06860d9c41d813f0006054a04ec30b097e20f202ac34b00aa20fa02ec05d10560274413809f843e17e204ec00716610176003881f1486017441080a5014600444018269013a01a40dd409d9006017441080a3014a09a411d405d811a001c40f813d00ba03bc1f7809f013a290a04fc36706c220ec1f98834813b000c003881f027a070c04e8a310cea004c04f883f0476121c2508a1701430b2c41a409d80260d0c04e809f894e0bb204ec343107e0d4447f883480bb001c40f813d0006174c2ea893100ba002e1a1801302b9001e009800b107e02742da8007001620fc111882b045e20bc03b8003105a2ba4065803b0b66208a04ec007001620fc1168827045220a40c68223105601dc117882f00d2027441080a1013e000c4018487093a20cc1fa85d7036d002e003800b1056087410f8829104e07642f6812f090e248a097c1d9025e000c2c4895104db20b403a84768477004c17641d9813a2084003800b10560884417821d1052098410f8827031a04bc0348003011a004c49485d1039a03bc26984d707de)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc0058015104e01dc002834300622cc44178a19105200e441b805100aa20fc1a88831106a00844f98033061616bc41e89150916248a01cc039107600544138031166220bc1a588cb107d015600280191066014441f8351106a0d0c0058015104e01dc0188b31105e286441484871246233c48a85af0139014601c883b002a209c0188b31119620ba01cc015104e00c4598882f000a0d241ab834f106e20fc41a822f123d00c60018005018d00660018005003201640184019802a209c00c88370072002c105805100ee2a2417b883905de2d1441180cd103e04fc463883a80a3000c0028031818e00c201cc48f091a004441f4031803220dc0058015104e082c03b881f105a00c42438039107e00440b483531076001c1df80d5107100e60058015104e207c00c8837041601dc52c82ef05ee0f0441c883b088e2312018c00b002a209c1058077006220fc2478355006f02344864031803220dc0058015104e082c03b8011091a0be44b88835157a20a4488892280330054413800b11ae20fc16c80fb003220bc1178031006e26ac40f4037827e2e3a018c015104e0d1c17a800b041601dc0284019802a209c1a382f50016082c03b8051027a2cba00ac00b00ee00541168225107e20a401b8837003220cc17a806716aa209200cc019006e20dc00a8225105208b441f8031093620c44f98055106900c600c8037106e20f4182872880330054116883f001600dc41b834b044a20a4115882f040e01dc001800505de019c412818f169620cc018883d003220ec0528487018e207c09e807c8033000c0a0816f0cfe006432781388063126c01880a5107500de00a800b0072081c116883f044a20a4115882f006e0bbc03b80750c0e18cc2834075840e08b441f8225105208ac417803700ee0d541a88357106620d441d830b107a20c44a985af0b6e182434d823710460a7c2258185020e03ac04f8820806f01dc17784d31062008401b85af0b6e182411a869b046e077c0e3882d10460a7c065881f027a19fc1ab883b0896061407a871480cf007c01b85b70c12186a02fc9310ca900e601c883d10620c043944039807225f4419403990620bc401c8015044a20a4005823115861be44124039802a08b441f8355001601dc01ac487137a20c200ac015006a20ca00ac015106e00144c54035802a20dc0028039130e20ea00ac00b0462001400a883d00d600d40618833075a03140dd4035907a0c1401a883305c21ca201ac487060a002c03b83ad107e0d9441a896f0c8616e401d4015801600544198035090e125c5954035802a20cc0058231000a28bc412801f006a16dc3048b770376031403540158936029a005c82b001620f402f8015104e126c562401580ce20dc03c882b00be0054002882d01de25fc03a834306ce0da4412883b107e06245428219121e04bc48640ef905a019c41b80791056017c00a80051052084449185ef121e03bc035834306ce196c41d812f95c629ec40f40ef80f2088c110883f105e157c10d4075825e20aa033c82b000a002c41e805f06b625ec413806712fe20a40c6830b070e004441f8015047e246c0ef80750bda24a41098b3a80eb08fc525882503f220b457e825c80cf002c02f835b002220fc002897f1052085400a8067066220d4418835109ae0afc18e864b0cea142a02fc0150016200c419805f002220fc077813500ea0d5410e882900ce0cc441a883109ae0bc418e863d05b904d615e883081df03bc419883105e220cc005805f10620af4008883f06aa1a94476818d104a052c41440ef9282209a02fc05f106d033e12a8b6680bf017c002897b104e20cc0678157107d033e10c80790899019e40180ce80bf0054419880300be20dc03389a5130a0d9441a896f0c8616e401a801f104a07ec0674067868620cc00a805f106e01e417a8599130601a4401883f1506209c033883506c620ec09a882903ea090c067c2af1059019e1a18833002a017c41b82f500f2260c2cc883f1506209c18c82d706d9017e0348005131200e441d405d804220c201cc003000a2e1a01ac2f516bd005601c8827090e00544c2883f091e20cc01a89f3136e08fa02ac4d706a2008417e82d508de133201ac039104e002c41e8015130a20fc10c830b106e20c401a800512fe20a424389f1106e0d2c03c8835057e015201ac367006220ea00ac039104e121c005883d002a2694120883f040e088424788331062008401a84cd13e613f419f405585fa2b8201ac00b107a0bbc185883700f20d2c2d6803500bd005601c8827090e002c002823900aa20dc02e8067106600544148211006220ec1b3806a806320c442c8166802b000c00281f312fe00c416f8015002d019e02e800b0072209c11c805503ce20ec16c8311019e20b202ec00b0472121c41e84cf00ba20cc0f38b6f16090176005883d090e133c002806b06ce01741b4883e80bb140c58d4055800a004441f848f0bc100e62438ac48017002c24381ef00160014245848d107e20cc11181fe8017002c41f800500720174413403980ce002c41f800512f604ec41982f901de20dc1ac88350586015432185b9126a209400f803881df01e4077815c82770d0c10f8003000a26341718837027600640e880168277087c002898d106e0c1403c895d16bd019e03381ee81df007c00180051382) (ReplayFast.packedGroup 6 0x33405080f0846b275c108410d8a02234a076c77b051a28dc3f682a50126043407685cf0831064e29e806d1091040e29c84250fb62c1409c82971092091c5b5819308f2040a113c3e902ee288a0eec1dd10d6089c2c14233850e013c3fc812906322d32101c285131d076e27c817282031404027820280cf019c14b81db0fc20402114c1d3166e0062112c28104ea1312110c22104e22742110c4f9065a15fc275421b93ca21a42958015865a00544ab8406843310942958525080613841084217850227aa10ac42503720842109c50d100108462128a10841f0a642888582841722ec5b442098a1a29a207fc32d09f2279420388bf073a03fa103c4250b1a114a0ffc4690a1a13a42b18a6883fb229c1d941fb810a2b7203ec08912f5007e00f807c83f3165414285ea83ef0e2c04e41f5815e28fa0f9c595030218020f7c28d0546228a0f3c287009e140410241e58b1a1f92074c40f01d1078e234850d10d907861ca88aa83b71ed4033404180822aac44e419989ce13b4114819883b313f455441d1833e12120e6c12b0ad60d020e5c747074e1cf20e0caf7053906fe3cf841d0f4d06ee0dd8430837b14c400bc39d0736005a0ddc58d0b0506e62c68abb08a6021c22841b79572120a0c6c18d0422072a0d7c27f03a61af20cbc14d04de27e20cac46b08da032a0c9c423080d063e2c187b90b0906262c78293000d061e14386f2830b0ecc2958a0e8307093c47d877a804b083401289210b4d05ce28689be828f0e1433b844281b7097406d4013828e0162007c013001e03020b7c8f504c901be037897882d3105451c41678db6105c20986dc82cb2bac3d2415d8f1602bc36c41578f5213c43d641538dda1f5455287fc819702dc05e8016810f021c06541238142048a022c285008903c623780f0823711bc08d40cf8b26033a0a8c5951561052e234884080db1634036414989ee269a0a0c4170cf104fe2798944827b10cc5bc413b885e2ca209cc595030504de1ff88cc826b08ac0df412f9666294a096c44107ee0dbc18c8338824703d42808a7e820305e415d40678b1e019a07dc8df0a8903be1ee83b4812b0f7453c8095076900ce2ca8285140a00ca075c3df13a503a61c68a4107f202a45bd40cf8a7627d2066c50113a9032e1af800a818b0314035842f10910316216850f15ed030e10281fd04fe21aa053c75d1571029612582c8814714e42a6406780ce1612050c4f914fd027e27b80a0813b155c350408d802a14ac4e8407f8262059203ec131129901e622d851a80ef0e541968409076d01d624b89ca80db14f421485130b01019e2c782b7056a1ee42c1405f85920b9202ec22b1341016e29e858480b3244c2c24057812e040202ac4270d0d014e27c8a9a80a314742f9403b87aa24e201cc4fb03a609fc1014037845a2c5a01ac363144100160028851109a078442740338b2a0a144f34031850a09f407f401989f6074c2764015865a26a2008c2810c6d002e1178a24800f0a1415c4005800a22140f28878800b07a40f18876800705340914001800a209c018881f0002002c0018935104a0d145c54003800a209c000805b001601b44158209000620a44198035038100164168031000a000410b882f041620ac154800704ba152406c4007800a208c000820b1056085c41782a9043220fc0c38837107a0c142bf857504ba20ec2bd81730a9610f439340058002002c042882b041a20bc107883f0062207c5c8800380020824414820f107e082c45688268003002c000814900020014005808b000620d4003883300c2014c46740038062207c1a8834f000500160008031103e002c0308005011218d441b883f06920044173883a8023001c4198349069620ec41f84a70149001e018881f00160d1c1aa8353106e01fc001c83f000e20ea000c031103e005401c800b002a00642d785f70062207c09b8821002200044138033105601b40308003000a00ec4148037121100ee5148179140d00de0c586c0802b0004413800b00da005448c4001800200642dc8657001600c440f8131104601fc0ec800b0062207c0988823025a01fa00cc00b0062207c0988823003201fa000c00b00da018c33f863f123216bc2f78001007606dc17782db090e0bac41940338062207c0058085104604c4036805d123100660368150802300c440f882f1486004400ac01f104a063c005806103710046018881f105e04f4005806d1231002e00c88330066002c1b388591075002e00c88330016005441380330062207c09e882f000a2864414820b00ee00442d785b7122a1824491823516b2121c0ef88250d720bb2008c0110b6220da019c011106e00cc0058015104e082c03b8152802300cc0058015104e082c03b80370022014402f863e80a300dc00c883306b60014035822f0b3d00de02880191066016401b40398262208a01bc039106a20fc00c883306b60014028803700aa286441484d7002a209c0c680330016082c00189230bda24a432281cd04be0c7c1f780e900ad00de01b80191066014402cc48710b900de019800b002a209c1058077006d01564178141026620ec463882280a320fc00c88330066002c00a882704160bbc18580a3107a1a4c245850880730054002883f007220bc4138003019d00e600c8833058a0d6c01980050d8e0bcc41e40338032)) (q (ReplayFast.packedGroup 6 0x1504355868106a905960bb893681b705dc1f380db141204942b2860082af02a4495411b89fa212a04eca0901b1024604882c50aa6032c29f809d07da046c0ab875309e60d820abc53f050e013c1a9812914121a5a08dc0cb0122154c3ce803b09de0e2c1a8828705a5027604e80cb01220b142a086a90aa6046c3cc838b09861e8c22f85a4823702740658091058a1504358867d0d56154c26183530f3a00ec08d84f3062203d40fb874882372a5c49b836f02b21dc204ec09102ae032c16285410d561a3434087990f4205941c5845d08f602740cf8787062e046a0abc091058a055a169c04f0695055e065855305a61e6c0ab803a85a71504355868d0c1a154c278834d00760d3a048c09116ba1e5a048c09101760acc160c19f14890246065802984be1ea2004c5430d561834127892d004e154c278845d1436068c01488430d4202ac16080090c720f441694029804e150c355855308ba286c0d186a101220b042d0802886d7093438181ef0e250d8e0cf80a905650d8638e803b0e3507ee49b81e703f604021adc52715750d5e20a893886ab1c7c37b847a86a313cc3ad431d89e215143548553063a27221a7c79b14aa1d421a6c4f10eaa11740cf831684fb163413e41038416040a0cbc529032d08a613f8228825b1034096434b88262c0a1a4c553139d00ee209803a868f16442a543438aae234218bc101078e1fe212fc5470d5618342a9845d04bd0b9e0a68406832f14bc0cb89cc85930b9c18b88a905910c7622e8a1b0746169218bc0f505cd0bb63ea88430dd90b2617684130f3a1f643b581c70f150a6e14d829900d5004e0098aba848b05f43ca809703ad07463d482450fa9058e1c5809d0d55032e0e880cb062e0b2439c87430aa60c74277855d0f02058c5ae8287009e1f5445485450716276218ecb5d0e7222a418e8730862f032c0bb82c905c7163430041d181960b245ae84b505b60744522422b884a01b42c68af90a2a29ba0b1c4f10e85032e25a822b01960b240b183db062d08ae39886d1015e0b6c52941d98a7a0852065c1d90456032c16541d985920b9c1a681d884570b2416582e306960b241a189c914a623a405485e482c70b241bf822b068e058c25a834d06aa29143bc819f034a12143f8422b85920dfc11543458dde12dc376422b84560f141a384b5068a13f44fd434584560d241a2422b86920d1c0b1822b019713f4065422b8f0208ac25b89c90aa61fea1a4c1630592130c3c0834706920f144fb88e9069d0d260b182c909861e041a3838106f214f41b783490b1e1ed442487cf15fe10bc47489c8869f27241e2851911f10d361e289f706a10d2e1a581d8867f1f3415c416385920dfc0b142e3879e1ce20b1c2cb0a6e04340b1422b96c21ffa0ecca5307c214620e0c35d06be07020b1c2c9096a0d1c0ec816309fe23020b1c2c9149a16341ed84b50a7a058c215837d0a2a1f3c115833f0a56293a0ecc347096a14041a6848503b20b8c4fd434d868e0dbc1a78349078a27dc1a68351879e1ba420887e286930d242a2855b0d5618341a883550fea11745b24355881a10543728a9906a702a452943518fe21ea41d586ec869f15640ab834f078a0d2c1d9847108ea0e24548434f8aba15642a286ab0d62183433e8b51069e11c44ee434f8fe2227c3764345868a12dc1a5434d86960d342a983cf0fe90d361e283cf0fea23e435b80a9071e27bc3f1434b879e1fc21a4c9c90a8a154c35887ad0fea1bc433e889e868f0b241bf82ca868b0f3c3f9434388ea291219fc4af09b212b20fbc45f03ed0c861e58b2685f30c8455282f8865f1c7c25b872086431b4c5a0431f85c210c217cc7d10ece13cc3e942ad8dc60ab43e542e785ce1b2c39642c985f20b2218ec41313910c463d584f30ead0c2e3eb87f3162a1bba17cc2f90e510c262808636832f10940cb42fb8ff61df43c881c70f51065e0cb8aba85f312d417c8461159d0be625d873c85230f642a286b30c621ac433e88fd02be10541478291129e11141b983710c050bde18282f911110bce29a84fd132d09d613a80f3084a0162176c0f50fea1e9c3bc81c70f1d0b9e20b84130d99071e0e388f2848b15145528a4514a61acc376819f0152091209ec13d163a103c3b7418f831e10a40b142e3833e12c216fc59511790b7627f849885b70f2c39842cb85961cc216bc73908261cc216ac8a50e090b2e39c8b150da10b2639484b90e810b0e1f082c2858b0f3c1e58798858712d44fd40cb896a11940ec847f08ce032a0cdc19b09d50afe1cb80cb07710af61ad805e81f7103407d420d841a180a15bc17f0015063e1f3858d04fa0df40c742b5882e27820b1c58d02c50ac61b58ab2855b1b8c20b86e6855711cc49d42a387961eda122c63104890a862ca817d000d00ce0be803302a109f62158ad081f70f3c07d41b9838e136a0c7ca7500d5058e0dc85808263163c156818e8117022c3da4021826200840b142758eca04142158aba84e304140eb426d885210ac14a84de84d30cb451e4261849a093c0cf80a90489097e5a889dc84ab162c448424b8a7206e458d4245926e299c0f34101850e0402001c78300b2000c2c2423f8496017a041ca6f02da01ac041812a847b02ec356423782a208dc21589888417109410540fb883a03ea11dc42513c908de2c683cc8143) (ReplayFast.packedGroup 6 0x1aac30680e0818b163c1418501065a1b143fb851d0a3e012427681cf0189086e52f870480330cb400c82290a56086a168c2d1081a104437442d18fc6105437242cb83e61ca2151c2d10545088625b8b230efd03b623580ec80cf0a0c033421b8442086a156c2850b1e0ab42c1896312ee14744cb885e83cb14340f2405595820152164c2f110f90ab60ba800684e316342c089b908a909160be824504e105163b587c90dad038639887c90da101be4a4806e81bb038406e8145018d0a8e1eb83ae817b02f43a140ab862a02aa0ffc24703fe271422b42918e52072c268804081571ca444989af01561ca2147c35f06ba161a13cc5110a1e01aa131c26314ba0d2213ac70b01d21c320aac53d14d2160c2558155063d09ce35f885684bf163c14a87ce834f069c0044259865a2744203852b0ae6014a07dc15f01f5059e103816704290866212858d0f660354228408b8b1e022c15c4149896a052406541a78b1a1434538820903ca073c0d3416582ca052a0ffc2470679058e0e9816283f71f6c28b40db81b61ca20e8c78f0ef61e9a0c7c3e7031d07261b28580838f13b427385111439069e215829c831722dc0d98582830b10bc34340278796009a0b3c527136627320b2c4690a1a14f445a81ff09d201745b6408d8ef602344514015884a086411d801506b5055e29e8156811b070c071808c82c709e40a9805680ab0154035415788d2285445a84ac82a709cc0a68278824301c422383310805044e4ed8482821f2a8c3ee410b89f20d02084c5550aae1e32076c32b1351036e264802c8157036c18380aa80032114178810f000203b4085885a81db2184178886281b702ac17f8303113102f6278873c816f011c1c340ab81560bf418088a08083226c020889281671ed419f40ab91360c1444b409381261c0c22f870081271c1c37a86fb02c61502020c2fd12da228201fc847008100b617b888d05ea222a015c2b3141e02dc05e89da801300ac00480cb005a24b4495819f01520acc577402d801200b401f802b01961c8c2a186ab0d66183430f863101260daa01fc03f001200b406585430d56183435986310c3e0dac391403f801200b406585430d56183407a803f0156002436740ab8f921cba01fc0cb125602a401585430d5618340ab824c805700ac06585430d5618340168009125602a4055803f01661bac3e486ad0fa502ce065892b0152150c355860d14be1b543e486ad0ed100fe01f80f10e7502ae004802d005600fc065892b015203d43fd80cb14be1ddc36a8b150ed22d6c148875e807f032c2a186ab0c1a187c359863106d500b6004802d01961c8c4958aef019624ac0548b5b0d9e1ab40ef872905221fd2016c0cb024200ae00487ac805302a40cf81fa8037006c01f401d8b1a09d2004c01d0012032c496819f078a061416d402787a21eea00ec01d004e1cc455286d0803b00b400484fd004e00a406585430d5618342a9892d049e067c00e802b074a277422c84828057032c2a186ab0c1a1acc31882610056024e14082f2803b14fc01680290196150c355860d049e02a40bb81070012009c2378109003a1c2a016c02d004e0b2a016c0270052032c2a186b30c621aac306826101ea0b24015c553139213cc2b8874f071623cc26a89dc804f002406585430d5618344968363049d007649685430d56183412780270d52185c30f81c7051a1dec47982590126062c0d385cd01650026065802d003a150c355860d0a7e00241278321015200ac06d83cb0a861aac2a98ab705d900ae1e882a2803b00b4014801d02ca10cc065853f02a6150c355860d049e24b401386b30c621a3430f855309e21174015813f03460c744e489dd01561044089839101da29cc2ce828f0bf6191c0e484db0636271a0b2c107005a032c015816503a21e020b2c01d0052032c2a186ab0c1a093c0548107005605dc01686b30c62154c4e482610faa103c17d8a8f0fcd0426140812500e72824586401d80e600b401480cb0aa6007415689c903a20be200ec92d0a861aac306824f004e154c22e802b034605944ee80ab02260e444a785970b5e0072039c02900e6032c2a186b30c621aac306826101ea0422039c107019600ae3aa80730056150c355845d0c1a154c12781a313ba0c741c8839312b500b60b383c5019600b20b3c1670196154c188878104be0b4c12f831101ea0bea12fc0cb04bd0b4e16987f0862300a406585430d56183412780a904be077c2a9812116b61ca41888ad305222b52188c5430d56183412780a913920b4c373841115321f7a169c3570dd904862a186ab0c1a1acc318826082131c440e386fe81230a343bd81090f7d00a604880cb0052048215fc42515f100a6014816781960f7c016c519125500a60168091019600a409087970a821aac306824f06c609320abc19f056500a6048802d01961e5c2a086ab0052055a016c091019600b4090c5430d56183437087c90f3900b604881670a7e0f844fb84fd16b60ecc1cb82bf04ba2c244ba802d02422b920b3c0cb0a861aac0ab80cb0a861aac3068b0116b5055e0b3815702cb154c58741578f421e6c58a86de8123032c048816505a608f40ab83fb0a821aac27e860d0aa60e2c3508459169d055e29f815701b50b4e11e879c82cb032c04881570a7e036c0b281f787a21ca20b2c15702ca))) (q (q (ReplayFast.packedGroup 6 0x28d4429405380ee028401d4029948a00a4529403b8a7e006c12e807708de06b401d88a916ba1ca426883d90dfa21fa01dc46f035a006c29f825d001201dc2a386ab017e00ec5ae84d1103621fc39b8691081a014c592403b8036002427c807f065a05cc00d853f0a8e1aac05f861f08de097400480770996206c49d807b007501fe05f8093012e1ca403f80b4817f13d4382407f8036002427c809300360024234853f04ba272429e850d14ca205c500807e816b151c355846f003614fc12e84cb1036295c38240a58d6618c4355860d04c20b12029c53709f20e54134832d017e27444f280f70946014c2bc81988143013c0ef810704e6023405040978a8e1aac30e8093012e13d43b982a30ed5025e52f80e0811b0354069893680f713e41408097163203ea01dca5f00361dd42ad800909a601dc083808d007601ec3a6408d80360024046874a814301bc42a409781f20962049ca5f0279022e1c0890280ff12cc18684ac8037006c25d82cb00ee05d403f8ac9126e02a44548a5280ff01dc00d806989761ca45ae88a900cf2c8c38240638a4e2b0200fc4f900d20c9c00f819a80a310b43de401f89f20c9c1af8338803701dc00d8ac900ee05d400f4035806a072200fc077003614dc2c780a1050a014415c8963003d014603b801b0b1e14dc0508297003f0a1405d81250f0a0eda00dc077050a01442c7801f0a02043457385230042006c0ba8501050a163c573810d0a46008447288c3009e24dc0eb809700c6043c15c40638eca014c2bf89e48043163c14282930ade09245b482b10b05006e142858f0a022b9c010813100350086531809103cd006e142858f0a022b9c086804f0a7e11bc49b81d7012e22a400d8765004220640338133099500861548144803f01dc0ba807700a203d414a8297052611bc0d6814b0a7e0a142c7808b0ada024c57388e5053e041c4548a09003e04ac02387b500fe0704010401f8576034c00f402181b211bc1f682ef00c60ce40108323026e2c5c53484ca81270a142c782bb020e1f0c06488a9003f0a7c00f408b8a7e01dc142858f02960aec07a8293052e0a54028846f0ace13e408e812b03ae02d406981051152024c29e813301162bfc39484d1052202944494133885a144c534411d80a203d41498077008e0a1427c83370f6a04cc504811d066a0364099853f078a0fb40a8831305c2024a0a8c3c50a8e1aac29f83ed01c60a2c03b846f09960c34194841b085a19ac30e88eb04e904ce03b81330249053e0448902829701dc14280f5136a011c0a540f58b1e014403b82850572053c02381510482097c454809394be01dc07a853f012505462c784f911ca1db20a7c077050a052e028812b026702a44548900821f2b9c2c28583029e088c4c489de803724dc02781df053e041c00d84d105de04bc08781330a020abc0a2ca6303ce06440d841339296214a097c30f152d043e4a588068037043c439888700362152087c0d310ea223c42b801b8266006a00fc80b1026007c40740b981722dfa084c0470fed03ee19684c481e30cb4079840680a301dc078804f0a02014407680fb088e0d02078c0770a7e11bc08480f101661094214842b048a011c3da806b0542097c11184cb03e60ab439482eb066e00fa084c595050a13e436288bf0a3a08ec07d8429085604241c1890282131ed413c82ac816705f42ca828508f204e40c9837b016503ee23c813906f62122076c0ed047208da076c17d02a20a84103818904d90086408881d00422032048c19103b901fe27c8279157d01de03f846f00ee0244004853f01da084c52840ed80ee002403f809101f612d427c80ed14ca28040a540ed896e11bc1a2877f01da1fa207dc4f9002a0cb400c8173043608841e289f681db15542088b42812301fc25d8729096a01dc00484f9012229940b981650296296c0e1832d034e06d416c80ed021203ec451861904ad03ee3c680fb0f1d042636c86e9079e23ca076c79f037e1e9c1c783cf0785024625b853f08de0cbc1a2879301221fa40738183015202bc5ad810e8123005445c815680ff01dc004807f125a067c02685430d56183449580a914be02440a28b5b0e520f4454c87730aaa10441c782ab13b9024652f892d033e013436b407f8a861aac30f807f125624b452f807701da042404886a108e6116c49d841105a21dcc0d387e8812304bc048838f0f1904be1c7879e81db150c358867d0d56187c496892b00fe01dc004801501da054c048815d0f1e0e541e7812e82a71e240b487a681db002400a861f0ab211cc350838913ca274420d80e303a21c941e7844280ff01dc00484d30a86297c49686ab0346187c076407b8a861aa430b86ab0c3e0a3412b88a30b561efc2d4818d00f617f42f3807e81db1b8436c88a3051a1efc30285a8809b13e413f81d30072013402480ed16e207540a9829b04f20c9c27540e18a8e1aac4f689390aaa1d8a03bc0e1019612ec25a807705061ca40f9858f0612055c286846900a605520abc4b7061501de07080cb09f2163c0f081cf0a6e29ac03b82d102ad073e23784b5019612ec394858f0a7e086c52881558a1a11a40aa4157896a032c0848157039d086e06584f9065a22a40b9822083c312ec16541578a1a055a0e7c4b716861dfa02bc1e100ae1f02070c21b01c214dc08640e18a86) (ReplayFast.packedGroup 6 0x9c212858d0b0a001c14e80fd018e2c32018c4251636003c00580270422005629380731399004e212835906be08d2007c013001e0052009c00f00161ecc10384250b1a0dec00985270a3a273409080310b0e053413589fc8063002c3d9842506f6004c293840306622734292851d06fe01c40468207001e026c013858d00a601944fe80cd07be2ae40db80468027001c28b8210801f002c10387b3001e149c28e89cd023e0482007c4250b1a1614013800f029a03e402c400f884a101c0058007065a09c2005c4250b1a002c007817b023227342038527000e00d4010400f884a002c04d80270b1a003c00981670a4e023a007c00b005a109404d858d0062149c2928403139a27c401b8451125e0a642c38abd159627dc2b5800f036e132c055403781a2002a018c00b01a20852016c42507d2092a005c02d004e10942c6800b160a2aec2c3852708062734504814302fe00dc0188a510996220a018cb0504b9002e0bf802d084a1634018800b045e021c2bd836908a2063c1f4821901b500c61088527139a2824212840313e22c6c01680270062113c34b40318b1a11441f38729099200fa016c027084a163401684070806050c293858500b209ac523402d804e10940188b1b042227c429389cd14121634016403186ca00c428b817f02e209e2018c027084a16343ed80070a4e27c44e68a09005b097444a845107ce1ca4267802c804f060402584250b1a009c2c381390f69009e212813900a21ecc0258027084a082c2c681930f6a212458282b90a4e2734071804100ca1444018837f099e1d74242804f00ab006c39e4041884a012c0c9804100a7005428b40518f66009c111899080831ecc212858d00a20a8455d8587044602240204051850a1ecc103804b084a163414b87b5052a020c0448054809706041bd87b2804f009c028858d0506109410580ed08f203cc025829500a6020c3f0805581a607e2029c0630381009e105802702190146141858d11622732025c58d05420a3c3f040478012097405b80930e55011619b81268083149c02a403b878a0f2446c8728805314d416e401781221d1a002c005002d0086003816c802f00243a34007884a08441178aba800b05d42c78007004200a445f8051117a0a144ff8075002e062415c80a103661ed4045804703961344404800500dd005e142858f15ce053c2c782410f6a0f92003c0750b1e159c28084f9016a011409185270a5614bc0c581ad000e258c4bb803b0a4e04c410f807c800f0184280807509f201142c78567016a048c0d6852703160e541cd8285000e05d415c82bb03ae04ac14b829500a62bfc0698729039613440d58040800f149c2c780470096005c0ce807f0b0a160c003842f085a08b44e2407f8b1e1ed4099813480c3163c030825f026601fc040817902d601aa040c28501b901fe03f858f00c204cc12f80450a0213e42b380b50246149c4b1813100fb01f404085bb00a6073203fc58f008a140427c8567016a048c03a81ad0a4e062c297852b00750186022850109f2163c2b380b5024601d40d68527031614bc29580970077067401d81bc80a729dc200833a808b01d428084f9016a163c2b380c5008a239c071828502f2011c09580a900c206b403f818509de03842018b1b160a0c6419885030516014c38186ff0dea0ea451d826480a703d438787130e2206940298a6c81eb0994310862311de1a3c12881a509ba1cea070c2850b1e0ffc19d898901bb096c15d407f81ba1c1c3a28717016e01fc13340dd819624aa027c7070e8a1c5c05b8760808b01440c2806b0b1e1ed43e7804f008903163418122808b01d4022809180461cf2027c0510f6a01d447b81030192140c39e85010e0a069412686110d1e1c540dc86c2808b13e4280807514a21c1c3a2813f0e7d00a62c7810103ce14043fc8a97008a230c10e8185123d008603a82850b1e06b402785010ff20314461802915ce0c940c280210fc2024410040c98a66162c09140a18b1e13e419681090142239445f84e709da15f456640b987922a4a042ca19159a06ea034c38d015e2bca024c53500d1009e00a84250a02163429085690a3a10141088585029a08bc013824700922b643d98085040102de59c873e80eb0a1429a858f132500ce12d83e90065017603a805c816b109405940a5847e0b92050c0f101fd023e22489250809017e02f82bd011d017647b805d1635025e09a89cb11ed024e164887a811f0d9c22a408d83f62c6a03fc8fb04a101ee299825480e3172c4f882e9058e100a034c4f705bd019e0cf809e8087010c3a1405380a610dc21a886e80a721c421f888080870e2c1e4868480770a140ba80b8803f1fdc00f80b711c100a62918890804f2b04035402380520f14011801b00ee14fc01380bb01d60e6412e80dc804f008c01d837f004e00a201dc077004607c4014c01b001213e403b8067050e008c0148815132d00a603b8067009e0a1c011801b001213e429f846f07ce023403d810b074e20640384023803601dc01184bb0e52010c01d8028808701dc034802280772d74454402380ee006c083853f08de097401d81df050e013c02983a101762d740948a0909a2219c42a88650046023c2de804280a701dc01d801b00a602942a1405380ee00ec29f801b04ba11bc029807b809e077c268812f05de)) (q (ReplayFast.packedGroup 6 0x105400180a900222bd438a401180021ce400786d1000602a420a80110e86154c47c4011801e1b4400180a900021ce4392815f082a27a408b803d022a038c008870504fe074c01c8277033e1a7a008c003001e1c9401e80010e721b440af8415015207b42aa87f70e69003e0008739000602a405d8a3f0e6100165808003800a1d1c00183e30771001600180230e7a0acc0cf81491259000e00080030e8e22a40028009148a067c011800b813e1cf2002c7310002000c3a38739162a1b4400d80750e79000e0018731000223c439e80050da2003c00082d700f602fc5a9834280071cc40008739000607d436840078da21cc4002c0af000228fc39c400380061c94142817504b60012001c73100021ce429982d7000e1cd400586d1000605640ad8161151e1c542c58011033e000439c87310e52162c29c8a3f016202b416b800b0da201ec3828b5303421cf427e84810e82004c312862f03dd004e382873100021ce41e982d70cba199c46d80b9059e107c04f84830b361d0c16a8459038a098a008c71500020b5c1a184ef0ada0a1c00f82d48007000439c87310e520f4c001860f05162c1420d8a95151a0932007c0c90e29000e3988729000e1cd4000873905ae002c36883d3033e000c315862f0c3a19f446e8a950ee21cf420d836f09fa158423e81128007000439c82a505160a9c29982d70e62162c582800308361c5454a85570cfa1aec27781eb0ada0a1c382400b82be02bc501865f0c62177c30a82a7054a2bc40128252800f000439c87310e520f4c20e80070c2618bc00786d102be02bc0a08147054e0a94129837306e20394005820c801f000416b85550e52001c35d84ef00021ce43988729083a0e2c1e982d7001e18a43a08a610e7a237405f86590cd208ca007c6630cca19ac33d812c800f000439c8731083a0e2c1e982d70cba19bc33e88dd0e7a13f4096400581ae0492000c00500021d1c004800700ee1cf427b86d1056a1cc4015819f125a291416181f6801b026455c40018a72003c38a83e900021cd400680e300261cc413e824b012a10a400883e90496106c0008735071e2a7c00386d10822155430586150cd2169459f8319002a130439e845d03b61d0a00ac3e9049610a413e80010e6a0e3c29c800f0e2a16442aa874100f2117c39e874309ee083c0ff40138aaa001c36887c900d202bc309865d153a00ec1e4873d0e52116c1cf8740801b000439a838f001e1c541f480070da2104400987310f92182c334800d07f1004e1c7853907d209f41258057012a106c21483f90cda23bc008c24f015203bc06c852f02fe01ac042829904f5003e1f480070da2000439a8411000a1c94073828d071e05bc006c41b0495001e003817705c5001e00087350e5200343a380070e62103c1eb85450d56183430e88dd0e7a2c4408d4007801a1d1c39480010e6a16341c783d10a8a1aac354860d000e13f400b400780221c540038016801b1f1c0bb800504ba14cc0078997001a1834127822707d202a404e8044801f003430f860d000a1c9414382810e0a1c5452a8aa7049a1cf40338742801b001412e80010e6a14e42998663068e05dc3f784b5083610a4006823d00ba1cc420782e30e52029405c87410982078c007400d82ee163430080010e6a0014006852f01d61cc4207825d0a660a044cb87ef083614e41a384b5044e05dc3318729008a02e4137874109820794007c0430e790036140800504ba1fbc21582270a7216341248246800b16540c0800504b60fa406f8452800b1d1c0028731001a00ac02a400d83e61ca41e882c0800b00143a3800f0716004c36880af082e1f2412d83e9019e184c30a85510e82197403c83b10e7a0f240064013800a00cc3a34005800a0ad4368400587420b6c00280cb0a821aac30e866b02fa0a14013873501d2106c05940058026003c002874700361cf402483fd0da100162ca82030da21f24305866107d2060406781f308a61d0400287288027004c01484ef0a6a0b7c16a84630da2165453587150aba009c39a80e7071e283c0cf81c7049a0c64563860a80271cf4277801b017e2c1c3a3400f8aaa009c39a400d898e1ca2005c41503d22d1a003c24d1166067c22c8a0e800b106c05c400394fe089419a8216800310942c680070412009c0048007057e1454212858d00b601b400089cd029a002a000c02d004e001400382bf084a163402d806d0a7a14840008003019a22c40c382b70f6601640a6840706660442001c007057e1454212858d00b601b4001813b0017091c00540038a42000c01384250b1a001c02d82bf00da14f414482b70f66016416682e6800314840018197000a00b400382bf0a2a10942c6805b03b214f401380d507ce086402f8247027605342038333059a0a243948001030d000e00280070a7a01b40108a8f0456009c212800d0666000a006c007084a101c002853d00da0084547802708fa0072002c425000e0afc28a858d00b6076406887b3000a003c2034005800e076406887b307be009c212858d0412026c01682bf0a2a0ccc00985210706091c09d82cd0662001455c80c10512003412180c28027001c15f8515084a163402d89cd001f0534123400b856e1eca003c00700160fa410340078062002c3d98013084a001c032851701e2014a003c00b001e009c00a800b001e) (q (ReplayFast.packedGroup 3 0x4c00582d5017a09fc00a8115022e038c01e80050c1a18ac15382a504620a2c1028a87005e06a4004800d03fa0f8c3a34015800602a44f4400b80221564007872500021ce4368815f082a000c054800b032a005438280bf03da1cf408b8a0f15da176a00ac01300021ce400786d10e4a057c20a80030152093c31686130462177458f81ae8017004c0078003002a002c13f8163001a0132005c011001e000c05380bf001500560008739000602a4007873116261d1c2998013002213bc00c80bf0e7a118c0db853907d5004e007872500021ce4368815f000602a438a824f0c1a18ac14682a48023000439c800f0da2) (ReplayFast.packedGroup 1 0x1400180a30001000e3a3800f000602a4495807702921cf2002c00f000d000600786d100021ce420a800301521c940af801109de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18420 : (runProg 6 (evenMask 217) (s18420,get4 s18420 0) p18420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h110 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18420 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5869 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1126,Z2339,Z3531⟩,⟨⟨(R u71 Z363 71),Z7558,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1536 126),Z2608,Z3776⟩,⟨(R Z647 u69 69),(R u4 Z1834 4),(R u126 (R u102 Z2818 102) 126),(R (R Z5068 u20 20) u84 84)⟩,⟨(R u76 Z803 76),(R u102 Z2069 102),(R u127 (R Z3258 u125 125) 127),(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u71 Z1163 71),(R Z2425 u63 63),Z3593⟩,⟨⟨(R u65 Z428 65),Z7844,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1614,Z2655,Z3835⟩,⟨Z689,(R Z1897 u5 5),(R u121 Z2952 121),(R (R Z5122 u20 20) u84 84)⟩,⟨(R u26 Z869 26),Z2136,Z3323,Z5632⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6922 u28 28),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R (R Z1231 u84 84) u120 120),(R Z2475 u64 64),Z3649⟩,⟨(R Z491 u90 90),(R u1 Z1668 1),Z2694,Z3877⟩,⟨(R u7 Z725 7),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R (R Z969 u67 67) u91 91),(R u43 Z2207 43),Z3384,(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7074 u98 98),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1461,(R u121 Z2535 121),Z3716⟩,⟨(R u76 (R Z598 u68 68) 76),Z1797,Z2757,(R (R Z4988 u56 56) u120 120)⟩,⟨Z778,(R u71 Z2016 71),(R u126 Z3200 126),Z5256⟩,⟨Z1077,(R u76 Z2283 76),Z3469,Z5819⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6094,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1132 7),(R (R Z2346 u110 110) u125 125),Z3550⟩,⟨⟨(R u71 Z370 71),(R Z7749 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1547 u90 90),Z2619,Z3799⟩,⟨Z653,Z1849,(R (R Z2850 u56 56) u63 63),(R (R Z5102 u20 20) u84 84)⟩,⟨(R u1 Z814 1),Z2083,(R u127 (R Z3263 u125 125) 127),(R (R Z5518 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6889,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1171 71),(R u127 Z2435 127),Z3614⟩,⟨Z440,Z1637,Z2659,Z3858⟩,⟨(R Z703 u110 110),(R u102 Z1902 102),(R u121 Z2957 121),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z897,Z2149,Z3333,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z6938 u98 98),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u121 Z1280 121),Z2487,Z3666⟩,⟨(R u76 Z575 76),(R u65 Z1701 65),(R Z2713 u120 120),(R (R Z4907 u20 20) u84 84)⟩,⟨(R u71 Z740 71),(R u7 Z1986 7),Z3117,Z5222⟩,⟨(R Z1044 u5 5),(R u43 Z2244 43),Z3390,Z5766⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7297 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1475,(R u121 Z2544 121),Z3733⟩,⟨Z615,(R (R Z1815 u67 67) u107 107),(R Z2767 u125 125),(R (R Z5039 u56 56) u120 120)⟩,⟨(R u76 Z785 76),(R u71 Z2022 71),(R u126 Z3206 126),Z5273⟩,⟨Z1088,(R u76 Z2287 76),Z3493,(R (R Z5829 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6342,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),(R u62 Z2358 62),Z3568⟩,⟨⟨(R u1 Z396 1),(R Z7798 u98 98),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u27 Z1559 27),Z2642,Z3818⟩,⟨Z663,(R (R Z1866 u68 68) u98 98),(R u127 Z2866 127),(R (R Z5109 u20 20) u84 84)⟩,⟨(R u65 Z843 65),(R u57 (R u43 Z2097 43) 57),(R u126 Z3302 126),(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z6893 u98 98),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,Z1182,(R Z2449 u107 107),Z3619⟩,⟨(R u26 Z460 26),Z1649,Z2664,Z3863⟩,⟨(R u7 Z710 7),(R u102 Z1953 102),(R (R u121 Z2964 121) u125 125),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2159 u58 58),Z3352,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6990,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z2501 u110 110),Z3690⟩,⟨(R u76 Z585 76),Z1726,(R (R Z2718 u84 84) u120 120),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u71 Z748 71),(R u7 Z1993 7),Z3123,Z5237⟩,⟨Z1054,(R u43 Z2250 43),Z3443,Z5772⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7408,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1487,Z2561,Z3742⟩,⟨Z628,(R u4 Z1822 4),(R u62 Z2777 62),(R (R Z5051 u56 56) u120 120)⟩,⟨(R u76 Z791 76),Z2035,(R u127 Z3244 127),Z5288⟩,⟨(R Z1101 u30 30),Z2304,Z3503,(R (R Z5840 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6562 u28 28),Z35,Z35⟩,(R u7 Z1148 7),(R Z2370 u38 38),Z3574⟩,⟨⟨(R u65 Z421 65),(R Z7810 u98 98),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u127 Z1594 127),Z2647,Z3824⟩,⟨Z679,Z1871,(R u57 Z2945 57),(R (R Z5115 u20 20) u84 84)⟩,⟨(R u65 Z854 65),(R u121 Z2119 121),Z3318,Z5610⟩⟩,⟨⟨⟨(R (R (R u4 (R Z165 u3 3) 4) u12 12) u20 20),Z6897,(R (R (R u4 (R Z165 u3 3) 4) u12 12) u20 20),(R (R (R u4 (R Z165 u3 3) 4) u12 12) u20 20)⟩,Z1210,Z2459,Z3641⟩,⟨(R u76 Z477 76),Z1656,Z2674,Z3873⟩,⟨(R u7 Z719 7),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R u127 (R u121 Z3045 121) 127),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z2188 u98 98) u110 110),Z3359,Z5668⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7058 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2507,Z3707⟩,⟨(R u76 (R Z594 u68 68) 76),Z1765,Z2740,(R (R Z4976 u56 56) u120 120)⟩,⟨Z758,(R u71 Z2007 71),(R u62 Z3181 62),Z5243⟩,⟨(R Z1072 u69 69),Z2259,Z3449,(R (R Z5783 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),Z7520,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R Z1498 u125 125),(R Z2581 u58 58),Z3759⟩,⟨Z635,(R u4 Z1828 4),(R u126 (R u102 Z2806 102) 126),(R (R Z5061 u20 20) u84 84)⟩,⟨Z798,(R u102 Z2057 102),(R u127 Z3254 127),(R (R Z5295 u56 56) u120 120)⟩,⟨Z1113,Z2318,Z3519,(R (R Z5850 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6030,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1127,(R (R Z2342 u110 110) u125 125),Z3545⟩,⟨⟨(R u71 Z364 71),(R Z7595 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1541 126),(R Z2611 u98 98),Z3780⟩,⟨(R Z649 u69 69),(R u4 Z1836 4),Z2825,(R (R Z5069 u20 20) u84 84)⟩,⟨Z804,(R u102 Z2071 102),(R u127 (R Z3259 u125 125) 127),Z5308⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6886,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1165 71),Z2429,Z3594⟩,⟨(R u65 Z430 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2656,Z3837⟩,⟨(R Z700 u110 110),(R u102 Z1898 102),(R u121 Z2953 121),(R (R Z5123 u20 20) u84 84)⟩,⟨(R u26 Z873 26),Z2141,Z3326,Z5633⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z6924 u98 98),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R (R Z1233 u84 84) u120 120),(R Z2477 u64 64),Z3651⟩,⟨Z493,(R u1 Z1672 1),Z2695,Z3878⟩,⟨(R u71 Z733 71),Z1977,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z5187 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z1023,(R (R u43 Z2210 43) u59 59),Z3385,Z5691⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7075,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1469 u25 25) u30 30),(R u121 Z2538 121),Z3718⟩,⟨Z599,Z1803,Z2758,Z5015⟩,⟨(R Z779 u12 12),(R u71 Z2018 71),(R u126 Z3201 126),Z5269⟩,⟨Z1079,(R u76 Z2284 76),Z3470,(R (R Z5820 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6218,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1135 7),(R Z2347 u125 125),Z3563⟩,⟨⟨(R Z386 u68 68),(R Z7752 u28 28),(R Z386 u68 68),(R Z386 u68 68)⟩,Z1553,Z2620,Z3800⟩,⟨Z654,Z1850,(R Z2851 u63 63),(R (R Z5105 u20 20) u84 84)⟩,⟨(R u1 Z817 1),(R u57 (R u43 Z2086 43) 57),(R u127 (R u126 Z3291 126) 127),(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6890,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1172 71),(R u127 Z2437 127),Z3615⟩,⟨(R u26 Z446 26),Z1638,Z2660,Z3859⟩,⟨(R Z704 u110 110),(R u102 Z1903 102),(R u121 Z2961 121),(R (R Z5136 u20 20) u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),Z2151,Z3339,Z5643⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6939,(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R Z1282 u90 90) u91 91),Z2489,Z3668⟩,⟨(R u76 Z578 76),(R u65 Z1703 65),(R (R Z2714 u84 84) u120 120),(R (R Z4911 u20 20) u84 84)⟩,⟨(R u71 Z742 71),(R u7 Z1987 7),Z3118,Z5225⟩,⟨(R Z1046 u5 5),(R u43 Z2245 43),Z3415,Z5768⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7299 u98 98),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1476,(R u121 Z2550 121),Z3735⟩,⟨(R Z620 u5 5),(R (R Z1816 u67 67) u107 107),(R Z2769 u125 125),Z5043⟩,⟨Z787,(R u71 Z2023 71),(R u126 Z3208 126),(R (R Z5274 u56 56) u120 120)⟩,⟨Z1089,(R u76 Z2288 76),Z3498,(R (R Z5832 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6386,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1143 7),(R u62 Z2360 62),Z3569⟩,⟨⟨(R u1 Z398 1),(R Z7799 u98 98),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u127 Z1583 127),Z2643,Z3821⟩,⟨Z665,(R (R Z1867 u68 68) u98 98),(R u127 Z2868 127),(R (R Z5111 u20 20) u84 84)⟩,⟨(R u65 Z849 65),(R u57 (R u43 Z2099 43) 57),(R u126 Z3303 126),(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20),Z6894,(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20),(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20)⟩,(R Z1203 u20 20),Z2454,Z3620⟩,⟨(R Z462 u12 12),Z1650,Z2665,Z3864⟩,⟨(R u7 Z713 7),(R u102 Z1954 102),(R u126 (R u121 Z2992 121) 126),(R (R Z5168 u20 20) u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2183 u98 98) u110 110),Z3353,Z5664⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6997 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2503 u110 110),Z3691⟩,⟨(R u76 Z588 76),(R Z1734 u38 38),Z2719,Z4931⟩,⟨(R u71 Z749 71),(R u7 Z1995 7),(R u62 (R u57 Z3129 57) 62),Z5240⟩,⟨Z1058,Z2253,Z3445,Z5775⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7451 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1495 u125 125),Z2567,Z3754⟩,⟨Z629,Z1824,(R u62 Z2781 62),(R (R Z5054 u56 56) u120 120)⟩,⟨(R u76 Z795 76),Z2048,(R u127 Z3245 127),(R (R Z5289 u56 56) u120 120)⟩,⟨Z1103,Z2310,Z3505,(R (R Z5844 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6563 u28 28),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u7 Z1149 7),Z2401,Z3579⟩,⟨⟨(R u65 Z422 65),(R Z7813 u98 98),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u127 Z1595 127),Z2649,Z3825⟩,⟨Z680,(R (R Z1893 u5 5) u38 38),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59),(R (R Z5117 u20 20) u84 84)⟩,⟨(R u65 Z856 65),(R u121 Z2126 121),Z3319,Z5611⟩⟩,⟨⟨⟨(R (R (R u4 (R Z166 u3 3) 4) u12 12) u20 20),Z6898,(R (R (R u4 (R Z166 u3 3) 4) u12 12) u20 20),(R (R (R u4 (R Z166 u3 3) 4) u12 12) u20 20)⟩,Z1222,Z2461,Z3642⟩,⟨(R u76 Z479 76),Z1658,Z2680,Z3874⟩,⟨(R u7 Z720 7),(R (R u102 (R Z1972 u98 98) 102) u110 110),(R u121 Z3046 121),(R (R Z5179 u20 20) u84 84)⟩,⟨(R (R Z966 u67 67) u84 84),(R u43 Z2194 43),Z3373,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7060 u98 98),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u76 Z1439 76),(R u57 Z2509 57),Z3708⟩,⟨(R u76 Z595 76),(R u43 Z1773 43),Z2741,Z4981⟩,⟨Z768,(R u71 Z2010 71),(R u62 Z3182 62),(R (R Z5244 u56 56) u120 120)⟩,⟨(R Z1073 u69 69),Z2279,Z3454,Z5784⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7523 u28 28) u98 98),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1499 u125 125),(R Z2582 u58 58),Z3760⟩,⟨Z641,Z1830,(R u126 Z2807 126),(R (R Z5063 u20 20) u84 84)⟩,⟨Z799,(R u102 Z2058 102),(R u127 Z3255 127),Z5299⟩,⟨Z1115,Z2320,Z3521,(R (R Z5857 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6031,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1128,(R (R Z2344 u110 110) u125 125),Z3546⟩,⟨⟨(R u71 Z368 71),Z7641,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u126 Z1542 126),(R Z2612 u98 98),Z3782⟩,⟨(R Z651 u69 69),(R u4 Z1837 4),(R Z2848 u56 56),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z808,Z2074,(R u127 (R Z3260 u125 125) 127),(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6887,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1167 71),(R u127 Z2430 127),Z3595⟩,⟨(R u65 Z431 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2657,Z3841⟩,⟨(R Z701 u110 110),(R u102 Z1899 102),(R u121 Z2955 121),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u26 Z882 26),Z2143,Z3327,Z5634⟩⟩,⟨⟨⟨Z287,Z6925,Z287,Z287⟩,(R (R Z1234 u84 84) u120 120),(R Z2480 u64 64),Z3663⟩,⟨(R u43 (R u27 Z512 27) 43),(R u65 Z1698 65),Z2700,Z3879⟩,⟨(R u71 Z736 71),(R u7 Z1981 7),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5188 u20 20) u84 84)⟩,⟨Z1025,Z2242,Z3386,Z5761⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7135 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1470 u25 25) u30 30),(R u121 Z2541 121),Z3719⟩,⟨Z603,(R (R Z1813 u67 67) u107 107),Z2761,(R (R Z5033 u56 56) u120 120)⟩,⟨(R Z780 u12 12),(R u71 Z2019 71),(R u126 Z3203 126),Z5270⟩,⟨Z1082,Z2285,Z3471,Z5821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6226,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1137 7),(R u62 Z2351 62),Z3564⟩,⟨⟨Z387,(R Z7761 u28 28),Z387,Z387⟩,(R u27 Z1554 27),Z2623,Z3803⟩,⟨Z656,Z1852,(R u127 Z2862 127),(R (R Z5107 u20 20) u84 84)⟩,⟨(R u1 Z823 1),(R u57 Z2089 57),(R u127 (R u126 Z3293 126) 127),(R (R Z5563 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6891 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1174 71),(R u127 Z2441 127),Z3616⟩,⟨(R u26 Z450 26),Z1640,Z2661,Z3860⟩,⟨Z705,(R u102 Z1905 102),(R u121 Z2962 121),(R (R Z5150 u20 20) u84 84)⟩,⟨(R (R Z912 u84 84) u90 90),Z2154,Z3341,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z6957,(R u102 Z292 102),(R u102 Z292 102)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2497,Z3670⟩,⟨(R u76 Z579 76),(R u65 Z1704 65),(R (R Z2715 u84 84) u120 120),(R (R Z4914 u20 20) u84 84)⟩,⟨(R u71 Z745 71),(R u7 Z1990 7),Z3120,Z5228⟩,⟨(R Z1049 u5 5),(R u43 Z2247 43),Z3417,Z5770⟩⟩,⟨⟨⟨Z334,Z7300,Z334,Z334⟩,Z1484,(R u121 Z2551 121),Z3737⟩,⟨(R Z621 u5 5),(R (R Z1817 u67 67) u107 107),(R Z2770 u125 125),(R (R Z5044 u56 56) u120 120)⟩,⟨Z788,Z2024,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z5275⟩,⟨Z1092,(R Z2289 u107 107),Z3500,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6554 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),(R u62 Z2364 62),Z3570⟩,⟨⟨(R u65 Z415 65),(R Z7801 u98 98),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u127 Z1588 127),Z2645,Z3822⟩,⟨(R Z675 u30 30),(R (R Z1868 u68 68) u98 98),(R u127 Z2869 127),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u65 Z851 65),(R u121 Z2115 121),(R u126 Z3306 126),Z5588⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z6895,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,(R (R Z1205 u20 20) u56 56),Z2456,Z3633⟩,⟨(R u76 Z467 76),Z1654,Z2666,Z3866⟩,⟨(R u7 Z714 7),(R u102 Z1960 102),(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z917,(R Z2186 u98 98),Z3355,Z5665⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6999 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u27 Z1358 27),(R Z2504 u110 110),Z3694⟩,⟨(R u76 Z591 76),(R Z1735 u38 38),Z2726,Z4933⟩,⟨(R u71 Z751 71),(R u7 Z1996 7),(R u62 (R u57 Z3130 57) 62),Z5241⟩,⟨Z1060,Z2254,Z3446,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z7484,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,(R Z1496 u125 125),Z2573,Z3756⟩,⟨Z631,(R u4 Z1825 4),(R u62 Z2790 62),(R (R Z5059 u20 20) u84 84)⟩,⟨(R u76 Z796 76),(R Z2052 u38 38),(R u127 Z3246 127),Z5290⟩,⟨Z1106,Z2313,Z3506,(R (R Z5847 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6622 u98 98),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u71 Z1158 71),(R u43 Z2402 43),Z3589⟩,⟨⟨(R u65 Z424 65),Z7825,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1600 u91 91),Z2651,Z3830⟩,⟨Z683,(R (R Z1894 u5 5) u38 38),(R u121 Z2949 121),(R (R Z5120 u20 20) u84 84)⟩,⟨Z859,(R u121 Z2128 121),Z3321,(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6899,Z247,Z247⟩,(R Z1229 u84 84),Z2463,Z3644⟩,⟨(R u76 Z481 76),(R u1 Z1663 1),(R (R Z2689 u20 20) u56 56),Z3875⟩,⟨(R u7 Z722 7),(R (R u102 Z1974 102) u110 110),(R u127 (R u121 Z3055 121) 127),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u43 Z2196 43),Z3375,Z5670⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7061,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u57 Z2512 57),Z3713⟩,⟨(R u76 (R Z596 u68 68) 76),(R Z1788 u3 3),Z2743,Z4984⟩,⟨Z773,(R u71 Z2012 71),(R u62 Z3191 62),Z5248⟩,⟨(R Z1075 u69 69),Z2280,Z3456,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7524 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1530 126),(R Z2585 u58 58),Z3762⟩,⟨Z644,(R u4 Z1831 4),(R u126 (R u102 Z2815 102) 126),(R (R Z5066 u20 20) u84 84)⟩,⟨Z800,Z2061,(R u127 Z3256 127),(R (R Z5300 u56 56) u120 120)⟩,⟨Z1123,Z2332,Z3522,(R (R Z5860 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6086,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1129,(R (R Z2345 u110 110) u125 125),Z3547⟩,⟨⟨(R u71 Z369 71),(R Z7739 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u126 Z1546 126),Z2613,Z3783⟩,⟨Z652,(R u4 Z1838 4),(R (R Z2849 u56 56) u63 63),(R (R Z5071 u20 20) u84 84)⟩,⟨Z811,(R Z2081 u120 120),(R u127 (R Z3261 u125 125) 127),Z5514⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6888,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1169 71),Z2431,Z3613⟩,⟨Z436,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2658,Z3854⟩,⟨(R Z702 u110 110),(R u102 Z1900 102),(R u121 Z2956 121),(R (R Z5131 u20 20) u84 84)⟩,⟨(R Z887 u20 20),Z2147,Z3328,(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6936 u28 28),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u121 Z1279 121),Z2485,Z3665⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u65 Z1700 65),Z2706,Z3881⟩,⟨(R u71 Z739 71),(R u7 Z1984 7),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z1032,(R u43 Z2243 43),Z3388,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7255 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1472 u25 25) u30 30),(R u121 Z2542 121),Z3722⟩,⟨Z609,(R Z1814 u67 67),(R Z2766 u125 125),Z5036⟩,⟨(R Z783 u12 12),(R u71 Z2021 71),(R u126 Z3204 126),Z5271⟩,⟨Z1083,(R u76 Z2286 76),Z3472,(R (R Z5825 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6334,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1139 7),(R u62 Z2354 62),Z3566⟩,⟨⟨(R u1 Z389 1),Z7792,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u27 Z1558 27),Z2632,Z3806⟩,⟨Z657,Z1861,(R u127 Z2865 127),(R (R Z5108 u20 20) u84 84)⟩,⟨(R u65 Z840 65),(R u57 (R u43 Z2095 43) 57),(R u127 (R u126 Z3294 126) 127),(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6892,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1175 71),(R u127 Z2443 127),Z3618⟩,⟨(R u26 Z459 26),Z1643,Z2662,Z3861⟩,⟨(R u7 Z707 7),(R Z1923 u69 69),(R u121 Z2963 121),(R (R Z5153 u20 20) u84 84)⟩,⟨(R Z913 u84 84),(R Z2157 u58 58),Z3351,Z5648⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6980,(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2498,Z3689⟩,⟨(R u76 Z582 76),Z1714,(R (R Z2717 u84 84) u120 120),(R (R Z4917 u20 20) u84 84)⟩,⟨(R u71 Z746 71),(R u7 Z1992 7),Z3121,(R (R Z5232 u56 56) u120 120)⟩,⟨Z1053,(R u43 Z2248 43),Z3441,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z7406,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,Z1485,Z2560,Z3739⟩,⟨(R Z625 u5 5),Z1818,Z2772,(R (R Z5048 u56 56) u120 120)⟩,⟨(R u76 Z790 76),Z2030,(R u127 Z3243 127),Z5285⟩,⟨Z1095,Z2295,Z3501,(R (R Z5835 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6555 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1146 7),(R u62 Z2367 62),Z3572⟩,⟨⟨(R u65 Z418 65),(R Z7808 u98 98),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u127 Z1589 127),Z2646,Z3823⟩,⟨(R Z678 u30 30),(R (R Z1870 u68 68) u98 98),(R Z2874 u120 120),(R (R Z5113 u20 20) u84 84)⟩,⟨(R u65 Z853 65),(R u121 Z2117 121),Z3317,Z5591⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u20 20),Z6896,(R (R u4 (R Z164 u3 3) 4) u20 20),(R (R u4 (R Z164 u3 3) 4) u20 20)⟩,(R (R Z1207 u20 20) u56 56),Z2458,Z3635⟩,⟨(R u76 Z470 76),Z1655,Z2668,Z3868⟩,⟨(R u7 Z716 7),(R u102 Z1966 102),(R u126 (R u121 Z2997 121) 126),(R (R Z5172 u20 20) u84 84)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z2187 u98 98) u110 110),Z3357,Z5666⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7032,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R Z2506 u110 110),Z3696⟩,⟨(R u76 (R Z593 u68 68) 76),(R Z1738 u38 38),Z2735,(R (R Z4934 u56 56) u120 120)⟩,⟨Z754,(R u7 Z1997 7),(R u62 (R u57 Z3131 57) 62),Z5242⟩,⟨(R Z1070 u69 69),Z2256,Z3447,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z7510,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R Z1497 u125 125),Z2576,Z3758⟩,⟨Z632,(R u4 Z1827 4),(R u126 Z2803 126),(R (R Z5060 u20 20) u84 84)⟩,⟨(R u76 Z797 76),(R (R Z2053 u38 38) u56 56),(R u127 Z3247 127),Z5294⟩,⟨Z1107,Z2316,Z3517,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u71 Z1161 71),(R u43 Z2406 43),Z3591⟩,⟨⟨(R u65 Z427 65),Z7828,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1606,Z2652,Z3833⟩,⟨Z684,(R (R Z1895 u5 5) u38 38),(R u121 Z2951 121),(R (R Z5121 u20 20) u84 84)⟩,⟨Z864,(R Z2131 u107 107),Z3322,(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6900,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1230 u84 84) u120 120),Z2469,Z3645⟩,⟨Z484,(R u1 Z1666 1),(R Z2690 u20 20),Z3876⟩,⟨(R u7 Z723 7),(R (R u102 (R Z1975 u98 98) 102) u110 110),Z3071,(R (R Z5181 u20 20) u84 84)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u43 Z2198 43),Z3382,Z5685⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7072 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,(R u57 Z2518 57),Z3715⟩,⟨(R u76 (R Z597 u68 68) 76),Z1792,Z2744,Z4985⟩,⟨Z774,(R u71 Z2013 71),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5254⟩,⟨Z1076,(R u76 Z2281 76),Z3458,Z5817⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7529 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1535 126),(R Z2607 u98 98),Z3763⟩,⟨(R Z646 u69 69),(R u4 Z1833 4),(R u126 Z2816 126),(R (R Z5067 u20 20) u84 84)⟩,⟨(R u76 Z802 76),(R u102 Z2067 102),(R u127 Z3257 127),(R (R Z5304 u56 56) u120 120)⟩,⟨Z1125,Z2336,Z3524,(R (R Z5863 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18420 ok18420)
