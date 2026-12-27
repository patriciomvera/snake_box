import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s29127 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14227767320) (lf 90117) (lf 90117)) (node (lf 58827026571307) (lf 15301853284) (lf 58827026571307) (lf 58827026571307)) (node (lf 102762974726246480931749908) (lf 1130522265537675312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905775325369)) (node (node (lf 81605370723245044590002182) (lf 7379517379178834346028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 1117009264277127252) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 118759604551688) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 100066162565266) (lf 15704342580) (lf 100066162565266) (lf 100066162565266)) (node (lf 175926222913568) (lf 138004682096648) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643239) (lf 972878685319921696) (lf 128108608643239) (lf 128108608643239)) (lf 3408215)) (node (node (lf 10625756967207516225552) (lf 954863185017077814) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12101532535098593320968) (lf 1130534358689366042) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 16040943791) (lf 94566456066059))) (node (node (node (lf 1335443) (lf 105561572507672) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8412697187890150195264) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 138004280049768) (lf 53332287348821) (lf 53332287348821)) (lf 2056381)) (node (node (lf 5435957261) (lf 136350985551916) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 8486511200076538052698) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177917086) (lf 8191048000041778364428) (lf 122610177917086) (lf 122610177917086)) (lf 3244331)) (node (node (lf 1270064574955216906) (lf 1035944469373550644) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 14161584323) (lf 1103509461450686476) (lf 14161584323) (lf 14161584323)) (node (lf 7047274597) (lf 7969786164642314584102) (lf 7047274597) (lf 7047274597)) (lf 3457381)) (node (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 1130531060557086752) (lf 15772246211) (lf 15772246211)) (lf 1007699) (lf 15301640203))) (node (node (node (lf 11074183301) (lf 119852807929880) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 109959619199048) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526963769417) (lf 138003608223824) (lf 66526963769417) (lf 66526963769417)) (lf 3547567)) (node (node (lf 5570256915) (lf 981879282807259180) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 1053967665586847844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101264032) (lf 8560036930209727168534) (lf 15101264032) (lf 15101264032)) (lf 3424567)) (node (node (lf 87971266199692) (lf 125352782102580) (lf 87971266199692) (lf 87971266199692)) (node (lf 13490495683) (lf 1130534358286712852) (lf 13490495683) (lf 13490495683)) (node (lf 16712016073) (lf 972878686393663536) (lf 16712016073) (lf 16712016073)) (lf 3391859)) (node (node (lf 1026915284114751620) (lf 128656283091016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 1044925281758674980) (lf 7449862223) (lf 7449862223)) (lf 2056403) (lf 94561490010136))) (node (node (node (lf 1269899) (lf 125352782102552) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1035944469373567060) (lf 11745452199) (lf 11745452199)) (node (lf 52232909905947) (lf 1044923081459761160) (lf 52232909905947) (lf 52232909905947)) (lf 3260687)) (node (node (lf 14295408787) (lf 1026915281496997932) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211759) (lf 134701314785288) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 101165405175834) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)) (node (node (lf 10805829787) (lf 864791192469504054) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 1103509462121775126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126030764498567338) (lf 909834882237677636) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3506557)) (node (node (lf 126456052375714) (lf 16643981398) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839151123) (lf 1130534359494672422) (lf 5839151123) (lf 5839151123)) (lf 8121147447) (lf 5771788312)))) (node (node (node (node (lf 155659) (lf 15301640216) (lf 155659) (lf 155659)) (node (lf 129204361732267) (lf 15704506474) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (lf 1121531563521802424)) (node (node (lf 1695889) (lf 8412535047308448284716) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 1117012562409111638) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 999906875724562440) (lf 69825498701911) (lf 69825498701911)) (lf 3293473)) (node (node (lf 18143619768329) (lf 1026926274868150324) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557171377) (lf 1130491476795719692) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257831) (lf 8191102056431446442020) (lf 15638257831) (lf 15638257831)) (lf 3440987)) (node (node (lf 123708011454623) (lf 1116992771199778870) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107668906181) (lf 1130496975696117792) (lf 128107668906181) (lf 128107668906181)) (lf 1076488969238724782) (lf 12214255627))) (node (node (node (lf 872488965) (lf 1026930672914726936) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 8634103152771341254720) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 1130514569895690302) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544902529118)) (node (node (lf 3288604689) (lf 8486367059599694495788) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 8634103167064992415834) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018385) (lf 972878683977744396) (lf 53332690018385) (lf 53332690018385)) (lf 3440941)) (node (node (lf 14698111123) (lf 123151745466420) (lf 14698111123) (lf 14698111123)) (node (lf 1859779) (lf 1130488178797658132) (lf 1859779) (lf 1859779)) (node (lf 8121032805) (lf 101166210482214) (lf 8121032805) (lf 8121032805)) (lf 3408231)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 1654980) (lf 1130496975964553252) (lf 1654980) (lf 1654980)) (lf 679987) (lf 16643981323))) (node (node (node (lf 188423) (lf 128649974693912) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 8634085142770878251080) (lf 4228259887) (lf 4228259887)) (node (lf 123709622493385) (lf 1130531064717836382) (lf 123709622493385) (lf 123709622493385)) (lf 3227913)) (node (node (lf 14161191059) (lf 1116987273641639980) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 138000521404464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 972878684648833046) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 103364831641740) (lf 105565330604086) (lf 103364831641740) (lf 103364831641740)) (node (lf 15369543875) (lf 1130493676490096662) (lf 15369543875) (lf 15369543875)) (node (lf 61030076801067) (lf 999903583229689918) (lf 61030076801067) (lf 61030076801067)) (lf 3424633)) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (node (lf 1827023) (lf 1103478676869480486) (lf 1827023) (lf 1827023)) (lf 1728691) (lf 954857684640038936))) (node (node (node (lf 9887652990688889487364) (lf 864785690750517292) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 8265123246295321624660) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 999889283538255880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227925)) (node (node (lf 47830433718291) (lf 954863182198259764) (lf 47830433718291) (lf 47830433718291)) (node (lf 96114251527134608588390430) (lf 138000520839176) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 107598678058756990325784612) (lf 8560172040397571784730) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178833)) (node (node (lf 10671579287) (lf 8265042165009354391606) (lf 10671579287) (lf 10671579287)) (node (lf 126457663258818) (lf 1130493676758532122) (lf 126457663258818) (lf 126457663258818)) (node (lf 7315693613) (lf 1044946171204337738) (lf 7315693613) (lf 7315693613)) (lf 3408255)) (node (node (lf 7046750245) (lf 126458467762266) (lf 7046750245) (lf 7046750245)) (node (lf 14698569923) (lf 1130507971483648042) (lf 14698569923) (lf 14698569923)) (lf 7986798679) (lf 12214255640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1032216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 954868679890862144) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9002984002601856041108) (lf 138002266783818) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1007723)) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (node (lf 100067571941522) (lf 1053965465221333078) (lf 100067571941522) (lf 100067571941522)) (node (lf 105785658228184424664121374) (lf 127550328799240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309863)) (node (node (lf 48930482233365) (lf 109956934729780) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194305118368) (lf 1130496974353940492) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577847527) (lf 101166076264484) (lf 16577847527) (lf 16577847527)) (lf 3375457)) (node (node (lf 1008911880453079184) (lf 8486484158687564480566) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979607107) (lf 1130507970812559392) (lf 58829979607107) (lf 58829979607107)) (lf 1949872) (lf 13422911560))) (node (node (node (lf 1409392645) (lf 116554004594712) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 8265096218100487585864) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106505241) (lf 1130531062570352702) (lf 48934106505241) (lf 48934106505241)) (lf 3195139)) (node (node (lf 11879456909) (lf 8043681230626878980140) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1117012562812010586) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287299617) (lf 828752501322055700) (lf 53332287299617) (lf 53332287299617)) (lf 3375413)) (node (node (lf 10805797005) (lf 1008926169741606964) (lf 10805797005) (lf 10805797005)) (node (lf 55530236715075) (lf 1130494775867523092) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 1071957877524906022) (lf 136904835916005) (lf 136904835916005)) (lf 3441003)) (node (node (lf 3557138469) (lf 136352327729216) (lf 3557138469) (lf 3557138469)) (node (lf 13557596300) (lf 138001058660388) (lf 13557596300) (lf 13557596300)) (lf 2007267) (lf 8456421387))) (node (node (node (lf 4899151881) (lf 1117012562409111576) (lf 4899151881) (lf 4899151881)) (node (lf 7449468971) (lf 9150611991234194735176) (lf 7449468971) (lf 7449468971)) (node (lf 123159866671304) (lf 101165136265224) (lf 123159866671304) (lf 123159866671304)) (lf 3195149)) (node (node (lf 12013756563) (lf 8634058105779951190060) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 137998641561608) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 8560172038198548529174) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 4228128799) (lf 119858981978166) (lf 4228128799) (lf 4228128799)) (node (lf 13490495621) (lf 134702523662358) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261609002) (lf 111063023091786) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321)) (node (node (lf 6912598055) (lf 128657088397396) (lf 6912598055) (lf 6912598055)) (node (lf 1513254010252492816) (lf 1130507971215212582) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 958549) (lf 1026915279751708696))) (node (node (node (lf 1187981) (lf 981879282806980652) (lf 1187981) (lf 1187981)) (node (lf 4362477615) (lf 8486511196778003169364) (lf 4362477615) (lf 4362477615)) (node (lf 120410684874907) (lf 972868784883023880) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 12885426228) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565935550638) (lf 138001863180296) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099005867797004484) (lf 738678305187987488) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3342673)) (node (node (lf 14966579351) (lf 900819989488533558) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 134702523695130) (lf 1646665) (lf 1646665)) (lf 69826438324303) (lf 3539327)) (node (node (lf 3288637449) (lf 125359358771296) (lf 3288637449) (lf 3288637449)) (node (lf 51132995625029) (lf 1130522265135022122) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743) (lf 981884780365135896)))) (node (node (node (node (lf 1597573) (lf 1026926274868150296) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1008911876090413120) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856315822162) (lf 138003206307928) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1007725)) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 126452293746774) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008928926708908190) (lf 5903651734897633214476) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457321)) (node (node (lf 10330573015638421438472) (lf 116554004594740) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 1103489670241091596) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1044925280483409956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 11208532131) (lf 1008906380545622070) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1103500666699710496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974947) (lf 14630871130))) (node (node (node (lf 4630683653) (lf 1035944469373550616) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 981894675970048072) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287332377) (lf 138002265931850) (lf 53332287332377) (lf 53332287332377)) (lf 3260675)) (node (node (lf 1812111379) (lf 8265096202707324796972) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1026943868799320160) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101313240) (lf 999900282278887444) (lf 15101313240) (lf 15101313240)) (lf 3506485)) (node (node (lf 10805747853) (lf 1035951066443415604) (lf 10805747853) (lf 10805747853)) (node (lf 55531042021381) (lf 138001058529300) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835915977) (lf 8560289140584953397286) (lf 136904835915977) (lf 136904835915977)) (lf 3309935)) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 137999715794980) (lf 6376005711) (lf 6376005711)) (lf 2023651) (lf 119856096591962))) (node (node (node (lf 221195) (lf 1053965465221333016) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1117002667207360584) (lf 11879702699) (lf 11879702699)) (node (lf 1117015867454554312) (lf 1044919782924828680) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326221)) (node (node (lf 46732801155093) (lf 8634085127377715462188) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 87969184874504) (lf 12953559213) (lf 12953559213)) (node (lf 15772442819) (lf 6494019610548032061466) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 137998776270870) (lf 15369674949) (lf 15369674949)) (node (lf 131407411765419) (lf 127555697705040) (lf 131407411765419) (lf 131407411765419)) (lf 3391869)) (node (node (lf 127005875298467) (lf 15033172054) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 1130522264866586662) (lf 1728595) (lf 1728595)) (lf 2007253) (lf 94566456066072))) (node (node (node (lf 11610988677) (lf 1116987273641361452) (lf 11610988677) (lf 11610988677)) (node (lf 106114751783085) (lf 9150611997831264501844) (lf 106114751783085) (lf 106114751783085)) (node (lf 1126020317460381850) (lf 972874282441244680) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244315)) (node (node (lf 100066162565266) (lf 14630469684) (lf 100066162565266) (lf 100066162565266)) (node (lf 1581121) (lf 138003205521416) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 747685504442744864) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 53328528744465) (lf 8412670160794827784246) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933166948361) (lf 137999044706330) (lf 48933166948361) (lf 48933166948361)) (lf 13503584176538181550126) (lf 1138712)) (node (node (lf 1333122667527847972) (lf 15033417824) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 51132995510293) (lf 138001058758704) (lf 51132995510293) (lf 51132995510293)) (lf 1693419988264583272) (lf 1116992771199516696))))) (node (node (node (node (node (lf 155653) (lf 704536) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 136354877866086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 102762974726248130400518164) (lf 1130525564072607792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136904835801273)) (node (node (lf 1187979) (lf 7822239236948668891180) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 1008926169741606998) (lf 12953460881) (lf 12953460881)) (node (lf 53332690034775) (lf 122058139484168) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 18143619768341) (lf 16643981364) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 1130484879725854732) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040927463) (lf 828753601907441700) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 87046201075363972919787536) (lf 981884780365398070) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14564270277) (lf 1103472079396962336) (lf 14564270277) (lf 14564270277)) (lf 16040911055) (lf 425995))) (node (node (node (lf 1597587) (lf 954873077803057176) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 8486484164185122619456) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106603593) (lf 134706147819630) (lf 48934106603593) (lf 48934106603593)) (lf 2007229)) (node (node (lf 2214731785) (lf 11543756844) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161703) (lf 9150593986731289870426) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843297) (lf 8781343810401557757964) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 10404368998033136959498) (lf 1117009263874179124) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 1130534357749841932) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 855785095410728998) (lf 8121032807) (lf 8121032807)) (lf 3506533)) (node (node (lf 12013854883) (lf 116561118134336) (lf 12013854883) (lf 12013854883)) (node (lf 15772377291) (lf 1130534359092019232) (lf 15772377291) (lf 15772377291)) (lf 1007667) (lf 15435874315))) (node (node (node (lf 13221666949) (lf 123151745466392) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 8265123239698251857992) (lf 1433647) (lf 1433647)) (node (lf 53332287234073) (lf 138004279394384) (lf 53332287234073) (lf 53332287234073)) (lf 3383707)) (node (node (lf 10134659219) (lf 1008900880974135340) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 16845283336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 828759098526138390) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 103364831690900) (lf 126452293746740) (lf 103364831690900) (lf 103364831690900)) (node (lf 117111478853827) (lf 1130488178931875862) (lf 117111478853827) (lf 117111478853827)) (node (lf 1117020816129425608) (lf 1044936280431722544) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3252619)) (node (node (lf 125355399856260) (lf 136352864600136) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695947) (lf 1130531060825522212) (lf 1695947) (lf 1695947)) (lf 2056371) (lf 11543085080))) (node (node (node (lf 1400971) (lf 126452293746712) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1053958868151484500) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 101166075904008) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 14295408773) (lf 8634112148975479734316) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 137999849668616) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076773038304280644) (lf 972878684917268506) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195211)) (node (node (lf 10805829783) (lf 7822320307239519846454) (lf 10805829783) (lf 10805829783)) (node (lf 15503794371) (lf 1130531059885998102) (lf 15503794371) (lf 15503794371)) (node (lf 1126029114627145898) (lf 8560199085085080240196) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3539325)) (node (node (lf 126456052433063) (lf 1032278) (lf 126456052433063) (lf 126456052433063)) (node (lf 14698586323) (lf 1130500274902138922) (lf 14698586323) (lf 14698586323)) (lf 8523800679) (lf 123151745187864)))) (node (node (node (node (lf 286739) (lf 15435874328) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 16644030584) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307415701) (lf 134702926594110) (lf 119311307415701) (lf 119311307415701)) (lf 1121530463204868280)) (node (node (lf 1302667) (lf 8633895976193365557292) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 119855223881814) (lf 3557187603) (lf 3557187603)) (node (lf 52232909938767) (lf 111056043720712) (lf 52232909938767) (lf 52232909938767)) (lf 3326241)) (node (node (lf 48930482233367) (lf 1035933474257109044) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115557105825) (lf 1130493675819008012) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911075) (lf 828759099465662500) (lf 16040911075) (lf 16040911075)) (lf 3490139)) (node (node (lf 12953329809) (lf 100064014549046) (lf 12953329809) (lf 12953329809)) (node (lf 127557845983428) (lf 1130500274231050272) (lf 127557845983428) (lf 127557845983428)) (lf 16040927409) (lf 864791188308672523))) (node (node (node (lf 1409359877) (lf 1053952271081603096) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511147) (lf 1026926276613275712) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526963769431) (lf 138001460625470) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529086)) (node (node (lf 5436088337) (lf 8633941012189639344172) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 1026940570264436826) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018337) (lf 7453340366678639755276) (lf 53332690018337) (lf 53332690018337)) (lf 3457325)) (node (node (lf 120407194820755) (lf 125351037157428) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 1130491477332590612) (lf 14161633475) (lf 14161633475)) (node (lf 7047258185) (lf 972878685722574886) (lf 7047258185) (lf 7047258185)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13557596300) (lf 1103478676735262756) (lf 13557596300) (lf 13557596300)) (lf 111830139851395718072385586) (lf 1032203))) (node (node (node (lf 319495) (lf 136347495612440) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 9150593976835685220424) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 1130534363252768862) (lf 136904298930389) (lf 136904298930389)) (lf 3260681)) (node (node (lf 10403111059) (lf 94566456410156) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 138001863581764) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 999900282413105174) (lf 15504023779) (lf 15504023779)) (lf 3309887)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1130494776001740822) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1044939579503476798) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 3691307043) (lf 123159530176596) (lf 3691307043) (lf 3691307043)) (node (lf 1958095) (lf 1130500274633703462) (lf 1958095) (lf 1958095)) (lf 9224480056518695862450) (lf 94563771711512))) (node (node (node (lf 1206973497100812292) (lf 900814488306352172) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583343) (lf 8486484175180238897236) (lf 16040583343) (lf 16040583343)) (node (lf 104576584816600607743361050) (lf 1044925280483049480) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277077)) (node (node (lf 47830836387863) (lf 100061329932340) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732696719070564040734) (lf 16443179016) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 107598678076771388835266596) (lf 1044919782925271066) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601)) (node (node (lf 12819095707) (lf 8412616117599299239990) (lf 12819095707) (lf 12819095707)) (node (lf 15436677314) (lf 1130494776270176282) (lf 15436677314) (lf 15436677314)) (node (lf 1957999) (lf 1044957166320730192) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 3288653833) (lf 128657491050586) (lf 3288653833) (lf 3288653833)) (node (lf 14698569875) (lf 1130511270018580522) (lf 14698569875) (lf 14698569875)) (lf 7986798647) (lf 900819985864507416)))) (node (node (node (node (lf 1138821) (lf 954868679756480536) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 8634031095177303195712) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1098995421161226388) (lf 16443179088) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1007707)) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (node (lf 29140480991253) (lf 1117015860944044118) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025195727) (lf 999917870841004040) (lf 123710025195727) (lf 123710025195727)) (lf 3326247)) (node (node (lf 48929945329673) (lf 981894675969933364) (lf 48929945329673) (lf 48929945329673)) (node (lf 869299194305052832) (lf 1130500272888872972) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805726941351) (lf 972878685588357156) (lf 135805726941351) (lf 135805726941351)) (lf 3408225)) (node (node (lf 1335331) (lf 981884782781349942) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 1103489671583268896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15973810352) (lf 14227767307))) (node (node (node (lf 2483134469) (lf 981901273039798296) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 8412670170690432434248) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426882073) (lf 1130534361105285182) (lf 66526426882073) (lf 66526426882073)) (lf 3219847)) (node (node (lf 11879587985) (lf 900814491930394668) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 8486529217773582450784) (lf 105015777091735) (lf 105015777091735)) (node (lf 12986944728738600517712) (lf 828753600833699860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391797)) (node (node (lf 10403094669) (lf 1026940568519524404) (lf 10403094669) (lf 10403094669)) (node (lf 55531042021443) (lf 1130496974890811412) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608659657) (lf 8560145025396877279270) (lf 128108608659657) (lf 128108608659657)) (lf 3457387)) (node (node (lf 6778363941) (lf 12885934144) (lf 6778363941) (lf 6778363941)) (node (lf 1605772) (lf 1130507971080994852) (lf 1605772) (lf 1605772)) (lf 2007251) (lf 1008926172627337306))) (node (node (node (lf 79791760533807327459983364) (lf 119855223881752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 1026930674659786824) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 1044917583901540360) (lf 136354476007636) (lf 136354476007636)) (lf 3244301)) (node (node (lf 14161240211) (lf 981879285223211052) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 137998775795720) (lf 16644513974) (lf 16644513974)) (node (lf 15772475619) (lf 1044917583902015510) (lf 15772475619) (lf 15772475619)) (lf 3506497)) (node (node (lf 6375612447) (lf 123157516910646) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 138001058545686) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288167125515646877738) (lf 1071967774337515594) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075)) (node (node (lf 6912663591) (lf 136353669906516) (lf 6912663591) (lf 6912663591)) (node (lf 1513262256791076880) (lf 1130511269750145062) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 958517) (lf 1035922479140667416))) (node (node (node (lf 11611021453) (lf 1008900880973856812) (lf 11611021453) (lf 11611021453)) (node (lf 4362477613) (lf 9150593983432754987092) (lf 4362477613) (lf 4362477613)) (node (lf 1126021967331868874) (lf 999890383049900040) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408153)) (node (node (lf 84023517546408279848181766) (lf 13422362676) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565935550622) (lf 138002265882632) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099005867797004452) (lf 8191093047033168429088) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3375445)) (node (node (lf 14966841503) (lf 954863182332723254) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 138001058578458) (lf 48933703852101) (lf 48933703852101)) (lf 69826438291535) (lf 94567328481304)) (node (node (lf 7046832165) (lf 126458870415456) (lf 7046832165) (lf 7046832165)) (node (lf 51133264076869) (lf 1130525563669954602) (lf 51133264076869) (lf 51133264076869)) (lf 16577781943) (lf 1008906378532012056)))) (node (node (node (node (lf 1204363) (lf 1035933474257109016) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1026926274868330560) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 134705074077790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007709)) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 128651317035094) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123160269373598) (lf 6272586616372495335436) (lf 123160269373598) (lf 123160269373598)) (lf 3522857)) (node (node (lf 1269787) (lf 981901273039798324) (lf 1269787) (lf 1269787)) (node (lf 5570601027) (lf 1130514566540247052) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 8560289139485441769508) (lf 1908841) (lf 1908841)) (lf 3375461)) (node (node (lf 11476967587) (lf 8634103147273783115830) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 1130522264463933472) (lf 14698537163) (lf 14698537163)) (lf 974931) (lf 15033171979))) (node (node (node (lf 10000375941) (lf 1053958868151468056) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123812) (lf 1008916274136924232) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526426865737) (lf 1130525565817438282) (lf 66526426865737) (lf 66526426865737)) (lf 3285391)) (node (node (lf 5570207763) (lf 8412670155297269645356) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 1035951068054077536) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709958062240) (lf 828750302432985110) (lf 123709958062240) (lf 123709958062240)) (lf 3522869)) (node (node (lf 12684894357) (lf 1117015860944044084) (lf 12684894357) (lf 12684894357)) (node (lf 11953868501719538221060) (lf 1130507970007253012) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712016101) (lf 972878685991010346) (lf 16712016101) (lf 16712016101)) (lf 3342703)) (node (node (lf 125905692565637) (lf 123158724870216) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 1103500666968145956) (lf 7449747535) (lf 7449747535)) (lf 2023635) (lf 123153758814219))) (node (node (node (lf 352267) (lf 1117015860944044056) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 981901273039814740) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 738678302235164680) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 46732801122309) (lf 9150593961442522431532) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581245) (lf 137999446966280) (lf 1581245) (lf 1581245)) (node (lf 15772442787) (lf 7010528444612839030810) (lf 15772442787) (lf 15772442787)) (lf 3227973)) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 1103500666028621846) (lf 14295801989) (lf 14295801989)) (node (lf 129207851638955) (lf 999917876880851032) (lf 129207851638955) (lf 129207851638955)) (lf 3416479)) (node (node (lf 127005875364007) (lf 15301640278) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 1130525563401519142) (lf 5839167571) (lf 5839167571)) (lf 8523817079) (lf 426008))) (node (node (node (lf 1417357) (lf 94566456131628) (lf 1417357) (lf 1417357)) (node (lf 11879702701) (lf 1026937271729553492) (lf 11879702701) (lf 11879702701)) (node (lf 6510321755) (lf 104465953177608) (lf 6510321755) (lf 6510321755)) (lf 3277083)) (node (node (lf 10604437650) (lf 15033172020) (lf 10604437650) (lf 10604437650)) (node (lf 35738356162593) (lf 138003608223752) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012188368994) (lf 8560036935707285307424) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3490133)) (node (node (lf 53330676293657) (lf 8486457137089800208438) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259970569) (lf 1130522264061280282) (lf 57729259970569) (lf 57729259970569)) (lf 110621361574202983892762670) (lf 11543085063)) (node (node (lf 1333122666856742920) (lf 126459138850916) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 102762974726248130400632900) (lf 1130507971886301232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988264583256) (lf 100064014286872))))) (node (node (node (node (node (lf 548869) (lf 14630469656) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 15436071014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 1103509463866605616) (lf 119311307530437) (lf 119311307530437)) (lf 1121531563521933528)) (node (node (lf 1302673) (lf 8043600165833586163756) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1026940568519524438) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034767) (lf 127555697704968) (lf 53332690034767) (lf 53332690034767)) (lf 3244321)) (node (node (lf 13745439023113) (lf 1032244) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 1130485979237498892) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777063) (lf 747687703466000420) (lf 131407277777063) (lf 131407277777063)) (lf 3490135)) (node (node (lf 12953329823) (lf 1008906378532274230) (lf 12953329823) (lf 12953329823)) (node (lf 15638012101) (lf 1130493677161185312) (lf 15638012101) (lf 15638012101)) (lf 16040911023) (lf 1138740))) (node (node (node (lf 1597603) (lf 109956934729752) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 981890280339488832) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426882133) (lf 138004682702958) (lf 66526426882133) (lf 66526426882133)) (lf 16779215036)) (node (node (lf 3288473609) (lf 864785692227010604) (lf 3288473609) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 1008926171754922074) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690051153) (lf 828753600296828940) (lf 53332690051153) (lf 53332690051153)) (lf 3326251)) (node (node (lf 10671579283) (lf 116556688949300) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 1103464382010146836) (lf 1663171) (lf 1663171)) (node (lf 7047274569) (lf 882806693175001126) (lf 7047274569) (lf 7047274569)) (lf 3539301)) (node (node (lf 15235080355) (lf 12885606464) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 1103473179177041956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091) (lf 15704342535))) (node (node (node (lf 13221798021) (lf 125351037157400) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 981894678385999944) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 138004682096720) (lf 66526963769369) (lf 66526963769369)) (lf 3178761)) (node (node (lf 10403094675) (lf 1026915279752052780) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 137999716098084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 855785094336987158) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 103364831690892) (lf 128651317035060) (lf 103364831690892) (lf 103364831690892)) (node (lf 125907571876035) (lf 1130491477466808342) (lf 125907571876035) (lf 125907571876035)) (node (lf 1925227) (lf 104465953325118) (lf 1925227) (lf 1925227)) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 13422805064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1130534359360454692) (lf 14966972619) (lf 14966972619)) (lf 1859795) (lf 864785690750451736))) (node (node (node (lf 1663115) (lf 128651317035032) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1117009263874195540) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961290) (lf 90165322481672) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326223)) (node (node (lf 116558232961156) (lf 1053936879261270060) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893667069982) (lf 138000118136840) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 107598678076773038304280612) (lf 7453340374375221149722) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260747)) (node (node (lf 12819112095) (lf 900819986804178998) (lf 12819112095) (lf 12819112095)) (node (lf 15503843529) (lf 1130534358420930582) (lf 15503843529) (lf 15503843529)) (node (lf 7315742821) (lf 999906875724660804) (lf 7315742821) (lf 7315742821)) (lf 3359103)) (node (node (lf 3288653861) (lf 123159932829786) (lf 3288653861) (lf 3288653861)) (node (lf 14295916739) (lf 134702523826218) (lf 14295916739) (lf 14295916739)) (lf 8523800663) (lf 125351036878872)))) (node (node (node (node (lf 548883) (lf 15704342552) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 8412616123096857378880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1098997070630109380) (lf 138001461477438) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2056315)) (node (node (lf 1433739) (lf 819749698637578284) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 1026943867054456918) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451415) (lf 1044946171204288520) (lf 69825364451415) (lf 69825364451415)) (lf 3227943)) (node (node (lf 48929945346057) (lf 105561572507700) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288670369) (lf 1103473177566429196) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 7969786163542802956324) (lf 131407143526567) (lf 131407143526567)) (lf 3277151)) (node (node (lf 15100813457) (lf 8265123229802647207990) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 134702523744288) (lf 1663051) (lf 1663051)) (lf 1949928) (lf 981884783653765174))) (node (node (node (lf 2483101701) (lf 1117002666804314136) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1035933475868033088) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348761) (lf 1130522266477199422) (lf 53332287348761) (lf 53332287348761)) (lf 14093884496544902398014)) (node (node (lf 5436219409) (lf 7822320301741961707564) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503480342) (lf 1035947769519194202) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332689952801) (lf 828744804740546580) (lf 53332689952801) (lf 53332689952801)) (lf 3522861)) (node (node (lf 981871590588432522) (lf 136347495612468) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1103472078591655956) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 999900283486847014) (lf 8121032777) (lf 8121032777)) (lf 3359083)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 13557596300) (lf 1130500274499485732) (lf 13557596300) (lf 13557596300)) (lf 2023669) (lf 1138814))) (node (node (node (lf 1677795333) (lf 8456421400) (lf 1677795333) (lf 1677795333)) (node (lf 3154468903) (lf 1008916276150272072) (lf 3154468903) (lf 3154468903)) (node (lf 136903762026697) (lf 1130534363923857512) (lf 136903762026697) (lf 136903762026697)) (lf 3326217)) (node (node (lf 12013723795) (lf 8265123224305089069100) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 138002266234954) (lf 12886417590) (lf 12886417590)) (node (lf 15772459235) (lf 1044936278686892054) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 2214846491) (lf 116560447045686) (lf 2214846491) (lf 2214846491)) (node (lf 14295834821) (lf 1130496975025029142) (lf 14295834821) (lf 14295834821)) (node (lf 58830516477995) (lf 107764488208452) (lf 58830516477995) (lf 58830516477995)) (lf 3473785)) (node (node (lf 6912532515) (lf 125358553464916) (lf 6912532515) (lf 6912532515)) (node (lf 16040845519) (lf 134702523793446) (lf 16040845519) (lf 16040845519)) (lf 991349) (lf 981879282806915096))) (node (node (node (lf 9887652990688889487364) (lf 954857684640104492) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 981901275455766612) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 101166210138120) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 47832447000599) (lf 1026920777309929524) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372719) (lf 16845832200) (lf 106115691372719) (lf 106115691372719)) (node (lf 107598678076773038304034852) (lf 6125057710773940551712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244369)) (node (node (lf 14966579355) (lf 8633977046484216512566) (lf 14966579355) (lf 14966579355)) (node (lf 15436726472) (lf 1130496975293464602) (lf 15436726472) (lf 15436726472)) (lf 69826438324327) (lf 3473791)) (node (node (lf 7046832167) (lf 136354072559706) (lf 7046832167) (lf 7046832167)) (node (lf 1744981) (lf 1130514568553513002) (lf 1744981) (lf 1744981)) (lf 7986667575) (lf 954863182198259736)))) (node (node (node (node (lf 1204357) (lf 105558888153112) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 9150539929242110165056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098997070629994644) (lf 16845832272) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2056427)) (node (node (lf 1695919) (lf 11543429164) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703204) (lf 123153758814294) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025195679) (lf 1044953867785797640) (lf 123710025195679) (lf 123710025195679)) (lf 3375401)) (node (node (lf 48930482233353) (lf 1035937872303685684) (lf 48930482233353) (lf 48930482233353)) (node (lf 869298094524989600) (lf 134702523580428) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911015) (lf 1044936279626416164) (lf 16040911015) (lf 16040911015)) (lf 3440993)) (node (node (lf 2885984291) (lf 8412724203990356328502) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 1130514567882424352) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1900720) (lf 704523))) (node (node (node (lf 4630618117) (lf 1008922871206674456) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 9150539933640156676168) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 1130514570298343492) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 1204243) (lf 954857684774584364) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8634103170363527299168) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517664) (lf 101165002522644) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424565)) (node (node (lf 12684845205) (lf 119855223881780) (lf 12684845205) (lf 12684845205)) (node (lf 55531042054213) (lf 1130500273425743892) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712016103) (lf 1044926379995037734) (lf 16712016103) (lf 16712016103)) (lf 3162479)) (node (node (lf 6778429477) (lf 116561655005256) (lf 6778429477) (lf 6778429477)) (node (lf 1695823) (lf 1103489671851704356) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 1117012563684425818))) (node (node (node (lf 1138699) (lf 1026943867054456856) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 9150620998433449492552) (lf 7449468967) (lf 7449468967)) (node (lf 136354006204616) (lf 882790193923571720) (lf 136354006204616) (lf 136354006204616)) (lf 3260685)) (node (node (lf 7748434236364146507923) (lf 8412724198492798189612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 137999044263944) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 6272613645666841002010) (lf 15504007363) (lf 15504007363)) (lf 3522881)) (node (node (lf 2080595991) (lf 125356540198966) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 1130507970141470742) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176132714901618730) (lf 118759604551760) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3219847)) (node (node (lf 88859811120685952352403462) (lf 14228111444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 1130514568285077542) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2040053) (lf 1053936877918584856))) (node (node (node (lf 11610988677) (lf 1026915279751774252) (lf 11610988677) (lf 11610988677)) (node (lf 4362477585) (lf 1008922873220038740) (lf 4362477585) (lf 4362477585)) (node (lf 1126021967331868826) (lf 792726996127137800) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162395)) (node (node (lf 84023517546408279781031942) (lf 14227767348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 16844980232) (lf 105565935485086) (lf 105565935485086)) (node (lf 1099004218327990436) (lf 8560027928508030550048) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)) (node (node (lf 8191210140627843104918) (lf 8043735279319965663286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 1130507970409906202) (lf 57729796874309) (lf 57729796874309)) (lf 69826438291503) (lf 9328558104)) (node (node (lf 7046733833) (lf 128657893703776) (lf 7046733833) (lf 7046733833)) (node (lf 51133264076821) (lf 1130531061228175402) (lf 51133264076821) (lf 51133264076821)) (lf 2039929) (lf 1026920777309929496)))) (node (node (node (node (lf 1335435) (lf 1053947873035026456) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 1116998268757917760) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104419557713788950) (lf 138003608961118) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 893021)) (node (node (lf 2214731789) (lf 126455380754476) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 136347898544214) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 7010456379322219577356) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162411)) (node (node (lf 1270031589404983306) (lf 1008922871206674484) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1614019) (lf 137998105182220) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 828755801064947750) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 12013838499) (lf 1026920779055136822) (lf 12013838499) (lf 12013838499)) (node (lf 15772278987) (lf 1130525562998865952) (lf 15772278987) (lf 15772278987)) (lf 974899) (lf 15033524320))) (node (node (node (lf 11074117765) (lf 1117009263874179096) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 1026930672914841672) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972287513) (lf 1130531063375659082) (lf 48933972287513) (lf 48933972287513)) (lf 3318163)) (node (node (lf 1812127763) (lf 8634031084182186917932) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 1117015861346893920) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101313184) (lf 828752501456273430) (lf 15101313184) (lf 15101313184)) (lf 3359031)) (node (node (lf 12684894349) (lf 123153758814260) (lf 12684894349) (lf 12684894349)) (node (lf 11953940559313576148996) (lf 1130514567077117972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 8560199070791429079082) (lf 15638241481) (lf 15638241481)) (lf 3482023)) (node (node (lf 94569074278532) (lf 125357748158536) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 1130525563267301412) (lf 6375989323) (lf 6375989323)) (lf 2023603) (lf 125352782102539))) (node (node (node (lf 614411) (lf 123153758814232) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1008922871206690900) (lf 12819243183) (lf 12819243183)) (node (lf 52233044189259) (lf 747685501624123400) (lf 52233044189259) (lf 52233044189259)) (lf 3211535)) (node (node (lf 10182836929063844724740) (lf 1008900882987483180) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548461) (lf 134701180551176) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 765696604417376282) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 6375596055) (lf 12214845494) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 1130522263792844822) (lf 15369543813) (lf 15369543813)) (node (lf 1126030764498763978) (lf 1044953873154637912) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3441021)) (node (node (lf 100067236438178) (lf 15435874390) (lf 100067236438178) (lf 100067236438178)) (node (lf 6107603027) (lf 1103509463195516966) (lf 6107603027) (lf 6107603027)) (lf 8121147495) (lf 109955995041816))) (node (node (node (lf 385041) (lf 100067101294636) (lf 385041) (lf 385041)) (node (lf 12953460911) (lf 1035944470984310868) (lf 12953460911) (lf 12953460911)) (node (lf 6241869909) (lf 107764488110088) (lf 6241869909) (lf 6241869909)) (lf 3293467)) (node (node (lf 12215050386) (lf 15301640244) (lf 12215050386) (lf 12215050386)) (node (lf 175926223028272) (lf 134705744510984) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238713586335782) (lf 828759099197227040) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3539285)) (node (node (lf 10625612834976808763408) (lf 8634031089679745056822) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933703852041) (lf 1130525562596212762) (lf 48933703852041) (lf 48933703852041)) (lf 16040943847) (lf 11543085067)) (node (node (lf 1333122667527831560) (lf 128658162139236) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 102762974726248130400632852) (lf 1130514568956166192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693419988130267224) (lf 12885426200))))) (node (node (node (node (node (lf 548871) (lf 15033171992) (lf 548871) (lf 548871)) (node (lf 10994736874783047434250) (lf 136355146301546) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311307530389) (lf 1130531061630828592) (lf 119311307530389) (lf 119311307530389)) (lf 1121531563521933496)) (node (node (lf 1433745) (lf 8264961094718503436332) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 1035947767908483158) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 909834881834975240) (lf 69825498701915) (lf 69825498701915)) (lf 3277089)) (node (node (lf 48929945346069) (lf 981890277923356724) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691323553) (lf 1130488178260787212) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577798375) (lf 7969741127546529169444) (lf 16577798375) (lf 16577798375)) (lf 3391835)) (node (node (lf 15100813471) (lf 1053942375477067830) (lf 15100813471) (lf 15100813471)) (node (lf 15638143177) (lf 1130494776672829472) (lf 15638143177) (lf 15638143177)) (lf 131407411994831) (lf 9328836660))) (node (node (node (lf 873787397950750852) (lf 1008916274136809496) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786243596) (lf 8486511185782886891584) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106603545) (lf 1130511271360757822) (lf 48934106603545) (lf 48934106603545)) (lf 69826438225983)) (node (node (lf 5435957257) (lf 8412580083304722071596) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 8486529214475047567450) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690051105) (lf 8191120057635816423436) (lf 53332690051105) (lf 53332690051105)) (lf 3391789)) (node (node (lf 14698143899) (lf 119852807929908) (lf 14698143899) (lf 14698143899)) (node (lf 1728707) (lf 1130485979774369812) (lf 1728707) (lf 1728707)) (node (lf 66527500738633) (lf 909828290939273254) (lf 66527500738633) (lf 66527500738633)) (lf 3359079)) (node (node (lf 12013887651) (lf 119859653066816) (lf 12013887651) (lf 12013887651)) (node (lf 13624713357) (lf 1130494776941264932) (lf 13624713357) (lf 13624713357)) (lf 811059) (lf 15704342539))) (node (node (node (lf 73735) (lf 126450683002904) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 8412724213885960978504) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 1130525566756962392) (lf 66526426767385) (lf 66526426767385)) (lf 3211529)) (node (node (lf 12013707411) (lf 1053936877918928940) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 137999850315814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 101165136740374) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 103364428988556) (lf 136347898544180) (lf 103364428988556) (lf 103364428988556)) (node (lf 14295802051) (lf 1103472078725873686) (lf 14295802051) (lf 14295802051)) (node (lf 61030211084331) (lf 972881985465417790) (lf 61030211084331) (lf 61030211084331)) (lf 3408249)) (node (node (lf 125355869642884) (lf 14227783764) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 1130496976098770982) (lf 16040714443) (lf 16040714443)) (lf 1859763) (lf 900814488306286616))) (node (node (node (lf 1155085) (lf 11543150636) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 116556688965716) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961242) (lf 972867685371379720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195157)) (node (node (lf 1237015) (lf 12214255668) (lf 1237015) (lf 1237015)) (node (lf 11732696719620923834398) (lf 134701985955848) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 107598382910851810972958756) (lf 882790194729222170) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3342667)) (node (node (lf 14966595743) (lf 8043681236124437119030) (lf 14966595743) (lf 14966595743)) (node (lf 13826064578) (lf 1130491477735243802) (lf 13826064578) (lf 13826064578)) (node (lf 7315742765) (lf 8560289157077627813956) (lf 7315742765) (lf 7315742765)) (lf 3383707)) (node (node (lf 2617548809) (lf 125358956118106) (lf 2617548809) (lf 2617548809)) (node (lf 14295916691) (lf 138001058709546) (lf 14295916691) (lf 14295916691)) (lf 8523800631) (lf 136347495333912)))) (node (node (node (node (lf 548899) (lf 16643981336) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 8486403099391829803072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098997070630109332) (lf 134703731900490) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1040507)) (node (node (lf 1695883) (lf 105564659515436) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 1035951066443415638) (lf 12282388627) (lf 12282388627)) (node (lf 69825364418639) (lf 122052099571720) (lf 69825364418639) (lf 69825364418639)) (lf 3260711)) (node (node (lf 18143619751945) (lf 954873077803057204) (lf 18143619751945) (lf 18143619751945)) (node (lf 869299194305118384) (lf 1130494775330652172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007335) (lf 855785095276511268) (lf 15504007335) (lf 15504007335)) (lf 3318163)) (node (node (lf 15101075617) (lf 8412697182392592056374) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 138001058627616) (lf 58829979639883) (lf 58829979639883)) (lf 15973810352) (lf 12885426187))) (node (node (node (lf 4630585349) (lf 109959619084312) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 954873077937373256) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 1130525565012131902) (lf 66526426882121) (lf 66526426882121)) (lf 3187075)) (node (node (lf 10805715085) (lf 900814489246040108) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 1053962168028708954) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555735073) (lf 828750302298767380) (lf 53332555735073) (lf 53332555735073)) (lf 3309873)) (node (node (lf 10805797013) (lf 8456421428) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 1130493676355878932) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1044936279760633894) (lf 15638257893) (lf 15638257893)) (lf 3391851)) (node (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (node (lf 1654924) (lf 134702523777060) (lf 1654924) (lf 1654924)) (lf 2056437) (lf 1053947875249963072))) (node (node (node (lf 1677860873) (lf 1008926169741606936) (lf 1677860873) (lf 1677860873)) (node (lf 4228243499) (lf 8486529204579442917448) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930377) (lf 101165002031112) (lf 136904298930377) (lf 136904298930377)) (lf 3178765)) (node (node (lf 14161207443) (lf 8412697176895033917484) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 137998104625160) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 8560145016600784257046) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 2214846487) (lf 12214517814) (lf 2214846487) (lf 2214846487)) (node (lf 15369576645) (lf 1130500273559961622) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133265261609034) (lf 972885284000301124) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506553)) (node (node (lf 3691372583) (lf 126458065109076) (lf 3691372583) (lf 3691372583)) (node (lf 12396644407632502259728) (lf 138001058676774) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 958565) (lf 1008900880973791256))) (node (node (node (lf 11611021453) (lf 94563771777068) (lf 11611021453) (lf 11611021453)) (node (lf 3288719405) (lf 8412724220483030745172) (lf 3288719405) (lf 3288719405)) (node (lf 122610245001371) (lf 91264834125832) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 100064014286900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 138001460477960) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 828752502127362080) (lf 128108474179749) (lf 128108474179749)) (lf 3260753)) (node (node (lf 12819095703) (lf 9150485880549023481910) (lf 12819095703) (lf 12819095703)) (node (lf 15436726466) (lf 1130500273828397082) (lf 15436726466) (lf 15436726466)) (lf 61030076833871) (lf 3506559)) (node (node (lf 7046750217) (lf 14630764634) (lf 7046750217) (lf 7046750217)) (node (lf 48933972369429) (lf 138000118448170) (lf 48933972369429) (lf 48933972369429)) (lf 16712130791) (lf 100061329932312)))) (node (node (node (node (lf 1335429) (lf 981890277923356696) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 981890277923536960) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 134704671424600) (lf 52232775720983) (lf 52232775720983)) (lf 2056411)) (node (node (lf 927837191354318986) (lf 119858310889516) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387172460461703188) (lf 125352782102614) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269373646) (lf 1044957166320730120) (lf 123160269373646) (lf 123160269373646)) (lf 3408169)) (node (node (lf 10330573011789929414664) (lf 109959619084340) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1597507) (lf 1130507969470382092) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 999889283538616356) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 2886000675) (lf 8486511180285328752694) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519692063694858) (lf 137999447359520) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1007735) (lf 14630469643))) (node (node (node (lf 2483200005) (lf 1026937269984591896) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 954873080621727816) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526963769429) (lf 1130525565414785092) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 1543675923) (lf 8043735273822407524396) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 9150612004428334268512) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025179297) (lf 972878684514615316) (lf 123710025179297) (lf 123710025179297)) (lf 3473717)) (node (node (lf 12684845197) (lf 1026943867054456884) (lf 12684845197) (lf 12684845197)) (node (lf 55530236715013) (lf 134702523645972) (lf 55530236715013) (lf 55530236715013)) (node (lf 15638257865) (lf 8560262118987189125158) (lf 15638257865) (lf 15638257865)) (lf 3285391)) (node (node (lf 55528894341157) (lf 13422477384) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 1130514568150859812) (lf 5436465227) (lf 5436465227)) (lf 2056439) (lf 119855223881739))) (node (node (node (lf 106507) (lf 1035951066443415576) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1035937873914544200) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007624) (lf 84667764260872) (lf 136354476007624) (lf 136354476007624)) (lf 3293453)) (node (node (lf 1220629) (lf 8486511174787770613804) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 134700912082952) (lf 16644571321) (lf 16644571321)) (node (lf 15504007331) (lf 828753601236353050) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 1130514567211335702) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962027) (lf 122058139484240) (lf 131407411962027) (lf 131407411962027)) (lf 3375485)) (node (node (lf 100617059360931) (lf 14630469718) (lf 100617059360931) (lf 100617059360931)) (node (lf 1513262256791027728) (lf 137999850012710) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2007269) (lf 1116987273641295896))) (node (node (node (lf 1155205) (lf 1035922479140732972) (lf 1155205) (lf 1155205)) (node (lf 11215908654132681342992) (lf 8634103163766457532500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1126021967331803290) (lf 101166881308680) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195163)) (node (node (lf 100615985488019) (lf 704564) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015575691422) (lf 134704670638088) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099005867796758692) (lf 828753601639006240) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424597)) (node (node (lf 1318945) (lf 8265096208204882935862) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 1130514567479771162) (lf 44535120437257) (lf 44535120437257)) (lf 13503516619794991923246) (lf 196619)) (node (node (lf 7046832137) (lf 136354475212896) (lf 7046832137) (lf 7046832137)) (node (lf 48933972254741) (lf 1130534359763107882) (lf 48933972254741) (lf 48933972254741)) (lf 13872496543863466164312) (lf 1053942375476805656)))) (node (node (node (node (lf 1597579) (lf 1116998268757737496) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 8265123235300205346880) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 134705745166440) (lf 1777753) (lf 1777753)) (lf 1711434936395595868)) (node (node (lf 3288473613) (lf 128654404042796) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 8412724223781565628506) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160269275294) (lf 693631313797922828) (lf 123160269275294) (lf 123160269275294)) (lf 3195179)) (node (node (lf 10404368998033136959498) (lf 1026937269984591924) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 1130525561656688652) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 828759099599880230) (lf 57731273498697) (lf 57731273498697)) (lf 3424613)) (node (node (lf 15235063971) (lf 1035927978309894198) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 1103509462792863776) (lf 14698504387) (lf 14698504387)) (lf 1007715) (lf 15301640199))) (node (node (node (lf 13221601413) (lf 116556688949272) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 1117002666804428872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526426865689) (lf 1130534361910591562) (lf 66526426865689) (lf 66526426865689)) (lf 3449251)) (node (node (lf 3422773267) (lf 9150539918246993887276) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 9150621013826612281444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958062240) (lf 828753600967917590) (lf 123709958062240) (lf 123709958062240)) (lf 3408183)) (node (node (lf 12684796045) (lf 1117018059967332404) (lf 12684796045) (lf 12684796045)) (node (lf 11953940565910847266820) (lf 1130525562193559572) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 136904835899593) (lf 855785096081817648) (lf 136904835899593) (lf 136904835899593)) (lf 3359091)) (node (node (lf 125355869642914) (lf 126457259802696) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 1103509463061299236) (lf 7449731147) (lf 7449731147)) (lf 2056419) (lf 128651317035019))) (node (node (node (lf 1155211) (lf 1035953265466703896) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 1026937269984608340) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189211) (lf 101165807435784) (lf 52233044189211) (lf 52233044189211)) (lf 3244303)) (node (node (lf 10182981044251920580612) (lf 9150611975841031946284) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 137999715434504) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 8191120065332397817882) (lf 59930430971973) (lf 59930430971973)) (lf 3408201)) (node (node (lf 6375858207) (lf 8043645207327418089526) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1130525562327777302) (lf 125908377182341) (lf 125908377182341)) (node (lf 1126030764498763946) (lf 1071975470918910040) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3473789)) (node (node (lf 126455515504802) (lf 15704342614) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107619411) (lf 1130531060959739942) (lf 6107619411) (lf 6107619411)) (lf 8121147479) (lf 116553870114840))) (node (node (node (lf 385055) (lf 7084369473998944649260) (lf 385055) (lf 385055)) (node (lf 12953460909) (lf 1053958869493825620) (lf 12953460909) (lf 12953460909)) (node (lf 6510321749) (lf 12348686344) (lf 6510321749) (lf 6510321749)) (lf 3326235)) (node (node (lf 12215107735) (lf 15435874356) (lf 12215107735) (lf 12215107735)) (node (lf 175926223028256) (lf 138004279394312) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638257891) (lf 101165807829024) (lf 15638257891) (lf 15638257891)) (lf 3359063)) (node (node (lf 10625756950164884619280) (lf 9150539923744552026166) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729796874249) (lf 1130531060154433562) (lf 57729796874249) (lf 57729796874249)) (lf 16040943823) (lf 11543863340)) (node (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 138000521101360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 136905775456473) (lf 13422362648))))))
set_option maxRecDepth 524288 in
private def p29127 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91435781f3877a3a1200bc1dd0a0a005c0cc81f315fe07c45e14eb184d63ac275cc48d16bd3ade0b782b305ed3ad6136859104d605ac71182f7004200541588ae3037a3ace0f88ba69d63389c757c62102853ab60628e2283e707cc0fb8ae315be3aa60cc81bc95873a941358e270c422b0c00a8e231d2a00f40a24ac39d522b0c70dc16f1c352b0e70e8ea91c46391c752826b1c4e39e4756856b048e012c16f81eb03da3a545618adb15a62bfc3ec810b15f2180c0e382d705f214bc30a8e559caa16223ecc6210b5e18342e087d91af21f5c301814301ca071c277840c9d5300847544ead9d4a09ac713814b05ee0acc73b8df7004200547544eab972a053c5ab4ea9837a3a5273bce77168605345a24ea782962e240a6814f16da38345a64ea584da1642751c04b0cc21a3c040857303a93a861028e93810218cc34f469d8ea61a72585ce9316162c4274fc6170c2a369c5f64e9d805201aa74dc7430d193a665a68b3315ca3a5e08280ee813f029404f8ace9d2b07940f58ade9d27088410d8ba89d231a14747c7430c913a3630b86151b4e2bca745c0a515c53a26084817c9d0f185c30a83bf1d0b369c5ea4e838092020472780f49cfb02d405e8e7c9d0302b40404e7f863e0eca73ece2316d539ee04982f69cf302a40528ada9cef053c0aa8b66961708645854e758b8616dc0b28e27058a0bda739c7550ca139c630b86151cdf369c5bb4d838b56187c6c1873e8c87190c3164e6d9cd23102710c5ab1c421c6a735c18f062939a61e48e609ccf196c3a9864e9ccb197c0404e638c42170c2db82c5062a0bc2730c6170941397e01082149cbb098c10a4e5b82622e2a72cc6170c2a0efc6d38bfc9c1b01847064e578cde03ba72ac3b50d5d394e72780809b4b36940404e518e8619ba727c66f0e86197a6d2c6611b4a03ba726caed03ee3082357c0810cc609dc31ec63d0d5d392e7258b7d02ba2d0a725c15502b22d7a724c54b16ad391e02c805b16d939165b78155169d390e3a9866c8c6f012431b4e1f84ce0ac40ee467b8e6e19ea6f5c6151c890bce31086151bd6387c02f82f31bde099c721823b1c8b068410a4e439bde38fc6124e4185f205f271fc30305620bc26f7c2f3178a2f840f38b0085e7387c6f58235181237bc1794e3d85f20a741784def84ce06646f781dc9c3f37ac71b8e2f0c42387c0b581449c3f37ac71b825d1c3e0bd271dc7550ced38e605e8463023d38de31086151c6b08f4120806304c638ce0cd82149c63185c30a8da68dcb0f14250463b8cee18ce3aa865c800f047c33b867b0c6618ec32e86e50102001c1c94e2f82ca097418382f49bd737ac6124e2d8d0205fa317c0bd009218ba715c2f5012e0be41da817d0102382e70586809c270bdc12e83149bd737ac7138e1318120c0c17a8e29810a0a12713c165060a0bd2709ce1d17ee37ac5d18b01008e02a4709824500b6389c0b9816f02d6312c5b28b811c12042431bc0bd010218be32d865d0cbe18bc31986370d0219dc337817f023e120c0784e2785ee0ac4712c1eb17c1388e0b58df68ccf1a0c3aa86669c431d9c39f4e1f8606309270ec6151c2f018c70b4d9980ca3662397c75b0e5d386e15980f89c33020431e86629c1b185c7064e1784c608420dfc1bf002e071a70ac2b3060a0bc2709c14b0c2e05340a78b8116ca38460308e0c9c1f12846254e0d819604b2705c7530cb5382630b8615077a381e6d38c3e9c0b021404382f69c07099c700c19903b937fe24084bc9bfb35dc2fb4dfb863a0daa3abc019004a06f2321c7650c861d5c30f4df98b8216bc1a9840c9bef185c6fac061025937ce1e484a09af3176c6bc4df1879212e26f7c2b1184937b628d858c9bd7099c12e8c0905e72f840f58b0085e30bcc04882f09bd3185413585890d87024c17a46418bb20d3420641a58c821b0a0d1c1a3034a172a6f3c5d5089a14e43024de585b6378e2ec86249bc301c41d946b58bb61ad2359c75b0d65377e31786e907a137762f484189bb7025424f4dd98be2175416586089b9317546e4419f833e009a6ebc5e70c5937560bd82fe8d7b1d9c35e4dd38a8216326e8c6f50eb61c4a35ac60f0c5918fe35a82ff0c7e1b426e7c7650ece1ac26cfc2970c3e367c35a45fb8b9a17ea6e6c5d50c49372e07682a88def1d2c37b4dc98a6a18126e3c0b3050937162ea85410c09370e0c784c09b8318fc36082a89b7f1bcc37fc7670dfd36f63a586b49b770a0c13e80969b7306a4132820e9b6f17b42168db581da106a6d9c5bf0b6236126d8c3a3075136be25987158e921d2c38a4dad8bae13c26d5c5e705c60a9a6d4c5d108460f6c1fd4d938792364a6d3c06507860c941d24499879205c424c4da58e6e19c227fc4ff0a0e172a6d1c5cf09da368630f871f1b3f1d2c3ae419f833a067c2e54d9d87860d9a6cdc0650c2a2bec6ccc3c50749365e2c6859504be36561e680969b27059c24c4d91876e0f4a305c5d50c15363e30a8a089b1b1d4c374449b95e6118c57d44978936024c24b4d8b8b8216cc6c4c2dd0c49361e2e085b31b0b0b6c3124d838ece1d5a6c0c265042135fe0d0820c9afb17342fc84e51af71d1c38ec75b0e3935e62fc862b1aef1d146bac7670ec935ce2e685e10bf535c61f283e7004d35be23d861309060f7c2324d6d83a607e22fbc5cd0bed) (q (ReplayFast.packedGroup 6 0x4bc59781051df53c460048eb91dea06f4787ce0d0b8616dc01081991c460b2277ec27306013bd603086210c2e0054020803d025a05840a44edd8b0616326f5c1ad0012018430a848502c237dc09880211dfa06c444f8b298c421854120823f04b208523dfc6151de9121602380091c1a018475c829d0c2e170c2db861516520be476e8091029605ac0b682c91bd63bec0278f0f155e1efc78881091d922d7c5a6824f05d21b2c38786630d12020424281809e23011c5c88b9d1712093c17486cb0e1e198c04083bd1c622e52787c16b02da024c04886151e1e2e445ce86271e1a2e8a787ce0d02d605b404980910c2a04247648b5f0c4e2d94786c5150b113bce14e8ec49dbb002430a876510193b1602380a3029e05f40778eb79ca21a123b2c6211bee03140a480671c1a1d945938b7b821e2d12594c0091c1a3ae42e185b716520b0c162816b04ce0bd2594c0091d723bec70680610c4216bc30b85c30b7e16dc7718b5d16523adc0878109164e3b145a78133018a0b24096825b010a37ac142823f0332010407a81c301ca146c5bd4eb79c1a3b8c5ae80610c4216bc30b85c30b7e16dc5c58b45020a2cac7568133018a0b24096825b010a37ac142823f033201040ef81c301ca14bc5bdc40b09e12ca67718b5d03ee03d476e8ba081eb042476e8b6280133ae40048b6f01ea2d9c56a81eb16e62dac15a8b4302123bea07acad500122dbc0fb8b7f16e603d43018b29070e115a594c00916de2dcc0fb8b7f0c06063c16b40f580122dbc0f58b6b16e63ae415a8b4316f6043477d400995aa002475a80091d72170c2db861501ea2d0c161830d16ce042440647358082066413f81bc81eb3bec0048ef31652030c75c85c30b6e3adc1608b6b061a079c5b38b69022a01045bd80e508160ea41c68e7080133ae439a800901ea3adc2e185b705822dac0f78b7f1dbb180c16b4eb79d720ad45b940f58e6a002477d804d009e2dd476e80471de62ca45a18eb70212096c5b380b3050a085c07a8191094612dc09c8b7916fa2c1c1dc83d51e13015c034857b8de21b3432c40f59686056c04581671bd62df45b68e47049e3ae414e86170c2a369c5bb83bd0102197432f86630eaa1d0c387869f0dc619bc39c82050326003c00581df073203d427c8515091a15ec5c040099dba011c75c829d0c2e1854717825d16ce0bd478480a3029605bc0b98b4316fa042402986450ea619b437080f301de00240068da716ee0ef41cc848d10c93b760288efa8e6b2dec76e873506fa2de2781c31d06cd3b765bd86151c5e09745b382f502de05cc5a18b7d09763b7239acf0316fe2dec7798b290b5e17045ba8f0d0e6a2dac75b81e704a6030c5b4804101ca103427781bf0386085c11a822903262c1c5b68e47013600a410280690caf1a8c38786568e6b011c75c825b1e123c2c39a8053021a2dcc15a8b429e1b2dec30a80b316f22d9c26084b113e91cd632487430dda19143a9873504b63bcc5948621050a162c5bc8b8104ae0eec1ea8577096213e45b381df0332068409c823e9e17029c5bc4f09805200b45838f0796d23c16058823505093c0e2d785b70a36181416b8b729e0338bc5b74eff8e921b4277ec61512013bce5b98ad51de63ae416b8efb020a044c5a18b7b056a180c5b581ef16fd3bee30a880c9de73bcc56a4ef98c423bde18681429deb068413082149de73ae45b98615101a04140878b4316ce0ad41868ef196d607ac5b74eef807a051a776c4a3092d3bae12d81dc9dd317e4773c61f0e8e1d6c3ac4ee58d6e1a6639e86989dc73b8c5a2811515a53b8e086810b15b52d765ae8b9b02122be276ec41709562a4276cc0c301f93ae676e8eb916863b645be8ee182e203fa76cc6170c2a27ac76c8d8e9d73383476e86170c2a27ac6c78eb9018a04bc6fb816d16be121c25e89f49d733b7470685af0b823b842078eb905a63b0a75cc6170c2a27ac6c7844b13be125c75c4ee18c2a27447068edd164e240430a80d910193b7e12d8e008e2b1c5425a4edd8c2a256440680ed13bd3b4e3108091010a058476982849db70c0c1784ed9891a277a76bc5db0bf13b567178e230262008400a8e3703793b4e11a81489da314240f147078eb61c1a767c26b0b213b362b5858e8e931d2c3a44ecb8cc60202764cb751c1a2d52763ce2f1c6d3b165a18ead164d3b0e5a98ec19c1a2dca75fc7050e321dba37ac75b0de93af61d28c289d7708545f44eb18c2a3ac46c74eb796d62dd42e185b70c2a2d0c16482a112b13ad61818b729d630b8c4ac462d8bca12243164e6380c218547314e8b82d60bda731c213042200840488df69c9b14746be4e0d82d23832581c02900562c5c0998b3a8ecb04240828b2b02622c0a35ac7670eca1ad2563cb6d0a962dda561cea5002e2b0c5e781eb15d9126e24d8ad4958709ac56182f7002e387430a82bd158e16240ef83b5079a00847118e471c960bdc15e82f505f22d4c0248be7182a091405686ae958f14147264ac384d6005c1368615012605bc0b285890a2a398a3ecc245048e2f1a00bc26d158616441358eb71c4e15ac16f8eb51d62005c1588ac716962e1c57181f103ee04245d38bdf008206f401087d8802f2b0c13685911d6a09ac7138eb71cee387472386170c2a0bc417b82f9012605cc2c4801716962f1c7458bdb0092) (ReplayFast.packedGroup 6 0x185c30a8f2d1e622ccc5f88041018603941f6840b028a2fac02f8235037e06f426e8025067e0e9436c8bed0eaa0ef47714f31832e0b9430a86c70d961d0c387868d0cc6075404084f907823824797c25f0b113cb60e38e4702a20be41da80810cc21cdc36482e4838f066c0e34b2f8bea01f400b8c0103ce013c0238bc3165e2e140848151169238340618b691c362ef407e829d05ae0be402c8f2d0d961c3c33180810782162c7044f2d85d2189c2c58bc49c3705c407d4c0183d63abc6008bfb060a0b5a600cc01166a04145a78e0d1c362dba789c3a517f9386e05c82d705a60be414e8e1a9e1f02e470dc15700b23c3a600c2df0b8616dc16982c917b3030c70a46db8e861b6a00bc07d0bea18842d785c117be2f3c7898e1b1802030c00b8bd9022a2e1c7578bcb03e22e9c02080e5027210342778f2b837e070c713c19b0479005e7898bcf1c362f4403e8bdf002e095c1248be10b162f2a70dcbd3169604245c38e2f1d9e389a5e9c0c31c35005e00b8b0f1e262f3c03e8bdf009a013c2fa80470c422f4460080c31c2a2f4c7988f1586260b5a5e9c0c300ae2f3c5e986150102196c33087530e6e193c3648069042e03ec07e808b01220a741088bc7043e086c78a82ea9c2b058c07d4c018b8616dc16482d297a72f4c5e8815702b630025e9cead16d605540a68b4b1c2a2e1a00bcf13179e01f45ef813316d6005c5e98155029a055c5a58b871c2a2f4200bcf2b179607c4124826f0fb22e9c5e8822f002d3cae1218f17178e09447974f1780be1854116821097a73c4c5e7807d17be17d45e98f2d05ae0b4c7958f1704da3c544824f2d82662dac02c804f00a2011c0f88bcb1e62020432d87530dd23cc41e88bd697a73c4c0998b6b00b200ec5e7807d17be013402780510bea011c2e185b705ae0b4c17c829d1e562f441648f17018603941f6840b17a63cb40da833f0db21d5432e80811e633a1c797c58b17c13cb61368ba71e2a08d417481bf0d8e13743a186db067d3cae18282b3170e04245a54f178c4204e41894f13979e17d45988deb020a043c5a58b871c1a38545b58bd100b2055c16b82d305f20c3414e8bcb04923c3e172811d0d961c3c33e4ef99cce020277bc03d045e3bce0cd81bc9dc71974040463b810218ec08e4eaf861a0b5a6c6c08107aa363432d4ea984be1632722c0a301362e1c0988b0e9bd702e405b8c0196d638345a5479180c61efa336ceff060113c60588284838f18540318229042501f6296852903de07d40fb851b0c421e440e384f1180201f45e78ef7179501f614e82f9008e37ac15a82b11df22dbc59a8e45169e2fec05c802b020a03bc336866f0ea61d0c32286c700a601f41724b7b820a2dea6f5cbb117f2066412d81df1d5e170c2db8e2f0586058c13f8edd037a004c6dd4c018bea30047898ef9175a06640ee82690b1d30061698bce89e3071c17c851b0bea011c70684f11bd62f3c5e58b4b16623b6c186802b020a2f445c3815b014630040294e1f8d0a05f26f5c2d31e253006748817c89e338342d785bf180213c45a484f3165e04144044c018b8616dc5e78bcb06060b22278cef51e1e06f470680610c42170c2db87bf09e204c4763823d061a0b0a278cef51e1e06f431084f1046a2fe4158831289e301843df8ef51e1e06f4310827f0479071e28d85f50c4216bc2e185bf0b6e071c0308e0d1d5a04cc062812f06220b4c16487bf18023bd478780e5004e070c1a584f0980318842d785bf09e608fc78b41c78a3617d40e38c011bd62eb45fc8bcb1c07066470f4deb85f20c0c7178b73179e2ec45c78b531c0602f40848ef2980317d428d81c70c42170c2db8c01061e2f3c5d882c31dbd30062fa851b038e18842d785c30b7e16dc39a829d05923b8c5d68313169e01040cc8ea9038613c46f583530816300408687fe9bd718840728139003637aa771c2f9061a09fc7954b5d9dc62d72795cea916d22d245c28f29817a3c760848ec49d5301047544f17837e20245a4810917091cd62fa82d2838f071c78b82d30e693c5e0618df982de03e20e3c1c705660af45e741c7818618842d785bf0e6a0ad45d38bcb00820c340728145046a071c1ac84f08e6b18841878bcf0e6a2ec23c8c52d03de07d40fb851b0bea16bc2e185bf0b6e3c5c78e8f291e560b5c5d88bf91c5e2f3c02081990166096c16181c303be058c06184f11dba039404b840b1bf21e42791c04701363c8a795c2d70c422f3c5d88bf904b602cc1428235028d3ca62fa862102860b5c3108bcf17622fe40cc8041037a3c9e11a81449e4b041459c4f2380d2014c790ce8f0ca53c7e05e80ee9e3b17d40fb81f503de3c5c78e82d717f13c7670685f50b8616dc77d82d705853c6e23d83df0906119a78cc4831571363e0598d8e9e2f0b3c5e78f1397623b7c5fc4efb82d6097417a4deb8f7e08f26c7c1611bee008470680610b8616dc71782c904b6077c76e8096965301ec11f448580b6080a004ceb9001237ac6c78efb16523c3c78984849e2b3b5c0fc86990e993c4e70680610c42170c2db861502c204c476382c903921efc11e826d0166096c04b81df1dba146c29a81f90d361b5c3a88a071daf173476b4b299df60024030848502c237dc098802116513c46310825b050a02140588df7018a052277dc0091c1a37ac7888b49090a))) (q (q (ReplayFast.packedGroup 6 0x2e1c084816b17a2391408d80090296024c04880470c2a016c12780810cb61d4c3228e3117aa152c5f085890a062f7c029837f17ad3c56014802b161e04cc59841f38c2e18540f94ee387823c347044edf84ae2fda5fcc29d01222fe476f8e010c2e18546d38bb69dbf2fe414e80930122022c30b861503ba078c01283a503ea142461e4bf98f220a7408d800901222fe42a58c21175207d40f1850917e930860488e0097f30a7404881dd03c6066428a8bc50a1207d462646798ade046c0048e0d16961e445a68bf9053a38c45ab854b16ca264c5b1867903ee2d3a5fcce0d02da2d7c5d6816b16aa15bc5a58791169a093c0b08b450146052c023805b0102198439b86c917f22d3c17d81f705d22d8c313899316c92fe6706816d16be2eb40b58b550ade2d2c3c88b4d049e05845a280a30296011c02d80810cc61c3c39c809117f22d240cc81df09f2308428a8b649da712b41ea4c218c4e15e25fcce0d02da2d7c5d6816b16aa15bc5a58791169a093c0b08b450146052c023805b0102198439b86c9010a024431081ad03ea2d8c4c98b650c4e0ba417c8b290509264e04980910c2a14142c446799c1a15bc5a58791169a046c00480930122022c30b86151dbe3bac0f18b49004a07d41d28b6316ae14142a58b648adf05840b6816b1c1a052c0498091008e170c2db861503920b2433c856f168a2d545af80a304a62eb44c98bf90102197c3a1868d03ce2d240e38b4d032e075427c858916ca189c4ae49939c1a15bc0f58b4e8adf05844c9856f1773028c73c8b8a8adf264c33c8e0d02d6170c2db81c90592046c004816102da052c0498091008e07ac0f38c0317162cbc2b78737186e3a72582c3c11c11264e08d800902d6079c0f78c2113262ecc5938c3093270244610816103ce07bc70586791c1a05ac2e185b703920b2408d800902da052c0498047177215bc39b8e9d1da6152c58289931e0a2ef2769c16102da30b461b8c4b1d7b162c6244c2d985a2e8274ec61712a12c16023816103ce07bc705811b00120244049814b02da19e4706816b0b8616dc0e482c9177215bc39b808b0c2e18542a58993160a30ea4c9c6791c1a05ac2e185b703920b240b086170c2a189c4c98c371c83369c5ca4c378d0e19c40a58047021203cc241817e9773386474e8bbd1786162c5e28e41177130860b081e703de382c33c8e0d02d6170c2db81c905920be46108c371c323af45d4827f1cc53af60b0816d1d3b071c5f98bf50b162fdc5f78e41897a189c25689989c67198439b86c89c332e240e38b849c17028c0538b96986f094c33c811b001205840b6814b01260244023856f0e6e1a1c36482e9184a2e745d08627185b162c5d14c2582963a22610c679023600240b0816d02d6052c0498091008e2e445d980a30212071c5f48c018ade1cdc343817c8cf3046c004816102da05ac0a580470cf20a845c88c2f03d6079c0f781cf014604245fd8bb31862071c5f4805b164e0be42c58c3318560f0425680811c16060a593c1c717d2024c048808b0c2e1854782858b1866152c6148b059cfe0e9233cc16b1c1a19e40f5868e8cf338340b68b5f175a05ac5aa825302c22d14051814b0122011c5fc80810cb61d4c32786791d3a2c1233cce0d02da2d7c5d6816b16aa094c0b08b450146052c023809117f2020432d87530d0204cc593810f03ce19e25fcc05b00ae2d3478b8b04975b185c30a83bd135f369c5ab46a3842e01a458b468f97f60a845a7467982c238340a58b49168a39047694633829602140488621047e2e1472082848adf09340cb805b0c2a1984347808103aa13e42b785891c12312a13cc25d1d1501f605e815500b60a84026c11d1e3e394433c401780fa185c2e185b70c2a0144027801703d6079c0268bb117f230840e38be70d460234048809504ba097c60682c1184a18cc5a980f90042005401183a5182206f42a582791d6226ba351c1c717ce09340cb80470b8616dc07a8b8f1c5e02cc60682c10d462d4c319c2a1021a30641c3894a8c63004404086330c611a8e02d80e702c63b0c07c81570042006c00a8097076a06f404082170cc6080c38786a281eb170c2db810f02122ce45a980c301f603f40b782c0809b005c0f381eb00fa17d4026824304a609345978bad176638bc18182b301ea2e125d6c1c717d238bc18182b317d603d607a8b5c965f18545d68be300c638ca026c01703d617d43108c01009a2e2c0878109166a2d3c5e98f14809b17d403e80171802079c026804f00a22cbc6168bb3170a0acc61b4c2d808e071c5f5810f0212045461b8e0d0566391c61642b385663b6a616ce0d0c42185c30a8b3b1d9230b402080c3029a039470d83ed081605146178c2700be08d40df81bd09ba009419f86d90eaa197404083b5077a3af261bc10916ba2d5418180f497d72e4418182d6965f17d400b8c010c422cbc06b8b7b1c1a050a597c5f505ae2cbc0e382df0bea005c600804d009e014402385c30b6e0be45f58b891656016c169829d059238345b38157186e0b9479886cb076a38625f5cb2f0bea005c600804d009e0144023811505a6054417c82df0c42170c2db829d059238345f58143186f38343108041018603941f68145046a06fc26e83591c3630dc19f82e50db21d543624bf18186386a5f5ce0d038e391c0a882f90c42) (ReplayFast.packedGroup 6 0x7ac150816713662cfc60e830d18051a3e0e5804d01ce03cc0488ba916622c9c5c88b7500b207ac0f381ef181a2fec186868e964f0244073804d17522cc40e58e7501e62d9c05e8059029607ac0f381ef171e2e2c70c8ba1164e3b6a4f1c04d01ce03cc04889e317522e6c5ba8e7516cd2ea60b3817317212e6e05e805913c60be40e5804d01ce052c0488b3103d6079c0f7868f1cea0bc45c78b8b1c322e84593c29d1c16093461683c11d06105c5cd860317d51a3e0a580850122011c3478bfb176630c414281c71e0a162c593821717d22c5c619824d01360f047504b858eb62dee3a085aa966330bc73a8b9c93c70be40e5804d01ce03cc2e185b705be0a841648e9d1d62278c5848b31167f0164129814b010a024402381eb03ce07bc6018bbd18920a140e38f050b16085c5f98b1f189631040cb809b07763a4c1014b318542094c0b380590296011c30b86151b4e2e5424b838f09462e5c05380810cb6197c3a987430dd219bc1e780511e3d2c265be816716cd278e15089b39d3a2574246894e8397013407380f30122185c2e185b70c2a2dac5c38e7502ce0b245e88bdb039618bc2318e848c5f185c74e82e313dd0b8630b89a6839701345c3816717b6185c0e589b3134e12344d241cb809a06145c3407d81da278a026c04d00fa072c170862f053a3b6c5e7462f809a01f40e58e7d1e390b8603e804d0396024c0488615179616442c481cf8a0607dc5ef41cb82e6028c079814b0126022c02386170c2a0b843178b090d0a1a1c3a187370c6a198459881eb039e072c5b78c0300b202f40408011077a0c5c7894b318146052c023800103d6073c6018081077a38c45fe4b098296028c744462f85c20a740b98edb183a18bc0f38bb08c5f03cc5b980590212028c0a58047038e2f9c317824d01020ef47188c1085c305cc08480a301e6052c0498091008e07ac794800903ce2dbc5b481c718022db203ec07d05c207ac026810903de2cc458480f30c2a0244045821100122dbc5bf8b6d0b162e042a58e7096630b8403e81e703d601340bb80f30c423ca45b78f2716d12cae13f831285c301f41704b09817a3b1203ec17701ce03cc0ba804d00fa03cc5b581090146052c32446ef842e2c0a324c0bd00b22cac08e407d82ee039c07981750212028c0a58093008e188430b82a116ea1a3c02c80bd028a05f434286870e861cdc31a86490dde125c251807d00a600441b8831706cd01f60178c27074e30ac6c88c28809b0be4026807d16111a3e048808b0c2a064c0cb8eba80fb0a7417882a10212028c0a5868f02fe1a143a1864900fa30ac1b8809306ee3c0c613468f82ee03cc14e82f101ce05d430b8eec80fb18840bb80f3028a0a7417882a116ea039c0ba84810212028c0238053005a07ac03e868e9657185c33b87550d063bb40bf4b0985f2013414e82f102122f441718810960700a4034467989f216222b7cbf7038e2f12026c2f902ee03cc310814505c215bc02c862102ee03cc0a280470212052c026856e8c6702f408e407d81223c5c7828bbd175205cc03e8bb28adf03cc04881eb03ce3c1c5b742e181e604240a5804716d60164026c0bd009903ce0a580930122022c30b85c30b6e1854706816b02da05842b7867905c203cc1648e4517a22f6c5c38f151e5a2f1c7318215042e00941d28bd500ba18cc17d8e9d179630dc78b8737161e1954034463382123c54722817d1d8a1a1c6f58737166219540998069161d03ce04980910c2a1e4459f86331dc603ca319c05b00ba3a7a079c79105c219e40b0816b0296011c0798be91712028c0848b030102197c31987430006395a581c7910126024430a82571e1a2fda319c67902c21e445c48109014605ac5f48b3f010a024432d87530c9e1a0461282f905f62f8c1428b2b042e01a2079c67902c205ac706814b008e3ccc0798b7b02122e44584824f0052020432d87530c9e01a410b821f1dea2e12079cf3305c219e40b5814b008e03cc0018b0301de093c72940f382c218cc5dc816b0c663cd459f82e10cf205840a580470102196c32f866116561d4c3a1873718421a0433786c9043603cc5c58bfb02fe12241754f35849e09145fd4633967e05ac0a580930122011c30a86331e662cac040824f04a23c346194b2b85c219e40b0814b008e185c32d865f0cc21d4c3a187370d0219bc07780f3016e2c2461b817f0912214a584cb0902662caa799c1611c1518ce3c8811b001205840a5804700ce026c61082170402087c040865b0ea61a043198ef583323bd40de4c21813605ac0a58093008e01a4791865106e21d5432e8081049e0944619851506d92cfe3c882e10cf205840b6816b029602140488047185e2e745f980a30212016c1278c210102196c32f87530e86193c340866f184a03bc17c82fb000602dc6018b3f050a04cc10b8069163d30860b686170c2a2e9e5d38bf99b4e30ea5d3c093012218541df8f0d18950b86170816d053a15bc5ed8c21177a1e445f9811b0012024c048808b0c2e18540fa81dd189200944c983a51896152c61d42e18cf215bc0b0816b0296024c048808b008e185c30a8bf91c8a2f445c3810903e63c547968bc71cc6085410b802503360e945d38bd500ba0b843aa865100d22c3c78b81f117950b8632e868301020b840be4f2d8ade3c540f9867902c2)) (q (ReplayFast.packedGroup 6 0x18544f589ef1366189c5bf49b38122024c02681f3014e0e446224649809a07cc053879117dd15c60f980a71c6230e4173846303e6029c0b38c4085cf382c0f9c04d0126024430b861503e6369c1c88b3083e703cc02687911c8e052c0498091008e0b9c0f9816302ca059c5938ba7010219743aa86770d3e1b8c1c886150c2e369c3248b3f0ae226ca59fc57116c9192674f8b4d1c722fca2b8c0bd024507ce17380f3009a1e44723814b0126024402386170c2a07cc0b98171164e2e846d381210cee1d5432e8081167e27bc4f586490ae22e8a4d9cb5516ae003c1cc41f3809a1e444d98ba10122024c59382f304a207cc71f8be6936701345d382e701e61e44723814b008e020432e87550cee391c0a581208ccb369c1cb8c288c67199404042e781e601343c88e470296024c04880470c2e1854173816302ca059c5938ba7010219743aa86771b4e18cc4d7cb5f08c62d5a173c04d0296024c04886170c2a0b9c0b98171164e26cc6d38391167e19244d74b3f96ca0efc5ab4b27964e093c128839118652c9e3c88be907222c5a4d9c2e702e203cc02687911c8e052c0498091008e185c30a80810cba1d5433b869f1b4e0e444d9811d001602f41038e4916c926ce0268791164e2e224d7c9af17451c3658b8b628c6f003c4d942e781e601343c88e470296011c5c58ba705ce05d45d082f304a2020432d865f0ea61d0c340866f0c6e2d7c5a48b9c8c6f01343c88b8b01e60b9c0ba8ba105e609445d38e470296185c30a84631b4e2e545ab81090c6d0b9e0268ba70f222e2c0798e470296011c30b861502de2e6c12780810cba1d5433b869f174204740058203040e085c173870d18950b9e079804d0f22391c0a580470102198439b86c903e6021404884631752189c59f82e6974f024c04886170c2a0e445828ba69753185c30a8e0697430134049809107212e6e30b8615185e369c2318c2897173a7c2318bf296ff152c6144b6397d209446194b49821205f471e8f1e9687102c22c4b3f85f20a12598c04d0f2203cc597c009158e2e021ccc54b07312c9e079804d0f222db40a581710c922d3258bc24f1dbd2c2614e81dc955f38fc60e4a259d1e1bb24d9c54b07290e4630a8f0c801f093c006800f02460e441034649821219224d7c3bf0c2e18544d983c102ce2fe24c9c00f072907ce0f985908d1f042478f44918cb602020f9c04d132616520e5cf3504922fa2026c621039601340b78163135e2e1c5e88bdb03e60c4c5e582fb097a2f5c25689a883e701340b189af170e028c0798b6b00b21a3c0a5804703962f6c0f980810cb61d4c37484910b162f7c5eb84ad06fe0f524d7c9af0922072c0f581ef1d7a300a08fc65d0eaa19dc08f49af83d607bc0798491155e01340b1856b135e2892557cb6f0b162dfa512cc2d171526be0498615012212442c4804d02c6072c4d789e38a06301a4d7c6150c2e162c25e8c431b4e12b461e846313c91a3e048804d02c605bc07986210d1e094c123824d17d2278c5fd468f812201340b1816f01e618845e8824f04922f1c4f18bca892301340b784910a8f151c12a825717a1151e5f082531865124634781cb0922312c0798b8100b2052c0238e09010219743aa86770c2e185409084631c0d124634781cb0c2e18542488bdb0a8e0efc5fc45478a8e2fcc0cb80f316fa01640a580470c2e1854040865d0eaa1a7c103870d8a962fe22a3c0910116185410a819b03ce2ef2248c04d02c605bc310861709220c4c2a3870d135e2abc5c38bd117aa2f2c3138a24955f02440f581e7165d289617d846314491c360798ef08a8f124407985471de1124607986170c2a12440048b6b0e1a369c563470d81e6071c0f38b68892301340b1854709222e1c0f38e1889230f04347814b008e01640408547135e198439b870d0cb61d4c327804d02de02440458615155e189c248846317da084478b821716062c6a557c0590122022c30a8be904223c5c10b8b03162d12460268163029612442568bef01e6024431089e39e2e05124d7c0930122022c30b8615071a0e9401282151d3d151e1e0868f0296011c02c80810cc21cdc364865d0eaa1b8c026816f0c2e18546d380590782052c1518c2908c60e5e2a583968547185c30686150c4e27bc1758a0908c6118422f85490a8e2f54566829f85460a7c6c146c78a9627aa347c04d02c6382a026c04d0122022c30a8b4b0d1e2d3410a819b03ce2d22347c04d16961a3c5b281eb03de2d3c2c58b628d1f01345a5824d03962d7c5d680f3168601640a58091008e185c30a8e3116ae118c2a58aaf0c4e2d5473a8b450146020432e87550dc60e5a0e5c04d02e22d2c0f58b4f03de2d8c2c580f3168605cc5aa81e71692071c5a681cb00b2094c0b38b450146052c023868f16ca185c30a82070d3e1d546d3865d16ae0efc040468f82e201345a581eb169e07bc5b1858b16ca079c5a481c7169a185c30a854b135d072e048808b0c2a064c0cb8215169901362e185b701ce01340e589e30d1e0b7c16486c69367185c30a83bf1c811e2e71980808d8f0a8412980f30296024c02381eb03ce1b1c5b38b0916e62dbc5b4830d038e3c2c3c58f3116d91b1e0f381eb0542094c0a580930122011c30a805913662e2c7058e19032e257417286c70d921d0c39b868d1d46075433c8ba29367) (ReplayFast.packedGroup 6 0x4840ab81550b5e2d52090c00d0f220f2c38681208b5f16bc606412180b2011c040865d0eaa19dc07981208b5f0ad47758021020103d60ab8159185d0036026800d01ea39a45d040f5876a39845e1400d81ea003412e804d180103d607a800d04ba013417a8e2f01e6185c73084bd0b5e2e1c5ed84ad0f6636ea2d7ce2f0d46097402682f506060b7c07985af0c2e16dc30687ad0546162c6dd86070f721ed40f785cd1af11eb6620804d04ba0bd417c8c310f593106026825d05ea0c0c7178b8e9863016402382550102196c3a986e90d0212b40c180511da503d6006804d04ba0bd41818e2f01ea05345c740f587960034179825d009a0bd41818bcf009a003412e82f506060be47178059008e0954040865b0ea62e3c34080f502f91a8e0ac814d173900360068c2b001a013430b86a3076a12845d0c6170c2a369c62083bd18711a8e0ab8059008e00345d085470d452e865d08bd6984f30fc6224c258dd20f521cbc7550dc50036006804d0c2e0e5c2504bdf80c6096404b4397879200360798059008e185c30a8397178600346178bd102b2369c6148bdf0a8e020432e87550cee1b8c613839297bf013412f858b073230c45f4837f049a003a5e1c6170c2a0ee41db8bf8801b0e5c006854700b2055c02386a3810219743aa867702ae03cc2b7c0590241047e12c8398801b055c0798059009a011c30b861504be369c2c58399001a047c5ed8bdf178e0dfc127808113de196c3a989d70dd212241ea411f82ae03cc02c804704a6020432e87550dc6003c1bf83931879003e0238b7e801b055c02c8047001a003c5e3811f049e02021ccc61500c608441408096823f03cc02c811e801f055c02c804704a6020432e81ef03ce1d5461e8bc30cee1a7c00781c717e90e5e0798059008e185c30a808f012a0ed41cc8c2f02b2369c1e58c290a8e0a8c040865b0cba1d4c3aa864f0dc60e4c002856f072e2fa22b7c6150c921a8c1084399876a03cc02c80470c2e18540ab83cb0a8e020432e87550dc6369c2b78c2518860e644f786271875310e1c98c331d3d309602380f307960ed402c81570a8e020432e87550cee30922b7c65d0eaa1a7c33b815700b22ea42b7800f0cba1d5437183b501e601641c98ba8987f189c4f74c37897a03cc30b8c4b174612b44f24c338c920eba613c0f300b230960068122935f185413589ae9723046c0a68e7717220af417b4c219c5e30aa608c6170c2a301e03283a498030bd41818c1497d7092c12a8bca978b0a842a58958977b12047364bb984b6025a5d9cb1d0c922fba31bc6770d3e1b8c31b4b9b84d22e6a5d6c377079d15e61d2831f04b615e404b4ba784d20e424f1c1eb03de278a5d0c58b03de310a31bc15700b218da5cdc5890a0a16525c5c3cd18892c7e0268e6081e703cc0268e688adf2fdc03187bf17c2079c2b74acd8492094c5e54aaf8c2a09944d7c5890a061652377c617009a07ce1e684a081e738c407981f3014e3102324c2591e2d07ce0f980f31876192461786ef17b62abc2c846ef81e61bbc3d6c04d04ba2e2c17a464983e603cc62583bf00b2011c0ab8257010219743aa86770d3e1b8c32487910c6e2fca324c1f301e6312c1df805902ae011c12b80810cba1d5434f8bdb0c922fcc2a58197040d19260798bdb03e6312c1df805902ae011c12b80810c921bbe0f58c028c93018c32d87530c9e03cc02c861504b23c5c10886ef163d15e605883b28a932d347948b8888c307ac5fd42a385e630ca079ce3101e50a7e04086630e1e1ce42bc40f383e6118c582815900b2011c61c80a701e6090c04086610e6e1b2414f8bed054630a4133825d167d0a8e151845f84b61642151c463054630fa14fc2590b2103ce2318c39014e07cc61f845f08c22c140ac8059009a011c079864917da0944040865d0cbe19843aa87430e6e1a7c33786c9053e152461482f70b220a7415e8e2f135e1a3c5ca4549987e189c3d680970a9202cc2c84549987212f45ca84ad13f10a7e0268bd5053e30a45d382f4853f2f540cb8251159a056402c860d0c4e080c10382eb0ace152414f46498c2a1922079c4631872029c0f98c3f160a056402c804d008e03cc5f682510102198439b86c917422e6c17b82f5174e2f541588c10974f07ac608830317f92e862318c3f04a2056431382eb053a0a8c768858c8547056412882a281e7023c231861501e507ce0f98ba104be09a45d34ba187962e825d3cc0303d62f6a5d0c6150b1207cc1c8850317b607bc6244b8b860630725bfc0811bbe196a589c0a501362c4a5b1cbe3169307ac5e341f383e609a412f84630c2e18546d38b3f93662ff20f9c6170c2a369c0f94b31890e26ea0f9c615079616240f98463009a30a461c82f5166238bc6dd84bd172a12b43ce4b318b2a2ff428289b383d62f520f9c6170c2a369c0f9824f1366118c0ac8059008e26bc61c80bd014e0ee431d49b38c2e18540f9824f1b4e01642318c39014e056402383b9010219743aa8677009a047405a80fa83e7118c4d981f31d3d26ce30a8bed0c93018c079c7bf01e515c677c806885cf086456141f380c618541328215004a185c1e383a481e708545ea819b03ce2eda026c0f303e6029c5bc804d0126024430b861505ce059c7188571072219244d98c3b0d8e312a4d9c6490ae238c417381650c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x243c88741008e196c32f87530e86191433780f30a962ccc74c802b020a0a7402983710a8f077410cc09506cd03ce32d87530c8a011c5a0802b020a014c0fb8371189a14241b54017801a013430b80171be603ca00bc00f167e073c2a3800f03960184706811f0c2e01340968021016a03142a6867103fe1b1c00b83bf04311b1e731821700ba185c030804d025a031405a811f1c1a011c040865b0cbe1d4c3a1864f0cde1b1c0f58f1500d22c3c1178eb28d8f011c5a78b350dde2f2a338c671163e1b1a3a0c74116c915e65fe8be30a9630222a6c615012a08543df41cf801e0f2c332800f0796072c030804d0c2e04b4011854d1796073c1b7454d801e0f2c0e58061009a185c0968023001e278c1b741cb801a3bc208fc0a3014a396c589406d9e6a072c5f1400f801a002430b8615001e01b4151811f0a9608766d38c28823f01b42a6825917d101b6007804d0c2e1854036811f0f22096c31780bf00ca15e208fc6170c2a369c007854700da013430b85c30b6e047c706862f0592128412c8e0d001a03cc3638671043a2f545ab862705422572338c61700c2013409680c5016a38340068009008e01741df854b178e2ccc5a68105054203bc33887370cc20204051809b171204c458846c7801a03cc30b8061009a04b406280b51c1a011c5fb8c4b155e016c58286710e6e19843638080823f013408f80be8d8f028c04d86c68c5f188430b862e817f0034597406d801a002430b861500da2b143c887b917de152c05f4ac9969a3c745c44ac5801a01b456280f3012a023c007804d0c2e18542a38b791c1a04b401080b5018a08546d3868f0f7d2b1604a808f001a002402686170c2a2e2c1e28b79187204b42a58021042a2fba036c095011e003c006804d0c2e0f240798ac50f222c5c036812d0042077c563c5090b192b1600683c901e6003c2a380a7012a023c02686170c2a01b4706812d004202d406282151b4e1efe1da800d0012011c3df805b0102197c3a1866f155e152c5ea8b570dde2cf2557c04716ca2d043778be08f7f0ed404a808f008e18345e38b4d00ba0a840408e4f1d3101b605383b5012a023c0068009008e185c30a8b811b4e2b1c5bb81c70c92084402e8b69160e085c040802d1cce01b23d6c15b16ca2d5c3a0c54b16991bbe1508e968d8f2e8c0988b228733094c5e3400f84be003402686210c2e003c5ba8061025a03141e58398801f097c006804d0c42185c1e5800f16f218be030812d018a0e663178096801f185430b8da7001e017c1d7400f8c2a185c34783cb1b4e097c2c58399049e016c006804d008e39a404b80f3178602cc040865b0ea61ba43638c3d06fe003a363c58b0d1e15ac6c883d106fe31242568c2c8d1f0034051809b014e2e5c58e813116f10e66006804d0c42185c1cc879116da018409680c507962ee4317c0b1016605222a6c00d009a185c30a8b7517d201842a643998c5e097c006804d0c2a0f2c2c4850307323a7c5f78bc717ea01741db825306fe39a4079800e8c5f026c0538bb28c1b003402686170c2a2ddc5f6854d9cbe04b2079c15b02be2d7c7068b7c809f2fb40e38bb6801b00340798617009e20122a4c1eb1d0d139e17d89a685c318bc170421d8c2e18545fc421997ee018c3df8e24817f369c61c40179cb23022006c00d0b22005c0068219017e2f5a10cc1eb002e00345ff4017802e0eec1db8bc30dde2ea207ac2a112a1005e0068591002e0034060c3cb135d005e0068017017f0f2c3324017809a185c1e580f50a9a15242a6856b001a03cc02c80470c2e183430a82490102196c32e87530eaa191433b869f0b2a146c34789eb13de005c09183770016030405f8203043a086428189e90992178c27d87270e521d9c3ad871b0e82139c2d589e7158a13bc565468f801a15341e58aaf169115362b5800d01e6016402386170c1a18545fd8ac902ae369c1e58aaf17fa2e9c5f18bcb159a27ac4f789e3010215344f4865d0b2a178c3aa851b09f619dc39481230eb6030405f8b7a8ccb18545cd454983d62f4200bc00d01e6016402386171372048c001859500a6150400b89ec8723151c5f58dee82431f641268bca801b00343c8825b02420ed42a48391160a03cc0268bbd0d8d15261da83bb076e2e9c5d44121801a096c02681210a92055c6108b908a930484006825b0f22016402680470cca38bc17a82f705f20a7415e87ad07220bcc34785488f5b01640238bef0f721a3e12880810cbe1d0c3378047172e1a3c5ac46658242003412d879101e62c9c1c88c2b0cca1eb2593c3c907961ee461585af0d8d1ee61e58c448ccb185c6134121801a096c0268617024219940ab8b911c5e03d625080f48ccb199400681210f7238fc58f8c1c8f73199471780f309021ed625e86a28ccb04840068665174e1eb63c880f3009a185c25086c78c2e18545f98c4b1b4e1b1c61d466580b2011c090800d04b62c9c040865d0eaa1b8c3c880f30c2e18543da87ad0cc91ed60908ba700191eb6090800d04b603cc02686170f5a12040798617187e30da3d9c05f00ca0eba3d6c0b30f32025a090c00d04b61e44026812105be38bc17b8e3f17220a7415e83cb05e601640238be704a2020432f87430cde2d4c78f8109171d1a8e30b89ef13ca12244eb466597d2199415145af8c2e30fa090c00d009a) (ReplayFast.packedGroup 6 0x2b941df854b0f4a18dc101c7550cba0a8a0f9c00d039f0f2c5d340f380c63602006c04d001a072a027c009093616bc57d400d801a1644006804f01ea099430a8063042a066c07940f580122ba2079c0091d2a2b8a027c04f01ea058c0b380f281eb013c00686210b8616dc18980f502e20b240048ae315d22b6c56982fb05422522027c009009e2bca08fc661010103d6310800d0626002430b8ae915b6126c273404f801a013a05fc3b71d01013e566815700b200245718af515ca2ba402580ad076e065c040865d0eaa19dc34f820304362b3c027813915a202e408e404f8c2e07cc0e7400d801a01360048ad4801b072c0048af3017e024430a808b009a084410b8649038e003402c814b023d01362e185b7009a0b2400680f4809b02fc0b88163001a12f400486171602126c57d8af515b6189c2568aa4801b016405f814b0126024430a858b0b1213e40068bd5187a012c129804d16ae02f4150804f032e0754348870f0cfa0472027c1e9009d013661c814b0126058c0b88b95009a30ec5e180810cb61d4c3748ed306e20dd47818c34801b30cc2e185b7043a0b2405f80590012003413c800f15c6059c00482f305422b4a179c1970096024404986150b1213e40a5861712b225440ea838f0d221c3c33182a3802e020213cc5c30b6e087416480bf001205d40c2849b05c1087605f817102c6073e25e800909361a8c57d41cb80122bba07ac00901ea2b92090c0091601047e0048b01077e2b8c025811e817f30cc05f411f80122b8c57a8adf159e094c01980a10ae103d6004861515c62b4c5e28b0081e7170c2db82c90012185c5718ad315de126c07a40bf801e02fc00486170c2a2bcc580854b13d639a424d40bf84be02fc05983cb012e39a4004861709361e62060c00915e502fe0048e6915f639a4004849b1cd21ed2026cc3901562e5200bc00915b602ac57a400f80122b92006c00d049e09345e8400d87322fa2004c04d001e03cc004826705ea0bdc17c829d057a00340608e2f1cee047c1e2862e801b003c004804d04ce0bdc15882f50f2218840068017062a04c471b80bf15863b5458540bf8012003c00b8591009a0034030826705ea188417b82b1062a062c04b83cd057a03cc5a7815d1805005e006800f0012013413382f7057a0a7417a82f90f2238bc31781cf023e0f34179400d801e0024026826705ee0af43c880f31cee392c05f8e2f0cc90026007804d0c2e18540048065039638340968023074a02541e282f505ee39d417c829d023d0026007804d0c2e18540e58061025a008472e861703960184026812d002a00847068017001e0034004812105e615e40e781311c6e2b0c0de8b0a84031cdc33541cf81e600340048ea70a963aaa090c00f009a383430b826b05ea0bdc73a82f9053a07cc08fc61700c2013409680b51c1a03cc08f8f1d02ba2e7208fcb4502a62d7a079c11f0d1e073c079800f023e1a3c0e7804d04ce0bdc15e829d05ea0be43c880650c2e38bc090812d04f218bc05a83c7159209441794121809a003c3478121039f047c032804d0c2e185400b81cb025a008c1d28095076a0f1c1c881ce823f1a3c007811f009a099c17b82bd0f22087410080c18b22030400742018c2e0a8c030804d025a02d400782f7053a0bd417c800d001238bc3b28ac9040209fc3e142a3801e013417a800d001202fc5b6824504022dbc1e58dbb04fe1dfa10ec00f023e013413382f705620bd402386210c2e0874030812d1d5a02d413c83150316025c1da82a30102016c02e860c8547003c026826705ee0ac414e80470cbe1d0c33782a31e4a03ba151c00f009a099c17b82b1001a3b0a13cc61700c2013409680b50042003c13382f7057a0a7417a82f90f22011c717862f0eca2b2404483b500b638ac040846116890876007811f009a048613382f7056200345b9411f801e170c2db8121043a383408f82439df609e418182c4843b0294051800f001a3c045b34121801e013430b85c30b6e185410e824305ea0bdc17c829d05460184706812d1cea0b1401080b5060608540908ac88547003c026824305ea00345b582471d6a2dba10ec00f009a185c30a81cb00c204b40108e5d043a005c007800d00120a8c17985490af10a8e10e83b5001e005c4d7421d801a002400b800f0396073c131826b0af20bcc5b1854b1365073e30b8061009a04b405a80211c1a003c023861505ea0bdc73a821505f20a743b28ac900b6020432d865f0ea61d0c340866f02fa03bc5a241cb8396005e007800d009a170c2db825d05ea0bdc1818ec10589003e30b8615002e087400680171d922dd430b8061009a04b40628b3b020a02d4010800f023e002402e81cf17a21e445f4806d0a960a8c13485470a9a05746178665879a19922a6c04708c202022a3c3b5174d1186023865f0e8619bc58480ee839f003c00b846081e716441e38664802f185430b8da7001a00240e780170f2202fc70687ad039e005c3c880bf0c2e0184026812d018a02d40118021001e047c7068b17008e03cc5ab8b3d17da00ac082805b0a8e02041da8b05094230ea2a3c0470cb6197c3a987430c8a19bc02980ef06e20a742a340f3839e005c3c880bf0c2e0184026812d018a02d40118021001e047c706800d001215e458b804700ba03cc04083b5077a0efc70740f3801a)) (q (ReplayFast.packedGroup 6 0x2b2618e838306cd2b1673f8c069587175c0e14aaf89a615724f1c0a1006a01a24d9c16f01f5080e26d82028a17008c06380c906de142c28885ca840f00a410349af86520c9c2e5463b80b6093c31d4993861618924a8c25d01660c1c14247bf87ba11923dcc3bb1aa6140c3dac38506d11eb61dc84908f4b05bc04b4791861218923c5c02906ee1d523b3c37d0ecb014c3b1c64d0cc60f523b0c02900d51d7e2668dac8ebb11ec31b475b84be0a123acc3bb16fd1d5636e80528d3b131427542078c9e01aa005c24f00da1a743aa800b040d1d560ab811c8ea708dc312473d82e61cf23a5c57f012d1d0e0bf874180d639cc341473f87920dba39ec26b1b291cee1e4836c8e7319a432947379d2205fa399c31d0e5b0f241b3472b852a1acc36782fc8e4f12c40bf47218a060dba11cc2390c490f5e51283d6895712ac20b817f1d6e03c238fc4911c5908061fb80de802308040084719863a0dba052c0a506fa1bc238bc2db02851c3e18e838506c11c366d084ea8e170d3c6d98dac8e0b05bc07f4703863a0d82191c3230642172a37dc15909211bc61dd83d08ddf1af435846e782761892371c6510d1e12ca370c0c301f51b763238e7300d51b6609f8624858f04f431242bf857e16f4163400780ba001a321c60f0c851b5e0538bac8dab0ee476946cd80ae3c8a0c9c14f03251b2e02b8b028937002424d46c98c1e375a363c6171b35014e02380528aab18442aa45538c22154a2a8c6110aa1153e308854e88d3184c23444658c261192274c5cf09d113ae2e784ea823b016408e420580b60812091c059024501a602b8068872b01741ca41d580960752078c04901e10e4e02e839280d7015c03542998ba60a6214bc5d3052d0a6e2e9829a87ff17441ff44038ba2100a200c5d108010ff62e883fc852b174c14a420780b6081a2fcc5cd0bf118a6307862888d7184c23544678c26119a2fec5cd0bf90fee2e883fa8c57183c31544ed8b9e13b2271c5cf09c513962e784e48d831d2c38146bb8e961b02356c74b0e3d19263ad86488d4f1d6c35346358e8618d2334c7430cd112463a984908d571d4c37046a38dae1b5234fc6d70d751a6e36b86ac8d231b5c34d468f8e321c5a346c7190e151a1e38c87048cfb1c6437d46778e7a1cca33ac73d0e5519c639e87208b571d9c2d5466f8ece1cb2335c7670e4d1996366873a8cc71b3437846618d9a1b7232fc70f0e71197639b86868cb71d5436c461f8ec6187a328c7610c3d19263ac861e8c731d7c30f46378eba187a2d5c73f0b55004631c80108c6b18d4008462f8c263c6a316c60f0c5918362f78de68c13018c6dc44f38bae13ca2afc6150abd08560318214841b018c106420f80c6083a108c0630421181e0318d7e8427018c10946058baa1812207c5d9081d11d630b84748ac718542b144778c2e11da23cc61708f111ce30b847289ef175c27b44f58bae13d220ac5d9082910462ec8410881b176420644138bb2104a2b0c6150ac1157630a855c8b5f175430345798baa1822027c38d009d15c60048e8c8a9b17bc6e44549864a36722a3c00915f5139e0048af88917002457a446180122bc21d2c00915c50e660048ade871f002456d42f380122b4a174c00915a10ace0048afe848704540bf420389b2009a0e7c73d0d55071e0b180fe81f3058c07c41838dd20f4a0bec48d09161e2c175412d896e03be0b3849e817f1c3c365404f801a170c2db804f1c1a090a027c00d009e3b6c151409f89122302040c6cd0dcd013e1518c33053a013c006825d06060bd40b980851c5e0acc73b81c700ba00245718afb15ca0ef41268197050a085c10282030d3d013e619804e80db1d4c33a404f801a097418182f51c5e0acc73b808b00122b8c572824d0a96013c580400d854604b4006800900da2bcc577805d025e04c4706800915d22b4c04f8acf15a20924024815b0062020403486510eaa197405f8af48103002410b821b1cc62b92036c00915de0024579812d039e1e4403686210626003402e8e0d00122ba473c8ad315b601240ad82fb05d22b4405b810302fa05b457d83bd0102196c32f87530e861a04337818301de03c414e848305c105f60048e0d15a6012402e861702fa1a1c39b866101020ed41de84a115f50ba60048ae515d218840998acf047a086c44741cf801a38342e185b70592188409683130599064e05b810301dd04b60c9825b001a018430b81cf02c204b40108eeb03be14246c741cf83960034174811b1d72064c3c8800915e62b940e7854b16010ba60c9800d00122bcc0e78b0100121e44572854b077e093c7068ad300922b6c0a8805d002e020432e87550d3e1b8c1748f11042e264c10242e98cc21cdc364824f00122b6c0a8829d05f20ba43138afb02da39a20c9c00d032604c41d742a380122bb20c9c1cb001a38342e185b70592064a0f9c1b51af9071e024804b1695064e08d8eb91c1a01840048ae315e62b6c569804b04a601740a882a1009e2c041df854b15ca398c0e38649042e2b7c567809d006615c2027c05d0096002430a825f15ea005c1db80810cbe1d0c346804f03aa064c0cb821515c9013e12f861509f20f2c2c4400d809a072c00681f300122c0402781671cd109e60b18096843b021404484a0801b072c06081f3001a1e4472381570f221c3400486151602) (ReplayFast.packedGroup 6 0x9745de446988f611a23c5c0a10f153a8e12784848dab02ac36a46cd80521b3274ec3b71d453a5e0b68e9c974715945d14dc981963722737c2e30d91064e02481928d97026c36546c780121b1a304c0590c2a185c02e8e6e8a03140474b45578aae1822303c2610c0d3b561e48ac89da7183c31c4ed1836e0892764c0d705353b1622484b89d87063c25e4ec181b22fda75ec521036615a45bd4ebb84b6078a75cc71d0d2d3ade01080150385117e0f1826908bd3ad60cc81e09d670f340b9849c9b1f065c6c74eb183360702755c3e308e90c8e2e583231d4f135c0134dfd8bb637f43144ea386320e4a750c5031b813a7e06984711be93a761e2846f09393a6626c83a10ab93a160598e849d2f16e42d885bf0b8a068c12d81de9d2b109c216843314e5360e2ee84c51b0617e230cc4c50a3a17e43a3871d170a18642714e9386e211521fdc47d07ba0fea748c475180d3a3618185949d1718a46bb85fa9d1300c43a14e6782fe399c34546d38d1e1b4a743c2a30c493a166c482849d070b1c1d94e818062027403547398062027439c4e7f8b8a104a63ac3591ce9091e123824d18e939f66c384129ceb132c6d64e718e9a17f2736c6f507fd39a616e8c089ccf198c1e94e5f8d3e0a6a72ec5df0bf5396e2b481b70536309c2764e598d6a3b5a72bc49103050b9e173800e809f013c0604e5388fa2fea727c52f06c13926263856509c9391e26584f28613189418482d69c8b13142714e418d660a6a0a0c46f074e050271fc5a90b3a106271ec5db0c5138e61d1855c9c6f01ec1d94e338e8e38b635982949c5706dc2b484ec8e7301ac39c80de9c4b1c743804e1988fe12d261ec5691879383e1ed8ddc9c1b0b6413f83149c1711ec3214e098baa3612703c5f1059616ba6f7c0d9080537ae1ed83fa8e570a243954c7983ca079c63c4de7984e0a52665c2db16cd042e640810b18a132e60818c50995f32bc084810f195932be65781051975320e6418ccb020a32e26dbc47f1b6d2df65be87109bbf0b8c36482fd1baf1a8c3b84dcb85ba01ec1204b8785ba2e1a682c6b3052d319668281ef18c936fe0f581e71a1532460f38c909b6f0f6c5bc8dbf1b6d2de606c8b789b9305a407d44118032007c0128d71082137061e583689b73024c04481909b3b022404385889b37068c0ee4d9580920574765432d865a172a6c7c24d03a9360e3a3871d09c53606226864096c70cd45b183ff0b4a16a42758c27052d2d8e37c86fd0ce21a7c5b14d7f8b4e0a626bcc3351aa7131c271459b8b3616745fa4c4d8bb617da5bac47f16e9312e1d183b08a67132c2994c4988f6121c232423d85ba01ec11e4345868a0d5c0134c458ad206cc139822698870b8c17f4c4183a634ba379c6f3187f1bfc20d45338a6636b261ec1b309d930ee06b83fc987301940308476986f17bc2d74c358a8216ba5cacb95096930066008de505b6004e02f801b00260184072814698670b6c5f54c318afa163a617c2970d3e1d442fd4c2d80be004c031801d038608fa615c449081930a62728c278ce21ada610c289052d2ffe16d805f00c22ffa604c5d70c49300e26384e498030234045806505ee00325ffc18f02892ff621c8bfb87ba0ff25f4c06500c22fa25fcc5ed1b952fde1ed842707f92fd61fe8bef852e2fb634f86fc97d7017c030814497d30f8c23c4be7802600740de4be3802600740e141a5834a17e25f0cdc10ed52f5634f8bd4834b06943a84bdb8052014c79086ca960f2c1c31b4bd7969e0fea2cfc71d0c92167c2724bd58ea217e25e8c2610342077a5e5c25b1795069e0d381a90b952f2e0cc81de8f6b0c743da4bc781660c341424bc583ee34ba5e1c5e30c552ef60598bb982ca025a5dbc0b31767059c04b4bad87960db25d4c2590452066c10646b58d6a1d125d3cd7b0bf12e8e26384ea8af317347738d72855b0b342bc42a5854a16741564ba188c60e4a5cec04101c905562a58394823b055405e811c973709741424b97944a0f425cac68f0ca1080601c82009723099c0ee4b8f81a237d25c5c4d50be6172a080c169019604025b4c3c316d12e266de86d0970f01ec0a44b8184ba0bda5becd750c512dee26284e496f30f6c21083fc96ef19ac38d4b7587b6108431683fd0dee1daa5b9c34d08292dbe1f1864096db0f8c2064b6b88962d225b4c32506d12d9e30b862496cb1ab43984b6385322d7e2d384ea96b317546c44b578c0a16e42794b558a762bba5a9c2890d3e0a525a7c67d0ca12d360bb84ba9697121c23d84b496930f8c2074adf8aca2b7a5a2c3e308252d0630a8624967f14f46d64b3d86b2104a59dc489085612d259ac35308292cce05984b902ce365a597c28905c60aa2593c3a308f12c8e1ac84f4963f13342ae4b1d831e0c4258bc3a308e52c4e1a98dac961f176c2fd87451aea2c2e3148b098ad61632234c48708d12c1e37b83fc960b176c2fd4b0384c60bd2580c0e308252bfe26884cf004d2bee19783b295f30f8c2394ad188fa2b4257acaf109792bce77f82fe95e306340c380968b2f187c2cb85fa95df13342794aed9dce17da574c27f0b212b962268dc495c7066c1074adf80ba016c5694adb9dce17ea317c62f0e122b563a485fa95a7131c2a94ad187ba11aa567c2631d152b3602f80af012d2b2e00a81bc800f053405e8463000d))) (q (q (ReplayFast.packedGroup 6 0x10fc2128842954b17b45524fe58bde14d42d74aa581da3f942334a75954a29d281fc065012d3d761448f5c94db11fc23d8a6ca07b06d443d4f4d889a181237bc43901b218dc6cf86f71e9940ee23f80d91cbd40e619784ea96fb2df425a503788fe29c204fc487013d40d67378dcf9b9e0cb2819c487091221022a8c4c70aa140c623d86489e8f06dc7a38224a05b06d48164da18c223682817c69b0e49246e23f847b123540b61968c27180540ae6f38c029bab37545c482969fcb3f9420d432b878e0cac60350298a3e2dea813cc2709d523163e880ed11893dbe2e78f6ea04b050c0a2902380760392810cdad008a06f2379c3db0de540468088a2f085a208a809d0131476109c413501f8bf635dc315462f8bbe18ba80ec0cf01f9406e08184b49de3173477850198c922c2e3b48b0a9f3305ec7cc861ea02f0e3419783a8a02b120c5cac17b1729404e211843d1085404621484431061403e228860a8e131c2437b83fa961717942448b0a926b24d423c4bef81b22fba806c2731bbd402e044849e8d4319243b486288c6b035c0a14485832a18d43508484841f066c1075009887e3be26d7c17b06012b6e6d785fa8b2f165c34f82950b46167456d500794ea110451b500594ea111441f4f95851217841534f0184e60bf2539c39b0751100e23f84029497292c7808ff9107a3a545324a4b94e63e545255003891236da539ca5d14e610bc5184a4b9496108c549499f8bb617842ee899ea00303ec15f4fff88ae103249ac3c5093d249e4938935090624ba493c489090e249a7fecffd0fc610cc4944ffd888a10ac3f04ffb82ca050a773c5cd1dcd2146428842d15113fe6222842b088220925f5c083011606445f54ff79fee10cc2238a3a9fef209c21788429feb018402f81469b3f174c6cf45978ea2165a107c259041d037e06f866702fd3dd62ef842f1ee93fce0d882949fe3123471e445d88ba3ee27f7c5191fdb0f2c1b34dfd891210ac6fe4f479e8e1aa27f5c1b106593ede3098fb69fd31924367830091c7360c4714fe7836e368a7f2c6c10e113f8e76b8fe19afa1d1c2d38e2c9fbf16746f34fdd9e8217f27edca91086621625a9c56916a52a162438a849fb30b8c3164f2f9e5e16326bfcdbd1afd2d4e0db8b529faf17cc26b85ca9fab12342438a929fa701dc1ad83b29fa3173456d4a8b8bb6177c5454aed8b9a2bb238ac7150bf53f3e6bd85f69f9b035c6104fcb899614bc6d64f9f9f3e2e8a7d4c5651f513f26614829a864717cc1914fc7808a01042094b538ba62d4a538c8b708f622e2530ca6114e13f162b58ea48e570b8c3954ba78aca2e9c6a94a61885629827c8c26d1f213f0e2b486489adf35bc2fb4da19b42354a7e0c0d907f93efe3b48fb89f7b1ab43684fbb808a0d827dcc56d0bc618a27dbc3dd17ad3ed62468a8c9f6706cc6be4fb188fa11fc4984aa588fa11fc5524faf884a2a5277cc0d91df13eb62a0860a9f5710dc4ca4fa98ace229a7d3c4890c51393626285dd1c993e9614485eb0b5521d62b2856710e93e8e228854c9f4313242b684fa9eb73d6c5374f9f984e0a6a754cea90b293cbe79785949f3b1a1c2f283db091210627cdc5f305893e663518efc9f2f14ec2f884510c093e56212843b14752f5e2e88bd69f2706dc719ce331ae50a667a6829897df2fbc7604f9182ee0c027c7c44f1b893e3613685929f1714dc2c64f89836e0cb6144829486570cac1964e5f9cbe187a7c3c53b0b193e16212843715193e0e0db829a9f0313242b6854e96a72d4c30f4f7f84da165277cc59b1df13df621289289ef7132c29784f29ef306d45bd4f778d721a7c33e861f0b42100277acef508013dd62e98ada9ee712245ca4f718aca19227b7c611098e15947b6cda109c938ce1448e329ed710bc4144d6f8e8e1c1c6b74f699e8217ea7b3c0e1004d2a162448a849ecb0d6c5804ad58bb62b527b1c5cd0b9e24fa78ec2e31e393d860108023042a02546034f518122024c7a846d38da60c027afc34f1c6d3d7606c82968cdb19b42fd4f5b8856297a569c56515a53d6616b8bae9eaf179c171862a9eab008c00c80e49ea70f1c1328f51842a00946034f179e2e1daa7a7c34f0a653be62fd87470d661bd477c4f4d8b520ff27a5ce330bf93c363078f0c9e931d1c2fc4e758a6239d25a7cb4f08013c460d68f109e8f36f414d4f458d620a527a1c4870912296a77fc4391dfd3d06720874698930f746244e57895a395a547c48d151d3cfe2438e589e7b02b45bf41f38a5207ca79dc01903853ce61e38590880710dc2014f378122064279ac6b50bf53cce29d84f29e6313242b685549e5b122425a4da9866a36a2794c5410b293c9e22784b89e4b0d3c27a4f23808a0eca790c35107653c7e34f82969e3b2bcc6b94f1b837613d278bc7491dad3c562e685d112453c4e0b080969e2309b41204f0d8c921d1c76b4f0b886a10dc5284f0788062fb65f6829a9e0b068413082149e0310d421b8421147d3bfe21a842110493bee21588309df30ff477ac5a9052d3bc630785db15b53b9e77385fc9dc7176c2f088ee928b183c30889448fcf10dc21c87e68957054c255463b82ae18ea6c1c51d1b053a2604e8e889883148c62042438146090a175c24f05d5142e1e5850a96f311fc5bc4bfd88fa2ff26bcc5651af13b7e050806a977b) (ReplayFast.packedGroup 6 0x5846fa4f0f829205140628b9c989308fc120827b04291b8e24486e28e131c2462448af915e12e265cc581186216425a6c48105ff2d3417f4caf995e317c65c8c4e9def1f642ca4edf95962bc425084bc9d6718445044ea58c2627ba74dc3591f953a362be855e8323059463b819083ab01940ea4017802e39de2a483ae9caf0b8c43e4e5581ea003417383989c53020c04682849c1b02cc0c84ac582522b12701c2590421342e24f84768d1302543444c3184b2097c2af4bd3899a3dec2be8ba90abd2e6e12c820c96bb01146d64b438a5e30c259ec27303f92b2e0488e2894eb31dc5cd47d99b3a1d6a344c089050919e66d3800c806b00d476f463d8b8e067481044ab82d637d2176c0211595075618f802681e303c44dd843b139503c621b8a7480df02dc078404d84fe090200bcd0b05b6175c03786250b7e2c8c68585d705b601bc31284ab031e18f400b8d0b0bae0b6c312818f071e128c77b800f00b618542e082f90606380c07a83a50fb239e40258197009a04cc5e982d31cee0a741768ea503021a143408e9b092207541da8678809b104c2778594802f3bdc007805b007a185c30a838f1c1a0c540de80250332388c1d2804f009a012c1268c070d8e05342458017076a395a255cd0b0bae0b6c03786250c2e0a8c31e8303060a03d41c78e790d1201340a1845717a6139c75282f316ba3acc05e84ab0a8d1a262e08133167918f62eb82db0c4a152e718800c80df342c2a5806e8723098c10a4277933e2bb2037cf7b05b60be402f85d70c4a16fc151839909ea0e9c0068303060a03d41c78e791caa050c0268bd3029a0bcc05e8b430946060434186891c7618f4091849b05ce085c037823b04ee1cf45e8839085cf185470b82e696872d0c8484e55874e003430a8e2300f6084c173454b9a160b6c17c85d7007a3bdc849818f0c4a3a341c786150546003c7e58f0f00b604cc026814d05a62e7401080c3037a0bcc10b827f009203d418982451cf23a941768e54840b152c1024e8d89de0e9c16d85d70c4a0a8c746800ca127342c16d85d70c4a1164848ca4b09cd3c3e77b803d05b6175c31282a3001e3c3c03d81bc9e1f0ba416d82f903320e941268e230286013418282d303960a747874e23804a008430b8df51c46024c7eacc11001926ce16289b305812a8e22b841495133f545448489154518fe31f82949e2b174c78a4d0b9a163f2c847cb6907510356092814302c60352597c5e7165d42362668b1f0ac6066c46e508b873e0ea2844cd471ab6189c6af46ef865a1bbc5975087824e11d2842c96312d210dc4b74d0b80f6342c2978f7b007e06f40389085050a1652842c0250431420e2dd8feea10317cc46985caa0df41bc4d84ff993ee12244f04ff79ff23fda83fc273044541f60d881f894eb11044da4a6d94da29d283dc2c520f3033c2e54d0b86920daa63bc087010a0bd246ec5630b02083209bc1370c49234e1469078902b205468548cb91ba234c24188ca902b205463b5079851e009a83bc26903bd37a66f4800ca03f176c80f4e8b8bb63a2a7a1c2d7054529a67a18a68a0eb079c6405073825211e2838c16f05e9401e503856d140520560f881e518d9204e40988149a8732146a181eb1a5d37761ef848d1bb9207e240881e886b10d48389006950301ec1d74a598b920b0221aca59150210d455e5071887610dc5264a6994ba12345345033a066213c2468842a0233bfc808485390a636fe241884c98ef347c6df8c7681cb010c072506f85c6256a800c6bb0ed53f262f88fc88193031c06485ca9f930a3c1604f1782ca0bd251aca351a3e07bc63b4ee58512254a6e7cdcf1ead2b161f58474947f0b5c8004a3583da07dc6364a159dca0a52458c2dd1681207e78b8e3c8f9b230445884310f99205640f8a149027204c2128813087e2052419c833084a10fc4204a1d8bb6173c5d383f31e1928460db8fc8907720ec212843f1091204e5088433102520ce419843314b520b651a882d087a109c51f481f943a109c40f48af958a0eba3e5c43b088e20c23e3c7c7115e111c3e547c7885e10cc3e3506da0da109421f87caa0db22d421987c89077298c219883aa0d70cd46d043ab96de0eaa51aca65107a10c451a482d905a108c42548c9917e232421387d687570d34320841507ca130425c81391b320eaa7f1c1b71fc507fe0ff838d0aa541a616b82be8a9f131c2a7503f878e40fa685cc631a0607ac6854db5891a36d2833c0ed199141962f98518a0c70b8c17e4db587be36d275fc2cd0b5d30ee2f88f8e954b179475f86288e0311f41ed85ed01da2a9420d811b0e02050c37a8c3aa05f40bc1134ac5878a2b12830c3970dd5417e2f7844f20bb14e4302505b889e130282cca8d0866215282bc42b088a21127efcfdf09c93a9e26a8ea6a0ab0d341d4505388662172828c3470825413e2f280ed1cde3afe75f841aa09b035c82550438b9e410a6bdc565036635ea7d9c4c70aca3eca5bfc0ab16fd3cd62ed8f34a07339c42724ad58c5a2b543b54de79bce2e8a6dec6ad1b7a0a6c14a80d70b4e40e4209504b865e1052601c565180518be215862ea09310ac22288409f6714a47d95047871a0ea2822c6a70d9d410e0db85968c9f1aac3274e718ce239c26bdc529180518d608d8634917b15a42b288bc980717dc6bd8c02a083)) (q (ReplayFast.packedGroup 6 0x17645ed86cb0cb20b5c0728ab70cc604141e88b51076a09e2586c27f0baa0b5c6094afb8baa0b5c58a40cb95f6032c1b88b0d046a1c0c5da4b0d86e239da31dc37122320eca065cafb003609fc10b8f5914f2032c5c98b190c761b32065c5d504fe032c2eb80450386066400d827f0c76175c2ec82170d9a2c340f7870f164144ae13f8a78972f0edc5cb4afb95f63d6613f823514f317547ac463b8bb2043c5ce8ab681970b5c5c6401b8baa09fc16b801b0196030c53c85d71d6e2ebc010827b04fe0bd431d401b8126032c06180c50bae3adc5d78a790036008413d863b177a188c3b3c07b028918ee2d685b5058607740f38bcc8197006c2da86230b660a0413d8767019629e413f85d505ae175c75b8baf1826029c01180150bb244ac1b09130819729e413f85d505ae2adc60980a7008e02d400d8623050209ec082810f16a22e34065827902c62dc41da8147045a2f9417a863b18152b1e8568ac6a2630f0c1d4512b94f200b41da8371172e014a55bc5d505ae2cda3b3c0d5012d0fbe053876685270fbc1494a7984fe20c21f7c5d50bb229e41f784210856248a1f7ca790baa44ac1f74a798bae175453c83ef084a06d455b4a798bae17542ec8421085629e2897c3cb06dd44b62128a3ca257109449d457b8af60f42894cbd1179608fa381c03f0e0544662eb85d9008a4462893c5ef219f15f486751259a2a34bc0f38c849a873aec1308e8c946b28d46a14ced99da07bc62d4c5d83ea07a462e512385c6254a24ec49d011e025a890c2e31295447e61885810b1d447630789c48da705ec36984b4a23716342be873aa2330d8418f83ae838b0d8401281c48b1317d42c48016a22f0f6c21283fca22b0d6484f4d0b88922cd2621cc431cdd1626032805f069e0eb2047c08f011601940308d0a80c701940318562811b023c046854d0b11444e2268b729e8314a40da8f411dad0a460128023052139fe1ac8e7ea05b15948164f1f9aa62e9c392859d1e3d3f3e7e78d52a223187487dc52921f5443e1a3839f0761124e1cd849308e53c6e30b89ea86bf0d7c78d510d89a206e4591450197a214042af4ff58bae3fd2885c26b0abd44261ce855c9c5b1c7471685a709d129e60da8a78a14f17845ea832c926f24dc0d98872a12f06d40d888d49feb08d40df4e2189d22b5e2d38294925b06cc43643ef8bae176453781b512390a4e149892d087e111408981110baa176457582d707de2972496c113022224b488485d90baa274a418c5d5106124b62ea83ef10630b5c57543ef831e2b5a149c5d510961f842ec88311c423fd4496841f07ee0fbc21b8843212e3f7c14988469fbf14dc5994e218bae211230cc5691fbd12ee0c784ba852713142ee85f90c321d1c149871d09d1138e71084e29e17029c8534da18aca3682579c5e115e5291e5238f0b14651c0e2eb85d90e0544262ea843901b224ea883c437087e215a7fac0d70c463fd2819d0a30b192cce2ca8b33098124b649685d50bb240cc532492d8bae1754883892d01b2212a883c529220b10fc42250338bae17642948a5e90a740cc429885ca20717cc1644ccda1a63aec2c742a19a5e33341508d4aa20317646c450ff8366392287ec2c1058a05bc83d80fa9fbf06dc7ef50fb836a3f7a87cc3590819428e1e690a28477188411d8e54830312b40c04fe38bb615a47f150f78bb22d9a87ac4871c79037e05b814f01bd43ce44d81b510cd43c67ea831f001943be2ed8ba6a1db010c2064e8d89a63a32875c57d155d29662dd8a589baf099410a4c439bae310a874c44b0c0924fe0d881b3127d439e01680528217042c08a81091991439616d8144a1c7069c10650e18052014a86fc38d08e5326e02d80591935198633086588e4f02ac39350dd899614c42794261834209840ee50db8bde078c04880fea1b30f0c192836ea1af0f041dd84b2a1ab012402582aaa1a709a40f14fe181b234127efcfe10b323f7a7f0cfe10bf1071602281c4a0db07640de4ad588562b5246dc5dd0ada18a245fc6171b9922e637e86a31efe0c023e4c8b90f9e10dc3e447d7917e236c21c87d69173111421f88b8919341b446450d18c2a3732867c4d30a3143366b8840c823f123c08f50cb9e7215fc2ae476d8cea1db2595c2d91655432602281d4a18f113c30250b5884a42d458246ef8bce1bba5f0c5e717c21b22862c22b0c49426601580b90146048c84c805280df057420b806e8353084410681a90ab9430e266855ea18317945f0862c87c302dc1f0841aa17f0b4c18850bd869a104a85dc353167d1c5623f84370e2942e613f8594a16f09fc2c750b58e8e42ce37a8dea9cff39fc27a50b186a614ca857c1a7042942b628a907685d7055c17550ab80f60ec22a7c5650a9d15462b285509ea715647a94d538aca354a854c60f1d493ace3078eb29ec7174c7b146198b9e18626d2c0491b49001e1de80068f730edc3dc50a786ee00bc0294fc38b9e3f0a2cfc5cf0b3d429660b862495e72bcc2fc4ecf84ba3b3a851c25f176d428665b8c81020a332235ac6b51899427e02f909d80ca0ec284dc5850b250d2e267834b1b593ede23e8fb6a13338ec3235097887e10ec41245138a26172a84ac17305e9424e1f183e71be9424626881b909e53c1678285190afa161410a4e69854639a2743c5d71d0d3cde0438f36a043) (ReplayFast.packedGroup 6 0x442a3fcc92f084a2492213c97f084e1fe421287ee884f109c21f898892ff1fb44b9843312fd35161788d44a1c30d0484543458a7a4384848834498bb15a413981b318b944ee0b683c51bee008c60851398b7a171c28c51379ef614bc1198594a26b14842745133a1f2171459151278c2623e26d0c5cf1b41436e86d87469a0b16746825121a2422712767c5dd0a4617e217acecf05e943868708dac941b14a42968a0ca1c32bfc0dd84f68e1f0114277870ea1b71bd47294bc39aea2f0a815c1b52055420e2ad85ca84a7094c1278d1c8f931f245004df9819a37e2782c5c70b7a170c2e481a71e0910661ef848d08313e762f085db13152ac65448ab09d970534765442388463e72684c14d1a113e9e2f28fa6a0f717c486d4f478b8a3d1a1d5c44907552f160f58bc498e716c463950618a6a449a824c61516b1410604d90e080df041c0374f1b8c2a3c6a64dc057193538460b48e108e03109c3804a1d8aca287281bc28f20f540ae2b2902a8b2f174c2cb4f778ba23dda3dcc3b50f713d1e1f490829b6b17946da4ed18ad23b42428c5691e8d20b68248850809b0b6402647cb8f9620b27ebc43720812c862519036948b0a347eb4a43863a2c8251cca39148a1224521419f8082067a765c09d02fd3a761de84ad1d3a418436b429f8092056c765426584ca1564571415f82be189c14f4c738b72171c2df8c72a08f038c0708ea684cf0d3c1d441e384ce078a232d04708c93b362f28ecd1f4d44c66c085bb15c944ae1ac8f67869636b42e284d108263d947b351179ba611425e5c1df179613442794e1f8a7a16526ebd0a1002d19a60cd8dd687c309fc795804c81bb0f6c2ef843708fe17ec38a87470e8a1d3c37a86ff0d1e445c6f5841b07c212cc01c814f0206037405586691c3d44a638c838aa2330b6c87b4fbd9d7a3ef477e4f0d82f610e470c4bfb83b206aa31ac44b081d119e1ee8bfb0c6a119a318c5cd1e1903a607580e90c61419e21990668cdb05dc136866ca20f0e2471b50e78a7a005a856c4c50a3e13ea850c53d206720941df834f09a206f401e83b287a30b641e8501386c200fc1d74a5d8aca15a445546b582a6054435a4a2f899a005c412c34f167d208e533843f10991f2e411842f0f95208e4118433087e28ba411c823084a2092518d0330b2920d68089013146220d42188a5c935f0a444d7509983a603b41554f3d87763cf283cc13f076541de67b8cbf021231b2835c44b0c152c1e2e88b06a0771784774c5cd1dd13bee34b81fa8c7306d42e986390c3e19c434f8efaa05f15a40db871d0d663bee56b84e49ddf32ec2e28b269d2b174c81d46f788fe174c37b4d3597c614621c9cdbb0725346e10185629a33053c0bf4d09821e426267dc56520d5141628290d2877f0d3c27b431f878a0c7a0aac3bf02a933d60218f5506c133b64d783668ccf0444393866704012e861de8ba0995b01047774c9185b243da639c9af06d531be2948a5296fb121c5be4abd95122af2634c495210d3196012820d0426099474c4a93836a2a4c14d4aed886e2bb2630c4db1975317681784e49727369c5c98e8c83df318462e8ced03de12b463241ef9a1207bc6344c5d98ba07d40f48c73095a31ba630cc6119ea346c2568d1898c3324463081e719f612b469c4c6198c212b464b4c91992234d23a5c5810e952ece2be8f8a95430b740a14a93984e13a218fc31f180d299674a8a65087e111452e4a61a20e2982543c065078a2eca532ce9515263a5421c8a6490b7331c65a810518fd212e5438489154120f677d885b107a10844254c4fa142313c656811318a1313e0868107189d3bee77d904110693bee21b8efaa0df16ec2e482c2a0a341dc2af4b1d85b62c721e8c27f061d042e08583d0a047171459f4f598ad63e3417e4ea1865e38da749cf4f002d39962948ab89caf05cc24f4cbb8746158a611c0271ae241425f1c5c717b716e41604bb984d62ee233fcd85050919563f4881105c61ff21c9c2db062500161dc80a108c6048c33f867b010219541c9800500d51eb605587ac82ab0c640aa4a6f873a2aba28bc3710a91068e0d181de8a27133427a4215863a29ba069c2650429034606880d30a1e145c2e5450d8a1a144a5dac0a3022a014a102c25104092e4e26985590a3108562ac8214971314240ef4b21864e104a58cc0b304f10e561db831907292c36066907895f7016c1278e64958f02b41ea4a6f870a3a824abcf0117123fca3ebc43f088a29ba3e4c9ab05c6255231dc9ad05c6255a248c88f1cae228a1e8cd0118be043465d4293a0de282a11fcd73133906863e487d6803709fc00d883081970f2c8568515004a0dba016c0b71b49006e2ea827f05ae0684116805f0196006c2ea85d904f609fc11f8139156e2f9470a8b51005a0a4c0c1c453182d00b60168c13014e060c5db84b8805b128c082802d076a304c05383ef182e060e02384a3096e306c1dc81831836057402d8491049e09446058c2307962ef211fc23f0982176400d81a1204609fc2ea8b8d156e032c11f84a318263a4c08780a307ae439a11fc1a10196006c2ec827f20462adc1498c170baa176422941a18c46032c0d6823f0baa09fc16b81e7179a44a40d08ac681973d64895863b1eb209fc57d8b0d1eb244ac2eb8be30196006c140827b04fe085c1d980a70baa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64e0648b010bea395c24f817120d103261438365158a2c042fa845305d60a1c2f984f90a360b5c60b85fb18321d143a886ff0d4607a4746857d219e164c6af81db0192172415d82b721c633246a3822d0092095c6548057032507a65628b010bea0bac2fd87510d461d1437f845305ae305c14384f90a3607a40648f0505760adc69d8cc91a8e016c12780490196064e6a38d5b1aaa0ee428d85931abe4224136815f15aa02ac18040c9819617cc60c8c170a36143c2e583d91aaa356c1b8829d0f66164c16182bd177a332468086d50dda39440c98cb7019203941c541e9960217d422982d705d6355460c8c171ab60a1c1b885f309f20a7428d8d2b03d2146481b858521fa3c1469d8d8f0d26198c36a8d011e2e0afc0b18a3e83d334ac2f985c717c60b140b780fb1d6e07a468942c3958a17cc161908901ce107425d4b198a522382580cded01962c02562c5db15892c062fa82d71bda1614580828f1632425415f8171147d2c666f685850bea0b5c580828f097a3c5c70a82be960317d416b8ded0b0a17cc160907105892b562948a2a958b177c25dc529152d0c8e2198447136d0a1e19185c70b920a1c25d85f50f660b5c22b8fff068e37fa560c497093e05b423c4323850e12ec2f985f50646115c2ec85f505ae3fdc60c8cc2941b1714823840e86470a1c25d85d90bea1ecc16b84571fee283460c84df158a0f8c5b68d35064528362fa82d708ae3fdc6ad4287897617d458e841f05ae37b42c18c6f0bb628342e48287158230bc06b8ac908252836637841f0ad6407c16f8e8b090216142c185f30f66146c1618595163212f24b4ccc7021231fa336c2d7058605c47308b0c89bf39b463744bb8cda12ec26f466d9bda15ac25d8c6f1d1612042ed8a0d0a36165433684bc897714b429484ba89bf2c045608ad509be25a44f84e6d8a5a2cc2637c52d18dd39ae23e847f13c9397600d8aca90eb21d44804dff8bb234d415190809a6b43b42074a478bea14b42948a46963b1ecc28d8b3295b7176c23d848715b52c064e6852713692b563ff852710112b06479852711f929062238a408fbf2b043ef843312312b06212843f0fc1208e4118a53884a10cc41f45978b2e2a54222884c8b2f10ac82944df9fae165c23f896909be200a2cbcfd70b2e210c54a85db14a5165e2cb880694a703642fd8f69185e1d1c27085a91cd9165e1ed80d90bbe39743a386f507fe13847b444df9cba1d1c37a84de81bb122406e44df9bd6137c2708596946717244698355160125be2b5913892db10cc212883684bb17cc12e496b88922dba12ec25d04be34d24b4c47f1df1259e07086c492c7183c3088ac081bf040c06f488185a607ca38ac0f11385195e6058d88897744b451944358cae28da0f9c18f1cd62c745c08173097903c686080f105b627142ec8b41137a270426385650bb607ca078c4bb01e2430425d8881086a17844de89bb0e2a258c16f8ad492c72cac7c84715937626d40bb8715091226da21aca53086a245c0da8e32910312ec860911d12e225ac4b1908512d22c1423f874712ce0b7c7e18881165605dc2ed896912c61c54244896492cf41944b844bba1820b6c25d85d91682259c4e2896f12da107c6e1496f8bc2063c16f8b2b137a425c4e0496d960a1d1435e87ff136e2fe414488f292cf430416d84bb0bb22d044b8896b0fd625b42ed8dff05be25bc4b34dff831e2cac7d9888092cf0b6c79a8965091a43dc4b344bba18227140c789bd09760b7c59588910a523f8c47944bb9bfe14a425d4dff831e37fc79a4b31966228e2860c94b2182271256acad5136d43064d087ff197a1ffc6b987450d7a26dc0768b2f11e5425e7d988908ecf0b743b3506592d22b544b24e5981da4302705c4871c1512ee20f80f1138a12ec72c4aafa2422682109c549155d069e0d382129c9b15a47cc41f383e623ca661c3c919d9293e2918a4e997b10cc4db496f92de10cc4b245518e3619bc2a84c518bb2172c1958405075129466618cbd03e2314210fc21f028d28f60d68e4c90532944414843314793e4e1968c21035a035c7264f91929622447c988f29c9b2e1c7c88dca96530b745944291852233b248ace4d1229404e2e48cec9ff705ac7fd4b6583663af413987250d222d927a2cbed1d81359e0da84c505123e947a24c27984e3af26b1c2db21a133a66b38d6308c633a2751d0131b61195e2128a4087370b74448421fa04205220cac347081900ce019821f032a01a432b8ea2850301ec6e5827b05022e1c0a3892915020e741cd8c49004240827cec1d920c92c3658680fa9eef0f6c5834e6b85b639aa25dc48109752b860f28ae09e9b0a245f74f13835a0efa233c47d08cd30fe1ed80ed187d3c2620580e498e338e42e28b16957f07c46384a559e122afc2958a549e1314942908a50969f3ddc14b85a30b522d3a783c53f1e9935b630e8f0696cb14846b64b138b722c4a268c4d1033213ca49bcb650a9d24c684b8936925301847894927924e24a44984a659e120f4a41ec5df1f391b166b8841285d7299441e415782ae0bac3628e3b0add450630b85cb07d30fac1f48026a27f0eec1ea513d8982059c25c51358c1e282a37dc0590df5442e26281b5226924a649e848d12513ed67da8ab8a07b121c2418a409aef35cc6bb8f56931306cc81e497f84c6) (ReplayFast.packedGroup 6 0xf9c20742bb857610dc21589728bf710dc7be457990c21fd417188188a5b436482a44bb86a613da195c34d07650bbe2e485bd1b3644e2085c10b0a5a3d7c28d80c921720bc453885f5059e303432b41d9950a0762161d005086e3eba160c63b14090aee3f9843f12ed07ce4258487151d042e085852d0a3640ca085c10b058107a63eb832a8217042c2969055216203242fa8da722320bc453882d5037e0b0a085c52d1e9e042a0c9c5d71b09042e0c9841f021612e42608dc3090205dc06485f5084e204c621888a8217042c0c9c19301921ecc28d858d1d5215ac2c18af5107a12042fd8e8b0e8a07a425d8889187e0aea0c9c1f305de064c538851b203e2c143a886a31eb22b12177ce6508fe07a20c9c7b303e614b428d8f8b0b2a361c2b585831b76061416d80c90bea064c8438e57217d064e064883d0bf61d146ba8a6d1cd6064a0f9c52d1e9e15e417781f29117294c25d488981922c020f9c579019217d416987b30a361634754856b0b062bd424081f31d16222456a4875810e0214044818b05ee0e4a2bcc0c90a3615e42968f4f132a222c56a88751cc9222e064851b0af214b47a78b0f14ba22f4472843717a2159c2b48ab490eb07a421b888a8af314b47a78a770bc23acc4cd8b191cca07a421b85fb0af21d1c4b588749337146c3d9852d1e9e3e2c2b585830b2a36ec6c3810b14ee3a2c240908716392226064851b1d66222c444883d1fa1239647288891de1239651f8d72911717847598fd11ae61d1c3a28d75111609b42c9856b1eae28047e1856511c9222e6b987510d461d1c759906305fa28047e1849082bf0f040af4889933622242b2888a9337159c2b4899a961f042c7784a5d94ba3ea45144a71819229c2562c529135529c629487c8932b03245388b0f158a159c294899497a314a446a4b2193b210cc4034b1d8bc217ec3a28d750a5227c487a89e694ef03242948954932b26744ca84371de122f645e88bb0ace29da587c0c90a522222580c52913392b16064852912f129c60648529133514b62fa80170a5a03240784a598b06164a527c21d0979291e28d8c74947f1d443518a3e81e317d40784a3f9aee15ac7c690629467178414480d9087e30ba4b6cc21165e040c78e4837888e10ec41b496b8d663faa42fcb2114e211f44664855869236b23a9c073075d1c5e01e804102911a4e265831d1fdd18f67c083558902437a064c0c90a3608d4064851b06aa163475485950c7a0a147a78d9d0cdb1334412463d8a36032438583548c5717d400b4561932612f211ac5d70b1a165411a8561078e3cbc57782331681158613f83af1bd21d4a11ac59504fe16342eb8fcb1ef6160c89b83490c4a08d47ea450f97a24142286c9c70856272a0edc5f30b0a076c28c44dfa25e163224fc03d21b20eb2204c5c7081110766408cb7021e3402204c63d09e50f865e3859486c729cc24f43558bea005c064423598220bd42ca83af046a2b2a1a1c96d220a297a195c855086e20da177c41f1639032606482c18a52148c4fd42878a46217a0d1d06f034507667da8a9e835314a42968a4e831306a42b040c98a3603240c48ec31b86120420f858d0ad63a2c2948a008313032428d90b9031217cc195858d0b061654141828705820bbc0df856b0bea0bac0ec835518dd0b0628d858d0b061654141828705de1ecc16083a92232369a160c5d90be6010c204834721e2234c3c8850d05810a1e3d9851b1b76426c04b418981921ecc28d8ea90b2a16341418583012e0a1c0c484bd02da1c5a143c0c90a363aa42ca82830f6616342c180970ad60a1c1a18c6f148e0d56745848109be361c84343438192146c754859505061ecc2c68583012e0bbc85c81bf049e0a1c2fa81d98be61ecc28d845306c6032c1c5835111a6076416480f7004d0cae746857d219e42dc303431f810a402a161cc7b03ea343a143c5f30a360a1c5a28415082616342e085c50b92093c62841d989ae076215ec2d907c10a1e2ec80c90f66146c85c824f057a0a1c18f8ea90b2a1634141873d05850a1e15e82870192176428d832b0972137c7fb85471ab61e442ca432b857a146c064824f21720a1c63785db0bb2107c58287451aea0d1c75485950b1a0a0c2b585830c56301c16f82c3801a19fa15ec51b050e31bc5a4841f057a120458742bd81923b0c2fa845683b307647ce80f303550a1e5b982bd050e032428d90b9037e17642f982c305de17643d9851b06860d5420290811dba304470e8dbb04750af65b982870bb217cc15e82c3968a41542098f8b0b8217242be832a857b17642f987b30a360d0c1aa840511a6172c76e90f0857714a443042878b8a42f2064c287019237b42c182bb057a05cc0648ded0bea0a1c15d8583057a05c416b80cb057d0af6250896b093d0aee3d985f3050e03242fa8ded0b06161415d82d706c6032c63b87a514660b1215dcded019617d414380c91bda15f42c182d7057e29646e483631d22415215bc5d91ae24202157d0b30ed1093e2be858c83d314a453d410b821614a47ad419394d238f2085c5291f090326143836501922c042fa819305d6114c0f482bb055e332424f816702da338c02c80bd1aaa0abc68080ab056e351c15d8cc902b60a740658d5f0776095c0858da483d32c042fa845305d6064c064850f05ae305c72b85f30cd9)) (q (ReplayFast.packedGroup 6 0x712114c50719d9083e114820e8eeb2cc451c903d14991c5649b8e488dcb14c461b463b812a39ea2fdc1731cae025417b45a58b9e33ea27ac4971839138e2e7833507b6138a242c69703f910fe25c83a9227a1b92213cec5227a37ca207c447085e2112200c71d0e5e354c80b854e87b32e2c753908084b3372c5948259215d0d5630e8f8106aa3ee21a2cfab12f10c8e2d28400837739fc1ac910d03761b1218dc4c7174e2ad472442d183a62a9a128cadf0a9e2b4c12884848403080421d842f123108064888425121d06e6436847f10e506be1ef8a3e822317ec48c842b123903e647a847f11f500de30885cd1ee1004607c8011006e1fdc2198986806f004401b80f9109220ec4b9842b10560eac42c403781f210fc21980110bc2107c08585f514c618ec2fc87470d66107c16889011842035c627401181f217d40088427006e004407c87ef08561fcc21783ab0fd500de07c80110bea109c07c80110866111c222898507562592008c01101f2042c01b85f511921f7c05dc5e10bf225ac3a3401181f206bc008810b020e107c05d90a7035a44ca008c1af01f2042c08883ab00223dac4224011821600443ed41af81f20c8c07c8715020f107c1a99023081900462f085f90e8e1acc61090a70e8a1af414490d5002102ee3ee842f0fc100de07c810703721f7c085834507b1004601b85f90e8e1cbc30885cd098e2b7c5d381af170a02ec18d801104010d162f08b010bf106e62f0810b0bf21d1c359841f0bea06e43ba840f068a1f92207c10b0bf21d1c3978565098e2e9c55a8d7c8373176461080d7081e17046c441119ffa17842fc87470d661c7420f8c2101ae10547fb899506a61f5a083c10b01f20f640dc87df0bc217e43a886a30e8a1af43a386b305120cb4610810702220aac0f28300837303e422384330bc2042c1ec85f90e8e1acc20f87150f5e06e45578af30222308447941b99a1606e406b8c210f0d06e61a98d0b1856038c2e290cd037213d23d7c445088e10cc51d841f166a3f347fe471581f2111c08585f50f5e0eac38a47af888a10cc2f085f90e8e1acc38e841f1ffa2a3461080d713290f662fa80f907b2204c2fa82d10bb23624178865518190f6607c85f5102603e422284330bea0f6450c83ab002d0f663ea80f9088e10cc2f0810b0bea1c541ec87ae8fab0a2447847af81f211142198a1887b3286c2fc87470c2217342638ba7170a0cbc1ec40f981f2256407c810b0bc217dc3a386b30f5e207443e87d4903b03e43d7881d114a24023d7c7af021617842fb87470d6603e44808feb113d1ebe07c89010f5e22960858b0e8f5f042c2f085f70e8e1acc07c87af115621f67f589008f5f03e43d7810b0bc217dc3a386b30bea21f4514834512023d74509487d81f2042c2f085f70e8e1acc480841d836a0cb207cc0f90fd2107407c810b1292239c2fe87510d461d3434c88a91fba21f413988a51df922a60d8887c914b043c0fe441d883a17d4425cf5f002d107607c810b12aa17f43a3872f0e3a107227ec5f505aa0b7456a441d8aca131c81c8ab51aa50f661ec8c2a877f115c89942a98a7a0efa07cc2a90bc217d416a810b0bee1d1c35980f91cd210740d682ed065a13f45ce87db109617d416a8455151e23da425c53d0b2a3aa4714868915e203f465744fd8bea0b545998016883b0aa42fa810b05aa39a42f085f70e9a19d47bd841d163a212c22a84fd1a2641d41398d2b1d763502425c5f505520b547348f7b109513f644e84c903a613f2425c10b0bc217dc3a286bd0e8e1acc47882891fd622943e29099115110767bd853d199a2c6207cc10b055217d416a8967165e06b417690a70fb62c4c5ce884b08b2313c07c841c962717d416a8b3311ee115c5894b338a7a42c475a8c4111fd2cbe15485f505aa2c7400b884b8216212a58ec2a91cfe2c8c07180e1222a2bfa425c5f51095259e2fa82a905ba2fac085834505aa005c425c53d10950d1600b853d09760d141a990910376259a58cc53d22492b160f58d3e918b38dc0ea8a8085532b1447e8ac50552042c2f085f70e8a1af43a386b305122c3c7f988c5165e2382587c5e10bee2c063a386b30ea21a8c7c94ac5821617845878ac516012c4e2fa82d5151d2c3e2f085f70e8e1c740da8e48960335ec43342a9821617842fb87470e3a1acc1548b01114e3fac4844b019c922bb60da81b310d10aa608585e10bee1d1435e8aed1436242440c80ed05121f241544aed82162b1256ac2a31bc52b162fb87470e5e159460184c71f9e2ad60d6832f03fd037e05580de951f419c07f8ed902c6107206ac0fd01fe033406a4a5586d60c9e193840c84bb096c12e428185ba0a020d4c1a914a902b6056913e8833179420c41818156060225dc53d0975215626b8f9c8a7f14fc58944cf899e215253bc2b91bf1119623d846481d301240744a7188f62df2536c47f15d9294e1258f3c8f5b096c5e5415982a61eb2002c159000928fe2e98fa48303054c0c0499ba22a44aa0ffcb2903fe42aa4cad04b1aa525de6f5889492e7111c217884882872bc40a149398f662cca472cd4b0b571f242b4849087e317342638ba707e216aa21ac435085e10ec53348bd94f611fc55c488b883e130417548899cd6272423d89ca9097114c6ae47d7a0ae416232bc93908fe248231dc0fd1db2) (ReplayFast.packedGroup 6 0x6dc189c5cf06250e267cd80c313650da62b48fe6858324f423f892484c713642ae407580ea2a7204fc007013e004430a84dd01e201ec16e8dcb0b3e3caa078c01b1b11027e29480070022027c3d980f106d21fac269857d21d632e42c8839d1dbd03c60038011013e22343d98bb301e2107c260913d0bf205dc0c687470ea21d2c351859104da0c04461887f10d103c604f800700222ecc26e85f5111a0b3c3d985f70e8e1c7416080f104c616342ca8ea90afe3b7a131cbb3037e0b3c13190d30b162052131c5910d122b2c30a88cd09420e2474184bc81e30bc426e81bf14f2302c0d98490813f17d400382d50022137404f80f106d21cd43d785f509ba150c31b409f8bea001c16a801104c61d1c38e83d104c20b0404f43d18bea001c16a801109a615f429b83d10b26284c195409f813e098a1b4c4d9074643ac1b443d1800e098c3a3801109a615f429b8e3907a10b0617884dd1b620cbc2868d4b058216ac722450d89ba06fc48c8994813f001c1788745092e027c2868d488e6b111c2208a890fc63f8c3e74637800e0bc42868d4a813f249c30c809f11951436854800709ba16ac2488ee70c3214321e8c00709ba0bc447283d08b3f01dc79140c580f60b745c380c50289160e03b8f20813b02743a14209841208f22aec3a31d45143647d847b11f10f462cf885f0c323ec448d891c87270d3473e4315870e1462003c967000e042c30a851d05b617d46f18b4105a6114c60b8a4b17662982189c6371afe2072126ce130621001e26e8007049a01ec16d827f009a324411e819b153a070a126c5f511020932173c2e701e9093600385d905b62d042fa8007107a09842fb87470e3a093488c8d531b0e0cbc7ff83079b4e415213bd09308250936480902f113d031606280e4800f0b6c003807b049a09dc1838ec7047a372c6c48acf033632b45614277800e17d41e842639dae17f42fc85e111ad0936003807b21ca09fc5958acf0479001e00389670a1a062c600824d0c760c1c5dc8590849b06144b38c0105b617d4169882f04fa36ec12685831f16116460c90a4849b06144b3826318020e4c2b2818b1d66267c2fb87470e3a354c197824d111209da126ca73012d001e2fa82631b0e0b6c1698311062a385c31d8b811ff605cc0b5816f1eaa3a4481282a3004218941898b8d17ca306c5b88b5115d6303c5e6824d0146001a1c9c9010c32227a0d7c3a300e20eba04fc60f013e06ba17bc0c32049098e6d980630bea21d4131897f105e09f417b8a872146157217bc9671b66098c4bf806310ea361c1c9816d164e125a131cdb300c621d426e8967037e0b6c5a0899904c60bdc0c2873518362e345d78931095a304a1c9cdb300c61d2c8848392933336cc03188750bea20bc4cc81850e9644246dd499985b617d485f497f82e625fc17b49678bea22024b2c0251e7508e611c8f0e9217186444948d7933210ac4c547538ad2259a1b1cb6f08920d8a03cc07906c108c630a857d1d1a164400d90c482571ecc1d187531b620ebc01f8073046e08c42c88eef1a3604ac3a5487f909221fa466cacb0d12128425c48c38e3a40bc75e890a911b176c2f0888d1dc5221e2b584008ea70e8c5b385b30b6211cc23c8e3902da1d4c3a541af91ae221c46181af1199223630c888c8b3f173c324859f224e06dc4b24ab185be0f4616983d086c70e8c1f1834d15f22c9c0b68362955f0f8c40fce39162e15ac40f44278892109a556cb7b17861c6a555c56b0d4109461c68250926b436c62641af898a06ba131c09104c624d24f2c9e5168a272a547c0d91e89135e3d98fde87cb135c547419587ca065229fc53f1e0d057e12b815e9483174c6b348c9829203142554345868a3b9a424c1b5214d124e5ff8493119111167ed842b088a2122213cb6d084d20be16d82d3061d10ce5208433085e20ba520ca4110992a9e307861115351b0e04a86c2951311045444a9d802a038c10f4a8f851a2fea108c5f30422069c04a9012951310bc54a4a6582e23aaa51fc389098128ee30b81929473272406c880494530e2425c4a1b8142299250ccf25002d284e61884f0932b320468981e703e234ac6a0858b0a01261e28d8aef0215261646c856511a906ae2e581ab1ae1088e82282228aa31544724426184c22c824b3c1b310391c1638280ff02c62caa130c4450856200a0f0c1e104c213424b2c613112d256628d875f021524de1e491288e1b173c38649358e96157a2b1c2030ac6009a414c5f5081e20a2286cfd70a1924661c48db0922311fc4f848e7935211fc4d148dd93f2448c4d448c998d2025a455cbad0b1922a6701858e8fd72da41b480250fd5214e57c8852914b2e6c2c7487d9be20db2439cc3907d211d242cc34107420ea2422d0071415139626284fb16ee1392409cdb902590d1681d834489b313642b1cc650ac51fae26c88128d43183c35041f383e61faa415c9d513460b8c4a6481d8b9e3db21b4c3691b822da404a8188902723742ae47f79e322aaa2b1c3a10ac51fce49a847483e707cc556848315311fae0f98aba8fc32a2455e8ab109062a723eec463191914162828c528fab008c1b047af8a9243aa282ccd306ee3342130c2610a0a430a3c3cd2b021a32fa189ceeb17220c4a283c50718f2319c0f58d0c8a0f348455f8d068087010c1b041c589de))) (q (q (ReplayFast.packedGroup 6 0x18f410b8acb008606fc04785f103720b043ec875b07ca01c400c8de1075e0fa426981d488b33ca422842c181e622a20dcc6050c7a085c07a83a303720b0488f84511e5213c41d742c189b6155c45241b987d60e8c65d8d1b0b8a0d4488d8b168337066c06486c8833718f410b8dd70d5a1b2431e861901f1010e02190e703361b640dc82c105d711fc4ea419b8086439c047863d042e0e8c1f590eb0a8624641a88d1b0406066c3038e390b160bac28342c193f206e631e86c90bb63ecc35640438a3614d429d80430c7a03d447380f90e2e1ab42628ebd0d4a3172093c273036218743a387510d4e1acc33b822681eb1cf42fa888905b618f410b8127058203243ab8b67037e010c5df853701ea11645dd40438c7a085c0dc893108fe010a160c73d000e222430b82db18121ab2093c75711121cf4093861b117a444416041279b0e049c085461b9b0e22246d987570e7a207c76b87470e8a1cbc6ba87a51202186c32b47a58c3a43ec35647579476222239ec2db1112185c6e686c8824f36cc0934717939e11fc4f946d993a211fc4fa46bb929a11fc4a9430f9c6a0c3a356c9111399066e2b1819b18c118f635686c90c7a1aec30e90fb01f11aee28a89f108fe1aea364c9d308fe27da013c3e920e6009a1f5c12907d62c9a35dc51513991abe17188e68cd3059c706423d9b9619a411e46ad8baa1ab43578b590c2e2222357cb6710bd1ab616e863d912611fc44c461b8c3a18f446d435d8be2175430b8e751e9e132c1ae83490b9645042688f4689c7186c30e84e28d4b1c9434f86779fe60a6c145864f84e61a8c3488f011dfa07f408781510e7211fc744459f8bde11522a7c5ef0c091456425853b046914167a88df689a704a43f944c385ae17a2255ce1f002d129e2e88b4e880b160c46243ef802e0e4629e88cc864719f419143618bb2127a1a3c18f05b6013438b82bc85ff265474642399d6e1c5c11c8869038509a606c8d6d16c508e611c81be848f0a4c04f87c8847700ac1f742059bd61bd458541e986322e84327806a83bb0dc46fd836b004603f428241a1880a0d8205ec6831c7602f4091819788b6125a0aac3cd097903d608881e90c320682040c7170379013e027893f036a21e2027c93f11bd007e011801f004a185430b800903ba0e940258e31001a030402782f11c0a18ec1c884ab00ba03d417c800f048e08ec0cb89650eae085c040826b0e7a2ee43d285471c9639e41de86ae8103085c00781210b1e081427786a508c202040aa41dd9dd607741348590857f03b45fc8be10d76120436882fe854f179c15390010d910ade14482e31ba9086626585310bde3fbc10c8e00852f1acc37a8296856315b42b28aac852f0a5c2d48fc0842703247f142118bf23b5c2ee8a5683df0b342f882d682832ea42c74077926205ec57689090362229a021c8bb0362247a00cc01900ee0ebc34485831fa60ecc2cf8c0709ba010c1c68ea91b8e050425e832f0b1a15ac79782131202129c28a81ef04220ac42d382950d6e19c429584ec83df13742b481ef13090ac6759870d057e27d2109c5cf0aca153c39886770d5a2e8c0dc8ed3131108460f78a48838326640314075a08e104a031c0630bb201d430b83e322322fa47b28011038242041a3908a80eb01d40e0c5c509861ecc506904708260cbc031841f1ce2354c25384e880eb08447b2806309ba027c03a82131b4e003454081c105463954158804e84271ecc1088f65013e1764840834714861b641d940758bb229146d3800d1502387403a421180c6137404f8da720aa3f4c3d98d710b821764540821100eb06fc1f24063813e15f403185370425018e87583a109a615f471c80630c2a20bc42a82dd00ea0ada4ccc0c9013d1f563f0800703b31f540ec8a96932b167c779497f8216176c7744967885635ba49ec34f002d1dbe210848908fe0f6c7d38aa50ed21dbc37a868f20362fda49dc2f10019221e2ca85910a36221a34ec1b70d390a461488366925b174c72f444988922dca493c5031759232e1db86d68fef00bc0298f0b014633e23eac1d90fed05260a488cb028d005600a87d4924b3bdc7c3491d812e09e40b2906e92372f5414d45e98b7617a2472c6270a8d235e20f8dc305d523361a98f6686bf17141af8d709187230c5a548cb82c23832461cdd11ca51db6244876c818b031471b488d8d12128224fc6151b090aa67a7834f05522094176849f15fd1a4e2f98fcb0a5e3dec349804520d91db62f28fb90eda3e82232c32f08c921fe2668e3890eb31cc6fd8dac8a1f066428748699c464092173c2e707310d261a4835d11a50e262f98388907b1d2c2c6482f8be63a3430390ce8e1338dc540832f071a1c223f3c1b71d291f8e0da892c8f9f0b7445f47c1836a3dba3a1c4970a8d12be0da8876894f06d448041b9836606d40dc44a5836a06cc43842bf857e129c2528cf0857f33cc2578d16834717c42ea81a3057d1cd63078f728dc706cc0da87c08313025c3a58f3903110d461a88077189513960db84e48c6f184440645e98b8a172487e45ab9b92299418f4581887a37ba2bfc5e90a3e35e45bb8fa089cb147c272449d8ad21272286c60f0dc50abe1578fa6893b06dc40e449192761f9c491431f87c61fca093ce39164e2c5c2bf8581024e0c7c24e4313836e0da4826831287a3) (ReplayFast.packedGroup 6 0x1d52047cc6d000a04e43c58ca4810f021c01788351a55021e0178450810714ec7c3911b079a1b94797402f800a34a40178d2b010e022c4138083063a34a40178d2b010e12a43968d2c810731b4694802f1a56021c6928b6d010601fe0028f0b0c9a198c465807e81170df46364087805e34ac6948087069a34945b6800518da3c2c32686630106232c69390d90a0634c41dd86d6810f00bc1a68b6d0a5a19042dd8b930751020e25884a919ee364c696402f9a520fb420584071a4a020c636819b000a2f345e780a7005e3c2c323864d0cb6198c19d833f062e0c641c38d271a5e019486c86f109c234c4681850b0a22067a041cd29081634940cd83ed000a31b40178f0b0c8e196c19d831900ff152469340338fc2027c0ec40059a520014019807399ee04f4038cbcd179e189201acbbd0b2500160198cf7000a32fc636810519662f345e786e6800b00cc67b8bd9196632946e48cd702c603ec05a80351a4a00141c180711a55001639985491a5a00146934071822631b2035c0a10af601aa01ac19b194a0cbc038909d006633dc02080a10af600d2038cca51a3e31b402b803319ee2f140388cb317b2011c65f8787070e01cc52989271a6101ce07589b680e300cc67b8bcd179e044c0828d2b197e0e1c0528e150046033c27f836a80d3385465f40438ce60462020c3bb077234c48518d2c806731b40bb810f20ee32cc06180731a5a00cc07e80fb1b920e240498cd70e3243646928d2708c63a74694403382ee045469580731a5a043c65990770186028c2e485bd0b8e0104652802900860ae41468d231e1234940618bcd179e03ec6e4808b19ae07a4693832521b215240cf83151a06034c0198d1c808705dc0878cb31db241da020c17700e6043c65990770146011c0478ed902d2335c0b78d23012200ec02f8d2d02a60a7414688d310e6010468e82530086275c23183251a4d010e02c817d00b215bc0ab867b023d0106106822d045e2052000c00100863292000c07f1a5a000467b8d29095a0ee40dc8099079e1bac739806b005231b2000c001011202140438acd0166329468f80710082194c042808701122b346528c6d005202640344041808232cc042808701122b346528c6d000206e47479041020a029465f4041810a021c0448acd194a31b401480b3000216f42e481b91a52020c5e68bcf018e0104056819d033e0c5c51a81c3037a137427782171a4a278c330833c815b02cc40a40418166010440a40a5819a3852047d077019a03ea021cd2900fe34b41dc8001013202c40578c6d1a3e33dc023804314ee348c17d824903020bac34040439a5201fc69680af19ee12b40588d1f18da06e404c8089197e41dc68c86850d163a3c33187f7008602b469287b50a0634c203fcde118da01fc67b8d290112023c0528cbf029e3b5469584b1063a0d9c1c280430c96197412140a58002033470d408f80fe00042e385bd010a2f345e78b0d20ed01fe00085c70b7a02240428bcd179e31b403f8b0d025a1e1a03fc089010e02145668ca518da06e482086471ce603d2038c2170442086c6818d1d033a0832021cc6d0372410403f4001800234940218ca50162022418e8367070a28d2000c0711a5631b40218ca5015e33dc08a8d29096202c468f800103720cbc3fb864d0cc602b44658d311a4e0c942a4873f0a060e2a021cc6d00e234ac042804301f2349404180890002021c0478cf7176e347c63680711a5606e469490410d9a191432682170442086c35586631a0634740528ae31a6215142ac83951a4d03e604180890002021c0478cf7176e347c63681b901f21b3410b82210436340c68e80451d6213bc5e240438f0e044c02140f998da01c46958787022632cc04286e0811f31b401480711a5606e45da86471ce6023a039ccf701f231b2038c00101122f345e7807100e601fe65280b1146901ce0008ed500ce0eca038c38704521cea000cd2901122f345e78d2d000212b42548cf71a5602cc6368d1f178a0e1c114836c80932f6465f40019a5a00040248d2700e232940588d1f049609146988d1d00e6099440a40719a5a34a41dc81b900fe194c32c8e8f0cc6057468f80b319ee31b48208071021e32ca03fcd2d000231b403f81b90132075468f80b319ee0564659810f0e6e41020eac26f0d95056669483b9037202643b18071837202140ea9040809334a41dc81b9010a012437686eb1d1e1b6c1cb8e7302b2347c05880b3194a33dc6368e8100e241020eac6e120ed0566125824504da31b451a8d31037234a428d82151a4a00bc18c8395067a07c42a84049837234a404c83ce800334a469683b90092329405880af1a3e0574636804719ee34a41dc81b901321ba400086fb058241da000c0470dda1ba474781590002014a0aec1b9158e34a2024cd291a5a0ee40dc809900ae075465f804902ba36320eacd291a5a0ee404c8c6d008e0754175c6fb0583372466b41d5837234a404c8c24837334a40448371037234ac1b98f031a4906e604481b9159234920dccd2903370ddc63640f9a0ee043c5f88cb281eb00a4047c09900d501c683b80438dc232ca00cc01901ea18f407c828911ce010c357895680331aec00c888880870bac4fc4019811e010c0cd85f1037218f410b80f500320d7449240198d5a010c0cd85f10c0a116488b80f50336)) (q (ReplayFast.packedGroup 6 0x14fc78980e59396006454740df8d66107206ac9bb0a4a254c0e988fb1dca06d44038051142a07ea069c8fb1132309c20e40cf97da0ffa066c9e1101e03b44ad40c3889a203c06680c3019e070440440cf819a030c1438999019b014c066880880a714f4858835300a503361a6841f0bfa1d1c71b87db205e1f0a063c4cd2175030e1a98958817b14ec4cd40b98a62153a05acc4b07c62d140998b26816304d459340af96ba13ca041c083097a023429d905b1f0e133c1e68366811b439c00b893d1d26014a041c08321ce3aa42ca8515031e371a041c53b016236b40418f870b2a02d4057808d016f28c425c40b59c5e00341e390f0815f14ec25b859501663e1c05785d71b9a1584119875a816314ec05785bf0b7216bc2ca8ea91b9a08cc5e340af815e14ec5ab8595016612dc2eb8f330b7e15847c38b590eb502be2558eaf015e439c2c640af8956162c27980af0b7e097c2eb8e84815f12ac1858e86810702bc05b80830c2a175c4c984cd1972371a041c0af099a32e42eb8b410c2a020c11b80b10cfd020e05784cd1972175c30a80b5016e0a143c88082816f175c5a084cd046a08ac2c5855e810712f426683b306b22094260808308a902d61d783a3149d02be2ca80ad8a76439a053cac518f502960a090c281432f4c5a1409b931223840d889408133013c5d740038dc6000a04bced9203a104a047ced9203a0352045c5d10ba623a2039c6f31d8100b62f2848907b6108430785d11ee63ddc28686510d42190c0a880ab0d0e0eec12b802d083501c60858ba680df0f8c1f58aaf1eca080a036c37100fd01ae0e9800080d32ecc3d74053967e0ca426f404984ce0d3c29990d8808f133c10c40418bde14d475f40398b723afa01ac2cb006317c461a402b82023b8480e847480170e146fd4005836621ba001c7d103621f92000c00119ee2f345e78031058e3292000c0031a5212b405580011a4e0ef40a980051ccd000e0008d2700060edc6944003801634ac0018cb3000a34a4258823b18d9002e69680011a4e001476a8d251a5202ac005837118da2e5c785400b87920d9c0018a4300561142000c00119ee002c69681531a5200d4005c00119ee34a4055800319661524020837119ae31b4684845b1dda002a01ac00119ee02ac0028d2d006a00e2020c16d011d00fe2ac80f2807312b40bf4035807e349400286851d1e3c2c6364001807e34940328005000234a46368047014e3c2c322806d00920f0c1928035012e2a1c494814b02ca34b466b8d2307721bec12b82531a621564091845b180d00d6000800500ca00e469483c321b215241c38053197e00fc6928c6d1e163a3c0488d2918da029c0238001006a348c0ad909b00822f7c57d8d1c806b09ac01a405382c603fc04d82788093000c65980b5016e01a201fc3a70062329201cc031194a0e9c6928073000632cc695803919ae02e40a686671a5100e66948d2b006232941d38d25000632cc1fb8039007e32fc0988cf70962037a01fc049007e34b2024cd29006232946958005095204c467b8153015605fc34586630a2e1b5201fc46f1c21002e1e48325180e15142a48371094201c40b681730d021a2c66b8d230cc6002c6948d1d1ea60f3c1dd8d30806300fc6958d29000632cc01880491a4e0edc045806a8093145c6368003196600c4002802e807f000c6598031000a31b40178d29000a31b43c58d2501420dc41bf8517063a34bc3dc87610cb2198c1e984a31bf614d422b402b80920c742518d29000632cc0028c6d0056029c0298367076a00fc697837f0ec900fe6948049063a014c2a48d2706ce0f24696805d1fda34c41da8dfb09f231b40538003196600ac02384a30e1e057c6c88d230dd639cc40a806f194a00fc727406f800632cc50d8e81042e254467b40539a5231b40538003196600ac251800500020dc41c180530c8a192c32687b31c861974331806f07aa0ed41dd8719012e1614698406f9a56128c0018cb300e234b425f806f02c632fa038c00502e2059c65f8d1919ed01262518d29000a34940388049029631b478580a70c96197404c83b91a5a12dc0bf8cf6813300146948c6d1e16193433184a30dad01260388d25094634a404c84b71a5a0ee40248c6c813301c469284a31a5200140008cf7015631b478580990c96349c32e80650786152486c8097070e026c07f8d19197d026e12e8a3481333c2c51288ca811f0f2423784a080e3349469484a3000a01c203fc549075101c66368f0b00fe19341c586631196349c29b90d88093001405740038006329409f80708007000c66b813500e1000e0248cf718da00a404d8003094600143a08eca809304bc66b8049011e31b404d8206811f01b408e408782221242017d04101361b72001c02f1a5a000c1e480ee800731b46948cf7005e34b40528d2b010e0dc4002808f194a04cc66b814d0e4e000c05e8cbe811f02ac0028098800731b40178d2d014a34ac694808706e200140998cd7029a1c9c34286831d1e38ec5da80030246116c24c402f805e02b465f80c3011e039469240ad814a34ac20b80ad1a5102be785864d0cc61b5a056c4a9000a210a047c0ad19ee023c69440ad98da34a40528d2b096202ac0438371000a0f5c78540a59a5231b400280a51a4a00bc5e7878b194a04fc6e68452814b0e0c04340998052) (ReplayFast.packedGroup 6 0x20245238046829f053c29587fe829f03c4023860d0a42202a052c54d1015011e0528809008e01243ff4047814a202404180f106e214947cb80471015029607880a5100214ac29087ff1016200c82f8019102203c482f80bb029e20342b285d10bca2aac6e980f0829f122440840a58a3602944048521049e202a052c51b0ebe0cbc57788010106029440880bb003215ac4018421055d03c64018811101e05f407880830176058c6fe880d0ad62c7c1c6814f10fe2012078c80901e22034407856502dd03c60348615101205f40b887451aea1d1c38e88031022203c4058ebd0f8604ac4028ff10ad603c42c8417d901e042c0be88090a3a149c4058bb30ffd05f6041880f130e06b413080c90fd238cc3ed417190223b5c407416fa1f61f6a0b6c0c90bf10596262841d036a1484614416382de15940b2816302da1f0a0b7c1650e5e05bc2a2871d0bb6042c18d816502c61f0a0b7c16502c617d42e684a30c2205b43b987d107de0064324416d8a2a20220b2c5db0a8a042c7a441638b9a1cbc2b385db0a8a042c2fa861102ca03e43a28d750ef2058c536864910020f8c1aa83ef1016018c40441658fd215142b3810b0946184481d80190bb215140088ccb02c7159c31b85cd206220120b0c2cb054500563e180150896065425c848122021b1c54040158baa137416e8b6700f638dc00a8cf5043d057e0da829b15260c8c35c415d8aca25fa0adc56d089612e420084811f7d00be2ef85f70e9e1a3c7968dfd09121ad42ba857316fe12ca014c029005d056630b850482af0c840d0414f8bbe259a0a6c5690d39052e7998a18828311f43df412da22a06ea090c58714dd02260988ec70c2e40840e580231faa02540448161001a40fc090913b11c9048e30883f0823f178c7d0411d86e2423a022c0450389045e72c85a9209d04562b2831a81f3032476b40f380f60d1a077c0a515dd03a613f8f28808f14d40238f7a81ab14d412740d3a1ce1c2c00b40c7818e005a05dc0d3017603544fb80e913e203bc85889ca81df02ec06a89f701d227c47e5832f13f20fb400c811e81d303a44a988fb0a52212206ac0bb01de03a407c811513e102ee4f980e911f602ec06a880681df03a447d80d30a8214dc05d89f281d323ec06980ef135200d44fb80c9022e14dc29e89f313e213140da80f313f23b5c3a3871d01d103ce06981170a7a03cc4f8411781a61e7408b89f1055203bc85c89a8822f03bc4d490b901a603ce07789a9006a27dc06488fb0c322262077c8fb022e03cc4fb89d901de201c07281b513e103ce47d80c901e627c430c812311321d1c38e86b3023a06b414a85a701d103ce07981170032272c7e589f9065e047e85a89d881e7032408b801911f6047c44c861913e203cc31889f8823f03244f985dd0bf21d1c359871d11f604740d682950b4e03a428a89f0823b23ec08b801913961bd435982811c6e035c1978ef4822f23ec069811913ee047408f89f1022e048e0648ed713f1047e069811913ee032447d90b1097627cc0d685dd12350476069879d023a0e444f8411d81a604644fb88fb0192186444c80d7023a107c2fe87470ea21c7435181c113e6131451e80e8823b2dcc06941198be22b92079c0d30ace19b44fa40e99d4213a2069c0f301a603a429d811913e63e5c07c411989f203a429d88aa81a7034c079c01701d1034e074853b069603bc07980d281d303a440341178e8e03d60da8e4081d327e44dd89f111f603a44fb84470a4e17f43a386f5022e1c740da8f411e96035c2d384e9065e2a8a074c9bb01ea03a208bc9cb00320cd42c040f591f627c408a8e070a3614d40da880713e6014407a871d205e3904885889901b20cbc08e89ca81eb27c408a8e0711f606d428d869703fa09b46b189f1022a23ec0da82cb01ea06fc080cbb11c1103d616c807b061d03a647d89f1137626a407488070a5606d40288105113214d407a869703fa07ec13681c90b1e418411e40f593e223ec4dd852b036a03a438e8e490f5e27d2074c9bb13e223ec4fc89f302020fb42f181b50a3e26a43cd880700a203d41978337066227642188105113204640fe81fb04e209d40e6811d1c8219cc36f8729022e0e0485683bb01d1047606b8d8b0825046634b86951c821bfc06b841913c904160da8273205e121207ac5e3036a147c885871b0e4a19ac34880f51f4218544fa41018c1e147c2ea89cb00320cd42d2836913ea22c444c40f580a207f41398100817702ec4fb852312a6074c27c82cf0022429c00081b503c227c205dc9f70a46254c07a80bb113103d64fb895303a6178429181a515623e5206ac95303a617ac27c8ee513b203b415586bf1fc2272c069c80712a627cc08c89f101aa276407681d30a4203d408280d3216e1c148698cc081eb27644a980f5137503562a080d4823314ec29f8874822b23ec04f89f71dca04644dd852b0229046689889d9139600645f78806822b254c81689f512a623ec0da809f13ee04544f980d501a63ca4136827f13f21cac4d441158a6a15f48308d430b1d044629880f8820b14fc4f8844d12a61534572854113e6074c29088dd05e234cc83d8cce82032d6444c40f98a9a3f2c1c1831d01e503d607681dc81e7086472340ef93b214ec47d880701de391c0d680e50a7e145434940ef91f614ec40389d91156)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec01f816703f6080c7018590840707ec0b3805900ae156c10182071941080e0fd855b02ce016402b8203193e081e5098590840707ec2ad81670176016402b84ad0b2232e42788dc7193107ee02c805b19be175464d860900b2016c66e80bb095a0b1c66a41378baa04da0b3c07b02ce015c02e8b1b16b1059e03d816700ae016c5888b5882cf059c0f7c5ef21b1059e3e78f530baa07ec5818167171e3a7c0f086152105059e0b387cf00f6016402b8ca1194607bc64e41fb8f9e41247a841ef8c4e1e543dd84830f6d059e3e7849682b305147558167063d003e007815883c33d447b08df482b30564227805509823c9c89e818d0a82365a0acc15903c107a63c78789201a1eaa0f0c54d10f9056622587930f061ddc3be808300ae016c06c88510f4103063d482db03c2003e02e805b20922d6430b8609001e03047b0815883c3373402d86091cc6003a0eec17b169507561f78018839b10ac62687450dfe10620e4c09f0192186448289990bb617e43a28d750e8e1cbc2b4860f1dd23f8c0e480bb08f607043c288f911fe01bc1f183551201072600c856903920b0c8218905039300642b485f50392021c77841c98c1e00642b4821316a60aec77841c59c4e09020e1cfc7038506ee30f869f053606c445041b9898a14843a941a5966e2ce4312419d836243ca0cdc43d04d1058e1b58dfb0821007e2a68e09003e16dc6e2401f9bb2382400f836a82bb3adc5ce411f83de43a2083c01f1fa901c6038811f02ba1f5c0838ff682bb01c40ae819c80e301c44b981b9088a05761d5811e80e31594308807102ba25fc2cb415d8aca047c038810b0c62368419784270865047e08f8071021620cc41d861302ba0d0c2b286390fbd05762fa81a4823f107c0dd810b039217d43e58823023e01241a1411f8c220574038c41f0336042c03881c50392208c2fa87cb1b8600440b1811f138d072620f83e316da2dbc87c832f037210cc877840e838b01c420f81bb907625cc5b781b882c710ec21289b70092058c1f6834282c70fb4085883b07ea0fcc1f68a1d1e3e1fe2038c16300e2066c08583ab0372111c0dd832f1c6e1f6c30c87c68377066c0388163075606e4223842f0c3a360c0e08846837332f43ff416380e2107c0cd83ab02c620a2038c0710bea0d0c0d2c0490f9501c641d810b00e20fcc23e8a8b174d01c60cd841f00e201ec457407180e222d453385db1f6501c60cd841f0bbe01c40d0c32f087d067e2178a96833b020c414411f81f21d3433a819b084a107c085811f09ae273a0cdc0190176107c2fa847b088210ac4db8b6f10590656144903505c6377c0f282a683030cd4134417d8c3e1c3434f8ad682e30364253414f9202042c7244047808e2044052814f01e205bc2f785ff0be2180440587e90176200c24481d3199a34e42fd8ee1054105be0b7880d02fa05c440480a50176011c07887db0f8211ec3e7880482df05bc06a80f082fb1f0c0be87fd0fb605c44048569014a02ec408860f008e18e400c847b223220120bec7c30fb609cc0b88809036615a40b780a501762044307804701e218e4817872b003211ec34b86cf0ed21fa440281f905fa200c2d581c905be3e9c164853512dd05c60b784cb01e214c40a7841f014a20443078c751b5a200400c8e47065e17440d685150f860bfc40685670c3e2f5c34f85a9052a1f6a0b7c80b02de05c407888110bc6029405d860f008e17540be8805090e18a43b481811012100440688b11f861f0a0c0c0f10a76012443a417d901605bc0b88811029e0294307804701e2185c5ac87db0f8605f40bf8809009211420bfc4c5093905f6078861716b21f0c3ed88110bc6053c06180bd0ffe20242b484e482e320442f1814f014a02ec078861d003211ec0618805117e02f43ff82dd10121f6c27287c282df202c078856b102215b44068e991ba60daa077c53b01dd056e2f7905c829f03c40a786050be21fa4401854d1016029405d804703a6056c4048ccd1a6e10a421087ff0a7e20020adc0f1029e18142f887e91006153440587db1022183c02384c514820f6c1ef8801100a2db45a4832f01ae2a4a0a7c0f10a9a202c29d8809098a1f6c0da85410ffe029405d814f0c3a006423d9029100a1c945a4869f1d91053e408860f008e03c42ea87c10ea6203445887c2814b03c4052905f089e1504058c9370971029604187db016220340a7815b10021ffc0788811008e175440484c7002a169419a8d79036e1c8c392867d014a107c40185e509c60f6c14583ff02de332c3fe416f8d36193c62240a581e22044401857f0149056e078804708962db45b5832f06b2035c4048e5b0029053e058815b101a1ffc023816f100216940a7416f8fb602c40ad880d01e2204430780470896058c4048565062600520adc805101a03c4408804708fa200422581631012056c052416386b243e420a83b30b8204fc60440b1829e1f6c3ff88110c1e011c0788015036e02c42b483d11b46035c19783351002112c20a40b1802a1ffc0788163065e0cd4400844b016210fa00ac01501e1058e26e821709b2058c1f6847d0aba20120b1c0470fb638ac392869f0d361a8c0db80f11ac61ff472d82950516311439c8efc816317545a08b6b07c602c20a7c0831011011e0788047029e202429f87ff02c614944054163829e) (ReplayFast.packedGroup 6 0x2f402080df01aa381c4d040d58a6a037a05ec057137e037c01c816501be26f429a80d50ffe085405e8565138102f605d89b70ba602f44e24215817605ec106861d042a36f43688daf1dfa09b42c7823d1121085605d847b041a0f8c4dc416581be06b486e81648423159437b420f8ad21f9a106c1011f46037a020c0df0082007c2ea8451199637943ba874282cb06d44de404181be0104080c9bf00af040406f8039137a148402b88f30f822702080c0df0c2a2d6408089bd02ca21ac02b911d037108261cc8de482cb037c01c8057223a26f4290817f1121040601c80de80af015c06f810102ca27bc23e847b146e2934225807b209222ba0b2c61716b2037a080c16500ae22cc48b829d0201059602b816512e1015e47982090c3a037c01c89bd1122015c38d8d750cde037c30e85d516b222c430b89c1137211747c0420982ca23cc080c0df007226f475e87250d3e06cc10b829b037e252c10489a105960402104c521020a3ef408787fe82cb037c0b280391379059630e816511e5047e08f906a834f445488681a681bf005c4de89c301be027a017c42b005d037e4e1801701bd081e1ee848708ca0fea101c27b0411037e4de80df0ffd07ee228801e8093027c02441e992c619220dec2db11924392024c019068900e60248038817b183c80c4039817a00e40f4801e8173006449640398072080c28a853b01721eb426886931cea3dec1ab81bc817300e428a81fb0d2602e473a41fb8a7600e42f885150812080c56581fb05da03ec53a82c883f7080c28a8689040d00e629d81fb007236b20fdc53b01060d3c1ac81fa840f14ec5aa8f2e840714ec2ca40b986ca2b2405c41a786be069a100c6130eb907ee166900e83d3020c22841e19b3e16a458341a786b23ffa0cdc9771125064e0b687470192173432486311d4905b606485fd02da17742ef8ed700e22a645d9843282cf04dc4e6414b91220cd443384dd21e6066c0234137921623d204ec61d06020bf411381510139003e0078758805f003c017402d801e00b2096c00f0e3d04ae007829e81f3003c6ca40ef801e18ca06fc0df036a23ca06fc0ef0192037c30c812b0bb20e6c5a040df82561764064891701f21d1c06f8b4102ce07040a5412b825a13740648137122e243c10085db180624040c98935122604ac1314193922e03e43a3871d01920804487911d01ae0a04435856909da0fe47734137819204dc07c87471c8203644da4137946e10d406c8fdc825b03240d6812d026e037c3a38210826f04b40d680c90c2a04dc6f1814b0735059e16e886a826f04b40d684dd019217d409b82110e8e052c43588ad01b239020a5c6190ad2245209bc6151b12006c2d885430a1e30145ee81eb15f904b60d684dd01de08c40df40ef8192037c3a381e081bf1c7472489c08187007c15640c1887a060205ac44b003d02be21884431505017614d861d0d6e19c402b405b83a6149406f81b51df5016606c829680af14847bc405584fe2ba45a0823c807f030c5b9400f8f5600fc3a381a7001d00fe3c180550d4e00fc02b805b00b21df476887a1099a04dc591405980aa00fc02c81ad00ba1e841ac851280bb01540da8059801e0fb438386b30e3a00fc02c805d05360a5419680d70b4e16a42ce8789018203243d084e91afa0cbc30e80b508d61e5a02ac05501de04ac01f4055815e01543be81ad0d4e04b402b805b20fd02be3d086a7025a015c622877c80ab00fc266814a807f0154007810b0f4e00fc56f40558f4e003c0858055007f1cc43a4803e80ab003c09682f90022064c3d180550b32169c0b687470d661e847bd81ad052a1e0a02ac1930f46017402d85550ad61e84007812d05f200442f980550bae132c7bd852f1f96076c057851910aa0d248a08167041e164a0c9c05d00b6132479885530f7a159c28a878082cf003c085805d00b6369c5c48d3c825b1e3c096800f0326059c003419383261e820d3ced7021601a429187a28327020c0c9812d001e3b3c3d18fcb03d20d3c0d341e9801e01643db87bb0c5e1ec20d3c00f0bb6069a0f0c0c9007d069e00785f91d9e042c3d787a28327185c3c7800f0326069c00387a0834f04b4007816781f21eaa096c78f0e8e04b40b387a1001e001c3978adf0f4e032466585b30b62207c3d5416782ce1d1a0b7c4690175059e39780ef0f422b7c1b087a681df1c1c02c805d01de1e4a096c5d70e8e1c1c02c805d025904de3be87070d661a9c02c805d00ae016c0d68225052a18742b385a90f4e11ac84683a30f2d04b63d58083017611a4665879681df2b443cb40c1825a1e4a01fc0710bf9003e3d480c1001e1e3c01f816701761df42f8805700b605bc3c1817b04e606c41118efc807f00fc02c805d00ae24ec178878f0f561e241718ce5026e32aa01fc16703c2120401f81e90ef900fe0b3878f0efa02ec3d5816703f6078474b8609007e1b3c1398daf0eed00fe2f8803f0baa016402e80570d4e1c1c234879708da069c62280ef0f4107ee3d5878f03c23a5c0b3805900b602ec3be81fb05e21e241718cda83f7016402d85f102de05ec1398cd50cd233620f0c05b03c2080c0fd8057194e2fcc09b42038f2a1eac0f7c489017507860fd81670baa398c10181e108e207bc0d342038ab607ec0b3803f197216441068021159631c46fa41fb82ce)) (q (ReplayFast.packedGroup 6 0x34c00f841f017e272c42780ed00e502fe4e49003008d02de04c89a6806b026406980b7006a205a05bc9ef013202fc06080b70912287a060c0990182034a05fc09901a602fc060c035142d02fe4f7809901a602dc50f8907017e04644d140bf885a179414e847f0ede2de403980d90dea03ac5ba871304ae12d486b82e502f202fc09540b7806a034a04cc8f90196030402380b702f602644f785d301a615a40618efd0d9e40bc29580dc8187128c30780191f31030604c8047019602dc0bd8fbd13d102de06580bb018602640db804701a602dc82f80410182272205bc0c301a602640db8569008e039c05b844f008203048148a6a816f011c4f78099036e034c06180e701ca03dc06080411876150482d878d016d03de75e8a6a81cf1c9434f8a390535030e0698099036e15a44f7844b01ca153406185f1023243a428d80e70e4a1a7c14d80d702c5039e069844b034238aa061c0d30896153406189910b76131431a840d01ae0cbc813829a81cb039c7c440b987da036405c409993ae02644f780f7092e225c24480d30a8e2d62057c28905c618fa04cc09901ee2a0c06a80f7153e06d407b804701ca034c226804101aa03dc54f88970a562d6415186030565026607b889701aa011c0698099153e2a0c08085f1036a03940698ae516b2010405784e6820303dc04c8a8301aa2a7c4f78047131a03b40da86ee813327bc07b849705f2225c16e804702f60264080898305120b8c15b863f01ae06b403d81491b95040616e80d3085a12246238dcc813327bc07b8497008e034c2f880cb02023714020901100a202645348c928203225c06980470be20b746e68ae509ce03e6221804081ef03dc46089ef01ee03e444282e30512034c02382bf17f2112c35f8fe1116d03e606a80f7008e034c2f888cf1f1e06fc0208051094a034c3e6809918ce112c45b40f781ee011c065804101a60b746e6852b05460acc30184e70862275a07bc0d31876001417c8d8905c20bc40e540dd8c1a010206ac03901a5032e06580d393de034c4f680d50022037451789e681bb27b404f80d593da03e407b80d501f2159c4f6819301ba1e640ea89e681f3225c07c851513cd03e644b80d513da05b43a3872f0e3a03242ed811481ab035444b89ed13d628bc4f380f7842623e206ac0051e363622069c00505b62d0406a89ed01a6001c0b687470e5e1c7406489ef0bb604544f540d5800a27b4069800713de0b6c5a0816d0e8e1c7406484dd094a392406a814e81a7034c4f340ef800a127a02ac00505b60152073c2e30d621acc6ba86cf169a39ba06fc3350081037604189e681ab23441098aa8819700e44f340b380b21c4a04cc1b5030102160d98b3c8097199432f80ef01f2012c152401b86e60102002c0050b2a16442eb801b12ca00a61e58720803700142c880cb003600a456e81eb174900a60f88ae0803700145738bab03ce2f22002c0051cee00142a48703075100163d98005010a02642ea82d7106200a458a8ff514f2079c000825b0036371a014c5d505ae0dc41c38c170052188c086811316a22f640d240998baa17641868100800b035404c800515ba011c5c1815d0165001604285d50bae05ac2ea80d501320b4c0b687450dfe1d1c38386f505ae1764023830305f2175c2d685b50c4616cc06f87df01ee026c2ed8125036600143f183db01ba02ec51f8ec31bc2120420d846701ce042443841258bb605b43a286ff0e8e1c1c37a82f90bae16b42da86230bb216cc495891f07b6037405d8a3f1d863784240841b08ce039c49981098592096c24940df8bb2175c0da834301be03de8838b8717322bdc07b810916b502662eb8099175e006c00140d58c4617647fa8f0e8133035404c40f78c4617646e482f681ab2bac5c686230bb20354087816905ee069204ccb8d0c462bac06a810f0dc20692042c5d501ee3abc07b8099010a17542ec8c1f02160594080c18f11ae060a07bc0f7013202140808c1f107a042a080c0f70132175416980c9173e04042ea82d30bae0ad407d8bdd1d6e2efc0f38afc81ef026472e818502aa175416980c9173e188c2ec80f7204a05a4080cb610202011a07bc5d505a603245cf85d71d6e049407b8767177e2d84080800282ab024c0488623183e0c44064817315ea058204cc1551cba06140aa85d5008e175c00d81bf0132013c56e815d9706175416986230bb205740b480f7204905562ea85d702aa05ae00d804e82ab006c2ea85d70bb206fc04c8a79061a36ec445858d02aa114c5dd408585060212059c15d021e1b8459640858166021402385d505ae2e34418810f01aa1b8455b41659cba20f20b0c6230b660c440b9816b183611d42eb85d50fa905762eb85d9021e0424592815d168d035606a8b508203042457e40998bae17540df809881bf175c44d81b111f9035657581091719033e30a851505ba30b46f18b41040616c400d80c521962bc205ec07b073e0d041d840418082037c05e801f136e1ffc22589c50baa361416d818f199626d44dc8161091a1c044a540bd820223cc06f85ef008214d487489b50a9a1ffc06c89b707b6107c0b28a8f019e11f419780df0baa26e430b8de10b2a16346c4875a80af17540b08d84808323cc020805701be02f406a8a0f0596083430b81f309e9083602b80d5017a283c6f2820c81ab) (ReplayFast.packedGroup 6 0x27c064816d0e8e00f403682dd00f6022410f83b300420cbc62481ad1c59022606b80f480f30ebc03c83a880db185404b800680671ebc1b54013800e007401e809f02da1d1c16e807b0ea21a8c39787070e3a03242fa80f10026176c08a806d1c82035c06c8b87028e274408d8089006607142028a8107d60e34067816f006900ce0bb826d00660c044d1406d836a00f2009c03d013e05b43a380070bea03c400e82dd00261cbc37a871d0192275441180d91a0a394c08a803514120d4405e83a3004e082c630403d800e038c04f80c902da1d1c38e89011aa60cbc0a781ad0e5e159400384c703fd001e01e806d000e05b43a380c9022640bc0778900822700f444f80ef00d9018e02d8034807b01b4003816d0e8e1c7406484dd1c92026c0368007019205b43a3871d21fe044c01a806d000e05b42b287490b9a00f40368007019205b43a3871d1c92354c197909f05b600ac0898545110e3b0c1d4840104fa36641e2913b0ada050c25780631ea9044e02d806c814b11cc01a406f9d5600d2036c06f014a044c052806d00de3acc04f816d0e8a032408c872f0e3a173432488a3113e1dec43388930bb6354c7248123065e0ccc19c828b04a20ea2052c119013e0324817806f0e3a43fc480406d80de027c06481190e3a070400e804100da40bc4808d53065e0472036c01d00820704037809f0192046438e8113014a0cbc03641138aca227a052cd5311c501be05281c91146029408c87070dea01bc00e8019039202ec4498437040e00d46d8832f033501be05281c9013e032405d877f0296224c0378035039a2252052c09f09b2044c02080c9023213740928569205e241431880a5026e157423e8034814b1ecc482816d0e8a1bfc06481c100de029447f8035088e377447b41258f6601040b687450dfe0324451814b1126070403787c3113a00d42238ddd1129044e04f81190e0e1bd42fa801d0226107c09284bd090204cc0958495006a04e41fd9017028104e604f80c9026d04ce0d7821c82571ecc3a5883d0b22246444641258f6618540158187031a04f425b883d14520eca089c7b310b2160c4698bb3098212e489e818d022628c417a874b05ae32e42c8850117b504663a3816d013d044e0c3818d15e21a240c4410d88b611f40c941098c2a3124711814482030a8c30b86150cf2185c182807b037903ce28a80f281ef092c12a81f881d721ec477890d16ca250a074c3cb01b9039e62a8463190d039601a8617012d001600289ae81c7001445840e1800a08e206ec005052103560028b6681a7001412c40d1800a0f62066c00505dd032e0028cec817f00140684097800a362202fc005058d014e0028a44807f00147424033800a264a015c0050c4900a600285ca804b173c726401da2620d34213805300560074014849700660e4c02f401d805600fc012801d00520cac82a8391027e00cc3638de280bf0bc405f403f865601ec07180e100be158c065802b027e04e40998029069a025c01f40bf85aa091c6a4403f9bc6125c0ba803f05aa004405f40cb805200ac24b82f11bca151c3f0809f03b20306056899a807f0b4c126402b86c600a4015911900220b5414982f1019a3312014c34d1c6e00a201dc005168100a6002834d00522fa48708b45065600ec46983e30c2e03841ec852c807b080405d4029860e034c06a8029072600f2014c34d07520e846c0844d0b8a00a42af403d865600f4002834d0196104a01ec0d5069a0ea41d085c50abe00f42038028807b0014195834d213e185401f803d0d8a0664261403f8656171406a855f069a427c1d483a101820e7430a80050b8a3c9401f844907ce16ec1a6909f1bc2160c611875b03560b5c0eb891d01ba01dc658810f18c503766778c5f03e233f206ac0d3000a0d3420991130752156430a86070bd20c242c840d386560014065c13f168100a6014838a81831724469803b082502fe3f08c1c816f027c04cc0b71356010404c8955017e2504470819f036238ca05fc9550132226c47e82e30512255a04cc099016e13f204cc0b7008220dc05f8941016e010441b80bf0fb602dc0208837017e23b4020883701321d146ba80c11e3a39bc0bb817b0902030e25e80ba818302dc0208837121202fe04c87450d7a1d1c35980bf018603044bc896d1345030e04c87510d461d1435e87470d661fd42bc8819065a3e540f29062818302643a386b31eba255205fc99d10c228cc53d40b7800e010420780b7000e280205bc05b000e2c1405b80350e8a1bfc2fa89db1b6a03c205bc00712a90266582823e80b7185c02bc0051b0900d60698039016e02645108099016e205c01a804100a2015c4af80d3120e0b3402d8fe5144502de05b80d3003e112c00280d30072007c16d80571c120a8c30182b3017e3b740838edb060a015411c82e6817f034c01c8057006a0104666852b074a0b444c740b7806a02dc0fd80d2816f034c01c8e090b8202dc7b2807b057902de0df82db01a6373410489ef092e12944988a850a8d015e0698057016d01ce64a836b00160c9a01ac0d501a600d42278fad006a034c227801f18760b3201ac8f901a602dc00f844d006a279c4f7860f00e626344c187f112ea1dbc107856b15d22212039c0d3016e007c22689e713de183c03988411506296c10780e9118101ce0f785e70032))) (q (q (ReplayFast.packedGroup 6 0x1c01684d90065001e0368017004e007402d8011000e159426385cf004e027c02680a10176032c07b803b001e3ffc1978de709d6389471f403b84021b0420c4017804e007403f802706b6001c016804d0ad2027c03685e50142005c00e803b00ce0e9c02484c1097a055c2408dbd0d521dac1138fc50c5101260c3805f05ea003201dc027003a39da016c027003a01ec73b401780aa005c041802c805f003c097818b00de03cc0178a86802f0124013801300763a6c0278007003a018c00b80ba80c704647b74017804e11ec00b404981de016a01dc055009200ec5f380d1004d012601d8083004e12ec1df403d801e029201dc027002606fc027803b008e150c0d4805118d500ee00e8026805f02446ed40278092009c056803a804f00bc05580191e2a023401e8071017619443468087004e0f7424384651f6d009e031802680773c54046802f003202ac01d86510cfa02ec038802705b6011c5fe80b6807700bc05580191e2a009c02a808d019100be041802700aa00b60df804f05b600ba013c075013200ec00c80271e2a02340558049017601b432481710ed200b201dc04900ea020c0038027011a00ec35b867100da027402681b71c5605345d1805b0a36093c05e40ad81b2011a01dc0990106001c013808d00da027402681b700760a543928b5e813b020c307800701c6025c02d80d5098e11f40da870c80771a6c35180830c1e001c25181b71f06049406c80db04e60272013c099009201d4750832f1e2a023406780ad018e001c0df804705ae0364658803b00b6009c026403ba0f200ea063c083018d033e05586f708fe19243b4806d005b00b404f40ad835a013c05684f6805b3f64016408d811a001c2b4804d011a001c2b280ce80f3152418e807881e303c41d4413799d635ac2318d688267322c2318c8e825b1a8c6d7412b9dfe1c22093c1271aa1028e26280a302fd04a664b87dd18b1049e6ab846319c104962e7817c822f10b424482e3022d047e05a811e824711542cf85ae80830ddc020412186fe010208ec3790081014602880408237149402041198a56010208ac3750081044e1bd8040821b10f4020410b86fa0102084c431008103de214804081eb116c6fa403588ee00d2079c479006903c61d1803481ab185c01a40d385ba0422068c03907dd00b623f802c819b170c06640cf81c6016a05bc0d50069028e30e8a1080a7268c012886c804f06dc2b28f9f1f060cbc35b83b30ce2073c0338e49044e146c7bf401180f6004416e8c2d0026016c00385651ec6033c01380a300da02ec04f80f100e9009e00e804100f60b7402d806d0176027c21480d10e261da47d380b70be603cc01a861707c6443c0ac805301a63d947ff81292192009a079c1dd008d034600e804100f60b742b286110e3a192423d80350c2e0f8c88781591eca3ffc4698129065e03446a9851f017903c62f2862d1c161dac3b880350d460f8c17e8f111b79033e0098098800f001c4ff40cb800e3fe2064c0070375031e00389f6817b001c501404f800e013a05bc007108902ae00391348147001c14940a1800e24fa04fc00713c1026600389b080eb001c4814071800e248a036c0071415016e0038a06809b001c4504049800e274a01ec007128d00be1cc802a802f446401a400f87c600d2003c00701c6003a003c03d002e001c4fd802f009200f40038ecf0e8e25ac47e402f807a00bc0038954809300f4003889a805f003c2fa8a2f000e003c077804902da1d4435187450dfe1d3434c80c9002e23f444d8a01135627ec3cf806d02ce40240d88efd1e0209cc83e81d102a207f405189db084a00bc096848f1c1d00be0b6874f0192108c0174049801e03bc00785f5018e032400e85f5002e150c02081bf05ae345464280510005005e0248017000e003c5d9809880930124146800f04623a342be8b9b0b2101260078bb3001e048430a85f30195005e050800e802300740d3400f801e17d400b858905521454007c011001e027c04b85f51e85003e0038049006a004400780f3113602240df88fd021a06c410489cc809300440b68617012e035416d80748023003c2fa88810021003e05d800f016e0124003810b009a06b402d801908f600d44ed861707c627f4500876d0386014c4fd405b800e02dc0b6874f0d1e1d1c35980bd11fa0a6c06b8b8702ee2cec4ed404d801e02dc0b687510d460124003807b1b96013413689ab1b5e2022007c049000e003c05d801d00f60a0402683b301ae0044197816d0e8e1bd420189cc801f02ec024805b01ca05b43a7868f0e8a35d43a68699035a0dc4038810b000e02f487a8b4b1e7e2b6c07b815101561e7c00740bd800e280202dc0550021012600385cd017a0064024801102da1d1c04481e8809302f400c800700b6012404481928093001c4b1810b0112012205ec007017a007404c40bd800e17340b687490176027c88c80350112080204fc16d00eb001c03a808993fa159c44d40758e8e001c4b1810b0b9a1924036c007113623f40038127135500f628a90a10c5500de5a28034805301d4014401382024402003c03d222201b400389df013e05b401b8746800f004c020803d000e18442b28f74800f00f404f816d0e8e03d404f816d0e8e1bd400980411b52001c036803d0192035c4e881b5168a0cbc7164007800e) (ReplayFast.packedGroup 6 0x7c02f800f0002014c521836b06ce024c099800d00222a8401140119b9203d405f828f2205003e00884a3001e0f242a48ac080bf00ec02d40538946001c074836c809b021c260404b836a373c1718037051210740da81950d6202bc39583c10d7a054c12580a91b56012c0f6902b0aed00de5848033009a00dc27c87ea809b038c01b4041820a3ef408780a2806f2c24000851b0ada13e40198037008e277c028810900e500de019851b008e009c48089fd13a2131406f80d9152500d60bd843901663862018c29d003d000604e800080530344010c0c9003d001e0278001000e04c41f0800701d204a471b90f1012d001e01380c7000e03dc010807900da025a010c03b0042008c56440218076031c07b84b701de00840118af506ce13540ed402381e62962010c06100ca001200fc06f0001006e06680c11395002e0568e5a800300a400080c9023a002c04a836c80170a8c000800b024204cc1b6400b8002008407d809306d9000600080fd005203fc049802306dd001601b8034800300a4002800b0062030400d80bb0002011405b808101060a246db80a1009a074c08182a680030014018801b0176002c06080190082014c000883913ba248408b801e80a7002c060841f011626043f6860f00ce2e52020c0050062006c05d800b0182006420f805313ba00043f788eb01663c32000c005017600040204053800a00c400d80bb0016030400c80530fb63c3438986f517ee035c65780631905014e005841f007e011a00dc0050176006c020c00b006203040208045016e0244026c0a501560a242f680ed1fc21afc15581d301190106002800b0062030400c8041009a241400fc005001600c40608019003e27747a68a7c803f01ac75d8eb5003e2942026c86300d6078c75d8eb502060132020c7fb001603044c0898b083e23bc01fc17b16f22a3c02186fd03e204b200dc489008a27744a7800183a60b8c00d800080630a8c0138097037e117c40a80f306d9006e0f18ebb1d6a0132002c0050036013c00580cd1bf5006e0058087019a048c6fd400580160a8c04380cd000a048c1b6873b08be025425e803f1469001600580cd016a0a8c04380cb000a03741b5872d012a044428484bd007e000405380530206014463e400b80be00ec06780310016010400d810b18f901066a780411901014e08080df020d000e03b80028027004c02940eb802603aa03bc01300ed001e08f800682230444003413380261b0a098c0131e6d04be0ad80068253004c0c8412780261d6a090c1a3000d047661a8006822b004c52e41139876001a083c0130f91040e00986548203004c41540f7a18e001a079c0130d1103be00380131d7d03a60098db881cf3e3c00340dba0be001a06acdd3000d03466e28006819f182c00340cd889e001a065c5ff000d03262f88006818f17bc00340c1889a001a05ec013144d02de00989a2816b004c17840ab80262082052c01312190286009881a813f14e4003409d8c06001a04cc0130f8902460098960811f004c515408d802628b2043c44b000d020e00989488103004c478407d802626aa03ac013111d01c600989ac80df004c1664039800e035401c8b591175019e003803912f215a42b2888301c625f202bc007083e128c00c860f007215344bc897b0a4206e402b80e31105018e0098812808b004c4d2402b826a00aa010c00700260a3c01085f103be0b148388fc88063001c02280310026018c32a8d44808b31fc03380451aaa04746fd8d4c80cf001c2a68045808a01bc038804f16d21cec03383ac80df35346ac811318fd0116003806f18fe01146ac81f5063a344401c8fba808b01bc60a804480cf04c4033407180e200a439d84bc808b025c0038063008a344401c800280e31144037c029000e152422580630e76214c6ab4067824e00d2031cc7f00a2001c63f803100ce018c67f403f802600fa031c063038e216a033c10f12d23b6465a4063800e305476c896919fe04ec6e6405f9f5a001a02dcdfb14a9015e4be87c111d1012606f815e803f01f44ae4013800e007c0098056807b046461e401380be004a017cf29000d004e0038e07005e18842db85af011e035400f844f032e004c2a382f3009200f41c7810305d23d5402d800d1d5a126a02dc3c3182100f6182854a805f001c70385b70b5e01b400380d50c42007c76a8571071a126c0068e231db60c1408080811ca900a67f280068027001c16d80671c0e018c01480930072004c6e681bf020e3b6c1734029800e007c226805b00ce018c0178c330c02381c2a4806d01d2001406e872d06d6025401e8037019a424c014406d8566118408a848a805f001c05a802f032e007c226806700b6152401b805b025e09da01bc03700da01bc03881130266315a038cd6108c6339a037c121022a039a036c06d02420454644406d991e044c6b24037825233a40208136805f001c02d80b5005e00da033c007003e180c031c2a31bc9016e00382db003e373402d805f8c060a8a02dc00705b6373400f844d1c0e1524564863b001901560da8a8e8087036402c8042809301246df885c80931234024404f8a6a001a026cc7b1a1e07c469f4049890e210a01dc54d000d00ce2a08006805b120c243892e804f00e4003401780a207f2003c0270182001a008c5490079001e03a8027003a)) (q (ReplayFast.packedGroup 6 0x3dfc7f440098016009c00380170002183c0098005000601a406d8019025e107c02386f7002205ec06c820f0aca230c07288c6800f002c0098005000601a406d8019025e107c0038049008e036400785650ad2013446c40018016004c002800301b60064000885d0092015454a40018016004c002800300d2036c00c80090002219402a802e8003002c0138017002600142e7800301b6006400086110aca1924367800d006e36bc0fb87c0801b001430880130aca1bdc0234009802600140018069109a009454d8aa704210016013800b0006027c06d8013002e001455c802d10c22a5c5bc817b117100160018047000a002c013801701b60064097841f013e01240108040800b002c0138003025e107c023801301b6006402c86cf000a2a3c4ed40058016009c00b80130006036c0008009036207c46d7809711a9000e001800d000a006402389dd003e00440138ab3003e006400a4011804e12240098035002d000e001800a800b00345024003819a000a000c0270016005c00680130002107c09780d10006277406480110016009c20f812f000a2acc0258996800b1084244819500090046005841f025e00c42108aba8007002c0978033016100060138017001600740238011019a00640008003003600e4010c17b091212d4369871104da35d476640038016009c0238011019a0064001802100462a32010c00b008e004406680190046002c001801d0c1e011c00880cd002600340da80b913ba15940348a908007002c0238011019a006400a800b004e033400c8013001a00fc5478ab300860084001401d8016009c0238011019a006400e808f005a2a5c55c803f0025007601380170016009c2e780470022033400c801d003600940bd8013001a06d4018800700d22b6462d802f037e159480a80e4803b002c0238011019a006400e8a95004705ec0218012803b002c00880cd0032011c00ac05500250046014800b804e004c0058011007601a420f80150046007400c804701b20224007401d801600ec003801d0979008e0058021800e0b7404b807b008a034a00ac0130022037c005803b083e005407283fb0df219c437e869f023206d471040158022004c00a80ad01be015a00ac14b002300840238051002e04640098105036a002c027800700460b740228c6a8017002c006801e8017003402980df0022218c08c800b002a1f4c01588568017002c009401180a6037c00980d9002203940068013113a015e08c8e5a8023004c06c805308fa0042029c00d13f500160028056809b00140624049800a272a00cc0050031011600280e08083001452f403d800a298a01cc005138d00de002883e8063001453e402f800a29fa016c00514f500960028a66804700144494021800a273200fc005139d007676a807e802f001400f807d00d2001c00e802f01aa036c0628115024e005c1978de0803b001403e8013016e037c08c801d001601d200ec07d0232007400fc00d00e1005e00280450066006400f8069002d007e0028019016e003405e808d0842081200bceb3000a02dc009817100450036006802d000a004c00b800d0042009c023801f0032009453d8ab9087200fc54b4025800a085c2f18037004a272c0bd803114e200e2018c41f01a203e2012c025000a006402c871301760774072401f808e009c00f8021002e003400280970226046c159800109ce00944e6402b8256039200bc005001a004c015801f0192009c470886114f6023c04d80d904e60a6c35b86b30d321b3c6d78ab901ce046c00b402b804e004c015804701b200c400680370bc600f436787690c52120444d82731dfa36bc0bb80c2807b004c359819d053500c6013800d00f900b6013807c80570014006802713990036002802b005a00dc0098521036a00c404b80e313a20ac438a82df071a0032018c02b005a004c30780050a4202dc4498041008d00b6015800513a900ae00980ad002600c4015803d0a4206d472084c500220a6c35c867d005a21341ed83fd083e0344064895c805b1ca42f1802c8057004c01e8021004a00aa01ec1b500b900ae29081b51c821314015910b1c920cbc2cd829b0d7219f47608e53007a03c454d403d8e5200b601b84fa80571c8c392867d0d3e0a62012c41f01a20432009c013004e23f2009c0050026046402480810fb60144012802d10da24840158ebc805b009400987db00a2020406f8867023200f4015ceb90109009600280130232009447a80df1b420132012c005005623d2009c01f000a014c307802d0092020408987db003202ec009802510ee21bc01b876e80a7001426e802d037e00cc024809b10f603ac4a1856902261314290801917822072016c033005a033449c402d8fb60084068841f005a01360718900805b001405d80190b9e18442b2802c809300142e7808100d200ec4a28901083e1594024804d01b6006405d87db02f6014c016c081172a00b40724053800a02ec00c887b0e6a21ba026c0490232219c00ec04f0039012602784dd042e06cc0df8049023231ac02887da8093001403489450102036c00c80bb004a1f6a015c47d01c9008e04c81b702490076159809680230464024400f83c216842d18bf4800b00740078007000a02ec043805a801f013405d800580be128c007819700021524008840b00da00ac00240118a92) (ReplayFast.packedGroup 1 0x8e002c0138009000e005c000860f000a173c001809f00d2036c00c812f083e05ec010803d0aca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29127 : (runProg 6 (evenMask 217) (s29127,get4 s29127 0) p29127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h76 h78 h84 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s29127 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1027,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1027,Z1027⟩,⟨Z2161,Z6520,Z2161,Z2161⟩,Z3107⟩,⟨⟨(R u7 Z317 7),Z5210,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R Z5788 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2401,(R (R Z6844 u28 28) u68 68),Z2401,Z2401⟩,Z3469⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z5336 u29 29) u90 90) u93 93),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6028 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z7449 u28 28),Z2643,Z2643⟩,Z3718⟩,⟨⟨(R Z782 u14 14),(R Z5472 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1843 u35 35),Z6292,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u120 Z2855 120),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4837 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5626,Z1088,Z1088⟩,⟨Z2243,(R Z6564 u28 28),Z2243,Z2243⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5233 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,Z5818,Z1358,Z1358⟩,⟨(R (R Z2453 u107 107) u127 127),Z6929,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3521⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5377 u90 90),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u65 Z1694 65),Z6094,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2670 20),Z7584,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),(R (R Z5509 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1903 102),Z6344,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z2943 57),(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4868 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),(R (R Z5679 u107 107) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2259,(R Z6680 u104 104),Z2259,Z2259⟩,Z3339⟩,⟨⟨(R u1 Z405 1),(R Z5277 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1389,(R Z5859 u127 127),Z1389,Z1389⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7225,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3575⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5407 u90 90) u127 127),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u102 Z1739 102),Z6168,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u120 Z2709 120),(R Z7693 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3835⟩,⟨⟨(R Z913 u84 84),(R (R Z5528 u29 29) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),Z6395,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2959 121),(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4893 u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5756 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2308,(R Z6791 u68 68),Z2308,Z2308⟩,Z3386⟩,⟨⟨(R u78 Z473 78),(R Z5302 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1558,(R Z5978 u68 68),Z1558,Z1558⟩,⟨Z2576,(R (R Z7357 u28 28) u104 104),Z2576,Z2576⟩,Z3661⟩,⟨⟨(R u71 Z733 71),(R Z5442 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,Z6226,Z1762,Z1762⟩,⟨(R Z2769 u118 118),(R Z7803 u104 104),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3878⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5557 u29 29) u93 93) u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2099 57),Z6448,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3022 57),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1053,(R (R (R Z5583 u29 29) u93 93) u127 127),Z1053,Z1053⟩,⟨Z2171,Z6532,Z2171,Z2171⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z322 71),Z5216,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5794 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,(R Z6860 u68 68),Z2407,Z2407⟩,Z3473⟩,⟨⟨Z551,(R Z5346 u90 90),Z551,Z551⟩,⟨Z1643,Z6044,Z1643,Z1643⟩,⟨(R u99 Z2649 99),Z7498,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3737⟩,⟨⟨Z794,(R Z5479 u107 107),Z794,Z794⟩,⟨Z1858,Z6304,Z1858,Z1858⟩,(R Z2877 u127 127),(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4843 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z5639,Z1103,Z1103⟩,⟨Z2247,Z6580,Z2247,Z2247⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z342 7),Z5242,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5824,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2459,(R Z6997 u28 28),Z2459,Z2459⟩,Z3530⟩,⟨⟨(R u78 Z632 78),(R (R Z5383 u90 90) u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6108,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u20 Z2681 20),(R (R Z7592 u28 28) u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3786⟩,⟨⟨(R u65 Z856 65),(R (R Z5514 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6356,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u57 Z2947 57),(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4872 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z5689,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2279,Z6704,Z2279,Z2279⟩,Z3353⟩,⟨⟨(R u65 Z422 65),(R Z5283 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5910,Z1393,Z1393⟩,⟨(R u57 Z2518 57),(R Z7253 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5418 u29 29) u93 93),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u102 Z1744 102),Z6180,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2732,(R Z7738 u28 28),Z2732,Z2732⟩,Z3860⟩,⟨⟨Z917,(R (R Z5543 u29 29) u93 93),Z917,Z917⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6406,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2963 121),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5195 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1174 71),Z5761,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2319,(R Z6803 u68 68),Z2319,Z2319⟩,Z3415⟩,⟨⟨Z497,(R Z5317 u90 90),Z497,Z497⟩,⟨Z1578,(R Z5988 u68 68),Z1578,Z1578⟩,⟨Z2584,Z7375,Z2584,Z2584⟩,Z3689⟩,⟨⟨(R u71 Z742 71),Z5447,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6240,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u62 Z2790 62),(R Z7835 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩,⟨⟨(R u20 Z974 20),(R (R Z5561 u29 29) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2126 121),Z6460,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3032 57),(R (R (R Z4799 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u93 93),(R Z5608 u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2186,(R Z6548 u28 28),Z2186,Z2186⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z330 71),(R (R Z5223 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5798 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2425,(R (R Z6876 u68 68) u104 104),Z2425,Z2425⟩,Z3505⟩,⟨⟨Z559,(R (R Z5354 u90 90) u107 107),Z559,Z559⟩,⟨(R Z1655 u128 128),Z6056,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u99 Z2656 99),(R (R Z7526 u28 28) u104 104),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3758⟩,⟨⟨(R Z809 u76 76),Z5483,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1888,Z6316,Z1888,Z1888⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4376 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4859 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,Z5665,Z1110,Z1110⟩,⟨Z2251,Z6596,Z2251,Z2251⟩,Z3319⟩,⟨⟨(R u71 Z363 71),Z5250,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5837 u127 127),Z1372,Z1372⟩,⟨Z2472,(R Z7085 u28 28),Z2472,Z2472⟩,Z3563⟩,⟨⟨(R u78 Z680 78),(R Z5390 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1715,Z6120,Z1715,Z1715⟩,⟨Z2694,(R Z7596 u28 28),Z2694,Z2694⟩,Z3805⟩,⟨⟨(R u20 Z875 20),(R (R Z5519 u29 29) u93 93),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6364 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u121 Z2951 121),(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4881 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1145 7),Z5696,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6754 u28 28) u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3373⟩,⟨⟨(R u65 Z430 65),Z5288,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5960 u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2542 121),Z7270,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R u7 Z713 7),(R (R Z5423 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1751 102),(R Z6194 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2741,(R (R Z7754 u28 28) u104 104),Z2741,Z2741⟩,Z3864⟩,⟨⟨(R u20 Z924 20),(R (R Z5547 u29 29) u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6416,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R Z5200 u90 90),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u20 Z1187 20),Z5769,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2339,(R Z6814 u68 68),Z2339,Z2339⟩,Z3427⟩,⟨⟨Z515,(R (R (R Z5327 u29 29) u90 90) u93 93),Z515,Z515⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6000 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2607 u118 118),(R Z7406 u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3696⟩,⟨⟨(R u71 Z749 71),(R Z5453 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z6254 u28 28),Z1818,Z1818⟩,Z2839,Z3886⟩,⟨⟨(R u20 Z982 20),(R (R Z5566 u29 29) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2141,Z6480,Z2141,Z2141⟩,(R u121 Z3048 121),(R Z4805 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4832 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5618 u107 107),Z1077,Z1077⟩,⟨(R Z2210 u35 35),(R Z6556 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u62 Z3181 62)⟩,⟨⟨Z334,(R (R Z5228 u29 29) u93 93),Z334,Z334⟩,⟨(R Z1312 u28 28),(R (R Z5810 u107 107) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2449 u107 107),Z6917,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3512⟩,⟨⟨(R Z572 u28 28),(R (R Z5373 u90 90) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),Z6070,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7559 u104 104),Z2661,Z2661⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5493 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6334,Z1897,Z1897⟩,(R u57 Z2939 57),(R (R Z4392 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4863 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,(R Z5672 u107 107),Z1119,Z1119⟩,⟨Z2255,(R Z6656 u104 104),Z2255,Z2255⟩,Z3323⟩,⟨⟨(R u1 Z392 1),Z5270,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5842 u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7134 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3569⟩,⟨⟨(R u78 Z689 78),(R Z5398 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1732,(R Z6132 u28 28),Z1732,Z1732⟩,⟨Z2700,Z7630,Z2700,Z2700⟩,Z3824⟩,⟨⟨Z897,(R (R Z5524 u29 29) u93 93),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z6384 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4885 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5707 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2294 u76 76),(R Z6777 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3380⟩,⟨⟨Z456,Z5294,Z456,Z456⟩,⟨(R u126 Z1541 126),(R Z5971 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2550 121),Z7332,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R (R Z5427 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1755 102),(R Z6216 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2761,(R (R Z7761 u28 28) u104 104),Z2761,Z2761⟩,Z3874⟩,⟨⟨Z958,(R (R (R Z5552 u29 29) u93 93) u107 107),Z958,Z958⟩,⟨Z2083,Z6436,Z2083,Z2083⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5206 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1210,Z5777,Z1210,Z1210⟩,⟨(R Z2346 u110 110),(R Z6835 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3445⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z5332 u29 29) u90 90) u93 93),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1606,(R Z6016 u68 68),Z1606,Z1606⟩,⟨Z2613,(R Z7418 u104 104),Z2613,Z2613⟩,Z3712⟩,⟨⟨Z776,Z5467,Z776,Z776⟩,⟨Z1833,(R Z6276 u104 104),Z1833,Z1833⟩,(R Z2850 u56 56),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5571 u29 29) u93 93) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2154,(R Z6496 u28 28),Z2154,Z2154⟩,(R (R Z3093 u28 28) u64 64),(R Z4811 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u29 29),(R (R Z5579 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2162,Z6524,Z2162,Z2162⟩,Z3117⟩,⟨⟨(R u71 Z318 71),Z5212,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R Z5789 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2402,(R (R Z6845 u28 28) u68 68),Z2402,Z2402⟩,Z3470⟩,⟨⟨Z547,(R (R (R Z5338 u29 29) u90 90) u93 93),Z547,Z547⟩,⟨Z1637,Z6032,Z1637,Z1637⟩,⟨(R u99 Z2645 99),(R Z7491 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3719⟩,⟨⟨Z783,(R Z5473 u107 107),Z783,Z783⟩,⟨(R u99 Z1846 99),Z6294,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u120 Z2857 120),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4839 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),Z5627,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2244,(R Z6566 u28 28),Z2244,Z2244⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1359,Z5821,Z1359,Z1359⟩,⟨Z2454,Z6931,Z2454,Z2454⟩,Z3524⟩,⟨⟨(R Z625 u29 29),(R Z5380 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1695 65),Z6100,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2675 20),(R Z7588 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3782⟩,⟨⟨(R u65 Z851 65),(R (R Z5511 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1905 102),Z6348,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z2944 57),(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4869 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z5680,Z1129,Z1129⟩,⟨Z2260,(R Z6684 u104 104),Z2260,Z2260⟩,Z3341⟩,⟨⟨(R u65 Z415 65),(R Z5278 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5874 u68 68),Z1390,Z1390⟩,⟨Z2507,(R Z7238 u28 28),Z2507,Z2507⟩,Z3579⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5411 u90 90) u127 127),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1740,Z6172,Z1740,Z1740⟩,⟨(R Z2716 u84 84),(R Z7695 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3854⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5530 u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6396,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2960 121),(R (R (R Z4770 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4897 u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5757 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R (R Z6796 u28 28) u68 68),Z2310,Z2310⟩,Z3388⟩,⟨⟨(R u78 Z484 78),Z5303,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1560,(R Z5980 u68 68),Z1560,Z1560⟩,⟨Z2581,(R Z7358 u28 28),Z2581,Z2581⟩,Z3663⟩,⟨⟨(R u71 Z736 71),Z5444,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1794 99),Z6228,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2770 u118 118),Z7806,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3879⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R (R Z5558 u29 29) u93 93) u107 107) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2115 121),Z6452,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3029 57),(R (R Z4792 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1056,Z1056⟩,⟨Z2177,(R Z6534 u28 28),Z2177,Z2177⟩,(R Z3123 u128 128)⟩,⟨⟨(R u71 Z324 71),Z5218,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R (R Z5795 u107 107) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2412,(R (R Z6869 u68 68) u104 104),Z2412,Z2412⟩,Z3475⟩,⟨⟨Z553,(R Z5347 u90 90),Z553,Z553⟩,⟨Z1646,Z6048,Z1646,Z1646⟩,⟨(R u99 Z2651 99),(R Z7512 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3739⟩,⟨⟨(R u78 Z798 78),(R (R Z5480 u107 107) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6308,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u120 Z2911 120),Z4319⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4845 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,(R Z5642 u127 127),Z1104,Z1104⟩,⟨Z2248,(R Z6584 u104 104),Z2248,Z2248⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z343 7),Z5243,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R Z5827 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2461,Z7003,Z2461,Z2461⟩,Z3531⟩,⟨⟨Z638,(R (R Z5384 u90 90) u107 107),Z638,Z638⟩,⟨(R u65 Z1703 65),Z6112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2682 20),(R Z7593 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3789⟩,⟨⟨Z859,(R (R Z5515 u29 29) u93 93),Z859,Z859⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6358,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u57 Z2948 57),(R (R (R Z4419 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4874 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5691,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,Z6708,Z2280,Z2280⟩,Z3355⟩,⟨⟨(R u65 Z424 65),(R (R Z5284 u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z5922,Z1427,Z1427⟩,⟨(R u121 Z2535 121),(R Z7254 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩,⟨⟨Z705,(R (R Z5419 u29 29) u93 93),Z705,Z705⟩,⟨Z1746,Z6184,Z1746,Z1746⟩,⟨Z2735,(R Z7739 u28 28),Z2735,Z2735⟩,Z3861⟩,⟨⟨(R u20 Z919 20),(R (R Z5544 u29 29) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6408,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2964 121),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5196 u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1175 71),Z5763,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2320,(R Z6804 u68 68),Z2320,Z2320⟩,Z3417⟩,⟨⟨Z500,(R (R Z5318 u90 90) u107 107),Z500,Z500⟩,⟨(R Z1579 u29 29),(R (R Z5990 u28 28) u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2585,(R Z7390 u104 104),Z2585,Z2585⟩,Z3690⟩,⟨⟨(R u71 Z745 71),Z5448,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z6244,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2825,(R Z7846 u104 104),Z2825,Z2825⟩,Z3883⟩,⟨⟨(R u20 Z976 20),(R (R Z5562 u29 29) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2128 121),Z6464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3033 57),(R Z4801 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4828 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u93 93),Z5613,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2187 u110 110),(R (R Z6550 u28 28) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5225 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1296,(R Z5800 u107 107),Z1296,Z1296⟩,⟨Z2429,(R Z6878 u68 68),Z2429,Z2429⟩,Z3506⟩,⟨⟨Z561,(R Z5355 u90 90),Z561,Z561⟩,⟨(R Z1656 u128 128),Z6060,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2657,(R Z7527 u28 28),Z2657,Z2657⟩,Z3759⟩,⟨⟨Z811,(R Z5487 u127 127),Z811,Z811⟩,⟨(R Z1893 u38 38),Z6318,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4860 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z5666,Z1113,Z1113⟩,⟨Z2252,Z6600,Z2252,Z2252⟩,Z3320⟩,⟨⟨(R u71 Z368 71),(R Z5257 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,Z5838,Z1373,Z1373⟩,⟨(R Z2475 u64 64),(R Z7097 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3564⟩,⟨⟨(R u78 Z683 78),(R Z5391 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1720,Z6124,Z1720,Z1720⟩,⟨Z2695,Z7603,Z2695,Z2695⟩,Z3806⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6368,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u121 Z2952 121),Z4624⟩⟩,⟨⟨⟨Z163,(R (R Z4882 u76 76) u127 127),Z163,Z163⟩,⟨(R u7 Z1146 7),(R Z5697 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6762 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R Z5291 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5964 u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),(R Z7285 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3618⟩,⟨⟨(R u7 Z714 7),(R (R Z5424 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R Z6196 u28 28),Z1752,Z1752⟩,⟨Z2744,(R Z7758 u28 28),Z2744,Z2744⟩,Z3866⟩,⟨⟨(R u20 Z926 20),(R (R Z5549 u29 29) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6420,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5201 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u20 Z1193 20),Z5772,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2342 u110 110),(R Z6815 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3433⟩,⟨⟨Z518,(R (R (R Z5328 u29 29) u90 90) u93 93),Z518,Z518⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6008 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2608 u118 118),Z7408,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3707⟩,⟨⟨(R u71 Z751 71),(R Z5464 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,(R Z6256 u28 28),Z1829,Z1829⟩,Z2842,(R Z3984 u76 76)⟩,⟨⟨(R u20 Z983 20),(R (R Z5567 u29 29) u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2147,Z6484,Z2147,Z2147⟩,(R u121 Z3059 121),(R Z4806 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4833 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z5619 u107 107),Z1079,Z1079⟩,⟨Z2212,(R Z6558 u28 28),Z2212,Z2212⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z335 7),(R (R Z5229 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5813 u107 107) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6920,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3515⟩,⟨⟨Z599,(R Z5374 u90 90),Z599,Z599⟩,⟨(R u1 Z1668 1),Z6080,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,Z7564,Z2666,Z2666⟩,Z3775⟩,⟨⟨(R u65 Z843 65),Z5495,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1899 102),Z6336,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z2940 57),(R (R Z4395 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4864 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u118 118),(R Z5673 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2256,Z6664,Z2256,Z2256⟩,Z3324⟩,⟨⟨(R u1 Z396 1),Z5271,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1381,(R Z5846 u127 127),Z1381,Z1381⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7192 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3570⟩,⟨⟨(R u78 Z690 78),(R Z5401 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1734 u38 38),Z6136,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2703 120),(R Z7648 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3825⟩,⟨⟨Z909,(R (R Z5525 u29 29) u93 93),Z909,Z909⟩,⟨(R u7 Z1987 7),Z6386,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5753 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,(R Z6779 u68 68),Z2295,Z2295⟩,Z3382⟩,⟨⟨Z460,Z5296,Z460,Z460⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5972 u68 68),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2551 121),Z7334,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R (R Z5429 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1756 102),Z6218,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2764,(R Z7763 u28 28),Z2764,Z2764⟩,Z3875⟩,⟨⟨Z961,(R (R (R Z5553 u29 29) u93 93) u107 107),Z961,Z961⟩,⟨(R u57 Z2086 57),Z6440,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3019 57),(R (R (R (R Z4785 u29 29) u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z5207 u90 90) u127 127),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u120 Z1212 120),(R Z5778 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2351 62),(R (R Z6839 u28 28) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3446⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z5333 u29 29) u90 90) u93 93),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1614,(R Z6020 u68 68),Z1614,Z1614⟩,⟨(R Z2634 u35 35),Z7421,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3713⟩,⟨⟨Z777,Z5468,Z777,Z777⟩,⟨Z1834,Z6280,Z1834,Z1834⟩,Z2851,(R (R Z4197 u29 29) u93 93)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5572 u29 29) u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2157,Z6500,Z2157,Z2157⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4812 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1046,Z1046⟩,⟨Z2164,Z6526,Z2164,Z2164⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z320 71),Z5214,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5790 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2403,(R (R Z6846 u28 28) u68 68),Z2403,Z2403⟩,Z3471⟩,⟨⟨Z548,(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),Z548,Z548⟩,⟨Z1638,Z6036,Z1638,Z1638⟩,⟨Z2646,(R Z7496 u104 104),Z2646,Z2646⟩,Z3722⟩,⟨⟨(R u78 Z787 78),(R Z5474 u107 107),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u99 Z1847 99),Z6296,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u120 Z2858 120),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4840 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R Z5631 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2245,(R Z6568 u28 28),Z2245,Z2245⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z5238 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),(R Z5822 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2456,(R Z6961 u28 28),Z2456,Z2456⟩,Z3525⟩,⟨⟨(R u78 Z626 78),(R (R Z5381 u90 90) u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6102,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u20 Z2676 20),(R Z7589 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3783⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z6350,Z1923,Z1923⟩,(R u57 Z2945 57),(R (R Z4405 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4870 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5686 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,(R Z6688 u104 104),Z2261,Z2261⟩,Z3351⟩,⟨⟨(R u65 Z418 65),(R Z5279 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5898,Z1391,Z1391⟩,⟨(R u57 Z2509 57),(R Z7248 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5414 u90 90) u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1741,Z6176,Z1741,Z1741⟩,⟨Z2719,(R (R Z7736 u28 28) u104 104),Z2719,Z2719⟩,Z3858⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5531 u29 29) u93 93) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),Z6400,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121),(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4900 u76 76) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5759 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2316,(R (R Z6801 u68 68) u104 104),Z2316,Z2316⟩,Z3390⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5309 u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),(R Z5984 u68 68),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2582,Z7364,Z2582,Z2582⟩,Z3666⟩,⟨⟨(R u71 Z739 71),(R Z5445 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1797 99),Z6232,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u62 Z2777 62),(R Z7809 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3880⟩,⟨⟨(R u20 Z971 20),(R (R Z5559 u29 29) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2117 121),(R Z6454 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3030 57),(R (R Z4793 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4822 u29 29) u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),Z5592,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2183 u110 110),(R Z6536 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3124⟩,⟨⟨(R u71 Z325 71),(R Z5221 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5796 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2413,(R Z6872 u68 68),Z2413,Z2413⟩,Z3501⟩,⟨⟨Z555,(R (R Z5351 u90 90) u127 127),Z555,Z555⟩,⟨Z1649,Z6050,Z1649,Z1649⟩,⟨Z2652,Z7518,Z2652,Z2652⟩,Z3754⟩,⟨⟨(R u78 Z799 78),Z5481,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1871,(R Z6310 u28 28),Z1871,Z1871⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z4340⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4847 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5646 u127 127),Z1105,Z1105⟩,⟨Z2249,Z6588,Z2249,Z2249⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z344 7),Z5248,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1366 u28 28),(R Z5831 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2463,(R Z7043 u28 28),Z2463,Z2463⟩,Z3534⟩,⟨⟨(R Z651 u93 93),(R (R Z5388 u90 90) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),Z6114,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2686 20),(R Z7594 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3801⟩,⟨⟨Z864,(R (R Z5516 u29 29) u93 93),Z864,Z864⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6360,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u121 Z2949 121),(R (R (R Z4420 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1141 7),(R Z5692 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2282,Z6712,Z2282,Z2282⟩,Z3359⟩,⟨⟨(R u65 Z427 65),Z5285,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5930,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),(R Z7255 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨(R u7 Z707 7),(R (R Z5421 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1749 102),Z6188,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2738,(R (R Z7743 u28 28) u104 104),Z2738,Z2738⟩,Z3862⟩,⟨⟨(R u20 Z921 20),(R (R Z5545 u29 29) u93 93),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2023 71),(R Z6410 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5198 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1182,(R Z5767 u127 127),Z1182,Z1182⟩,⟨Z2332,(R (R Z6808 u28 28) u68 68),Z2332,Z2332⟩,Z3422⟩,⟨⟨Z503,(R Z5321 u90 90),Z503,Z503⟩,⟨Z1584,(R (R Z5992 u28 28) u68 68),Z1584,Z1584⟩,⟨Z2586,Z7398,Z2586,Z2586⟩,Z3691⟩,⟨⟨(R u71 Z746 71),Z5450,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z6248,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,Z2836,Z3884⟩,⟨⟨(R u20 Z977 20),(R (R Z5564 u29 29) u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2136,Z6472,Z2136,Z2136⟩,(R u57 Z3034 57),(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4829 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u93 93),Z5615,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2188 u110 110),(R (R Z6552 u28 28) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5801 u107 107) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2431,(R Z6879 u68 68),Z2431,Z2431⟩,Z3508⟩,⟨⟨Z564,(R Z5358 u90 90),Z564,Z564⟩,⟨(R Z1658 u128 128),(R Z6062 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u99 Z2658 99),(R Z7529 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3760⟩,⟨⟨(R u1 Z817 1),Z5488,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u38 38),Z6328,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R (R Z4387 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4861 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5670,Z1114,Z1114⟩,⟨Z2253,Z6608,Z2253,Z2253⟩,Z3321⟩,⟨⟨Z387,(R Z5268 u107 107),Z387,Z387⟩,⟨Z1375,Z5839,Z1375,Z1375⟩,⟨(R Z2477 u64 64),(R (R Z7132 u28 28) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3566⟩,⟨⟨(R u78 Z684 78),(R (R Z5396 u90 90) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1726,Z6128,Z1726,Z1726⟩,⟨(R u120 Z2697 120),(R Z7625 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3818⟩,⟨⟨(R u20 Z879 20),(R (R Z5522 u29 29) u93 93),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,(R u121 Z2953 121),Z4644⟩⟩,⟨⟨⟨Z194,(R Z4883 u76 76),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5700,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6771 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3376⟩,⟨⟨Z436,Z5292,Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5968 u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2547 121),Z7295,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩,⟨⟨(R u7 Z716 7),(R (R Z5425 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z6200,Z1753,Z1753⟩,⟨Z2745,(R (R Z7759 u28 28) u104 104),Z2745,Z2745⟩,Z3868⟩,⟨⟨Z943,(R (R (R Z5550 u29 29) u93 93) u127 127),Z943,Z943⟩,⟨(R Z2055 u56 56),Z6428,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5202 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u20 Z1199 20),(R Z5773 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2344 u110 110),(R Z6818 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3441⟩,⟨⟨Z519,(R (R (R Z5330 u29 29) u90 90) u93 93),Z519,Z519⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6012 u68 68) u104 104),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2611 u118 118),Z7409,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3708⟩,⟨⟨Z754,Z5465,Z754,Z754⟩,⟨Z1830,Z6260,Z1830,Z1830⟩,Z2843,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u20 Z986 20),(R (R Z5568 u29 29) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2149,Z6488,Z2149,Z2149⟩,Z3071,(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4834 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1080,(R Z5623 u107 107),Z1080,Z1080⟩,⟨(R Z2213 u35 35),(R Z6560 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z5230 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R Z5816 u107 107) u127 127),Z1341,Z1341⟩,⟨(R Z2451 u127 127),Z6923,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3517⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5375 u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6084 u104 104),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2668,(R Z7568 u28 28),Z2668,Z2668⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5498 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1900 102),Z6340,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z2941 57),(R (R Z4396 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4866 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),(R Z5674 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2257,Z6668,Z2257,Z2257⟩,Z3326⟩,⟨⟨(R u1 Z398 1),Z5273,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5852 u127 127),Z1384,Z1384⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7205 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3572⟩,⟨⟨(R u78 Z692 78),(R (R Z5402 u90 90) u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1735 u38 38),Z6148,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2704 120),Z7676,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3830⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5526 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6392,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4888 u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5754 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2297,(R Z6780 u68 68),Z2297,Z2297⟩,Z3384⟩,⟨⟨(R Z461 u14 14),(R Z5297 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5974 u68 68),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2560,(R Z7338 u104 104),Z2560,Z2560⟩,Z3641⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1757 102),Z6220,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2766 u118 118),(R Z7764 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3876⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5554 u29 29) u93 93) u107 107),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z6442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3020 57),(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5208 u29 29) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),(R Z5782 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2354 62),(R (R Z6840 u28 28) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3447⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z5334 u29 29) u90 90) u93 93),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6022 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u35 35),(R Z7434 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3715⟩,⟨⟨(R Z779 u14 14),Z5469,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1836,Z6284,Z1836,Z1836⟩,(R u120 Z2852 120),(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5573 u29 29) u93 93),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2159,Z6512,Z2159,Z2159⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4813 u29 29) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1049 u29 29),(R (R Z5582 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2166,Z6528,Z2166,Z2166⟩,(R Z3119 u128 128)⟩,⟨⟨(R u71 Z321 71),Z5215,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5791 u107 107),Z1235,Z1235⟩,⟨Z2404,(R Z6857 u68 68),Z2404,Z2404⟩,Z3472⟩,⟨⟨Z550,(R Z5344 u90 90),Z550,Z550⟩,⟨Z1640,Z6040,Z1640,Z1640⟩,⟨(R u99 Z2647 99),Z7497,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3735⟩,⟨⟨(R u78 Z788 78),(R Z5477 u107 107),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u99 Z1852 99),Z6300,(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2863,(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4842 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1102 u30 30),Z5633,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2246,Z6572,Z2246,Z2246⟩,Z3231⟩,⟨⟨(R u7 Z341 7),Z5241,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z5823,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2458,Z6979,Z2458,Z2458⟩,Z3528⟩,⟨⟨(R u78 Z629 78),(R (R Z5382 u90 90) u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6104,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2680,(R Z7591 u28 28),Z2680,Z2680⟩,Z3784⟩,⟨⟨(R u65 Z854 65),(R (R Z5513 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1957 102),Z6352,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z2946 57),(R (R Z4407 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4871 u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5687,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,Z6692,Z2262,Z2262⟩,Z3352⟩,⟨⟨(R u65 Z421 65),(R Z5281 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z5902,Z1392,Z1392⟩,⟨(R u57 Z2512 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5417 u90 90) u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u102 Z1743 102),Z6178,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2723,(R Z7737 u28 28),Z2723,Z2723⟩,Z3859⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5542 u29 29) u93 93) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6404,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121),(R Z4772 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5194 u29 29) u90 90) u93 93),Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5760 u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2318,(R Z6802 u68 68),Z2318,Z2318⟩,Z3413⟩,⟨⟨Z493,(R (R (R Z5313 u29 29) u90 90) u93 93),Z493,Z493⟩,⟨(R Z1577 u29 29),(R Z5986 u68 68),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2583,(R Z7372 u104 104),Z2583,Z2583⟩,Z3670⟩,⟨⟨(R u71 Z740 71),Z5446,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z6236,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u62 Z2781 62),Z7815,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩,⟨⟨(R u20 Z973 20),(R (R Z5560 u29 29) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2119 121),(R Z6456 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3031 57),(R (R Z4797 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,Z5593,Z1072,Z1072⟩,⟨(R Z2185 u110 110),(R Z6546 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z5222 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5797 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2418,(R (R Z6875 u68 68) u104 104),Z2418,Z2418⟩,Z3503⟩,⟨⟨Z557,(R Z5353 u90 90),Z557,Z557⟩,⟨(R Z1654 u128 128),Z6052,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u99 Z2655 99),(R Z7522 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3756⟩,⟨⟨(R u78 Z800 78),Z5482,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1885,(R Z6312 u28 28),Z1885,Z1885⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4848 u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5663 u107 107),Z1108,Z1108⟩,⟨Z2250,Z6592,Z2250,Z2250⟩,Z3318⟩,⟨⟨(R u71 Z362 71),(R Z5249 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R Z5834 u127 127),Z1369,Z1369⟩,⟨Z2469,(R Z7072 u28 28),Z2469,Z2469⟩,Z3550⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,Z6116,Z1712,Z1712⟩,⟨(R u120 Z2693 120),(R Z7595 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3803⟩,⟨⟨Z873,(R (R Z5517 u29 29) u93 93),Z873,Z873⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z6362 u28 28),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u121 Z2950 121),Z4456⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4876 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1143 7),Z5693,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2285,(R (R Z6738 u28 28) u68 68),Z2285,Z2285⟩,Z3372⟩,⟨⟨(R u65 Z428 65),Z5286,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5956 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z7263,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1750 102),Z6192,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2740,(R Z7744 u28 28),Z2740,Z2740⟩,Z3863⟩,⟨⟨(R u20 Z922 20),(R (R Z5546 u29 29) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2052 u38 38),(R Z6412 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z5199 u90 90) u107 107),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u20 Z1183 20),Z5768,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2336,(R (R Z6813 u68 68) u104 104),Z2336,Z2336⟩,Z3425⟩,⟨⟨Z514,(R (R Z5326 u90 90) u127 127),Z514,Z514⟩,⟨Z1585,(R Z5996 u68 68),Z1585,Z1585⟩,⟨Z2602,(R Z7401 u28 28),Z2602,Z2602⟩,Z3692⟩,⟨⟨(R u71 Z748 71),Z5452,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6252,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,Z2837,Z3885⟩,⟨⟨(R u20 Z980 20),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2140,(R Z6476 u104 104),Z2140,Z2140⟩,(R u121 Z3046 121),(R (R Z4804 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4830 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5617 u107 107),Z1076,Z1076⟩,⟨Z2196,(R Z6554 u28 28),Z2196,Z2196⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5227 u29 29) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5806 u107 107) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6881 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3509⟩,⟨⟨(R Z570 u28 28),(R (R Z5362 u90 90) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1659,Z6068,Z1659,Z1659⟩,⟨(R u99 Z2659 99),(R Z7558 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),Z5489,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1895 u38 38),(R Z6332 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u57 Z2938 57),(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4862 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R Z5671 u127 127),Z1116,Z1116⟩,⟨Z2254,Z6620,Z2254,Z2254⟩,Z3322⟩,⟨⟨(R u1 Z389 1),Z5269,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,Z5841,Z1378,Z1378⟩,⟨Z2487,(R Z7133 u28 28),Z2487,Z2487⟩,Z3568⟩,⟨⟨(R u78 Z686 78),(R Z5397 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1728,(R Z6130 u28 28),Z1728,Z1728⟩,⟨(R u120 Z2698 120),Z7628,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3823⟩,⟨⟨Z882,(R (R (R Z5523 u29 29) u93 93) u107 107),Z882,Z882⟩,⟨(R u7 Z1981 7),Z6380,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2954 121),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4884 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5701 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6774 u68 68) u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3378⟩,⟨⟨Z440,Z5293,Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5970 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R Z7322 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R u7 Z719 7),(R (R Z5426 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z6212,Z1754,Z1754⟩,⟨Z2758,(R (R Z7760 u28 28) u104 104),Z2758,Z2758⟩,Z3873⟩,⟨⟨Z954,(R (R (R Z5551 u29 29) u93 93) u107 107),Z954,Z954⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6432 u104 104),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5203 u90 90),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1206 u56 56),Z5775,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2345 u110 110),(R (R Z6829 u28 28) u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3443⟩,⟨⟨Z531,(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107),Z531,Z531⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6014 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2612 u118 118),(R Z7413 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3710⟩,⟨⟨Z758,Z5466,Z758,Z758⟩,⟨Z1831,Z6272,Z1831,Z1831⟩,(R Z2848 u56 56),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R u20 Z989 20),(R (R Z5570 u29 29) u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2151,Z6492,Z2151,Z2151⟩,(R Z3092 u64 64),(R Z4809 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4836 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5625,Z1082,Z1082⟩,⟨Z2242,(R Z6562 u28 28),Z2242,Z2242⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z5231 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,Z5817,Z1352,Z1352⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6927 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3519⟩,⟨⟨(R Z621 u14 14),(R Z5376 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1692 65),Z6092,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z7578 u28 28),Z2669,Z2669⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R Z5502 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1902 102),Z6342,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z2942 57),(R (R Z4397 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4867 u76 76) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),(R Z5678 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2258,Z6672,Z2258,Z2258⟩,Z3333⟩,⟨⟨(R u1 Z404 1),Z5275,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1388,Z5855,Z1388,Z1388⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7217 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3574⟩,⟨⟨(R u78 Z695 78),(R Z5406 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1738 u38 38),Z6160,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2706,(R Z7688 u28 28),Z2706,Z2706⟩,Z3833⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5527 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6394,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2958 121),(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4889 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5755 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2299,(R (R Z6783 u28 28) u68 68),Z2299,Z2299⟩,Z3385⟩,⟨⟨(R Z462 u14 14),Z5301,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1553,(R Z5976 u68 68),Z1553,Z1553⟩,⟨Z2572,Z7340,Z2572,Z2572⟩,Z3653⟩,⟨⟨(R u7 Z725 7),Z5435,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z6224,Z1758,Z1758⟩,⟨(R Z2767 u118 118),(R Z7765 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3877⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5555 u29 29) u93 93) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),Z6444,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57),(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5209,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1223 120),(R Z5785 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2360 62),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3449⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z5335 u29 29) u90 90) u93 93),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6024 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2642 99),(R (R Z7448 u28 28) u104 104),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3716⟩,⟨⟨(R Z780 u14 14),Z5471,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1837,Z6288,Z1837,Z1837⟩,(R u120 Z2854 120),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z1023,(R (R Z5575 u29 29) u93 93),Z1023,Z1023⟩,⟨Z2160,(R Z6516 u104 104),Z2160,Z2160⟩,Z3105,(R (R (R Z4814 u29 29) u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29127 ok29127)
