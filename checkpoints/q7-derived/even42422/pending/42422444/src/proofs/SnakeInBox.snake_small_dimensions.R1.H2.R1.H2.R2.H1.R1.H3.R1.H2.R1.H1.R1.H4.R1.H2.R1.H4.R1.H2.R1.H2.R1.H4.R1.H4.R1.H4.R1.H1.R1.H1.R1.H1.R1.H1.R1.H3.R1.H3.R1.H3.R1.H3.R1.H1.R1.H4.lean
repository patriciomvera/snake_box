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
private def s36903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981879282806915083) (lf 57349) (lf 57349)) (node (lf 3288653861) (lf 128649974693940) (lf 3288653861) (lf 3288653861)) (node (lf 15772377291) (lf 1130531060154433562) (lf 15772377291) (lf 15772377291)) (node (lf 974899) (lf 8560145015501272629268) (lf 974899) (lf 974899))) (node (node (lf 9887652990688889487364) (lf 125353386082390) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 8486403099391829803072) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 1130512370872401982) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 828753601639006240) (lf 3211529) (lf 3211529))) (node (node (lf 47830836387863) (lf 981894675969933336) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581245) (lf 116556688965716) (lf 1581245) (lf 1581245)) (node (lf 53332287299617) (lf 747685501624123400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 972878685722574886) (lf 3359035) (lf 3359035))) (node (node (lf 14966579351) (lf 900814491930394668) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 16844980232) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394278) (lf 111056043720712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457381) (lf 8560289157077627813956) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 125351036878859) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 128651317035060) (lf 7181017131) (lf 7181017131)) (node (lf 6375989319) (lf 1130496975964553252) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 8191075027137100775446) (lf 958565) (lf 958565))) (node (node (lf 1433739) (lf 1035953265466703883) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 8265123235300205346880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368585) (lf 138002265931850) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 7969885240535582031904) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346057) (lf 126450683002904) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935550622) (lf 1026940568519524438) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772459235) (lf 999889283538255880) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 7969786166841337839658) (lf 3178821) (lf 3178821))) (node (node (lf 15101075617) (lf 8412724198492798189612) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 1130514566540247052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908965) (lf 8781325796003048243212) (lf 1908965) (lf 1908965)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 100064618856502) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 8633977046484216512566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 15638143161) (lf 792716003158392854) (lf 15638143161) (lf 15638143161))) (node (node (lf 5435957257) (lf 94566456066072) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 8043735289215570313288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967331868874) (lf 76971182751752) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178785) (lf 7305703376888051138596) (lf 3178785) (lf 3178785))) (node (node (lf 12684894363) (lf 864785690750517292) (lf 12684894363) (lf 12684894363)) (node (lf 106115557105825) (lf 8634085152666482901082) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678076773038304034852) (lf 101166881308680) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211601) (lf 891820490707484740) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 1026920777309929524) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 137998642053140) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207851638955) (lf 6051207677487115059220) (lf 129207851638955) (lf 129207851638955)) (lf 3408255))) (node (node (node (lf 1677795333) (lf 981894678989979720) (lf 1677795333) (lf 1677795333)) (node (lf 3288719403) (lf 8634058111277509328950) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 138001058758704) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1720444884563509310) (lf 738675006653104154) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403111059) (lf 981884780365135896) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 981894678385999944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424664121374) (lf 747680004065902600) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375405) (lf 972867685371740196) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 7379562415175108132908) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 16845283336) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 104458973855752) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277145) (lf 891817185193279550) (lf 3277145) (lf 3277145))) (node (node (lf 1026915284114751620) (lf 1008916274136809524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 1130525562327777302) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503584176538181550126) (lf 7305649324896429572116) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 109960223064088)))) (node (node (node (node (lf 548869) (lf 94566456066059) (lf 548869) (lf 548869)) (node (lf 7046832167) (lf 1035947767908483124) (lf 7046832167) (lf 7046832167)) (node (lf 13557596300) (lf 1130496975696117792) (lf 13557596300) (lf 13557596300)) (node (lf 13651122103079349665842) (lf 7969885233938512265236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155205) (lf 8456421387) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 8043735284817523802176) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1130525565012131902) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 8560036935707285307424) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 1053952271081603096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362592303) (lf 981901275455766612) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179297) (lf 87966299193352) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506491) (lf 7969849215037097885734) (lf 3506491) (lf 3506491))) (node (node (lf 35736342749209) (lf 8486457131592242069548) (lf 35736342749209) (lf 35736342749209)) (node (lf 14295801989) (lf 138004279394312) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 122052099571720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 1044943972181082182) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597579) (lf 128652189450292) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 8043645207327418089526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1130511269615927332) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 6493992586751244533782) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 128651921178730) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 981890280339488832) (lf 450611) (lf 450611)) (node (lf 52233044189259) (lf 138003608223824) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211543) (lf 8560289137286418513952) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233353) (lf 1026940568519524376) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 1026943867054456918) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 855775192826560520) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 101166881570864) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 8486529189186280128556) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1130534357749841932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 7969732107153134878732) (lf 1925227) (lf 1925227)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 105558888153099) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 8265096208204882935862) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1130531060959739942) (lf 6107619411) (lf 6107619411)) (node (lf 15571026104) (lf 101165136740374) (lf 15571026104) (lf 15571026104))) (node (node (lf 10805715085) (lf 116553870114840) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 8634031099575349706824) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321755) (lf 720657306387382280) (lf 6510321755) (lf 6510321755)) (node (lf 3326241) (lf 882806693040783396) (lf 3326241) (lf 3326241))) (node (node (lf 10805747853) (lf 981879282806980652) (lf 10805747853) (lf 10805747853)) (node (lf 869299194305052832) (lf 1026940570264436826) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 127558718603460) (lf 999895880608120840) (lf 127558718603460) (lf 127558718603460)) (node (lf 3342673) (lf 909835988728627270) (lf 3342673) (lf 3342673))) (node (node (lf 3557072931) (lf 900825483422728244) (lf 3557072931) (lf 3557072931)) (node (lf 57729796874309) (lf 1130491477466808342) (lf 57729796874309) (lf 57729796874309)) (node (lf 1126029114627145898) (lf 7305586274501646270484) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3539327))) (node (node (node (lf 1138699) (lf 1035937874518523976) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8634085132875273601078) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 138000521101360) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 882790194729222170) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 100064014286872) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1008916276150272072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 891795194289242120) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 8560289139485441769508) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 8265006130714777223212) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 137998775795720) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 891820483057057800) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 999903577189777470) (lf 3490139) (lf 3490139))) (node (node (lf 6912532515) (lf 109959619084340) (lf 6912532515) (lf 6912532515)) (node (lf 127557845983430) (lf 1130493676758532122) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943791) (lf 8560027921910960783380) (lf 16040943791) (lf 16040943791)) (lf 123154362794008)))) (node (node (node (node (lf 548899) (lf 109955995041803) (lf 548899) (lf 548899)) (node (lf 7046733833) (lf 1035951066443415604) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 1130512368859136032) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1044916484390387732) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 1053962168901124186) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 8634031095177303195712) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348761) (lf 138001863278660) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 891813892027105312) (lf 3293453) (lf 3293453))) (node (node (lf 100065692762246) (lf 1008922871206674456) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956079) (lf 1008922873220038740) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709958062240) (lf 747687700647411720) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309887) (lf 7969885243834116915238) (lf 3309887) (lf 3309887))) (node (node (lf 10625612834976808763408) (lf 1008900880974135340) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 47833655337027) (lf 1130488178260787212) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047274569) (lf 1071975465952673800) (lf 7047274569) (lf 7047274569)) (node (lf 3391851) (lf 8781623065464292442182) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8633941017687197483062) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1130525563267301412) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 8560027923010472411158) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 900814488306286616) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 100067571941522) (lf 1008911878103760960) (lf 100067571941522) (lf 100067571941522)) (node (lf 50033349713947) (lf 1130531064717836382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 747687703466000420) (lf 3408153) (lf 3408153))) (node (node (lf 6107160603) (lf 1035951066443415576) (lf 6107160603) (lf 6107160603)) (node (lf 175926222913568) (lf 1035953265466703958) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 999890383049900040) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7969885249331675054128) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 1035922480751755308) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 1130493676355878932) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 7969786150348663422988) (lf 61030076604459) (lf 61030076604459)) (lf 3391869))) (node (node (node (lf 1105927) (lf 1035933476740448320) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 954863185017077814) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1130507971483648042) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 7969849206241004863510) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 125351036878872) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 1026930672914841672) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 101165002031112) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375401) (lf 1044936279626416164) (lf 3375401) (lf 3375401))) (node (node (lf 87971266199692) (lf 1053936877918650412) (lf 87971266199692) (lf 87971266199692)) (node (lf 5033730115) (lf 8486529217773582450784) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 108863999754248) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 1044943977549987910) (lf 3473749) (lf 3473749))) (node (node (lf 6778429477) (lf 1008911876090232884) (lf 6778429477) (lf 6778429477)) (node (lf 57730333810761) (lf 1130500273559961622) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693613) (lf 8559964871516177481748) (lf 7315693613) (lf 7315693613)) (lf 94560952975371))) (node (node (node (lf 614411) (lf 1008922873824018516) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1026920779055136822) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 138001461477438) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293443) (lf 1044919782925271066) (lf 3293443) (lf 3293443))) (node (node (lf 46732801122309) (lf 981890277923356696) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228276267) (lf 8634112164368642523208) (lf 4228276267) (lf 4228276267)) (node (lf 122610177917086) (lf 1044917583901540360) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473717) (lf 792724799251415078) (lf 3473717) (lf 3473717))) (node (node (lf 10805829787) (lf 864785694911365164) (lf 10805829787) (lf 10805829787)) (node (lf 11953868501719538221060) (lf 137999849668616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526599) (lf 999906875724562440) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 891820483728162884) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120685952352403462) (lf 1026937269984591924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 138001058578458) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040927409) (lf 8191102047635353419796) (lf 16040927409) (lf 16040927409)) (lf 126450682494987)))) (node (node (node (node (lf 1204357) (lf 5771788299) (lf 1204357) (lf 1204357)) (node (lf 1333122667527831560) (lf 1053967664244621364) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 7449747535) (lf 1130525562998865952) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 1035951068658057312) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 1026926274868330560) (lf 12953460911) (lf 12953460911)) (node (lf 48933972287513) (lf 138001997496390) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244303) (lf 855771895499833376) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 116556688949272) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 8634112170965712289876) (lf 8523341871) (lf 8523341871)) (node (lf 7181475939) (lf 855774093314916360) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 1044926379995037734) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919787536) (lf 94566456410156) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630687883331) (lf 1130496974353940492) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608659657) (lf 6051207673089068548108) (lf 128108608659657) (lf 128108608659657)) (node (lf 3285391) (lf 1044953867785797712) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 1035927978913873974) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8043681236124437119030) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 1130500274633703462) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781943) (lf 7969741119849947774998) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 1008900880973791256) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 8634112159970596012096) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765570287405265141786) (lf 765688905285599240) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 765702101975515172) (lf 3195163) (lf 3195163))) (node (node (lf 14698111123) (lf 1053967664244621336) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389089) (lf 126452293746774) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280644) (lf 891806189405683720) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 104465953325118) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 954863182198259764) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 138001058529300) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355929156955920744490) (lf 8191246158425383026700) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506557))) (node (node (node (lf 581639) (lf 109956934729735) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 1053942375477067830) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51132995510293) (lf 138000118448170) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975096895) (lf 999881586957221910) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10134659219) (lf 864791188308672536) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8265123239698251857992) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909938767) (lf 972858889278226440) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 8560172045895129923620) (lf 3522857) (lf 3522857))) (node (node (lf 103364831641740) (lf 8043600165833586163756) (lf 103364831641740) (lf 103364831641740)) (node (lf 13624713411) (lf 1035951068054077536) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 122058139484168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 122058139484240) (lf 3408215) (lf 3408215))) (node (node (lf 94569074278532) (lf 105561572507700) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754527523827993837576) (lf 1130512368188047382) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826438324271) (lf 720657309608706068) (lf 69826438324271) (lf 69826438324271)) (lf 9328558104))) (node (node (node (lf 1663115) (lf 119855827861590) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 900825484362317888) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 138003608961118) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 738678305187987488) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 1053947873035026456) (lf 116558232961156) (lf 116558232961156)) (node (lf 172627486720026) (lf 1008922871206690900) (lf 172627486720026) (lf 172627486720026)) (node (lf 53332690018385) (lf 84667764260872) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 882806693175001126) (lf 3408183) (lf 3408183))) (node (node (lf 10671579287) (lf 8265042159511796252716) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 138001460477960) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 972886377069330440) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539297) (lf 8560199085085080240196) (lf 3539297) (lf 3539297))) (node (node (lf 1035923583015338118) (lf 119852807929908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1130514567479771162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973810352) (lf 891813891221798932) (lf 15973810352) (lf 15973810352)) (lf 900814492534374444))))) (node (node (node (node (node (lf 90117) (lf 981879286095626284) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 8456421428) (lf 2617548809) (lf 2617548809)) (node (lf 8634058124478159274122) (lf 1130534358689366042) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 882786896194338836) (lf 811091) (lf 811091))) (node (node (lf 11611021453) (lf 126452897726550) (lf 11611021453) (lf 11611021453)) (node (lf 12819226791) (lf 8633977051981774651456) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 1130514569895690302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 747685504442744864) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 1008916274136809496) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548461) (lf 8265123246295321624660) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 792721498568917000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 999900283486847014) (lf 3391803) (lf 3391803))) (node (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 138003205521416) (lf 125908377215173) (lf 125908377215173)) (node (lf 8781695141208057757862) (lf 972888576092618760) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506533) (lf 8560199086184591867974) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 126452897726516) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 7379562420672666271798) (lf 7181033515) (lf 7181033515)) (node (lf 7449731143) (lf 1130500274499485732) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 8560009908611962896406) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 1053968763756265483) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 8412697187890150195264) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 1130525565817438282) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 8560181050895361425440) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 128649974693912) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935485086) (lf 1035947767908483158) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789635) (lf 1044925280483049480) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 891806190077001770) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454609) (lf 8486511174787770613804) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 137998105182220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 7010456379322219577356) (lf 15638241481) (lf 15638241481)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 900825487650652224) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 900819989488533558) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 1130514568285077542) (lf 5839167571) (lf 5839167571)) (node (lf 16510681304) (lf 7969786155846221561878) (lf 16510681304) (lf 16510681304))) (node (node (lf 3288604689) (lf 100059182432280) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 8265096218100487585864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331868826) (lf 972854491231649800) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211553) (lf 7969786163542802956324) (lf 3211553) (lf 3211553))) (node (node (lf 10403094669) (lf 900814488306352172) (lf 10403094669) (lf 10403094669)) (node (lf 106115288670369) (lf 1008926171754922074) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425541) (lf 891809487940616200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 107764488208452) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 1035927976698888244) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1130525562193559572) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764498763978) (lf 6124994653782087483412) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3441023))) (node (node (node (lf 1677860873) (lf 1008916276754251848) (lf 1677860873) (lf 1677860873)) (node (lf 3288719399) (lf 981884782781349942) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 1130507971886301232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1720444884026638398) (lf 828753601236353050) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013723795) (lf 1008906378532012056) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8412724213885960978504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658223678075989245982) (lf 792716001010696200) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 999889283538616356) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 7822284272944942678060) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 138001460928574) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 972881979022753800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 7969885257028256448574) (lf 3359067) (lf 3359067))) (node (node (lf 125355869642884) (lf 1026930672914726964) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874296258756) (lf 1130531059885998102) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110621361574202983892762670) (lf 738671708118220820) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 116553869885447)))) (node (node (node (node (lf 155659) (lf 100064618266676) (lf 155659) (lf 155659)) (node (lf 7046750217) (lf 1053962166686400564) (lf 7046750217) (lf 7046750217)) (node (lf 1654924) (lf 1130500274231050272) (lf 1654924) (lf 1654924)) (node (lf 2056439) (lf 8560181044298291658772) (lf 2056439) (lf 2056439))) (node (node (lf 11610988677) (lf 1008926172627337306) (lf 11610988677) (lf 11610988677)) (node (lf 3288719405) (lf 8265096213702441074752) (lf 3288719405) (lf 3288719405)) (node (lf 48934106603593) (lf 1130531062570352702) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 792721500716531744) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 109959619084312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523358271) (lf 8412724220483030745172) (lf 8523358271) (lf 8523358271)) (node (lf 15101313240) (lf 972865486348091400) (lf 15101313240) (lf 15101313240)) (node (lf 3522875) (lf 8191210143922015158310) (lf 3522875) (lf 3522875))) (node (node (lf 35736342700049) (lf 8634031084182186917932) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543813) (lf 138004682096648) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 127550328799240) (lf 1908841) (lf 1908841)) (node (lf 3424615) (lf 1071965570347958342) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 9060728884) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438154) (lf 8265006136212335362102) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714443) (lf 1130512369127571492) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 828752501456273430) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 94561490010136) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 8412724209487914467392) (lf 3691405347) (lf 3691405347)) (node (lf 52233044189211) (lf 138004279394384) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 6494001601647080685604) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421454856) (lf 1053962166686400536) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738356162593) (lf 1035951066443415638) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 891803990382395400) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 1044936280431722544) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 8634103141776224976940) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1130485979774369812) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084331) (lf 828753600296828940) (lf 61030211084331) (lf 61030211084331)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 105562445103168) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 8412670160794827784246) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 1130534359494672422) (lf 14698586323) (lf 14698586323)) (node (lf 2056427) (lf 972878684648833046) (lf 2056427) (lf 2056427))) (node (node (lf 11879456909) (lf 5771788312) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 954873080621727816) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 738671705165299720) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 891813892295540772) (lf 3227943) (lf 3227943))) (node (node (lf 12684894357) (lf 1008900880973856812) (lf 12684894357) (lf 12684894357)) (node (lf 869298094524989600) (lf 8634112174264247173210) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 127558718603428) (lf 1044931877552914440) (lf 127558718603428) (lf 127558718603428)) (node (lf 3375445) (lf 108863999836230) (lf 3375445) (lf 3375445))) (node (node (lf 3557138469) (lf 954868679756480564) (lf 3557138469) (lf 3557138469)) (node (lf 44535120437257) (lf 1130493676490096662) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444022773874507946) (lf 675621313334919188) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 9059893259))) (node (node (node (lf 106507) (lf 1035937872303685643) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1008906380545622070) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130525564072607792) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 8560172040397571784730) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 900825483422728216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8486529204579442917448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373598) (lf 82468740972552) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375413) (lf 828755801064947750) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 8412580083304722071596) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 137999044263944) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 909834881834975240) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 1044939574134571070) (lf 3539291) (lf 3539291))) (node (node (lf 3691372583) (lf 116554004594740) (lf 3691372583) (lf 3691372583)) (node (lf 127557845983428) (lf 1130494776270176282) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040911055) (lf 828753600833699860) (lf 16040911055) (lf 16040911055)) (lf 125353386082328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960491499572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 1053965465221333044) (lf 7046832137) (lf 7046832137)) (node (lf 5436465227) (lf 1130514567882424352) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1071938082557263892) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 119855828156506) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 954868682575216704) (lf 4362477585) (lf 4362477585)) (node (lf 48934106505241) (lf 1130525565414785092) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 101165807829024) (lf 3326221) (lf 3326221))) (node (node (lf 100066162565254) (lf 1026937269984591896) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956063) (lf 8486529211176512684116) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101264032) (lf 765702099425329160) (lf 15101264032) (lf 15101264032)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884619280) (lf 1026915279752052780) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 47834058006599) (lf 1130491476795719692) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258185) (lf 1044957166320730120) (lf 7047258185) (lf 7047258185)) (node (lf 3441003) (lf 8560289158177139441734) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 864791192469504054) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 1130531060825522212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 6494001593950499291158) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 954857684640038936) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 8486529200181396406336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765570287955625001034) (lf 1130534363252768862) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424537) (lf 7969741127546529169444) (lf 3424537) (lf 3424537))) (node (node (lf 6107127827) (lf 1053965465221333016) (lf 6107127827) (lf 6107127827)) (node (lf 106115691421881) (lf 1053967664244621398) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139264581) (lf 1044926379994693640) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424585) (lf 972874282441506864) (lf 3424585) (lf 3424585))) (node (node (lf 11208532131) (lf 1053936879261270060) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1130494775867523092) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830516477995) (lf 101164465651724) (lf 58830516477995) (lf 58830516477995)) (lf 3416479))) (node (node (node (lf 73735) (lf 105562176995392) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 981884780365398070) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 1130511270018580522) (lf 14698569875) (lf 14698569875)) (node (lf 208914994790492) (lf 8560172038198548529174) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1812111379) (lf 126450682724376) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1035937872303800392) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 855765297221763080) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408169) (lf 1071957877390688292) (lf 3408169) (lf 3408169))) (node (node (lf 103364831690900) (lf 94566456131628) (lf 103364831690900) (lf 103364831690900)) (node (lf 5570601027) (lf 8634103170363527299168) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 111063023042568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 111063023091786) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 1026926274868150324) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 138001058545686) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 6125039689778361270292) (lf 1957999) (lf 1957999)) (lf 3489857543))) (node (node (node (lf 1155211) (lf 1035944471588290644) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1035927978309894198) (lf 7449600047) (lf 7449600047)) (node (lf 118761551593620) (lf 138001998348358) (lf 118761551593620) (lf 118761551593620)) (node (lf 3318163) (lf 6125057710773940551712) (lf 3318163) (lf 3318163))) (node (node (lf 10182981044251920580612) (lf 1008911876090232856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228210715) (lf 1035937873914544200) (lf 4228210715) (lf 4228210715)) (node (lf 1843297) (lf 101165404733448) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7969786164642314584102) (lf 3506485) (lf 3506485))) (node (node (lf 10805829783) (lf 7822320301741961707564) (lf 10805829783) (lf 10805829783)) (node (lf 11953940559313576148996) (lf 138000118136840) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526567) (lf 1044942872669356040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 7969885260326791331908) (lf 3408225) (lf 3408225))) (node (node (lf 127005875298467) (lf 1035944469373550644) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 1130507970409906202) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1949928) (lf 8560036929110215540756) (lf 1949928) (lf 1949928)) (lf 9060728856)))) (node (node (node (node (lf 1335429) (lf 119852807651339) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 125352782102580) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1130531060557086752) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 1035951066443415563) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1035933474257289280) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 1130525565549002822) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 8191210140623480274976) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 119852807929880) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608588390430) (lf 1035944470984310868) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806307) (lf 891802890870751240) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 8191327237512327004198) (lf 3506497) (lf 3506497))) (node (node (lf 15100813471) (lf 8265123224305089069100) (lf 15100813471) (lf 15100813471)) (node (lf 56630687948871) (lf 1130500272888872972) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908967) (lf 6272568601973985820684) (lf 1908967) (lf 1908967)) (node (lf 3309935) (lf 1044957166320730192) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 1035927976698888203) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 138001058676774) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577798361) (lf 8191102048734865047574) (lf 16577798361) (lf 16577798361))) (node (node (lf 5435957261) (lf 1026915279751708696) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1035933475868033088) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 792710503452475400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 7969759141945038684196) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 125352782102552) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 128651317035094) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280612) (lf 93463857414152) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244363) (lf 972881985465417790) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 100061329932340) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1130507970007253012) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962059) (lf 8781541968785162420236) (lf 131407411962059) (lf 131407411962059)) (lf 3539325))) (node (node (node (lf 1237127) (lf 109960223178824) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 100064014549046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 1130525563669954602) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438225983) (lf 1044917583902015510) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 900819985864507416) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 8412697192288196706376) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 999880487445102600) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 891802891542118436) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1053965466563592288) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 127555697704968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 127555697705040) (lf 3424599) (lf 3424599))) (node (node (lf 125355869642914) (lf 954873077803057204) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125765) (lf 1130514567211335702) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 7969714097152671875092) (lf 69826438291535) (lf 69826438291535)) (lf 100064618266648))) (node (node (node (lf 1155085) (lf 119852807929867) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 8043681241621995257920) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 138004280049768) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 7969732118148251156512) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 105561572507672) (lf 1237015) (lf 1237015)) (node (lf 172627486654490) (lf 1026937269984608340) (lf 172627486654490) (lf 172627486654490)) (node (lf 53332690018337) (lf 972862187813158920) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 891813892429758502) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 8412616112101741101100) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 138001863180296) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 999907975236206600) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 972885277557784644) (lf 3375461) (lf 3375461))) (node (node (lf 1035927981061849222) (lf 123151745466420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 137999044706330) (lf 14698537163) (lf 14698537163)) (node (lf 1900720) (lf 101165002522644) (lf 1900720) (lf 1900720)) (lf 900814492802809900))))) (node (node (node (node (node (lf 155653) (lf 1008900880973791243) (lf 155653) (lf 155653)) (node (lf 7046750245) (lf 1008926169741606964) (lf 7046750245) (lf 7046750245)) (node (lf 13624713357) (lf 1130493677161185312) (lf 13624713357) (lf 13624713357)) (node (lf 811059) (lf 7453376399873705295892) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 126450683002891) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 900825487046672448) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 138001460625470) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 7969741125347505913888) (lf 3260681) (lf 3260681))) (node (node (lf 84022336846697872777953286) (lf 1026930672914726936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 8412697198885266473044) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 101165807435784) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440955) (lf 1044936279760633894) (lf 3440955) (lf 3440955))) (node (node (lf 8191210140627843104918) (lf 8265096202707324796972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 138003608223752) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 1044946171204288520) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539301) (lf 972886377069412422) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 126450682724363) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 7822284278442500816950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 138001058660388) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 6125057705276382412822) (lf 958517) (lf 958517))) (node (node (lf 1302663) (lf 126452897923174) (lf 1302663) (lf 1302663)) (node (lf 434227) (lf 8486484164185122619456) (lf 434227) (lf 434227)) (node (lf 123159866671304) (lf 1130531063375659082) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227925) (lf 1044923081460154400) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233365) (lf 8456421400) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144030826654) (lf 1053962166686400598) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 792724797103849480) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 8560181056392919564330) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453079184) (lf 8634085127377715462188) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007486189767) (lf 1130522263121756172) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 8191048000041778364428) (lf 15638241481) (lf 15638241481)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 900825487919087680) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 954863182332723254) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 137999850012710) (lf 6107603027) (lf 6107603027)) (node (lf 16510681272) (lf 8560081966206000955414) (lf 16510681272) (lf 16510681272))) (node (node (lf 5436088337) (lf 105557411659800) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 8412670170690432434248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126021967331803290) (lf 1044912086343319560) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244321) (lf 8560081973902582349860) (lf 3244321) (lf 3244321))) (node (node (lf 12684845205) (lf 954857684640104492) (lf 12684845205) (lf 12684845205)) (node (lf 869299194305118384) (lf 8486529214475047567450) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 125909316706469) (lf 96762392346632) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260753) (lf 972885284000301124) (lf 3260753) (lf 3260753))) (node (node (lf 8338730055520019054755) (lf 1053942375476805684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 1130534358286712852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126030764498763946) (lf 828744804740546580) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3473791))) (node (node (node (lf 4899151881) (lf 1026930672914726919) (lf 4899151881) (lf 4899151881)) (node (lf 4228259887) (lf 8412724203990356328502) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 1130512369932877872) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 891813891624452122) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 1026920777309929496) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8486511190180933402696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 101165136265224) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 1044925280483409956) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 864785692227010604) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 137998104625160) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 999903577189629960) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 8560181067388035842110) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 1035937872303685684) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 1130534358420930582) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943847) (lf 7969732111551181389844) (lf 16040943847) (lf 16040943847)) (lf 116557292929048)))) (node (node (node (node (lf 286739) (lf 105557411659787) (lf 286739) (lf 286739)) (node (lf 3288637449) (lf 119855223881780) (lf 3288637449) (lf 3288637449)) (node (lf 13557596300) (lf 138001058627616) (lf 13557596300) (lf 13557596300)) (node (lf 2023651) (lf 8781541973183208931348) (lf 2023651) (lf 2023651))) (node (node (lf 1417357) (lf 1035947770123173978) (lf 1417357) (lf 1417357)) (node (lf 4362477615) (lf 8412670166292385923136) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603545) (lf 1130534361105285182) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 7969786161343779700768) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 116554004594712) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211759) (lf 8486511196778003169364) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958062240) (lf 999887084514967560) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244351) (lf 882796791798988838) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293657) (lf 954857687458938924) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 1130484879725854732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 999917870841004040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 8191327255104513048646) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 8456142859) (lf 1597587) (lf 1597587)) (node (lf 1053936882281627786) (lf 8412580088802280210486) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972615) (lf 1130514568150859812) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 738672807629848598) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 819749693805658136) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 8486511185782886891584) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 138004682096720) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 10330573015638421438472) (lf 119855223881752) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 175926223028272) (lf 1053965465221333078) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 91264834125832) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 882802289357127728) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 1026915281496997932) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 1130488178797658132) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 8191102043237306908684) (lf 59930564976683) (lf 59930564976683)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1026926277485690944) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 8486457137089800208438) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1130500274902138922) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 999900282413105174) (lf 2056411) (lf 2056411))) (node (node (lf 11879587985) (lf 119852807651352) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 981894675970048072) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 747678904554258440) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 101166076264484) (lf 3260711) (lf 3260711))) (node (node (lf 12684894349) (lf 1026915279751774252) (lf 12684894349) (lf 12684894349)) (node (lf 1597507) (lf 1035947769519194202) (lf 1597507) (lf 1597507)) (node (lf 127558718357668) (lf 104465953177608) (lf 127558718357668) (lf 127558718357668)) (node (lf 3391829) (lf 972886383511928902) (lf 3391829) (lf 3391829))) (node (node (lf 6778363941) (lf 105558888153140) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 1130494776001740822) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 7969669061156398088212) (lf 7315742821) (lf 7315742821)) (lf 100064618266635))) (node (node (node (lf 221195) (lf 109960223506504) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708356) (lf 1130531061630828592) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227907) (lf 891797393983979546) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 954868679756480536) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 8634103157169387765832) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708908190) (lf 972859988789870600) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 828759099599880230) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 8486367059599694495788) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 137999446966280) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 107757508788232) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277151) (lf 8560262132181328658494) (lf 3277151) (lf 3277151))) (node (node (lf 6912598055) (lf 981901273039798324) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 1130496975293464602) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7305658332095684329492) (lf 16040911023) (lf 16040911023)) (lf 125351036649483)))) (node (node (node (node (lf 1106053) (lf 116553870114827) (lf 1106053) (lf 1106053)) (node (lf 1333122667527847972) (lf 123153758814260) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5436465223) (lf 137999447359520) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 8560289130689348747284) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 119855223881739) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 981890277923536960) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 1130534361507938372) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 999900283084193824) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 1035944469373550616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 8634103163766457532500) (lf 4228309039) (lf 4228309039)) (node (lf 1859683) (lf 792723697592205320) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 972868784883367974) (lf 3375425) (lf 3375425))) (node (node (lf 10625756967207516225560) (lf 1035922479141011500) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 56630151028807) (lf 1130493675819008012) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257893) (lf 7305577262904345001996) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 1044946171204337738) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409359877) (lf 100064618528822) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7822320307239519846454) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 1130534359360454692) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 828753600967917590) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 94563771711512) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 8634103152771341254720) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765570287955624935450) (lf 1130534363923857512) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490073) (lf 8191102056431446442020) (lf 3490073) (lf 3490073))) (node (node (lf 10404368998033136959498) (lf 123153758814232) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421873) (lf 125352782102614) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162520133) (lf 792726996127137800) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457353) (lf 1044931877553176624) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 864791188308672564) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1130496974890811412) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535475786) (lf 7305766414088694906892) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3441021))) (node (node (node (lf 188423) (lf 954873081225707592) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 1008906378532274230) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1130512369530224682) (lf 1744981) (lf 1744981)) (node (lf 2056381) (lf 8560181045397803286550) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 128649974415384) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1053952271081717832) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701911) (lf 891794094777597960) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424553) (lf 855774094523088932) (lf 3424553) (lf 3424553))) (node (node (lf 103364831690892) (lf 7379517379178834346028) (lf 103364831690892) (lf 103364831690892)) (node (lf 5033746499) (lf 1026943868799320160) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 12348686344) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 999910180299456586) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 1035933474257109044) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 1130507970141470742) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324327) (lf 828750302298767380) (lf 69826438324327) (lf 69826438324327)) (lf 9060122648))) (node (node (node (lf 1269899) (lf 1035944469373550603) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1053942376819408950) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 138002266783818) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 828752502127362080) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 1026926274868150296) (lf 14295408787) (lf 14295408787)) (node (lf 3422904347) (lf 1053952272424058952) (lf 3422904347) (lf 3422904347)) (node (lf 53332690051153) (lf 882790193923571720) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522869) (lf 8560081975002093977638) (lf 3522869) (lf 3522869))) (node (node (lf 12819112095) (lf 900814489246040108) (lf 12819112095) (lf 12819112095)) (node (lf 11953940565910847266820) (lf 138000520839176) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 127008828350631) (lf 909835981346619400) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 8560181070686570725444) (lf 3490145) (lf 3490145))) (node (node (lf 127005875364007) (lf 1053958868151468084) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1130511268944838682) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15973810352) (lf 7305703368091958116372) (lf 15973810352) (lf 15973810352)) (lf 94561490010123)))) (node (node (node (node (lf 1597573) (lf 123154362794036) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 1053968763756265524) (lf 3154485291) (lf 3154485291)) (node (lf 6375989323) (lf 1130534359092019232) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 720658409120333846) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 123154363039840) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1053947873035206720) (lf 11879686289) (lf 11879686289)) (node (lf 103971162662587912732344344) (lf 1130531063107223622) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293455) (lf 8560145022098342395936) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 123151745466392) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144030826654) (lf 1053958869493825620) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 90165322481672) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 8560262118987189125158) (lf 3522881) (lf 3522881))) (node (node (lf 12953329809) (lf 8412697176895033917484) (lf 12953329809) (lf 12953329809)) (node (lf 98530627489893313900199942) (lf 1130507969470382092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 6493929530858903093260) (lf 15638257865) (lf 15638257865)) (node (lf 3342703) (lf 8781695132953935151192) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 1053942375476805639) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 8412616117599299239990) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 1130507971215212582) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577798329) (lf 8560036930209727168534) (lf 16577798329) (lf 16577798329))) (node (node (lf 2214731785) (lf 1035922479140667416) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 1053947874377547840) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 101164465094664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 8560054952304818077732) (lf 3277083) (lf 3277083))) (node (node (lf 10805797013) (lf 126452293746712) (lf 10805797013) (lf 10805797013)) (node (lf 106115557171377) (lf 8412724223781565628506) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 972870983906312200) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342667) (lf 999903583229689918) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 981884780365135924) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 1130512368053829652) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962027) (lf 1044912086343876620) (lf 131407411962027) (lf 131407411962027)) (lf 3359103))) (node (node (node (lf 1368199) (lf 109960491614280) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 8265123229802647207990) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632852) (lf 1130531061228175402) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1720444884563640414) (lf 8191327228716233981974) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013707411) (lf 954863182198259736) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 8486484168583169130568) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 1044916484389896200) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 7969885242734605287460) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 8633895976193365557292) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1035953267077333092) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 130854232637448) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473751) (lf 999917876880851032) (lf 3473751) (lf 3473751))) (node (node (lf 1026915284114751620) (lf 109956934729780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 137998776270870) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503516619794991923246) (lf 8560009907512451268628) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105562176487448))) (node (node (node (lf 9887652990688889487364) (lf 123154362794070) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 8265042170506912530496) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 138004682702958) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 8191093047033168429088) (lf 3383707) (lf 3383707))) (node (node (lf 47830433718291) (lf 954873077803057176) (lf 47830433718291) (lf 47830433718291)) (node (lf 172626681348122) (lf 1035944469373567060) (lf 172626681348122) (lf 172626681348122)) (node (lf 53332689952801) (lf 1044919782924828680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473719) (lf 909828290939273254) (lf 3473719) (lf 3473719))) (node (node (lf 14966579355) (lf 8486403088396713525292) (lf 14966579355) (lf 14966579355)) (node (lf 14295834821) (lf 138001997414408) (lf 14295834821) (lf 14295834821)) (node (lf 135805189808295) (lf 1044943972181000200) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 999906875724660804) (lf 3391845) (lf 3391845))) (node (node (lf 1035927981531652230) (lf 125351037157428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772278987) (lf 1130522264061280282) (lf 15772278987) (lf 15772278987)) (node (lf 974947) (lf 999900282278887444) (lf 974947) (lf 974947)) (lf 954857684640038923))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667403) (lf 286725) (lf 286725)) (node (lf 3288653833) (lf 1026940568519524404) (lf 3288653833) (lf 3288653833)) (node (lf 1654980) (lf 1130494776672829472) (lf 1654980) (lf 1654980)) (node (lf 679987) (lf 891794095449096212) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 9060728918) (lf 11611021453) (lf 11611021453)) (node (lf 16040583343) (lf 954868679890862144) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 1130522266477199422) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8191102054232423186464) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 1035937872303685656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592311) (lf 8634058127770183745620) (lf 4362592311) (lf 4362592311)) (node (lf 12986944727638820388896) (lf 891800691847462920) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473723) (lf 1071957877524906022) (lf 3473723) (lf 3473723))) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 127551201411080) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 118753162035208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359079) (lf 999907975236288582) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 128651921014836) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 864791189785149494) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1130507971080994852) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 6272631657866327261206) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 126452293746699) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 8634058116775067467840) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 1130534361910591562) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 8191327234213792120864) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 1008926169741606936) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015575691422) (lf 119855223881814) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772475619) (lf 101166210138120) (lf 15772475619) (lf 15772475619)) (node (lf 3342661) (lf 855785096081817648) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 1008900882987483180) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 1130525561656688652) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1908937) (lf 8781343810401557757964) (lf 1908937) (lf 1908937)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 105562176667712) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 8043735279319965663286) (lf 103915728511147) (lf 103915728511147)) (node (lf 5704933395) (lf 1130525563401519142) (lf 5704933395) (lf 5704933395)) (node (lf 16510550200) (lf 882806692101259286) (lf 16510550200) (lf 16510550200))) (node (node (lf 5436219409) (lf 109955995041816) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503480342) (lf 8486457146985404858440) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126020317460381850) (lf 675621309442588680) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 855785095276511268) (lf 3277089) (lf 3277089))) (node (node (lf 12684845197) (lf 94563771777068) (lf 12684845197) (lf 12684845197)) (node (lf 869299194305118368) (lf 8634103167064992415834) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474179749) (lf 972874282441244680) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293521) (lf 999906881764573252) (lf 3293521) (lf 3293521))) (node (node (lf 1351717) (lf 100064014286900) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1130488178931875862) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498567338) (lf 7010438369321756573716) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3506559))) (node (node (node (lf 79791760533807327459983364) (lf 1026930675263766600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 8486511180285328752694) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 1130514568956166192) (lf 119311307530389) (lf 119311307530389)) (node (lf 3187075) (lf 101165405175834) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1053942375476805656) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 8634085142770878251080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373646) (lf 855766396733407240) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522861) (lf 8781623046772594769956) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 8043645201829859950636) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 137998641561608) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 1044939574134423560) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 972881979022901310) (lf 3440987) (lf 3440987))) (node (node (lf 3691307043) (lf 1053952271081603124) (lf 3691307043) (lf 3691307043)) (node (lf 127556839325892) (lf 1130491477735243802) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943823) (lf 8191093040436098662420) (lf 16040943823) (lf 16040943823)) (lf 9060401176)))) (node (node (node (node (lf 548883) (lf 109960223064116) (lf 548883) (lf 548883)) (node (lf 7046832165) (lf 1026943867054456884) (lf 7046832165) (lf 7046832165)) (node (lf 1605772) (lf 1130507970812559392) (lf 1605772) (lf 1605772)) (node (lf 2023635) (lf 972858889278717972) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 1035947767908483083) (lf 385035) (lf 385035)) (node (lf 4362477613) (lf 8486457142587358347328) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348809) (lf 1130512371275055172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 855785095008075808) (lf 3260685) (lf 3260685))) (node (node (lf 86871553228934) (lf 981901273039798296) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 8634085149367948017748) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101313184) (lf 1044923081459761160) (lf 15101313184) (lf 15101313184)) (node (lf 3277119) (lf 891803991053746214) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293649) (lf 981879282807259180) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 1130485979237498892) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 1044953867785797640) (lf 7047274597) (lf 7047274597)) (node (lf 3359083) (lf 8560262136579375169606) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 864791188308672523) (lf 1597603) (lf 1597603)) (node (lf 1053937981793255562) (lf 8486367065097252634678) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714439) (lf 137999715794980) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7969732112650693017622) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 864785690750451736) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 8634085138372831739968) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1130525566756962392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7305658340891777351716) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 1026943867054456856) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 123153758814294) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 972868784883023880) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 891809488611885104) (lf 3260743) (lf 3260743))) (node (node (lf 3422871587) (lf 8634112148975479734316) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 1130491477332590612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801067) (lf 7969759128750899150860) (lf 61030076801067) (lf 61030076801067)) (lf 3375485))) (node (node (node (lf 13221798021) (lf 1035933474257109003) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 8634031089679745056822) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 138001058709546) (lf 14295916691) (lf 14295916691)) (node (lf 958557) (lf 1044936278686892054) (lf 958557) (lf 958557))) (node (node (lf 1204243) (lf 123151745187864) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1008916274136924232) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 792714901499052040) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 999900283352629284) (lf 3309863) (lf 3309863))) (node (node (lf 12684796045) (lf 1035922479140732972) (lf 12684796045) (lf 12684796045)) (node (lf 4765294659) (lf 1053962168028708954) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 107764488110088) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 999907981276201030) (lf 3424597) (lf 3424597))) (node (node (lf 3557072901) (lf 981890277923356724) (lf 3557072901) (lf 3557072901)) (node (lf 57729259970569) (lf 1130496975025029142) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 8191029990041315360788) (lf 7315742765) (lf 7315742765)) (lf 109960223064075))) (node (node (node (lf 352267) (lf 116557292945492) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8634103147273783115830) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708308) (lf 1130534360165761072) (lf 118761551708308) (lf 118761551708308)) (node (lf 3252619) (lf 8560181047596826542106) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 105558888153112) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417590) (lf 1026930674659786824) (lf 12886417590) (lf 12886417590)) (node (lf 123160269275294) (lf 999881586956746760) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 7305703377987562766374) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 8633941012189639344172) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 137999715434504) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608413863) (lf 972885277557686280) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 8560289153779092930622) (lf 3318163) (lf 3318163))) (node (node (lf 6912663591) (lf 1008922871206674484) (lf 6912663591) (lf 6912663591)) (node (lf 58829979639883) (lf 1130500273828397082) (lf 58829979639883) (lf 58829979639883)) (node (lf 1076488969238724782) (lf 747678907372978196) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 126452897726488)))) (node (node (node (node (lf 1138821) (lf 9060401204) (lf 1138821) (lf 1138821)) (node (lf 1333122666856742920) (lf 1035953265466703924) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6376005711) (lf 1130522264463933472) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 6051252714582900473878) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 119856096591962) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 1008911876090413120) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332377) (lf 1130514570432561222) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211535) (lf 1071957877122252832) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 1053958868151468056) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523341879) (lf 1026937271729553492) (lf 8523341879) (lf 8523341879)) (node (lf 6913040483) (lf 101166075904008) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 999890383050244134) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516225552) (lf 1053936877918928940) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 1130494775330652172) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257893) (lf 666609716033650700) (lf 15638257893) (lf 15638257893)) (node (lf 3162479) (lf 999917870841004112) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483101701) (lf 1008906381149601846) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 900819986804178998) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644407632502259728) (lf 1130496976098770982) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023607) (lf 7305658333195195957270) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 981879282806915096) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 1026926276613275712) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765561280206010400794) (lf 738667307118723080) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162395) (lf 8560036937906308562980) (lf 3162395) (lf 3162395))) (node (node (lf 10671579283) (lf 1035953265466703896) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389105) (lf 1053968763756265558) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 101166478606344) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 891817192172601406) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 900819985864507444) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1130500273425743892) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164705535475754) (lf 8191210129628363997196) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3473789))) (node (node (node (lf 319495) (lf 954873081494143048) (lf 319495) (lf 319495)) (node (lf 846773498580123812) (lf 1035927976699150390) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933972254741) (lf 1130514568553513002) (lf 48933972254741) (lf 48933972254741)) (node (lf 2048188) (lf 972859988790345750) (lf 2048188) (lf 2048188))) (node (node (lf 5570224147) (lf 8456142872) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 109959619199048) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 81369229328392) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457321) (lf 882795692287361060) (lf 3457321) (lf 3457321))) (node (node (lf 103364428988556) (lf 7822239236948668891180) (lf 103364428988556) (lf 103364428988556)) (node (lf 13356277955) (lf 8634112177562782056544) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 118759604551688) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 118759604551760) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565637) (lf 1053947873035026484) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1130511268676403222) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076833871) (lf 7305631310497920057364) (lf 61030076833871) (lf 61030076833871)) (lf 3489857547))) (node (node (node (lf 1400971) (lf 116557293273172) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 7822320312737077985344) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 16845832272) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 7305649331493499338784) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 1035933474257109016) (lf 14295408773) (lf 14295408773)) (node (lf 172627486720042) (lf 981901273039814740) (lf 172627486720042) (lf 172627486720042)) (node (lf 53332690051105) (lf 891797393312530440) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359031) (lf 855785095410728998) (lf 3359031) (lf 3359031))) (node (node (lf 14966595743) (lf 8043681230626878980140) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 16845832200) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941383) (lf 108857020432392) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 909834882237677636) (lf 3514795) (lf 3514795))) (node (node (lf 819750800901554310) (lf 116556688949300) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519692063694858) (lf 1130512368456482842) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1949872) (lf 792714903646765076) (lf 1949872) (lf 1949872)) (lf 864785690750451723)))) (node (node (node (node (lf 1138823) (lf 123154631229492) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 126452293746740) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 1130494776941264932) (lf 7449731147) (lf 7449731147)) (node (lf 1126035161941164210) (lf 7969714098252183502870) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1302667) (lf 123153758814219) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 105561572687936) (lf 12953460881) (lf 12953460881)) (node (lf 15101272277) (lf 1130534361642156102) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 891800692518862880) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 125351037157400) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935550638) (lf 1008926169741606998) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 972867685371379720) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8560289140584953397286) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 981879285223211052) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 1130512367516958732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 7010438364923710062604) (lf 15638257865) (lf 15638257865)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 1053942377423388726) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 8486403093894271664182) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1513262256791027728) (lf 1130511269750145062) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577667257) (lf 6494019608349008805910) (lf 16577667257) (lf 16577667257))) (node (node (lf 3288473609) (lf 1053936877918584856) (lf 3288473609) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 954873077937373256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410684874907) (lf 891789696731021320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 828759099465662500) (lf 3326235) (lf 3326235))) (node (node (lf 10805797005) (lf 128651317035032) (lf 10805797005) (lf 10805797005)) (node (lf 106115557171361) (lf 8486511200076538052698) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076771388835266596) (lf 1044928579017981960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 1044939579503476798) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 1008906378532012084) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1130514567077117972) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 8781650055176219508748) (lf 131407411765419) (lf 131407411765419)) (lf 3383707))) (node (node (node (lf 1630343) (lf 981894675969933319) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8412697182392592056374) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 1130534359763107882) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1720444884563640382) (lf 8560289131788860375062) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161191059) (lf 100061329932312) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 8634058121173113978952) (lf 135801968320663) (lf 135801968320663)) (node (lf 105784551419033653416149022) (lf 738672804676943880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 8560181053094384680996) (lf 3326251) (lf 3326251))) (node (node (lf 2214846487) (lf 819749698637578284) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1053967665586847844) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 891817184522125320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 1044957171689521246) (lf 3490135) (lf 3490135))) (node (node (lf 125355399856260) (lf 981894675969933364) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906183) (lf 1130522263792844822) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503584176538449985582) (lf 828752501322055700) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 109955994812423))) (node (node (node (lf 1206973497100812292) (lf 123151745466379) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819226795) (lf 8412616123096857378880) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1130511271360757822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 8560027928508030550048) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 109956934729752) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 1053958868151484500) (lf 12953559213) (lf 12953559213)) (node (lf 53332555735073) (lf 738678302235164680) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522871) (lf 101166210482214) (lf 3522871) (lf 3522871))) (node (node (lf 12819095703) (lf 8633977040986658373676) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 138002265882632) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 1071965570347876360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424613) (lf 1044942872669454404) (lf 3424613) (lf 3424613))) (node (node (lf 8486322024707295297670) (lf 126450683002932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246211) (lf 1130525562596212762) (lf 15772246211) (lf 15772246211)) (node (lf 974931) (lf 7969849205141493235732) (lf 974931) (lf 974931)) (lf 94563771711499))))))
set_option maxRecDepth 524288 in
private def p36903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba402b869b0d9a024c2ed81f0a21f0894049907b0db5438e88790e317314476326864b18ae3f5462a511b806601fa88cc7a70d95445e5e78bb516e6445608c8104a22702fc05c8b64a22308041038b6ea21f08ec11a8c20a21b1b14885c7a70d05442602d8112a20f19343258b7f1faa2df2882c0bf16e1440e2d88c42a20304740c850ff8c9a192c20f842321fb310c7ea8c40a1f7015404990a3021543be06780d521dd43e6326847f09e2311a87bc0c7012543d6159900305f143ce3df8700a1e30d6420750efa0ca2faa876c0ad064d43ae326864b21d33f5464c50e7818602fc5b650e582be05945f350b98c9a42e463c50e384662e52870c6170c1605d483482e7064d437e6218557192d43763d6868aa1b719343258beb17f2155c7ea8bf69f5718243298fab0f4119f633e8660a1b3326486a8ca8a0bf14ec304905f0ef5435e0d0834aa1ab10b486150d3812601fc868c6950f561a22867c41f0846325a866c7310ceb024c33a869e8cdf19bc865c69901254326049839f0d32431e3d3872ca18b195430b860b05ce0d2c18f43a386aa11fc1d150c38c9a13c2860c557073d42fe015822ea17b09fc11750bb827e302a85cc1a109d942de326864b083e108c85acc671faa3192859c5b106aa12bc1fc505180ea4142858cfd5193542be3558104a15b033c06a906517d942ae2088294a153428c0494c7b98f6024a853c7a70d55429623f8bd2a1471aac3d3869898f71a6c374cfcd020919ce5bb821318f50a56049869d052a19cc37450a1a13e2ffc0b68bc6a13f05940b48be0a13b16c45ed509b80da01bc5f65099818e02fc5c050978f561a9a835c05520d5413e827867ea12b11fc085505d8506017416781f68d7b1e6435e503f98c208345bb502f8caa0264064903e985330a45b783b9185531f6325909486431954325902f20ba01cc1909031050631f412b9095837608ba63ed031212231f2849c3290321424619b82cf063d40c61908c351896080c5c54321a0ba40bc1288c6f20620c82847c32905760c7a818c05d050606cc81881f6a11b0594082505da05e421c83c865520ba05ec0aa505da05e421c13c905d0645422e3d686b8a11303542578134a10f1954325908584b2097403b827f2101420e12e9081836a08ba64ac64d0c963f542028c9f192a32b41a783b30cce32cc83fc42909e141f63d587288ccf105402c816901261a5434c86670cde1cfc396843709a20e7283dc7ad0d2d41e60ba827906760c8a817d02f18f941de36081928cd7035402a866aa0eb0c8c058832908220644839c09320e3413c360506f8caa0c7c19382790695415e30b860b00b601741739048a05f40bc834905718de0cdc191906d81320a82834c17506720c8a82bd05b18be40bc60e8b8b00a6030c82b826100de41a40c1817f02f632cc5f28c03209a0474835c0d5012619ae34a86970d32199c335866f0d821ae43558193026a13440835069864e0b3c833c207189541960bd9036a0c71a9c3d5867ea0c31b0c351c7ad0d45417e3df87a0a0bb0cdc63e505b8c96416603b90588f231ecc3c850518c9a414282cc27f0455076e0ed801b03c5415e0ad864d02ba057c6018be520ab01d4828505389e232ca828c0e10275413e3d58694a09b19343258421083a412e64f8fd5194d412605280a7064d411e04c809b064d41160d981f6a087081c637504188d603e281fc34b064540f602f8357075540ee00e9039805e07623dec65f0cfb1ef433e87af8f5e194a81bc64d206b01d409d5033885a13c2818c2cf18f940be141827918de0c86625820717150c7e19080ab063d40b632582870bde40ae05683228dff0df4236467b8cf61bfa801d0030e0106fe0de81bf0c3d40a60f78e38a04f1284812c59f0c85408e042840e8ddb1ecc37650218cce1cfc21c501f8c5e0e5c241501d83060c8c80dc0af09dd406631b82ed0c8d19e63ba86790e360cba80bcfc50061405633e8714a02718b43305011831a0cba807c32f0586403638a86f78f7e1bda805c5a70be540263a687b30ee5401e0c688ba8ddf1bbc19786778cee1c62802c7bd20071efc3755001856a3f1e3298fc70ddd3ffe08182c29ffb0a8c0f782c08f4b1e94304474f8f521d3a35ac6790d693fee3b487770e113fe63a587638f7e1d8a7fbc59b0c853fd606682a09fe7169c3214ff18342144a7f7c6770df60b0a7f6c4831fd71d2c3abc7bf0ead3fa63d486ee85330a7c14c80b09fcf070c14082289fcb18cc2488fe3820612127f0c6131f593f7e13f82269fbb09f41144fdb8802101a7ecc62d061e0b027ebc6230916110c22d424b836a092c1134fb9885a3ee27eac079084e0d7c20143c18782361c1de8d7887830f446c583c11aed3f4e216818109d10f461e883bb1af93f4602f83a6800300240028001082a0eec23c839d020e3f3e3978fcd8f321ab27e5c5610ad6187a7e4c6530efe3f1e3d487b49f8b06dc0dc861e9f87017c21383a69f8301e43258b850852100a7dfc05f0c8618d41d74fbd8be617ec13d8fbb886202c27dcc17709d13ede209843a9f6b128c3244fb38f561cfa275cb7f095e2e12273c4eb015a139a7d8c3030cad3ebe30a8fad8602195a7d5c7bf0f5d3ea6140822a8efb1ecc3be4fa78f7e1ef27d2c44d089e00c27d1c2a9060e0bda7d0c1bb04fa07fa7cfc1ef0429) (ReplayFast.packedGroup 6 0x7ec2cc825903b944ee32a8119057a2d945ba8b7103ee09f45b990f584b208d489e506f8e02321c52c906f020605cc5e3506f8e02321c41f811314b2040c5e34a6994d241ba827c093209e019a534d0f50c9619345308a7509b21c0441f8abd22762eb40b89037005606845dc8a690686134c5db8bc3040e13b45d980af03ed44ee3808c8721ea20fc55e811922aa0d0c89d8bc702e6044a89dc64b0c9a298453a905102e240dc5e8802b040e06845e68a6903ee134c05784ed17c143d6380864b14ea19345308abd034229a426984e7170941be26c8be7175e41445e48b6d0c96046447344d98e0220fc326864b20de01d4828814301b640dc09e80ab02b605f464384d92276047460c90f50c960c5c0818b3aa277195455e830506922d9489d82bd16e22d1c63e8b6f16e6096c11c913ca2772e14326864b21eb29d4530907389a6143c53444d9971e2f245f08b6900d602dc02984d914b3192c52c8317167513668a2864d0c96136453a84db14c11366326864b062a0c5c5a784d109b241cc0cb50b9a1722f240948b68a173048408f8b6c97bf2f7c60b811d170522a623b84fb165920fe32588a9062e20fa837c701157a2d8c5e38c8716d604740908bf117ce2ff41a18bef042619046004c878c96239c18b893e96c7016c06c8110968f09dc8224a6f8caa02ac04c817122ca0a82518c337063d1c063258b470e02071c89289c48e031c0489d8b4714de2d8c0bd832704fe192c51883370caa095c4e2895d0c4a0a940e590f496c7192c518833722d619343258a6114ea0c9c0c1916117fd29be380864b22762d1c51888e722aa2fc48a7817b22c6303419380af21711c06638864b168e27145b1915b0c962d1c30982a505f21c043df86eb05660ad40e381d114de152c32088e70236321a5a3d13b0c960aa45a381c720de0c7c5b190f513ad41be5a3916d18e241bc5f8916fa0f2419409f802b0032421c0ec506fa0de05ec5f8516da2de0cdc8b6916f067205ec0bf818317ce2f1c5ff892b023a2daa8b7cb4722b62fcc8b78c630686303c8bc917780ea19348bb813aa2f305f4644892b023a2de28bbc6550056006406d9175a2ca07628b7c0750caa19343258289069205c409d813f005600640ec825916f208bc103827d1879459612881588ecb1ecc3b24b47a2ca18b4154916f0c4a0be438087050e161efc3d4871f0dd61bec3e482b3058207440f790130c262d1c8b9864d0c962d2c26d8b36968f19343258b4709b62cca8b9c5970a9545be8b29171202645bc3e051718c9a192c50584db140145be3d98703215945b6193916b850e17da8b4c12316d14596154864b1442189432582f90e021efc375916518e22fc40bd8327050609e45108c3b18c2080415951658c26192c30a8a21127e0acc15a81c703a203b40778b5f163a152c320846ea277184c3258329063e2d8c8b282a905f21c043df86eb2276288415981c703a22d7c8b3c5a10a9544ee15482f90e0a1ea437d87010f7e1bac5b1864b22763f64100820903de0acc645859b143924ae326864b127e24ac26d8922a2cb0ca418f8bf300ea456c326864b11ce458c644817d0276036c5dd811916f1458e326864b14c229d48b0c4db14b1457e2e985f4a2bb1a74049515b97e641445ea5159a0f2421a8abcbc7225a2eaa8aacbd322a741445f851518ebe1ddc3e3474d8f661d328a7c11717e244b45dc514d8c4a045c15a514b8c4a0a9415a51498806320a8a3c22f18a145161948abca287192c4d9830b12dd44f6325913ca2832fcc30b860b05d62af289fc33717e144f64d9831712b92af6325913d060e0c5c55e513d8c9629d41858a30a27742b489cc32d202b405438051378c5613543305133854a0aca897cc83083e3232891c0750c96448a895c17b064d448e116822b005602ac81b510584360d0c09f90e3173608e4611505182f24142862c033006a2e740a18bbaa15b0aa418b82f8a0b7047408c8baf027e2e32339cbed0b622fe20f1d11f03c619cc61d820716ed13ae2758b6a8ce70a1c856832703c6415c82d864b05ba19cc2f781f9082210c401590652136428419382dd06460ca45e98055189e31dc13080c7052919ce2b48672a15b0a1c0f1905b0512195432580ad02b605ec0bf818302ea17bc84d834b218a15ec18f82bb215a31cc63c8421051a0a4c5e98bf108fe035487d50ad8c9a25c44b3896509b631e284ac26104c630da824c05518b63154856816d2129078e14491230bee0a1c8349133225e41241678b71041a084c60f8c490096076401581e2a093448c14485f722660a1c834913521ca416c84d864d0c96412418f8327065202b40c185ef22562f3461b9105188e0154130829521fb108420e90fca25707dc2b4801b036644ac5c4820d186544be143912ea26b05fc1688326a2670a242fb828702f64194193802b00320b3c5b881d92263083460f512fa0d219540a9512d81b64192895c20f04262dc45b781b303b144963129124a2532ec408b8bcaa247447c14390690caa448c00c90652222011c0aa5123a246419488f828720d2081c104911103c62e22855c64b215617ba0f1c6550c2a19040a980f903c6151c23651238056448a893cc1302be2f6a892c2a521e9448e0ec9110a1cb43945e3815d179144860ad8c0902ba057c5f69051179d447e14485f68dd3)) (q (ReplayFast.packedGroup 6 0x412380c0cd0e01441602e8b4698fb05ec13c83228e0305c481b80210056414403a86170c1641e4175827703f22eb4058400d811a096a005c19500161c0463e9141001a414403a86550c2e182c0b89037027e00848ac82eb107a09640668277016207e42cd8bac98fb1c040058075001a05c481b813f005631f25d8c65504ee0a8404c80cb14c340dc06d81588e03453c3808c2500164144380914f1796003409e8bb10232002c8918c210c96235445f910514c1453e0058195207e07648a0d0510c2e182c01581b320ca0baa89ec28f066140fe03a86550c9a00640258047027605c40ac46778cee1b525d6c5eb0be526ce4eb870386160cb2380c20d038e002c8288075032a192c006818702e240dc09f802b175a1c0c0e58c7d13661c04176896e98fb1954325825d04b62ff613a822e8e0706543258a2122e20bb44eb833106161c5c38e87b30e3e1c0c3e482f90c0219825d6c6170c160b9483c903e8e030c2c380483d8c9620f2380c2a5224a0be41069138801b065400682ed0e012af63e08a758f661c0a495c053017a057c0c88105214e1b12454c655206e036c0ac807b20a222a2380c00d0caa1c041a548a9a0b62eac41fc12317911c0630b860b001641440ca82e520ae09e41739065005607e4348c59b0c8900360059051032a185c305800d05ca0b9c0bd82830645003600581950c96003436e88f90d220cb41068a6111a91a46325893f0e2e1c743d9871f0e061f2417c860112561982006d05100ea195432686170c26182c85c8bdf0d2220fc091811d1756455c5e8814301b60bac09d8277013231f4150825b0366012c00681df01f2162c380483fa0a242e45ef80750caa193430b86130c16302c5e48119175e44b40a180db05d604ec02e8277013231f4150825b0366012c0fc81df01f21654380c46b0a911a4685c8bdf042600343208c1a801b04743208be28017065432a800b17de00345f38b6b040e2fc45f582cf05a62fcc1a48bc7023a1b72006cb6b00162fbc5f88213180219040058bef041a2fa41098c010e022eb4025820717d606cc5f881df0a8e06541698bc7157a2fcc325861517fa11b409089170dba248c0d084891265002e5b5800b227e002c0ca86170c16003417682e480c70a6c0ec400d8016065403181950c2e182c17682e280170654348800b001a20fc30b860b14ea0b8a41fc19500c70b4c5f8400d8d22002c41f806100c62fcc45480530e022eb45e39141023a09dc5f380cd054208c400681a509e614240a48bfb17fe2e4420b9129887a321e035807d0bc71d243898692801b2f1c0b5864b013e05dc63e8bff17da426c135800d17ee11fc54e830b1675003602e8195057619343258fd517f2107404986970d321a743d687a70ede1b6c39c86ab0f3608940d38011001a07e41fc810b0a9e15ec26d85e31805002e4548053032a0aec326864b20f209e45f38323225202f40ad817f03062f1c5ff811d00ce19fc3d586a70e6e0424082847f0016003c5fb8fd517f210741fc84db127d22a6032883f04f20c8c0c1892b17fd20fe5f986dd8c9620fa348cbfd0dba1a441e98bfa8f2f0d5c1d346dd97fa192c83c827917ce0c8c0bf8183178e2ffc28688a88d23321c6008bfd0e022eb430a8bf3227a1e5c5f59141040609bc06c8be9009603e4236854703b6077c1188251048a069c5c88bed213602d4019822500fa1b743b786908f2f014c0ca8277225244ec3cb806702422fc41698bc6a27b2ff432580cd17f62f9c289850116b60c2c55747978d061e9c3a1867f0f561e5c13b805d0e022eb432a82a10be22fec6018273083210f42ee85010a9e2f9c0fc81b30376052412d513b81822fea894c033006e2e4487acbe920e7032c12882a0990f182c2c58642957b0b3c83c84d891cf41e45f7470197e21c045b546758cea1d22380c8e70e0206543258a2113ae2354185811917e60b445e348e797e22dac4738701032a298408c8127178e2ff41698a758c8229a65f5820b18012986325893f11f22576185912491cf1c040ca864b17e22dac106820317de2fac84882d317e62f1c08c883f927e0c2c47c483d837609f41174701832a0bb45f844d997d6081c5f741958caa1364534818702a619543808a69030e13644ae815900f60654643905b16cd0656473817d206e033c326870109b229a44ae864b107e20f48a28161022e041435387ab0d82065452cc4f309cd239e38084d914d2257441f864b14b22f0c08b88e694b319343258a6114ea136c52c495d8c9620fc53a864d14c241440c3895d157a05f48398be0957b195455e8305030e45dc1a4495d8c96414432a8abd060a0d245e589c503960a6c4ae46718ede19c241fd051107e2eac8289169190d41be13b81f6907f414415e864b062e20fc5d98117127d20fe18b8655157a0c140c38349107e192c5a38a2120de44f40e59129127d41be14d8abc971b1bc436bc79f0dad29a6380883f157a0c1432a864b14d20c5c5c6834917ce41445e482bd180e2d1c6028a2103960a6c4d94b8d89b21c0441f8abd0caa41bc5d6905102e240dc09f8bab00562e3415e8bb917660d0c0fb827d176e43d45da506f8e020c5c41f8abd20de41440b89037027e00ac00c8c8722760d0c5bb811922a944ee32a864b22762da45e88207041a084c0328bcd17962f8c57a81f704fa) (q (ReplayFast.packedGroup 6 0x1a640b8815b00a601bc13591af012546ee537872d0f4e1a6415d817102f6056c02990452376309c602806f04d602f404951bba2da41146104a6f94de46e68b682bb001a05c40bd815b015a02ac052809f00a6193432581f7005e100c6098c8318ae02f408e806f04d6024c34a87ab0d8246de183819094df45b415d800d025e002c05580a500a629bc2d89045184208440fe8c5d0a9e15bc1d18c54a08b02ac052904494df0aec00680ab014a014c0fb81fd0366153c1d18a6f193e30d42b78211196929be2bd91991856084464e400d8bae04bc005817102fa05ec828815b00a62f345e48bd517c245b405e919f179e01bc13580930d321e9c396800d057646dc5ed85b117ca46645f18a6f04262f428dbc0ad0156029404f80530c9a192c7ea840317b200bc1a6835903fe2f5c2a791b387720e7a8d0c54f03f10036828817d17c2467c0bd8bd50bae2f348b68bcf04d605c45e480bd02b6014c03780930d361e64387800d17a20cac109831b17c6196c8cc8be4801b41440be8be1233e05ec5ea85d7179a45b45e7826b02e22f2405e815b00a601bc049869d0ede1e6c34a87ab0e7e02ac052800d179606cc0fc854f23422f942b4857b17c62f645ee83c5234f13f421e51a18cb61782006d05102fa2f848cf817b17aa175c5e6916d179e09ac0b88bc9017a056c029806f01261a6c3cc870f013202ac32a81c704222f8c8cc8be50cb60c6c194800d0541466605680ab0c9615a42f74a6fa0a2175c5e6916d179e04bc00580ad0156029404f864d0c962d1c83781fd179600bc108840317c62f6c2b485b117c9175e097800b02e205f40bd905102b602ac02985d717922f545f080bd04de467c8cc91a114de024c5c7869500661eac3448203179609145e7822100f9466682885d7040e2f422ebc1712332175c838c0bd21ce302a2ebd19920e241440bd86170c160794175812f001605c40be815b015a02ac02982070406318c6358c0b1846175c3cc86c7235a298c8d451a3884a41328ccc12f001605ec101820b2372466461391a5191546668cc80ab237205c4101820b235e41c4828817b0c2e182c0f282eb025e002c0be815b015a014c8d3806f035a175c3cc8a63236e16c48d191b320e630c28dbc17102fa46ac8d68cb3236b17c465851aba356306a531c64d0616298a8d1c05302e2080c10591af025e002c05580ad02b605f4838905102f6185c30581e505d6469c2eb8799035a01bc04f864d0c9616c48d991a3194546ce137907120a205ec30b860b03ca0bac0b8815b00a6193432584250cb6024c53186990f4e1b2c0f88557235a304c7ea8c10a35b1b1c356815b00a6047408484d10325469e8d891b5186230cc2f88c35236630ba8ccd1b902e2080c10591af20e241440bd86170c160794175817d1466469c8d691b1236e30c48cc8c32a37305c4101820b235e41c4828817b0c2e182c0f282eb0652469c8d691b1236e308414d9122a36f05c40be91b5848a316c62e85f118be31648d9c50f0cb613f453551b19812091460251af817a030460a51ad84de41c4097800b02e205f40ad80ad0156014c2eb87990d8e1c3c18d91a91832306c32d91ab8be230728d4c15b2201469e838812f001605c40be817b02b602b40558053181e309c05e811d048a314488dc5d70f321b1c0c85071825e002c0b8817d02f6056c029911b057a303c64482070406082c0f580bd023a318c6138c8b048a314403791a5065217c46468c85084a13f40499071033146961228c51015a02ac04f864d0c9641cc2f88c8d0b62320c8d1d0f10805446e0bd90512236081c840511ba0a205f45f0919f02f62f541378171179202f40ad80ab00a6468404986950f561a24537911b171d29be828817d17c2467c0bd8bd504de05c45e480bd02b6014c05591a101261a543d586c102862eac091820314dd4686037806b179e461c5c7519f8c9a192c20e842117b63f545ec512b846201f45ce509382f605c4607811d017a05f4644815b00a61934325909317760344083847f19023f546418071083a024a849c17b02e2303c05e817d1912056c0298143173a01ac049841d082e10848758c82a103318c15e8bd094df05c4828815b17962f248498a6e8d9b056c04c80ab0caa096c60290930541175e13481ad00de192c34d86cd012607c42a785d70bde4134659507b84f244aa5dcc013012641ec33441118c2e182c091811d17722f4c06c805b021e04440bf82e29847192c6118c4d00ee42028cec2d114611c4606c91948e1b06b4386831b05e6196c60085f118051c36325870d0e221e9c3b786cb0d3a07c4049854f084a41348cdc27b0bdd464e8c98c02848b06d412251998cb617c461a519780b604428cac05b0302043a8c9c2f318bd46462018c66a313016c06c91888e4b1e9c392518f83b6077c8c6c1b504b1462e02d918982e6043a398c7130e61461e039864b049208aa8c2d0d10125460e0da81d8a3031a5c0494fb3812610f47d98694a2ff09ec2f9517d817a02d4603813f172d45ee06980d117d641445e65179989a45c61798c62a2db01dc41e516981960a82122c64b00ee0914116483f823220fa85cc2850be941760d9905c97bf42e45ef516581aa458e08e892a821b016c0bf810ca29f014c05a914ea2c309440aa515782322ee28a7c07d00ce442c346514181aa) (ReplayFast.packedGroup 6 0x2fa4122911b17d9175e084811d001a175c3a2892b17e51d162eb8745040e042408e80bd04de082c61f892b001a192c055809f0456426c0ad805300162fbc6008bed035a17c45fd8c03083216c404990db0d3244640f84c3f8e8a175c10182070212061c006865522ca2fbc8b08be89257035449545d78212175c3a2c745187930a605680ab0c96166c2f747458e8a2e5c0068beb0156027c32582f3186e08bc8c381b5226230e23a2c00d17d601b4084811d017a056c055809f0c96064436382f30f3230dc34786bb84561a0e11886a68baf061c07d800d030a047405e815b015a02ac05280530caa193415e8bf30f2e01b406a81550bae06441a486c50d8e461c3d3879918a219b434186ab0d361d1413481070126139c27986bb00ce004c1d88393069a0e9c64046bb807231fc2028c851f6e320a084c3290212175c35d4c05801a2fcc06a806d030e03ec0c2811d017a02b4052809f00a6193432580670cfe1eac3328013069a100c2738c830a260d441aa8c7f19020f6c1d347978156027c32581a7035a451a2ebc2bb063e0af408e80bd02b630140c986c50f4e1a0c2eb8c85076202b405283bf079632043cb8c7e980b061c00682bb063e03ec0c2864d14b1175e32a8187001a055415d831f057a2fcc07d8185099e047405e805300ce00dc10385d721011b3652c81928d770ca408482bb063e0c1c61e46a7806601f2186c54f0bdd0c2662f8245186904261948187001a19540aa8309061a01b432a8187001a0554029811d02b60c348a08203040e1aac3d386bb01aa02ac0848135095e175c6118c6b0436060c8bc45d78156461c8398c311842060c1798c26861b0034055820704061a9a084c11d017a00340ad80530c9a192c18687990d5a1b1c8a0810903262fe42798fd509ce2fdc23f8bfe861b061c08e80bd0d0a175c18646a7a1ea2fba2ebc69b0caa061c0068155017a056c055809f00a6193432580390bae3f54202808d191e3244115841518a609a404945d7806e02ac61682070bad0c3632a800d02aa054c055805300ce081c101830d185a175e8398c66861b0114056809f0c9a192c7ea8403080a30a40469038861319540c3800d02aa047405e80fb02b6014c326864b17d601b406a91410d4e1ab435587ab0f321e9c33f869b0d7604d41848c431faa10146208c45187e0efc01c8066861301b40ad86170c1612bc623818305d630f48a2830907de024a006c15b015a02ac04f864d0c2e182c325905102f605f40b885d7001a0c3436682eb22fa30f46238c07237643f461b9123045e08c40178403188601c4602832b14c630e48d691870f322e5c347807c980b04748dd917d032224ac363917b0f322ecc3478143175f01f45cb46cd801a05c40be80ad0156192c8b69045175e41343664baf80de01c4604911d08fe143c62c84fd10fd1b36822916d061a00340b8817d02f6056c02986cd18a2302405e811d180a024c34c8baf0f4e00148574c05a2da302405680ab0c9609cc62f85ef0af6143c62c8c5509fa11fc18c8b2e975f00340b8916d1812047405e817b18a2411404c80ab0d2a1eac34486c123520ca41958c4d0542470c41fc23100f91b36006817102f641440ad805323821b3441f811d181e2ebc135803301261a543d5868900fa08c411c903f18091b368e0830d001a05ec0ad80530d9a0014862810504d642a2366c1710d9a41c40bd86cd238a4114097800b02b6014c04991c3044246f28e2c26b04c2318a366d045025e002c0ad80530d9a47048e182230125470e186800d02e2056c029864d0d2a1a6434d87ab0f4e1e6436086ab020a04240688baf235a064c26a892c975f2e4c0a18baea38305c48d746cda2da04bc005817102b6014c03d80b5237a08c410f823901261a543d586c10d9a40fe0d9903f03b146f605a9045061a00340bd815b015a0294029807d229e1a3434583b10f4e1eb435586970212024c23f826b04da3204646857b075941168b6830d001a05c40be817b02b6026405580531912306462d80bd023a01bc135904501261a5434c87ab0f4e1a2436086ab23520414194832b000a03446358bc30542050c118807d174d41160be864d0c96307c6518fd5193610546544c1f815a02ac325841b083e326c6598a6f8af617ba186c30d02fa0aec2eb8c47208a30c48b68c5b025e002c05680ab014a027c326864b042207dc658802f2332100c65985b119450c3600685d702e205ec0ad80ad0156027c029864d0c9629bc8be8c3d180e047484991bb21fa30dc891822f046200bc0da8403183e310c038830d0f5a1a2c03e8b97230e083461c430d8d2e1b0c049830d032143f62eb91bb212600340b88c07023a05ec61e917d025e002c0ad80ad0156014c325806f04d6024c34a86990f561e9c33f872d21fa310c2d88c4b0bde153c1d18c410ace312403383d5188946ee0198035172e050c5d951b980a600e41e78066a1fb175c849800d015a027c029864d0c963f542018c41069a0d6423f839d077230fa849c64d0c9643f2537c0ad0156192c537904d884a105c210904d0bde15ec64c4a6fa2da00340bd8a6f0e5a1cbc3d387990d321ab48dd91b918a2424c1368c8d0422466464551b9a37629bc39687a70d3245b40b8815b00a646f460480bd042246e462e80712332024c8dfc27318bd46f6537872d0f4e)))) (q (q (ReplayFast.packedGroup 6 0x2f40068beb00da2eac0ad805307de311c84980930d2a1eac39f81e70be231246228c3f89fa0f5421e46758cea079c1f78207041646d46354c318d2e1eb435c81348f2f31b42b38c648ceb30c40f385d3021205cc00682070406082c6058c8f187e02f433a841718d119d600681e7191e01b408481730ba6302c5d5815b00a619d43cb4c8f97de30062f88c00981746ac6054797815a192c05581e70bde30fc636856718ca1e5c6344c3f8be230ce619824505e63172618c1e7021205fc103820b18c6306e2f88c8a975702ac084817302fe003432a8c1b04de098c1348c511756318a60dc0ab021205cc0bf800d0caa30f41358265186e2eac61c41e7821205fc0f38a6394c609c41398c3c94c7312c1378c8c83cf04240bf80ab013e192c0f38c4b191a298c62f822f036a080c61a4a63801a0bcc60141e7821205fc1f7800d03ce311c6448bff14c640e25e3d0b119452aa68d98c9294c702ac04f864b045e1c360da82031861079e0f3810902e605fc0ad80530caa19342128bc706921c3460d806d01261a643d3872d14c630fc6038c3d188630e432d8aa8987f02ac1038c238406308a554c32b095e2aa260dc00d09b11c365e3800d0e1a13625e3c42503ce00340ad80ad013e014c326864b178e002c5f58c1b21362fb433980930b623f54201869921b62fdc1a683590f4e2fd439691b29837003460bc24504062fa25e3c10902e61c345e38c07040646c25e3c42503ce056c029806d01261a643d3872d0e1a298c34d87990eda1a543d58689021205fc055809f0c96305c32d8bc7095e315c115918704621a9c5d04c1780da02ac04f864b18a208ac8c382310d4e2e725e3c10902e6056c27084fd18b2003405586551757461c0aa4b8f8d4e2e52531c0ad0156027c029864d0c960fb4201802f069a0d641178c53186e20bc88e470d83ce1c32417c55723651c3604f80ad0c9a192c084817f02e610940ad805300da024c34b87ad0e721c34201834d1faa1a643d3872d105e301c60a8c11077e4302417c1090c9619340bf842502b6014c03680930d2e1eb439c870d1faa1a543d5873f05e63214640879789fa0efc21b470d80da10941798c83095e0fde2d883f683cf04240b991ae82130424055809f0c962f340f38bcf045e06d41018bca83cf04245e681e717ca081c1058bd10be22f8a0f3c109179a09a41f78be1233e00345e3806d02b602ac029864d0c96079c5ed84af0b622d3c32d8bd521c22f2405e80930d2e1eb439c83f683cf079c0068bc700da056c056809f00a619343258fd508062f641a683590aae2f5c01c83b9073e1cac39687ad0f4e19a434c80130126034c05e80b517562f240a48b8e87df0424006818303022f545e38bcd040e080c5e88bcb048a0bcc5e741e78156027c32581a7035a08bc5e741098c2e182c07d810903ce0fbc3cb830505d60af4137800d02b602b402982070406082c5318be7191e2fc45f78be90686091489d882f0e1a2fb2531c203040e298c60582f32361298e1018207057a05dc81f80ab05e6308c53183430bae28cc269819b1455298e627824518491e5e0f3810901f60034055904514c6305c6078bf300da081c101820b18e2318c1a18796982f02ac07d8109208a298c0f390e1001a2f9c06a806d02b6081c101820b181a302c8d88c1b182e28c21f7c10901f6003405583ef208a30fc5f990e117cd41160bb8183181d30fe06a806d07de0ca40f3810901f6056c0558a63040e080c105879721c20c7c6068c0b2362306c60bc2bb235e09a48d5842521f611dc3208c168f2f056c04c80ab00a61e5c6318c2719160a8412290730be246941188c51173a323413480b5084a443a3d1c7b30f461822531cc8921c230621f7c1e7021203ec00686170c160c1415e82eb14c6451461f8c8f07de40fe103820318d630c4122903985e6316a1f7c2bd04de05dc03683ef182230540ad80530c9a03041df841501261a54648c7ab09ce1cfc279843c87df05dc036815b00a619343258fd51826139c1f784f3182a030404986950d321eac3d3873f0d5610dc0329140991f2ffc0bb8be6987f0af418280fb001a133c0c28a630616066c53584d114b5079e08480fb001a02b4055809f0c9a185c305864b17d6301c870817705d630f462381e70cd612bc6218403005e08bc495c2f3186d19ae1838a6283cf04246038177188e424c05580fb21c230f430b860b05d600345f5806d02b602b404f80530c9a192c0f38c37045e08ac01782310806310c25785d7053630e405f82650529175e3268a29062e2aa20f3c109180e02ac07d90e1187a00341798bea821304242eb81e70cd624ac15d8a31187524ae08485d703ce43bc8b1466b8bae060c08481e7015a02ac3258c390bee17bc335874584263122335cc47030e159c2ce8c450a1e310427e847f077e2b3a0f3c183017a00340ad80ad013e014c326864b0e8a19ac49586c50d8e1e9c3cc866d0d561a6c61f820703d6079c5f78c6b00da03540498013083a0d348c84c3f823a02f40ad805300060014083820703d631ac049847f082e10748758c669257056c05e91008cd71d1415d8183146231e43358203184919ae0068bf100da047405e815b00a60914627866b04d2024c20b841d084243ac63a47458306047405e800d02b602b40558053040e4594005820317de) (ReplayFast.packedGroup 6 0x29bc646504ba2da314462a8a6f21d51b36006810922da426c0ad80530126061482286950f561b040c184cf02b6193417986cd181d411634c87a70d561a543d586c1030604248b68c5121ea302264ecc5505e63202629d11d083e317a61fd0eb18a506162ec800d021245b484d815b00a61ca460f8c3f030a3244190826d01261a5434c87ab0f4e1b043558c9d17c2423c60c4c9d821245b42ec8729001a30fc0c28c91064209b460f909b02b6193432584af208a3f546098c9d17b541162ec800d021245b484d815b18222f6464ec11d20d532461f78109001a061484885d9015a02ac5378c72987f04242ec916d0e5205fc1798baa983f02b4055864d0c9630fc8d18c9b183e413261fca6f1936105c64c4c2f8c9a192c8254bd78bb2042405680ab233229bc64d8c11193a30fc64c4bab8c9a192c6408c891faa12bc6414729a23a12bc62d45d9801a04248b6909b02b6014c3948c2f0bb2300c5f6917d04da024a2ecc5d9216643bc394810922da1934325818702ea32446288c8d233e2f5423f8c830b6212bc59245d9a16643bc6178729001a04248b6909b02b6014c5d58bd701264114326864b030a17641904bd7a16643bc1f7800d021245b484d815b0d2e1eb435c813501aa424c5ea4baba16643bc6178729001a04248b6909b02b6014c0998bab01262f5c822c18318a731441368c8c97af04248b6800d02b602b404f80530c9a192c0c2832104da30245e78c5b08fe12bc8a38c570d5a100c3cc834d06b21cbc1ce83b918a52eae877815b0c9a1a543d586c117ae133c0c190450d9b2eac08e86cc97af1a643d386ab0d2a1eac36090b307de0424006815b00a606148488c0d17ae423e08e8191211e45025ebd0b3185e042405680ab014a027c326864b17c212bc5ed8403219e0d645eb50b3a1de30bc394800d021245b484d815b00a603ec0bf8bab18a2323413680930d2e1eb439c919f2166320a8cfc00d021245b484d8c2f02b6014c8778729191a31441368093015a02ac052809f0c9a192c8bdc403219e0d6463f45d984da2f3c62d847f164a176459350ef985e1ca4006810922da426c0ad805321d6024c34c869b0f4e1e64396876d22fa45ec0bb8173021245b400680ad013e014c326864b23260bcc8778c59179e316c62b83bf08fe100c1a6839c89c7464c1798bcf18b6196c23f84e2a32311ac252517d985e1ca4084800d015a02ac052809f0c9a192c88d8403219e0d645fa517b85e60034084916d213630bc0ad80530e5243ac04986990f4e1aac34a87ab0e7e1b0462c8c09077e43d48d38c5aa2c30efc08c8066a2930464083514780a60474083514586520a8289dc47f17b5446e084916d001a44060058673180543f62d883f8a1eb0034084916d17da056c0298181179e04748db9140a1df056c0b98177179e316c23f865b095e138a875c26b237d433e34c87a70e5a0d340178053077246841cf50c1857607da617c729021245b400684231806317c1908b4785e63232394c10922da00343948421082a32a462c8bfb03062aa61798c848e5302b432580ab0bde153c0849199001a45b484d815b013e014c3948aa919560efc854843895531ca4056864b015617bc2a7800d021245b484d815b013e014c32683c521522d1c5548c2f07420e7c23f834d06aa100c5ed8173182530be84d815b0e5a1e9c34c809304d610e462c4aa980a6027c056815b021245b4006909b0156192c2f7854f0e520f148548c2f02ee316c5548ca8985f2d1c029809f015a056c084916d001a426c055864b0bde153c39483c52152302460a8aa984d610f404984f30d3e1cc45544b4780a6027c056815b021245b4006909b0156192c2f7854f0e520f14854864d168e30bc21e84f315521cb43d38699012609ac2738c5a9553014c326839f06aa139c5544c2f8e520034084916d18b20bcc5fd4b47830e014c04f80ad02b604248b6800d213602ac32585ef0a9e1ca41e290a9060a0fbc05284cf030a469c1088c2f18ee0b4c5a350a98c9a192c3a187490f4e1c4c396869f073e024c1a6835504d63f3e2018c569817426c5f68bfb04d6301627e8fb28e530fbc084800d0e522fcc8488bf08e530fbc056864b015617bc2a781092332174c144815b0e52322c655817502fe060c1df8c0b17c63f3c6584729815a192c05585ef0a9e014c1e28c05192242a46078c8502e62f5423f83a120421ca2854c3ef021242440ba8c0c992341146448175183130161e280ad0c9602ac2f7854f00a6193485484cf03062eac6428c05073e324439450b194b210f2602c00900223012854c3ef021242a464490afa12231e2854c3c5015a192c05585ef0a9e056c02990af02fe42a47e7c0d51f9d42be056809f0c9a192c64284fd087a1d0c3d3872d073e0d341aa9148a153061c1f78109001a0614849d09117a541c688587429f9f014c08e847f020e3f3c1d04a6f8c9629ba554c0ad013e014c326864b19463f542018c9b069a0d64554504d9faa328a81fc01107e9324e23f90fa991f1e9c85743ef87de17da636c11d228131268678c9f0836329a5d5cc8903022f5233ac69501250fbe08491990bf5079e8e2826518a10426006815b0156027c029864b07de04240bf8173175619d45f58c07187a311c849806d017a079c61c832b052a08c4115892a83cf04240b98675180e)) (q (ReplayFast.packedGroup 6 0x14c04986990f4e1cb441782790bed20be00f8c3500a62eac61e882f18fd1ca68b28729192b02f405f80c1190a31a4646d07918291ca600f85f7003e468c03681690cde459461a826d00a6024c34c87a70d961a543d5873f0c9619340998fd523921ca4036816904da014c0498c9519191ca6325864d1faa003439491cb99020c8c19b8c72a393472c64c4c958d2a1eac360800d192a304664091c920f213f46084c8d801a30f46468322992b1a743b7879b04da32528e5c26d001a014c6228c85035a155c19382bb03e14726640832320f20ca40cb8c10a2cb0bcc3374b958196103a333c66708051ca61df84d3086d19be00f800d0e5219bc8b68c5105060c9c19185f705760b741949079179e4594604466f8e5219bc5ca827f04ea470e61e8c91840e318a5cac66f003e1ca461a8133001a470c5ca8a6304ce09c41918c39191b0cdc61d4b958c9601e411781b5045608c48d1816900da014c04986950f561a245ca4c3586423232337c7290c9619340998fd5003e468c0b4806d00a6317c61b8c5104e232448e1866f186932463948c5104f246a261ac6ab001a0c9c15d9049179e44d46274729986a1ca413a801f0bed1ca609980790c9a192c61a80af08060d3412f87291922316261ac01f238630d48b68729238f45b462c83bf234601b40b4805321d640828e1c0bf016a030462c8c69230e2e8a61ac01f060a298c325813300f2468c0b4806d00a6024c34a87ab0d1230d48e1822b045e08c40da8b958bee461c3538b9704062e528e1c65b003e468c0368169060a298c02980930d3a1dbc3cd8729186e32562ab85e0986b01e4036800d0c96317c115822f046206d461a8c95006e02045d446cd81261a743b7879b0bc104ce00f84af02661b3462b82f319060a0c13c9198a38309dc2fb46cd84ea17da099c4af1942030400f8ca7234605a4036800d00a604cc62b826d01261a643d386ab23820bcc64183270bee0aec16e90790d9a31b460951c1801a310c1798c83237e0c8a099c64b026546fe1038c75066e319a8decc6b040e311a8d9c41300a60d548d951b580a646ce1df839ea363020c12e51af866e31e2810c09320421a52386c64b107a1c328d6c0bf016a2e6a8d4cc4d234b081c61b51a1988a467e1038c68a333446c633517d8bf6319c2b4911b840e310a877c299066e415a859cc41208b081c632502f882e03040c2c053077e10f426883a0826701dc41e8184803f04cc817801f21660a1c8228c88a1672f84006904519120c9c19182bb0652458c60c906918f1314e8c2807c8ccf0094058401f803e01b4326864b18a601e42158403069a42cc12f8287190a199c5d550b38c96314c03c864d0856100c1ac840f004a42ca7e7c23303c5314e00f84af205e04cc00686cd19060a1c193832305760ca48b18c1320d231d200fc4af0c9a192c1798c530046007c01280a7015208bc7e7502fa05e41146448287226a31e2822c64b05e6316c03b883d05021c36117870d188d40be02d8c5321de2eac143800d064644d4257864d0c96411403c842b080602c41ac829f205e103a877c4af00b6314c326864b208a01e42158403069a43bc12f828719223212877c64b095e411403c864d0856100c1ac840f00b642ce0068085016141166418287226a31d2629c4af0c960bcc629872900ee20f4140822f036a4114849c0770c960a04117802f0c9a10ac20150458212310a629c2f3095e0034326864b185a01e42158403005e0d341ac840f18a6324462c8281045d3246036866781820efc3334c538c96097c13280b1045e032c6264c2d8c96315c03b883d050206161178c43036a04261018c2c801b00340c280c102122fea60fd16d18b12f5e5378c98968f32cc23f8be4955319346288bcf18b6317c23f865b164d0fbe8b68aa918b10426084916d030a030462c83ef02ea2aa22ecc40507cd0fbe8d781858212003405680ab0c9a192c2ec818517ee3f54537911a830b1764006810922da426c0ad80ad0156014c0c283ef02e605d40bb904b183e024c34b87ad0d721ce464e8a6f0c96193464e8fd517ae2d1c1798c9097af44745e7908918b50fbe0c285d9001a04248b6909b02b602b405580530c9a192c1f781830302412c5eb90931faa314c82286b90f5a1a5c8598092a08b04d406a90ee98a702ac05681090bb2060c825800d22da426c0ad805318a6411404950ef85e62f525ebc0ab015a04241f78a6f21250fbe084916d21de2f5c05580ad0bb2412c190826d07de44be8488c4ea1df2f5c08483ef0bb2307c0c2800d22da426c0ad8053012643bc848817f064245f48978c0d0c9619347ea800d021245b484d815b00a6024c34b87ad0e721a543d5867f030a2f4c08e919921fa31d28ccc0ad014a014c1a68009074e0ec4033517d8bb231ca897c10921eb45b462750ef8d2e1eb439c86b92136056c326864b026a003c87782f3190232347ea90fd190543be34b87ad0e72433e1f9911ca11f3f54648c3f719052f5e08485d9183e00348b6909b02b602b4055805317ae32443a4817f0e26412c34fc69f012506162ec810922da06140ba817717560bcc39446cd97c212bc5ed41858bb2042405680ab0c9a192c0c2818320961b3484790931faa29bc859c2f3225d424e0c185d9021245b464e508fa2da31545378c52a097412c135826d1902) (q (ReplayFast.packedGroup 6 0x30dc34e826b01252e7e3258077045620fe14e80b08d3b007c0368c3087ef082c1018c328227138c00f806d00a6193432580a3015e10440898c89190205a47ea842f1906298c61a80930d2a1a5c3d587ad0d121ce41f980090d3a0fdc628469d8c963044895822a8bc3007c03691f882271044271801f00da014c326864b02ce20fc53180930d2e1eb439c8b9f1faa044c17983f323ea4472089c4e300a6007c41f841100da059c531809323e22e7c00686970f5a1ae434d87990eda192c3268fd5022647ec1d8869d0ede1e6c34c87a70d9602a41a680110756153c0f883170bc1044e0b3841100da311c6218c4b0cb6138427984fd2112301c0898bcca3f71a543d5873f082210e25cfcc2b188120fe0b38411015e028c036864b085610bc64b8c4104de024c34a86970f561eb4344873907e600241798c55182208ac41f8b9e98570bcc62a8203048a30aa271c01f00da014c32686130c160e3c20a83bf09c64734531858923f6322461e8c3502d2155c0498b4d0d2a1a643d587a70e7e1cb421e84d5183547ee1c784e3239a298c20a806d00a6059c81751f38cb62d328f8c2f30611306e1c7839d07420d341aa912f21be329a271c3bf082a0e3c00f806d00a61934309860b09c6322461e8169183630d453185890aae024c5a686950d321eac3d3873f0e5a10f426a83a09837105400f806d0856320c1aa8bcb2366154c60d4bcb8e561c363d6873907e5138e20a806d00a6059c8f98a6301261a5c3d686b923f6138c054801f001a47c2271c06d02ce014c049869b0f321db405780a3003e04bc271870d048a11fc5e58203179947ee34c87a70e5a1a5c3d686b902ce0efc20a801f00da014c1ce91f9801e04d2089c09d0152185c3058113034a0d0c17151f780a61a643d3872d175e0e728f9c42b02ce1054036805323e6024c135826f186e47d6608840aa3e710ac05483bf082a007c00680530d2e1a643d687a70d721cb45d7839d236a17c48f88be397c6154c623847f17992f8e658847f17c547c6087816700da32560678134975f0d541798c2c803f2ebc64a801ea3df024c85181068f2f192c14385ef0bf6162c2b387970263081c620401f803e1934006813109e147b6097815d21ca303c8e5c2dd064d46be06591e2a25f19343258b9d80f2100a098c01f086217dc00680af175e007c21691cb003e10c42fb800d015e2ebc0988c85171f0c8c19b8c76826310440368baf003e10c461a8b8f04da014c09880930d2a1eac39f9042971f007c2188b8f0bed2e4e133827118712e3e5d78b8f22da44bc6284b8f975e007c2188c350852104405780a300da003402991ed23de2e3c6088c51186e41e413891af224243325c7cbaf173a2e3c83c815d172547be03d840aa3db192c62b8c8304560a6c1914b8f975e007c2188c3508222e645cb8271171d47ae019807f0d161eb43a09042a3d3133c86c51e7885a32625d7cbaf016a030405f8c6923cb0bcc8f051e380ba09dc05851e19746304462c51cd8c26182c32591cca3a30a148e851df885200348c391a0a3bb0f2c21b51db80f219343258b9588060d640128277172a02c2537c28514dd461e309860b0c9609ec2f790d5230d4766103820b0f2d04ce0b3806d0265475e2f8820b195547562168431193d474e1df8ca0975f0bcc5d751d18bde15a42fd51cd84f617bc8c3c5f10b0941162188caca08719348224baf803e2ebc326800d20fd2ebe00f800d0d06461c821827302ce007c036800d00a6193404986950f561cfc5d7916d239a42c68b6864d2161467e00690c2a1633164822c3bf21612ebe821827302ce007c8e78b8f175e007c822800d0c9a40cc6205045801a19348199044975f09cc0b3919900da00343268baf1872467c05784f0a33f01dc325822f036a44c25d7c05301261a643d3872d0aae46cc8cf4b8f80ee192c13a8245182208ac118806d00a6024c34a87ab0d122e3c01b8203175d2e3e34a87ab0d1201b45c751cf84e601b40b3805301261a643d3872d001a193462b8c37235e47368198c54a35f155c8d98c58a087007c3419042a30f4354624504398be01dc41e8c4b20860c2662f8077107a312c1018308a15f09941378c38991b192c14085ef0ace17ea341c64d001a19be21884f08267035415e90fa803f007c099866f0d0642bc6448ba7974e3232857d0af00da059c325864d1faa46bc6598c9b084609b402980930d2a1eac39f843919511a0e099866f18b601e441e8c47230e1a0a8d7c64b0c9a3f5464d83bf1951461e03c82750e1919be099866f215f03046544c1184ea461a337c01f0266328c3378c891822323662390af0bed30460998ba78d061ca60068279235e0c8a337c1330cde45b481c466f826640e40998c47003e32cc20f806d02ce014c13980930cde1a0e1038c6a8cdf01dc34a87ab0d1204cc036864b04ea461c1158683174d04ce00f866f05e604cc05e80c1190a32342fb4133803e17dc00f91a30cde04cc39482f3186a01b40b4826d182232148e4d09118ed304613b805301261a543d586c10c9619347ea800d18224596029902f81261a543d5873f18ff0efc21c4bab80a620be04986990f4e1cb434a87ab0e7e40ba394c66f0e520bcc41780bf0182321413c8c68905f007c099866f0e520bcc03c864d0c9602bc2018359069a097c8d1816900da) (ReplayFast.packedGroup 6 0x44432585ef0a9e45b402e801f00da0034029864d0d7203340588079112e042418c80928d73133c1df801f00da014c28786b905e6302235cc64d09fa469c44590a88223004413b916d001a04441829079064e42448f682bb05ba1ae4394832100da014c627826d01261a643d386ab17a6450408e8c0c8e5310bc63946b9822200440068277064e0b741918329060a41e48f6909122da007c03680530c9a1ca419086b9174e10a45c7826d01261a5434b87ab0f5a1b0439c84e709e62ebc6098bdb023a06625d7c35521f9042e1ce800f06aa042c5ed4b8f8022424487a46b9877e007c0368053099e1ae413680930d321e9c39690a50c9a192c5c7472982220044848843118f20444008800d04ee0c9c16e843120f2143c18291ed22da007c03680530c9a192c35c87290126088c5a78b4109aa2c92394c42b022200440068277064e0b74182907923da014c34c87a70d561ca46098bdb023a035423f81068e531a5c3d68739003e01b45e546b98a1e19346048bcf09fa11fc58f41118e5204440b386bb085a3202088c729002245b40888c3f003e01b4029864d0c96024c34b87ad0e721ae45a5cc511902423c61a46b9802245b40888c3f00da014c04986970f5a1ae4394801f001a2d2c1798c5b085a31525a5d16d00ba01b4179911d21122f3c64a810e8e5300440068b4b02ce05943948bd4969700448b68111187e007c036805301262d2c34b87ad0e722ebc644842919062f2e1aa83f2975f00448b68111187e01b4029809316960bcc8b68c5b0d2a1eac39f90b096970efc0888011003e01b4006805301261a643d3872d169630d45d787298e5231c25d7c64d0c962f5423f8b8f964a0e842ea8b2696970bcc8e380108e530174169906f00560452088c01122da10c421786bb0222327235dc16702d23222089c18709fa143c0894111822200448b68c4f05e631c2088c42b08620274008827722da017403680530222024c2f585f103f206cc35d826b1916084461346bb98ba08446104111822200441df827700ba003434a81090f56153c39f81fd05a610f427986bb0686069235dcc0f18322f2423f91f6822300448b6801f00da014c0c3850f0222024c08984fd191209ac62d41138c9a192c5a18b4104460c64628411180220efc13b805d00a61a5434c87ab0f4e1cfc35581090a9e07f415d82d3234e31b45f041098d321e9c39691b3236a2ebc6414011801a042400884110222044c8e690d50d75044e19091a308464362088c411082a430c61940118022042413c800d171d0046008810904f200341919079003e1934861850f0222301c62384fd111643ba088d079022609e40068323066e0c143058111186a17c43224111911a003413c832306520444394488d801a09e4191833720f23032088c06d00a609c404986950f561cfc36084fd033201948d340118212003413c8323066e41e4008815d181900460088109064209e40068323066e30ec006810904f20c8c19b832920f201b4029827101261a543d58c0d0d8204440c84011801a042413c8323066e31dc08490790862044c2178279001a0c8c19b801118e5044e0b4815d183100460848279001a0c8c19b8c3b0862042413c800d06460cdc63c81090856028c13c800d06460cdc036801104d2223463a8355022646ca446c64b0aa617c414d822b18b9044e00f806d179500461df800d04f20c9c15d805301261a5434c87ab0f4e1cfc39686cb022646d400881f08227174c83c8553234e46aa084c109190a042400f800d0c9a044c20884f10822193432586bb234632cc211841f209a30c235dc4110c9a192c8e68fd5195210746504113822604248cf801f0c9a184c305864b014602bc2168431085241148f38c45194216242ab8b4b169a16c418591cf154a0a6c11541138212311408481130d7622348f882f31952017c00f800d0c9a196c44b8c2b016209d462c4c2b825e195406580cd02a9223600f800d0c9a184c3058589186247c42ab888d169a0bcc32d892b18b51aee8eb8c448227059c084806d00a6192c05180af0226298c04986950f561a241798c590d764782089c167021201b4029842b085e32846228c9906aa09bc04986990f4e1cb42f0839f078a044a2f0c553022717c4655410982260424208919e8213042461e8113001a19342f084f098371cfc21e45e1803e01b421684310852320461a8c830aae0d545e591b289c71eb439c4109822600340848411082a10642099187185d0426089800d0c9a042427843f780ee09d4058430980a60efc60d410982ce044c0368053085a10c453180930d2a1eac39f810920863102084c431085a10a461582f300da059c02980930d321e9c3968309239e155c12291b30211044e00f806d00a6193432584e3022630cc1fb8c89187a32040b4805f1faa320c64d8a6301261a5c3d686b90e7217841f94c9b801a09ec2f88b9f191631441ea82690d3930ce326864b082e104c5e343f78226138c00f800d07ee298c618806d02ce014c0498c3305e6017c34b87ad0e72007c036800d1256433a619c6970f5a1ae40b385e09863193464d8c9f0cb6224c1798c55125709d45cf43f7801a193432591cd04f6017c7ea85f1173e0fdc4958167003e01b4029826f01261a5c3d687390d3a0f541f98ca48d3b014c81043f782ce01b4029800f07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5402f8bcb04f617c42f0826b00de00440068053230e02c43358c33019a024c34a87ab0e7e2f4c65283d50d392f4e2f883f10ba63edc21c83d5196213f48d54bcb87e20e8c2f0826b00de00440298415077e467c5d1c66b20410fc600880bd016a030460a8ba3027e2fea1d1c011086219ac217842b082202a405185e104d601bc00680530c9a024c34c87a70d560e8c44883f117f61c34828813b17ba033c06d8ba788fe45245e0489180220034029864d17ee414409d8bd90056033c06d8bbd0232041415d906e87e3004400680530c9a13845fc8ca320a204ec5ed80cf01b611fc8a48bbe87471784037826b002210c4335841100a6024c34b87ad0cd210bc21580a307e2224462283a319410fc6037801100160034029864d17ee310464b813b035a0fc406780db002600d45de4891802210c4335842b0822028c006864d09c22fe46518c43107b414409d8bdb019e0af464945e184f6004400686550c9a178441e916d18b22fb444880750276036c5d391e3178f032c0668158974f00445f69051179e193403a800d0276036c5da8119006a002c029842b086210bc3988c5b111a2e7e1f88b8f877e11fc033839d169741f433f472980220034326864b17e6314403a8728907b178413d8011001a192c41e91cd0bde017c1c78567173e447462c8c3718ba01c4209826f07aa4354335869c907b178413d8011014610ac218842f107a2234398866b04de0e8a2f0c0b5018247821d1c0710822004402980930d321e9c39684e117f61c342f0905107462f72446c011001a19343258bf70e52315241ec011001a19343258beb0e5230da398c011001a19343258bf918ae1ca685f813a8cd705ac0b78be120a22ffa270c07122c90c360298071219a46ca008c011017e0304634830d002202f4446430d8022030405a80bf18d24794642401f840e43fa008c4e1061a007c006864d0c96004464c8fd51942107486c401180220c34208810b003e106c2108ca123be32a22ebc66b0bad1aee326864b178d1ae662f8077107a419a270c30d003e19343258cad0846107c1fccc991faa32821f7d0b718dd0c3600885f707de0c3400f8011001a0a1c19383f904c2138415d806d188a0b740858bdd0d721c3406a816519250fe600f8c1f07f10fbe00f83ef07f11a0e8818c4a89c3081c18643f9861a007c1038c44861b007c0088c68803f007c20a8419082630cc3418c2e8213193432590b4803f00442fb801f002200340848287064e0c3408582cf0e510c360088111061a1e5a088cc65085e29bc3cb4109803e0044084916d021610bc64e4109803e042408882f30022007c084830d234a3234859430d885e04c2084c01118ca10bc6469178803f00442fb801f0022192c08482870bde044e2cd85fa8213004400f810b001a193427081088217192c8e841098212042c1798111840e30f2085c01122e10426008810b021242bc1318c3c8213042c00f806d00a6192c04991a521260a041868108821700446318c4d21262e3a00fc0110bee2d2c057800d0862007c35d91cb213d007e2158431169645b405783bf0022007c00680530c9a192c0888323064e0ca415d82cf05ba044c08582610d5e088c592410b877e0044036805301261a643d3872d0d56042c3578c7907f244ea357cc6b08fe2f42089c38f18b6315c5e78355209211fc3578731073904461df801100da014c088842b169645b4008801f00da014c6288c4d18ae09940894b4b80222d2c2fb4b9394c62e4c8184b4b802210c45a5816923792d2e2188011237a00445d3821b16962ebe84a826918712d2e5d3800d015e2d2c191832908560efc008806d00a6024c34c87a70e5a2ebc1fc91bf18850fe6036805301261a643d3872d0d2e1eb439c801f06aa46cc1fc854f044242aa5d7c0af00a6319c1aa839d18c211fc89a8bd0974f02bc5a580a3002201b432591a9045e06d45d78ba704c644c25d3c0af00222e9a5d7c64b015e028c0068323065246a411582310856014c04986990f4e1cb45d790ab0a9e081c8d98c42975f02bc5d3cc2318712d2e21580111696470c5c7c011003e01b402990af185a044e049835502252d2e1df801100da014c088d1c520410046006801122da09dc088841111222e3c5eb8ba7186a107c5a54ba7a34600348f49038971f2244208841b1697476c65048918822105420c8413185e29bc8ed8c96900732b435cc42f19310446088801123921ae2386c43119511ae60888c8505e6044460f801082271c3434b4111802209dc006864d0222044c0b391ed20f2138627886ba8227044c5c78011001a09dc1918111003e193432590ef05362244110880282270444008800d0226138435c8c8921aa320235cd16d001a1934278903889c301b40298111002209dc089904b01261a5c3d6873922da007c326864b0d7213845a546b9822200448b68a6f1939044e0888113002245b48cf90391911044e088801104ee45b402e801f00da014c326864b022630fc04986970f5a1ce42708c51186a2ebc641807922f51386088801104ee45b402e801f025e003432684e1019a02c444b865b2325138634d87990eda00448b6801f23e2196c27082f309fa3022089c3bf0222004413b916d00ba007c036800d00a61ae40898c0f019a02c4445c07300f2102a089c4cf0226301235cc01104ee) (ReplayFast.packedGroup 6 0x19ac5f28b4718960af487d8803817a02d441e430985320e3c62480110cd6298c01b800b001a014c32686170c160304401807520a204ec2f082eb019e036c13a8185105e01bc04986990f4e1cb43558309074611fc84e480381820e3c624801118062fac5fc85570619178632a864d178d0fe60089100806f0a64008800b0c9a192c01b86730cd617848b690eb1122200c62c85b107f12246054916d0e1a414432680a3001a04ec01580cf0ce6104483782bb07e232a45ee8c5908fe01bc87d488d979e458c604470d80222fea2f0c011006e19cc33580af01460a64006864d0c96298c2f08bfb20a204ec01580cf01b608bc87483f1010119ce05780a30022002c006864d0c9641142148bfb194204ec2d8802b045e31622f0c60b0532184c1c78589006e00446568bfb188a32a42ab90510cb62f74219c47f167106163058613071e162462d870d0bc100de20880af0152028c14c8011001a014c326864b01820614446866b0ce645b4875803720a204ec01580cf01b607e421983ed1faa44745ec8bbd00de0464049906f0d320aec6474433886615bc2f9467380220614446866b0532298c339488d815e028c008800b001a475486a8429111a16c464b46738182104405780a3001a014c326864b006e414409d802b019e036c117808107da3f5488e8c4117b22ef403782bd023231ea040c4110022002c029808100de024c34c87a70d560e8c2d88c4317b629a45df43a380a62f945e28a691895020620880af0146014c3988c37179e01c415e80932146445a01bc0c1082202bc05180110016014c326864b17ee300c7ea867317f20914608822b00e22fa45c88231012600dc8688080830b02bc05480a305320044005800d0c9a192c1d19051027600ac06d822f21d61a0c0fc854f030a10a4554869d877e030420880af0146014c186873117b62efc03780350232413a0c2c2990746414434180a90c9a028c006813b005602bc0fc906f0576153c325822f21d60efc06084110022014c3358891002219ac057864b0146193400683a3027600ac11790eb01b6033c82880c10822014c34e806f01261a5434c87ab0f4e1cfc39686ab030a2f8488a8bc28d3b02bc32580a30c9a00341d1813b005608bc87580c108220044335905118be316c5e7865b08fe22245d54683815e192c051864d001a04ec015822f01b6033c82880110016185c30582eb0d3a10a43418aa982d62f945ed86e98b622f3a341d0eb01821044008800b00a61ba4386806f01261a643d386ab0d06014c2ab8be5178a29a615e91148dd30e3c30586130b12030420880af0146014c1868ca718861cc45ed8bbf035a01bc374469da0a2185c30582eb015e192c051864d001a04ec015822f21d6036c06783bf0182104400880530cd620bc34e8891955201bc810483d983a04fc5d4482f802219ac1c7860b0c26162487580531966316c6238be1178601bc2ab81ad0dd30af408c86e914e51a7687580c100a61a74386806f205d1c3662f8557186d1a761c7860b0c26162487580c100a61784037882e8bc3317c61b8bcf0cb60af453943a3877e030420880110016014c6018273074645b484d867308522e8a1d1c01118060e3c005864d0c26182c2c48beb0aae1784339842917fe0e8c8f945e18022305a1d1c01118062fac2ab838f0c16184c2c4827301821044029866b17fe196c453882e8533004400686550c9a09ec1f8829917e6321403a813b0042036c34e801122b62fcc3268075001a04ec06d8bbb023243140298411085610c42178c83191232041aa8b8e853309ec008800d0caa19342f08bcb0bc2222c38683a30022003402e8a6f23c60a645fb80cd053a2ec21d1c5e10be20e8c008800d0c2e182c8e6805f0532175c175905114d11c361c78415077e47348cf80110cd645b402e83f1001a014c8f18299019a0a745d88bff18162f9a2f0c3a307e20044006864d0146104421584310cd622442f08bfb0e1a3284828813b00e22f74067847f164e0c6441e4891802210c4335842f082202a405183f104f60034029864d111a2fdc037826b20a204ec0498bd9019e036c34c8bbd0f4e0464355810511220af462045e1802210c4335842b0822028c1d183f104f6003432685e10e622fe4651806f04d6414409d8bdb019e11fc593883d862e43ea2f0c5e122da0044218866b082202a405183f104f60034029864d107a414409d802b019e036c0fc854f23660c34397826b0f32316c5e78bb50d5a2e7e23f9148907b17848b68011086219ac20883f117da09ac27045e1802210c4335842b0822028c1f8827b001a19342f08c430e622fe4651826f00de20f22f0c011086219ac20880a304f60034326864b0bc2414409d802b045e2e7c135826f186d2e7e1aa8071077e0fc4029830d01261a643d385f10e5a2f8c1ce45e1802210c4335841107e22fac137830d0aa630021d1c3f104f6004400686550c9a0e8c5f98c8500ea04ec01080db0d3a00448ad8bf30c9a01d4006813b01b62eec08c90c50016014c208842b086210bc6418c89173e32021d1c3f104f6004400686550c9a0e8c2f08bcb97f62f1e03a813b0042036c34ecbc7016117861f883a30022003432a864d179617845378bf700ea04ec8f180db178d178632583f1074619348e68fd50bc201cc20545e18c9619341f883a3239a)) (q (ReplayFast.packedGroup 6 0x320c7ea8403190202bc208842b08521ca41178c3f191201bc0b6818501250426008808122b62fcc3268075001a04ec06d8bbb0232033c010802b006e1a740058071021230f48b68c5103ce16c461a828506120e8c0b68c89021710c408543a380a60a6404943098822106c5378c808533014c34c87a70d5643040824109806e3244040c03701020424098c1310bed061602986950d321eac3d3873f0d5631fc5ee8ba7195104c6215810a821300dc325864d01023f541f68185026204220c2c03701020614325864d00f2003430b860b0866414409d82eb005a100c341842917ba31146568ca9057a196c23f8a5a830b0044006842b225e00b481b84d8810300440058185010245b41fc905115520614040916d07f2193403a800d0276036c067802d005600dc34e905121d60a640298309192e2f6c5df8c57006a046403783a3012610448d184f119450e8e02e80530d2a1a643d587a70cfe1aac033810507620aec1d14309830a02048b683f90c9a01d4006813b01b6033c016802b006e1a748288011001612a4875829900a601c418480930822107420f905286130044005916d09c2017402986950d321eac3d3867f0d560c242d88c55176a445c01a81190576019c1d883a383ee02bc1d343098d2a1eac33f805d00a62f1464f80350232019c10983b1196a15bc1d54081853200dc008800d0c9a10cc828808102d619ac8198bd8810300dc14c808122360422040c18514c600dc219807520a21a74326800d027600ac06780db01020c2410d83a307de107c35c43a3a24608c4038864d00ea003409d80db019e1a74828805301261a5434c87ab0f4e1a2435583a3040e46ec03e8b97049a44c21d1c05317a22edc5348c388613108c8cf83a28533061401b801100160a648b683f920a21a742548aa907f2193403a800d0276036c82890eb071e312402984ad0612315c5ed8bbf00de00d408c80930d2a1eac33f91d300cd0c26326800d09e243ac029807101261a543d586c10cfe0044005905109c2193403a800d0276036c339830923d616c482d883d06560642256c3f90c9a01d4006813b01b6033c828838f189200440058053095a01c404986990f4e1aac27086ad0b622d1c8a48bc48d5b014c5da8b9f18b513863748be4895b014c62b8bdb177e328c037811908fe47ba254cc67189a16c46374299830a00dc0088433053219ac35686830ce50a6601b818514c610cc3268075001a04ec06d80cf0056414434e808109e206145318037086601d4828869d0c9a003409d802b019e036c040838f1892014c25480930d321e9c35584e1030a00dc531843320a2193403a800d0276033c34e838f1892081c14c44a98c160e3c309858900e2329c5ed8ca321be11fc442429998ce42045e886af00e243ea040c64b015e08bc0404185806e06140858037030a0a642198075001a193409d8021005a12a461c8c41075e159c3a244a9806e061414c843300ea0034326813b004200b4103803718ca47641d7443380221362186c4ad09523eaa14cc185006e042c0c282990d5a00dc34e830d050210cc8cc46ad8022003432684f10cd51a7605e80bf217646b2219c355083601c4857864d00ea003409d80db019e414402980930d2e1a643d687a70cd21aac8d4843309c32f345d990f9229110ce3268075001a04ec06d80cf00a606b40098035040e2eda186c64d00ea003409d80210c9617bc058854f016613c485780110cd6466420d830d23410a660c2801117f200dc0088bef001a19342788011083601c413280bf00a619ac04986950f561cfc63f8bfa830b00dc008800d00a6193432580a3015202bc2088431085e0fc4335818520a204ec01580cf01b608bc0f3829918ca325c5ec8bbd00e2046404986990f4e1aac10381052182310214cc037015e192c051864d001a061409d802b045e079c06d9051002210c433580a9053207e42a785690865079e8e281e7189910ce34e8cab042631a2184c3f100a62ed45e78c59006a458214cc037234246642088037215e0044218866b07e213820c2c011086219ac1f8842f08222fbc5fc8bfb17ee099427040378022002c00680530c9a192c14c803717e6456c61a80750276431401680db177604640c2806f04da16c46418fd508063204208842907e2321464483bf02da413a0c2c0370e5209d4628403785320034326864b006e06148b682770bc20fe403c8b94830b00dc008800d0c9a192c0c2830900f23f542018bf7005a04ea184c1850532298c01b800d0c9a185c305830920a2178417584f104ea4144008800b0cd60e8c211911d0d76310c5ed865b057a088414b895e8847193403a800d0276036c06790510022002c0298071083e16c461b8bb5179e046415e81050d5a1e6434d8093017a02d4604813f17310e8e008866b0c9a01d4006813b01b6033c828805318be32cc1d1806f23461ab43cc869b1006024a184c011001a2fdc1fc805f1255061601b800d0c9a13c430582990c260e3c2c48a63006e004400680530c9a192c335818507da01e4201802d069a0d6481b8bf518062ffc86d83b90846196c1cf88a70e5a1e9c34c83f10125061630582990c260e3c2c48a63006e0044005800d0c2e3124184870d20a217841758275030a01bc41785b121be328c5ed865b086520be3268075001a04ec06790510022) (q (ReplayFast.packedGroup 6 0x19c436740118022007c005808116fe2de4038813d027e41440058b7516d2444c5b28b6704ca01540b5803b012601f434587ad0d2e078c5c04093801608c411a912316e502060058b7900162dfc00881ab22da079c32a8349003e01c4828800b16ea439c5b48b6d00aa05ac195808116ce034408b819102fa2e1420e80930d2a1a643d587a70d821aac0cc8105020e0aec26885d68323002c8288b6900aa01c432681910d8e1e6434d8093082210742788b848103002c5b98b7516c21954326814301b62d9412c9037046a450c4b3817d12e216b42d98081170906ae00f90510c2e182c175865500220d24177413b81a2045c0824011848a09dc8b6805d003e414403a800b0c9a185c305801102e204fc06681110276178409e802b082241bc0fc82e506861c0415085690ade08c461f8b7d16fe2da45c08b6516ce0164038816b017600ec62940118222007c008812f032a09148b6801f00162dfc5b982dd0b622e2a008c245003e002c5bf82dd1716002c8b68b730b62107c135905116d201545b6816100e2004404986970f5a1b6c39c81ab176208c481f822483571a6c3cc870f0d2e1eb4334826b001641445b4805516da058403882bb00ea1934194831b0cb62e140be90d5027645dc5be80cf01b62dbc1aa8b670356010400942dd80162db40b0807104ee45b402e80750c9a192c16e85f105e2153c2f781f9015a00ac09d43f98c962ff2122c01f048a04fc20543f180162dda122c24502210fbe2808436848b007c82886170c160bac12243a780aa015c5e64245825e0654828807500162dc45bf8b6d16d2015c137807102c20af40d38b8b083e16c45b99123048a30441188b6f16ca02dc01e8c52834f01c402b800b0c9609ec5c080110826024c34c87a70d960e9c0f881a7035a08bc5b943a784f6002c325854f0bde17c42178b890aa62df200fc18502220bcc00f430d82e602c200fc01f22da0032184c099013a13c2098c7ad0d2e04c2178c00b16e600445c08b7d171209ac209805906aa0ef486442dd885e29ba111c0771f51007e0c2801f0221042e03b86550c96420c115401f803e17dc00f810b05320a043258077045e06d4111429980162dd2111c00b22222dc210fc69b0125078e20990f6830b002c5b541318022024a088c00b16f1042e00582f316e504260058b8a803f47d400f40818cb20bc4186403780162dfa00fc00b16d6003400582f316f100460058b6d018a2e02006cb730017003401b801f00160a0c191832706520aec16e8011010241e4872811108521782040c0110262002a008c037001600341418327059e0c8c8b68655002202041a5813f210e04240f1916f21c504260058037010217dc006801100ea0a0c02e83230caa0c9c167834b033a02c421882dd003e2f440b68c6a8103004401b800b001a0a0c19382dd05760c8c194916d20f2178410f811108620c82008c03700160034141832705ba45b400f90e521420fe483c810a801700dc006864d0c96002c03c810920a204ec0168403015e10a4191832721c20ca415d8110801700dc006864d0c96042403a813b005642f4326810900ea003409d80190056414404080370022002c0c283210952087c09f908703c60764871421f803e004400591210b62449a0c2c037001a4144326828706460c9c8708329057619bc088c64d00ea003409d80cf20a2007c088916302da3062088cbc902c62f82047c4312399007e00f83f1011e04c401b801f07e2023c0068283064e0b7415d8323065245b403c864d20f2044409d82990bc2033c215888d04da0c82088c00d006e0fc4184808f803e01e4006864d0c960204084813b005a100c057841108562e4c0c2401f87e200dc00f800d05060c9c16e82cf064645b432a83a707de44b411185f7069604fc8438423011e0a2c0f1408f811e00dc008800b176e31345cd811118d200d408c821f077e453a211cbd104c22f3a111c64d07de01d4006813b019e00dc19382bb06460ca4008800b20f2088c44643ef8022002c1118bec874f00dc00f800d05060c9c167832300ba014c32a864d074e01d409d912d019e0a641a5819d016210441f7809300de01c439843ef806e00341418327059e0aec02986990f4e1aac1f7915702090fbe01b800d05060c9c167801122a90a663268075001a04ec067802b006e0a0c19382dd05760c8c194916d00ba014c83c85e11152223404e841100de41d4049829917910e9e01b801f001a0c261418327059e00445f8401f806e185c305801f0612414434e83a398fa41ec19b82e6861302fc05e80370022239c5f3401f806e003432686170c16192c00f825f06460c9c19482bb061201d4828813b21c20b9c01580cf066e08bc5d7888c861300dc006825f064600445f58263227e2fba00fc037001a1934325810900ea04ec01590bd0612020401b801100160e8c190801f09510e8e1848411006e020432582870bde1e5c20d917c861300440058081006e04240c2827f050e12a419091a90b62446a0c2c64d00ea003409d80cf0056414401b80530c960c8c19390e1045e0ca415d88a9111a01bc04986950d321eac3d386c10d5606440828bc8821310cc040c0370022003430b860b04f20c8c193833722a60b9a01bc011001a014c326864b006e02045f9915b00ea414409d869d005600b406780db0212) (ReplayFast.packedGroup 6 0xc044038707109e0bc4147823e8ed71dac385c70b17511b565f8888f114e11bc2208bdd110a1d9c393862b09b61b5439987c717f61214330860f0c86162c07d861d0c1e0c143f8810310760bac41281e500ca085c0e885a111412fee24987f097eb134c5f9c4c90a092fc6225846e972f17345cb4bdd914e01b4038844108962f744474bef889611c25f4c30b05f52f9e325865697cb168c2a44be385460c3c16146e18dca1b825f0c401098d2f7625c84db11092f6e076882517522f663828fe922952f5e2e885cf1142228c29085c297ab10042604383870615225e9c52500612f4632e8bcf8ba617ca5e6c4d309692f2e0368071096e11145e4c767178f1d3c22e4bc584fe0c8a5e1c18d0a0d2efe07b8470977b149429180309777112c2604ba980da01bc5d4483f852e20fa25bc4cb096d2ede287819f033602c25d7c301175e0c1c4274bb5889212e25d9c70f0d352ec6290854a975f01b403782fa97570a6c2fb4ba9904a2e9e15282fc974712847f94b9f836a08a25cbc07100de2e5a5cdc1cd04812e5e28c85b8896f111425b4b9580e603240584b93803207625c8c35707b63f425c7d0f117392e2e02581de9713425c3444b858a4e170a5a5cb4b00cd2e0e0b582bd02092e0605d803f00f92d1e0bf810e869314bc1a44571805a037406f81ab0ae215dc30f42d780662d1a166c2cd05ae2dfe1b183610c3d2df61a0865696f70c0c150433b84f2033419d82a096f30f741d44b77882e19d25bac05b02fe02c25b9c33d0cad2dc601983cb16c12dbe1e98b6d80ce2dae34386cb08792da6290854896cf13243364b6584f60a82186c05b06192d863b68066968f1a2403f4aa984a6195a19ac3350cad22460c1889094df0d3c1ce4a698bce02c2531c30304b5257e0c9892b80fe437436148e786b60e32454c42d035522461438fba911b10b41d6483d8a421722352c6a50d1920be886819290070d5c3dfc42d1fa11eee15282f68f3b0ca43ce47b9805e077a3dbc2b30dda1c5c19647b58a02064a3d9c4c709e1095612a86568f630d5c7e8443fa0e210fa3d6c67520ed1eae22b80f28bbf1aec2ef47a986ae06aa3d3c02303b11e9615d831c8f43002c32b479f817e0f4c3bf479d85760bba3cdc35707ba0e323ccc28706491e5e7e4853e8f2b00ac0f0478f86fe3f842a4478d8a8e0e323c5c17f22111e1e329871d065d0d6e1ae835b0c3d1e060b486748eff106421c47778dee1baa0a5c14b0cad1dd635587290a051dbe06c810e8edb1a0486e807e85d3053432b42e185c21844174476982d241aa3b0c06b18a51d7e0638c7e8eb703048ee4753882e469a099c26f02651d26035914e8783162c1e0413b82be04ea3a2c15f228d1a9e03586a689d7002c275473d809607621e8c3d307a11ce63268fc080cf014c033453d8c4214f229fc6210a7d08960378224826b01b409a439f80b20e7a03ec06b00f90fd603883f4873b01641ce43a180b20e820f8c05703e1041e02a8106820b015408243f380e20fca03fc06b00fd0ade31282b6856b189415a42b98c4a0ae222fc62308bd118e311846288c3188c230445d8c461172159c6250565116e311845a8a8318842a045398c4214e229dc6210a751cde3d487a48e6b1ea43c547338f521d6a398c7a90e651bee3d486fa8dab1ea436a46b38f521aca396c7a90efd1a763d9869c8dc71ecc37140138f4e004a352c7a70d4919d63d586748ccb1eac332471f8f561cda38ec71f0e391c2e38f870a8deb1c7c37a46e78e3e1b9a36cc71f0db11ca63bb87748e4f1ddc3b447238eee1d7a389c7770ea51c3e3cf87948e1b1e7c3c647018f3e1cd2374c79f0f0118263df86088dcb1efc3c746db8f7e1e1a367c7130f391b2e38987488d8f1c4c39346bb8ede1e6a35cc7990ed91ade3cc87608d5f1e6436346698f5a19a2356c7ad0e45194e3dd86528d571ee4329469d8f62194a34dc7b70ca519b63da86528c131e8430440138cda004a334c6690025199633280128d33035402a908c8d2f017483746958c4a44ca345c635204d1a0e03b8fe68ce701dc7ee467180ee3f7a125c077049507de02e81f68b8b192c2e241ff80ba07fa0fdc05d03f507e602e81f883fb01740fe422f80ee08ba113c077044d08a603b8228845701dc115422d80ee08b2261c64d0985172632585c8898b193426244c78c9a131a260c64d09810ea602f83a8822b016c08a410f80b6043a2e3c64b0b8d172e32585ca8b87192c2e143ab80be0eaa1d6c05f075902061f6808087f301dc1fc466f8016441a335c6351fed19661af8fc28bc301747d045b380162e122d6c00b170513860058b8089b3002c5be44ad80162dea254c00b16e110ce0058b6e8847002c5b6440380162da21d7c00b16cd0e9e0058b88874704a40c943498a5a00c218dc6f105e31e7c37242dd85fe095a122c1732211079e0b38057057a45020f1c73f087506ae02f83ae834f14240c8c17709dd020600886170c16020482883a2810300440408a3107e104c6389873c81030fc48fa82bb0102004413c83370646060c04c9079233a43941d3807100162dc45c28b73083a09a40d682a10462089409886da810347d404040938f561ada040c01104f20cdc1919079233a439404f800b16e22dcc13485b1034e2e2a008c01107e100f603580b9047600f403e401f8026)))) (q (q (ReplayFast.packedGroup 6 0x397e6ea8e5f19a2016c743c11719c9397e02d8d051bab375408e81231b8937566ea81191c353856675811719ad373e010801501f1318608c8e48864f0c9c6308e871d2a373c2d986569b9f190402f8f171b9e35ec6c98d0d1c2a11ac6b883b706023f7a6e7c05d00b6397c6e78e3a9d2b16cc193805b0cae3c5c6ac8e4d023a3a5278bc0a5012e0c040d24e8798c2129272fc11d1d0d385602d8cef1c2a34326e7c05b1cbd318619380a9014a025c25084ef201e37c46308dcf1e2e06941a1902f1a93364c1048d489b9f029405484ef0042005407c805b1b9e33bc70ac11719b5373e02d8e150246373a818c05b19de0af46b2502f9be2016c70a8e5f8416397a78bc05b1a1a38547104c61864e029405484ef201e32d46318f1718c1409e05280971f5a06926fecd591c9a04646fe4c61814a02a4277805b107231844414c9d899a327270acdf10232008400a80f9041638526f8c05d00b6008400a8d311c76046407c8df09e2f017c02e8f9b1f0e154c78b4327864e029405484ef201f19047ac4fbb90ea1dc23eec05f1e9d0c9e05480a7014a1fcc3ee8cb50fb613bc19383171e7932d631b86448fbb1fcc00a80230c7e32d40e3900f0fb60bb43ee81df061632a43f786290cc21f043768fbaa01f0aec177805d002a008c0ef81d919520bfc3f78fff83de3fee25486569fef0c3c8098fef865a3fae38e87c89fcf08046a54fe58606023412e4885860622127f0c6ed05691d5e3ab8fe49fbf218c3f0818d10853f7608e81231b953f0e654838c9f83040c42d4ea983de1fba743c05d1d0e34341058ea89f771a543ea4dd380ba37746e9820b19913eae61e914a9f5312147f5845a80c70054011806305dd32d602e8cb51f523ac6758820b1a393ea602e82051f4308446964cb580ba362c78c8cb384063b92658c7ef0fc20e5c3f34cad840e080c75f4cab8406362a654c05f00ba329e28f8584994b017c6a88ca384063b2a650c0150046077a3abc7570ee1327e2d081de993b110c64d8feb1fc9326e077882499331a1439783bf073a00240334c9782ca059c8074c95a01a0cba649c179021d324621783a8991f02b404e81a4991b027404d85ee991706fc0fb4c8580aa05b48ae4c838dca1baa63fcde11bca11e46e04c7d89421bfa36ac36d0daa117c30186070a7e314c15a46d58ea21d5437486f50da9310628c85388bff17fc3008c4098eb10042064c698a3e31a2638c4c909a612ca12cc303011a0962626c625189931be6938ef907723bea636c66d1fd20aca635c74b0eae121262bc07900ee315a634c5990a91319e0e6854098cb09a433a4c638c6a1912630c1031c99317e2d3864498bb2f2c2824c5b8b4e129262cc3011871315e30685c898ab174c32f4c538dd21bc2628c2a30569313e19f8656989b3f1c34a4c4b8a3214ea624c079060230e419c80110cad311e222845c986f01e403a8c36988b18cc7ff4c438886123422e4c4188ba30fe15a8c3d8dea1d5261cc07300ea055261bc44b098d157e2af861e986b1c3c3834bb3976616da619cfef0f8530c639b87c2978f2f1c3364c2f84fa06ec0fc4105a372418c0824c2784ee309a616c5cf04421ebc87982f6985707040e1861e984f06cc0fc466580ae06a43324b7986ae2de2611c0cd06860a8260fc5570741307606a8b9a983301c420e8674982f084c7824c158c52197a609c0cd182305d40584c0f819a30360bb80b0981710bc1d64c09836a089a603c0d502ca01548c090cb21f619a488c839903e1300628c853e96972d2c1ce42c785de191a15fc2bf0c020b1a5ffc4af07e52ff602580f897b716c41fa4bd784f20a825e6d07108712f2e39486aa8f57010c3d54baf81ce40d25cdc05523dd229e2a381de9147013c01848a182f2038408a489b884e2e6a447cfe90e312216046815890eb3e9c32e484f83de3bda41dc5170a752096221848908b9201e23a845c8fe3145c82f47658e521f1a25cc74f0f85092e31b85a10c8908fe3b2823f0b4e1d94125888f114e01b40388643110a182c31b844909b6195c41d84b91ff62eba3b2c24b111e229c0368071090e201c4278301104a226c26484d3179a1d9c39387650e661f1c3b98505030e22143f88449226e3f94182883b05da0d1a412c24b111e121c4124807890e201c44d8825893e1fc443a84cb179603bc4124807914e121c03680710992134c5e687650ee614140c687f085fb112c236424b90d601b4038806b00de0c0c4038825054a0bf438382f10e1e092c12081c703a622842d0876b0a96228c28a85b88497173c2e888a3114210043b5883d17ae0a041254ba5893e2fc25cdc35f075121ae3268656847f2f6c11f470b8e5a1e4a36ac2b70c0a14fa11fc86b0daa21d411f889b092a1c2c181806b011a2e6a385c86b0daa21d411f889b0e16201a5cdcba50cad1c2e266862300d601bc385869b05e209040e38b9b114216845fdc6430c1a152a5cdc06f00d6188c266869b05e22e6a3b5c5a117611c2e2e885cf1142228c2d085210c8615242a5863706d2071c442883b1fae20943aa82a30dea0aca11fc86b0daa21d403680710ed612dc447864d0cae08fc18188070b9e228c2008513029a102a11fc86b0daa21d4038806d0ed612dc447864d047e188c385865297bb1c4c3554ba9830e143211fc65100d601bc32b83031752) (q (ReplayFast.packedGroup 6 0xf4c1ea8f8e87af3e141eb8f889133226402f8cd51c0e0f541e9805f1c12382c3208df8913322641df83c51c2222641dc83bf1c0632946368de29133336c030805b198e33447198cc91c8a336466b8641113106c60d881af0c11391608f8e3d88f21f9a719c5091c6333641dd8cd69be70edc6b64df18a32173429d4b7b8a3e152a19ec33d014e025c5bd4de99fce34ca6a4c5471715343677082031e29333e1038f308b0f1bb415c45838b0e18342c14ca580ba080c6f74ca19e96327e1dc8f428f1b009400a878c98db151c6504c67897a316e2028150983f10042e14c1d811a103a405c16518391f5637682b28f9b074434a46a5814a025c0d28398864f01fc35280f281ff01ac0388cbd080a354a030c0a5012e0c9c64f80610faa190407f83b10f9a069440583bf0766353c23583990b3632c2405c64100be017477d85a1194232923e6c3b100be009400a87cd101635423e6c3b1004a00541df83b30f991f3e0318d5081ff1f542d387e1193e1f543208061014a025c02e805b004200540d2839901da03fc17080f9060a12844218fdf101e1bbc8a540ff8faa169c0528061012e069464f87d50c820c9c02f805d00b601443e78fdf10623a447408d051c36105415e80c101fe040c74787991d2e09c48668c1e9133017c66e83bd19a920ce26685048fdf017c02d8cf1077a33a23f5c05f1a1e0ef468347e5872e35f23eec1cb0b9e31b23edc2031dbd1f56030808f8152029c04b805f00ba17ec2f982a1239a3ec2030cc9f090e017c03087dd0c820bb43f487d50fb60a8c04787e109420f9c3f387e506d2110c266845b0eaa1bd43ea837f0fd60744159408f8fba327c320832700be017471985fb0be60cf404786568fbb018464f805f002a008c3ee84a10fc238c42cd85a119621fac3ea81df03a23b2a3eec0611066191431a90330fde1f7402e8e3d1e0520e62e88c6686970bfc14d834a90673a5403083270b4e017c01280150fc2202e1df83cb0b420e347a047cda08a353a1ccc05b1cbd018602d8c9f00c2190402e839905c2415c7d643998732002c7d64399993e0184320805d1a4e327c1cc84a100c2202c41887cd10b5202e64f80610c82017c40587cd0b3620e41cb8d508f9b040c3e6480b8b3640e23e6cc9f0c82016c672439980c2316c64f4063877e0f2c7a0406180c201742548fac80c3388464f80630942017c19383e706d2226431f839900c208241028021002a03e402f80230f9a202c6678cd519960cdc2a981df19a632a415e883890171f3405480a5022e202c2778d48901702a4052834309de34323e6c021002a03e402d802319c6337c19e834322e9018602d806119e10e66010801501f2016c105820700c239146e883430246388a030c021002a03e402f839900c2382c08c8d7c873301746f981191a650186010801501f2008c0308ca903be0e6466e8d23022e080468783431a950e6608c82031bd1018620a8021002a03e402890391016040c08080fd0f9a20cc41c80ef03da07a41cc8cdd018201845dc4899993e121c32286270c6a40cc3ee8df1113238f62a98f5e913320e443988991106133422181031f51388631b82ed0c89018e64f83271c4238c402d8063077e0ef467883b31ae60174699863f004a00540118e3d1952077c1c68d2308d6080466e8d4b022e0d0c6874e3d80c60ef402e83bf1a6638f40f78397106938f602d8cf100ba34cc41c82bd0bf60cdc6b3406380be01740328d2b1afa08141048d1b00c6350a719c05f1c4a3e4c1ea8d7a9c630c9c81987dd1c4b0efc1de8d929c4320c402d8fc100ba388471a8e3d19c2084c1088e3300c63892710c80f00b6005401181ef10d218d4654886703be0744718820b19bd327e02f805b2086412c64f90191c420fa43f088312066216c0818e5c9c43412c71087e10b423a12710cc9f2032410c2d2859f1d0a38847534e85993e4134821805d002a008c81781df1d523a147598343041a3bca754c203040e3aa41a18ec2993f327c82182ef201d327e826904b208618dc3218c9f0b4e1f8264fc0a5012e069400a80231d0a080c64f8ea8a09b410c8198d8ca097410c193903300be36341df8f8ca093110c22d47b785461eda822c5a10719410e02f8e590b4e0fa2777c05f00ba34ac757ceaf041a3bba81fc05f00ba0eec1e98d2a9017202c0f78822a06308041018d469ebb314c1594327a0660c9a78dc30505d53aa602d8e2f1a3e047473d4e8580ba016c6978e39023a3a12753c7d500ba005401181df0fd607447594e599cb23a9c43e849b10b53a9e248849310c539663f487e1091e1f9a677c30110d50c9e1938f9700b633bc72c4e4d8d5a0dc271dc83703de2262710cea90fb533be02f8cef08f23e1a677c3271c9a21f471d8e211b1a33bc42387e7014a025c0c681a51a1933be02d8cef05da1f9c41a811f20620ce46864e21864e393471d8e2105da20d40f7866b1105388643e88471d4e1f9c052809700b606340d28e209d4f0c9c423887d014a025c0d287e7031a04847534e3b80b6017478d8d311c7604843f34e4da0663564193903300b6017c02e8f5d1e9e393478183c308f2216c7f986350c6e40e644181ef106940ce05480a509dd40be05480a500b63a54807812109de3932807c0a9014a13bc7ae4e95815202942778d58864f02a405284ef064d) (ReplayFast.packedGroup 6 0x57c06286a312be33141d387cb082a034407f80a71a962dcc8398d230cca078a4afc03b12bd1fae0f5864101fd01460288333077a0efc0f580ff0fd638c432082e919891fae1df86410fd50146138833301fe07ac01d8641077e0094054807b081644bc62780bb00d60ef420a80a700ba014401187eb1a66142432b8e2502da0c0c03f82270d12319469f4c4f8c82409c3f54bcb818a3a5a5cdc1931bea1b223d2cbcb0a0d1e360af80c3173507ae3c6833303d60efc1e1805d001603fc05385130f4a3ccc32b8c23049e34323d2c05d040e3c523c6c33303d60efc1e183b91ef6017478a8f9904e203b41d880a9014a1e9423f8f9709d22fc43c682031dc11e9613881eb02321f9a0f5c27103d60ccc08d8e3c83d71e940f58d0b1b0e1a8c28987e883d703fc1998d8704e203443d2841503d60174697805106860ce46a38d6304c6031c15e816b0f9631ea603c7290e351eb6307861d05d51e9613880ff022e342c2d68c4f066609c408b8d0b1b0e07ae7d4841500ba34bc05380a5004605340a08303198633ec113806b007602ec69e8269035a0bcc60387a51ac503fe13881eb01fe1eb408c811b1aad1eb607f833300b633941e18e4a81ff09c40f5833300b603fc67283bf18c103fe13881eb023237b43d681eb04e20464076839907e20ccc6aa841518da1a942848d5902da03fc32b805d1a4e029c0288023029a0c0c65e8227017601fc7028d3698db31b40f5827101da06841cc4c6d83d609c407683991e2e0fc432b47ad83d609c408c80ed07320fc401d82e9197907ae636805b19ca0ccc65281eb18da3cc46ac850900c107ae6368d5506661054138805b19ca014468287cb02be03143518d39214e04ec3d6805d03d6349a69cc05b19ca057c650c6c5032531b619983c5077e017c02e8ca11dfe3d6c1018c6d1d9932fe0b6847f020d2e0e5c183cb079e3e225c1cf7107aa3dd23d3c24f06791a8e2798b82866737cc19983010606029c04b82a1067a373c02f8eef067f080c760433d802a1e9a199c05f04e2354419f86a31a0e0cf46bb84f300be016c674811709b203141998656970713f403046a9807602dc03f46a380be1364813805f0d4635e402d8ce90a1235ec0b68d388d47017c02d8ce902361f9a19fc27100be016c67480d100ba34ac6a8833d1bee35e408d848b0a2637cc19f8d5f17061aa4351805f00b633a4068814d01e600ec65f433f867e029c05283229bef017c19e827100b633a46fb81170202341c69cc05f1aee14246bd841700ba34ac26c80a700a2008c32b814d060632fc113806b007602ec03f8d391c0b31943444df780be35dc19e84f300ba34ac02d8ce9014e014401187cb1bee14246bd816d082e37cc0a68303197e089c05d8d3904d23a526fbc05f1aee0cf42798d5104e2341c06283331be7017c742433380be016c674815f01a2017469580a7014a01440c986c5214e04ec5c182bb0666357a193c03b016e0c9a19ec33d04e1372e2a4861908e11d861c38898867b017c02d8ce909b201846bb833d204e341a19ec11709fa1fa2138c76104e2017c6e582710ec20cf402f8def1ad235dc1e48d7c9bdf365c6b983b31b150cf6320833c9bdb017c6e5cd511a9e0ecc6aa4d4984c635226cbc3bd1be5365626780a9014a016c01280210c9a100c897903708fe13ac43c4d4984d234d23b0cd49079e0f2c3b0833d00be3d2c3208f889a931d84138833d00be3d0402f8f7107aa19047ba48998a3e15223b0c06511320cf413883b9078a1d84652c47f0fcd1d8602d8e470c82394a138c33d004200548208d95075e22646a48421194a017402d8cd7078a38446e58def02da09c46cb8761040e37da3b0c0a7012e2dcc55482a084e30ebc01980b51bda37dc5b9805d1bde029c04b8051054217c41188e1304e21d826f6c05d040e37ba6ebcfb1054136566a483bf194a0ef419e864119b9352644c805f09b235247038d9509e613f48138dd69b2b017c66a83d51c1637b402d8dc902da105c06080511b2a3a526fac6cb087537b602e805f1bda098c1388df50be238326cac05f00d601c46ca84051c093526722833c999f1bd415c4ca5867a32947228dfa994b329419e83bf1c8a3342652c33d00be39146fc433d91320174011833d1c1232946678f991cb2351c6c38d2f076635bc6a482011a3d396626783b10a163962667c05f099e016c6bb8d7919d213e423b850b10f9329602f8fc1194a333c1e982071e5d333e02f8ccf19493f0602e83c3077e3c541038f3286670ccc18e4fa98b5a195a742c4d90cad38c605480a7004a44bc83480109c13017c7188e851c120f4c7034e8587860efc7074e3180be38c466a433d9d0a0cf4798c05f1e623ea41e183bf1ead3ea67a683d31e953e6602f8f8f07823e641dd8d8a9d0b3a1432b4f8f87863e3a7ccc05f0782363a7c7c3bf078a3e627c2c5d103a60ae4754cc530a813a9e1018eda8e7b093c39e4dcf8512081c77748999b9e018444c8ea71d523dce0a585129e63017c6a88d5707763552754c0a9014a430a753c5b30296143274bc15f082a014474ac67503c53a3e7e7800c9d0b02a402e8025225e397e0408036988f132c6234e5d8c8235f26e7c89900c2127c6e74e4588d6373a719c5950719336e1df8f7a999335e47b983cb1f09329602f805d1e2240fc78743d787ae))) (q (ReplayFast.packedGroup 6 0x455e0e991559eba312a8a9d011229f223c15a514983de156a8a3c01b005603e2825c621209530fe0778c3ea287054c0aa9141808a03e289fc285191544ee2a4804f03b131ae2218c6aa237446c55f849111f9447688e8acf091a240a89ac18d116d44ce0729196a263045c282512b8d3a2f463e08bd09d5f06347578652a24f0fb41b48406a243134462ec18d18b9447624584991239446e247849b1219445e25286488ecf1d9c3a7804097a318ac26a8bd0a22b43f426351138c522b4a841c0ef2105444604e84eea21b1a743e0865ca20f0634198510386d222626cbc0891b2d4406147832ca1ff13342658aa08fc300943f044b7899612da87ec42909dd43ee87d88c70922277287dc49b091e232a7b4cf69141a13445014f6989aa134c4fc4c39812a027c0d28c389d3743ec7b485011d3543ee27d84f91d3140063129000a1f3054c0ab80c9034943de13a8228a1eb03cc8308192a1e3135454a50ef8c1e11943214fef9fde197a875c1cb056543a62c2858121cb10bc7e850e3839641ba870c69d0e2e0cc2583c4cd09922c1a86fcc53107540fe269903ea12342442f950db80ca04b286cc0890712103a2c1c6590b05435684a8bf6a153173485450d1809e012c23850cf961632944c250cd948e132452450c9930613244c250c58ba6447a861c1d321830c3c3db50bf8dd2329285ec5d10d393f267e48c40a17703bc22e4b41899613345a050b78e5a1c6285ac04f071942ce2ea86290cb942c62e99076a15f132c2668a049687132c2668b42a157169c32450a98b9e25aa231cc3f08c5429626a865ca1470a8c3188608a13f1294335509d8a3a17547064bd38a9a152c1c58bd2a137174c83d509598a60ae2849d17f0bf542468cd85fa87a31ca439187130c56110c26a83d0a11f18e41734eaf8e3a44f2628c4431d5e3142846c5a10c6e129432150899d820ada841cc3f1979415e82b89d8a103128c7f9507b851217e283bc59d0be541d60e9906f85460aca667cccf0ca541ae2d085f2a0d3166c2f95067851217ea831c42b0161417e0128830a0b7314c15b50578baa2752829c51f22e541460e8883aa09f166c72b504d89aa3172825c5190b9a41167e4853a9f4b01e47d2846d08de0d64821c0f5006141063b28502a07f13545904bbf87122efa817c2ff0cad403e012886ca00700944214ff9805600b411780af17393cbe05580ad1e5d3f9e0bd83229fbf16cc084865b0221301e60383309f9f03bc15a4fc38c5a0c3c32f4fc1805a007407c4f9981da04bc0ab4f8fa0061eea7bdc42b05023cba798c1c3036a152a797c22f005e2e7278bd0050cbd3bbe1bf8c689d83181c22e4eaf987a117274bc5970a3e395a44cc59711312f765ee84609d0b19046824e598402156a72bc6350afd394e4e4830f136d392e37582b29c8f134c26a8af69a1b125c6864c71888a31c21e8c45b09060ecc28143c187820f4225bc445096e3fe422d4e4589b62caa71ec0c7204138c600e81de9c4b10ac2fb4e13815606925d3cba720061a52706c3970ab138261b68fd69c0b169c2fd4df78946142a6fac04f081d37ce1c0840e9bdf1c3c3e2865e9bdb168c1bf83e69b9f05c40584d978716103a6cac4631a7f30f415c4d39850217d2686c495091223fa64dcabd0cbd3266341865699271a0c7d64873818221ca609c0c119310e8e05e83a28ae310bc2b8475f88321d7a601c4cd193530061e28d9697f302ec03f4b7184f2304a4afc0bb16e11d4e06287528e9300cc3a441bd837a257a3f5c4130fd50cce0be833297ef173460040e181c2324a5f6c30f20251e660c18798904b1334412413b80aa04ea353c0b50d4d1ce6005873897d701b4325864d00e22fe47ea8bf700de2fb48b68beb2126300c309860b1a191a0e052805f09b219340548d9509e216ca07fc56301fd16f62de86829a6f01b40378ba69a1b155c2c4823e99f710b45c8424183a60902672c1a10a1d330e0d981f6997b03bc6214cb1893e191a654c49f0cd532962c781cd0ba220ea636c27703f931962c781cd0ba2085c41d8c618efa1b4a627c02b0032077a5e5c1fd050a47024afc2cb03f522060d981fa87af186c2c243c187ae0f021e8c3d71b160f446c743d79f1e0f5a439c3d307dd07760da81dc9047112c26147ef8a5600c23f5c35107e51f2e2b38c908ce706ec33946a381d212fc81a433f9d5e081c19f4333885212f427642718a5a0ffc2e141eb819a375a0f1c1b303fd03fe30686130c3206fc13b81f880a3431c1ce402580b60ccc012805101fe0f0c1df8e5681ff016c67683bb19d5014602d802500a233ac07f86410fdd0146199802500b603fc1df83c50c82396a012c1eb01fe0ccc02883b9077e0f1401286411efd014601281eb01fe0ccc3208dee804b07ac07f864100490106265844508b5009602083b103d603fc199827100a204640f180248ccb130c5ce4025804a00541c686650c7e32a2332c05d1b1619942a98d2c8ccb21cc077882283c7127c030847f070e22042c98d8a80a307ac1998051093e078a028c0ff03d618fc1d88333004a005402841e3994a0182028cfc3196101061388051022e1a8c3e580c502be0ccc1de83bf01fe029c02e895f0fd60e9c6628d33080a36143328d4b03c62dcc02090731a4519961318bca83c70ccc1aa83bf077a01746998271022e) (q (ReplayFast.packedGroup 6 0xcc241ac847061e20d2931ca7524c1035e06b80d108b9498615282f8a04f0aa41604f118886120a449d027073121e63f4889309aa134c43c4e3b804a331a71cc7f309aa1f9a71bc05f00ba135423f8477114a07bc7884cc790b61354436487d906a135442048719f86476c7ec48638232045c6874837854a182240ecd270aae35423f4c0a5012e017402d8021002a018401288630b4e21f441b8e210c6e20745d187e9034a21c407c80ef1ba638dc6638dc29c6f017c23f811d19a9331e02d8cc71ba120de41b802510c621f4030805f00ba016c3f4810324c21a2c5d18e3b1c7211d471b5261804a218c43e88370fd2040c2d3805d00b6008400a8871103a03e40778dd11b86331e1058cc69c73017402d86351c7638d431f8e38a4bf0aa418382c0a4bb0a6c2fd51ab853617d28b2c74d209130ae615822ea17b15ec8f94fcd8b9a46aa7bdc5cd22c9325e2df8f7a988317346204c7b80aa31ea609c15d192d1da6036876896970f2c01c80668e8b047460983bf1f9a1d1400780051695202e036880a8ecb188485e45038a061d943304c3f997a0a9461f516b84f245aa92dc27b181d453e8a7920ea4b301240268150a4af01cc206c0790819495603a8079098d494e44d8406a39701d40398095013e472a928c2a506161bba927c5ed0bf14936291837b0a91492e54085d51505492684586808af315e430f52478896113c81a41d58a4a07542a54e138136384a922c1712069490e0ac815501b62ff2920cef704063532638c25b04ba0a5c117477589aa1dd23b3c76718e13c5e1858f170d292e3e5c7850aa47f17a491385f69d0f088411e4ba997520cba6eacdd51a0a3a1c668523da43e17ea91dc44b098e05142384c83844245dc64185b6a4730a949195237861648360e5920ca46b08cc19651f98bca1712790c17523f2069209bc21b026d3aee185920c9b9b48742fb4db180f237326d7c443159936a66d48f211b6208e47614da99b5208cc11d8dae9b5336a411a8ebaa4670c2c17c523185320044747843292d3258c2668968a45f1334283522d819a0692902c1cb2409471e09c91c684eb09d41154a618cae29840aa522b89de131290ec0af243948a638e8702a44f09d413d85c4a44b09d411351f58a42152c8fa9223809e1522910c28f043141b6055906c97af47e45eb521f991a2d9290ec09d05412fe601f8bf8a42b06d4116513b8c3606dc89d417b82f640d25c9c02b1725376e341815502b201d483280db225a01340088dcd86b200c266cd2151bb6336408e8dcca43707bc586521981a2041a90bc29b04b9485690a8ced0246387a90ac1170232342a909c27f045d3a3e32590591d1d08962d88224a0cb00bc015864d206a41940569211a25e00425a3c2e7168e0b8a377c6ef056504de2e985c481d704dc0a9817301d5483e185832ea41b4404447869497c741bc3bb8be29ca317545044dff9ca237fa905c2212399482630790e8a40f18e48d4861ea40b1a544ec520383962e9a616c62506160a946165201861644028ffc6f522ef072c34a4b43a2ee2d0a8fec2e723f7039430f51f98136026419151f78b9217a411351f58a4217248c1854aa393051c32b51a9855a47d2656c05d014e472244ed1a9113a32b28fac2af006147ce14281f8a3cf40b40084e479c8e479a8f8c139098d0bee1858661157a0bea8f7c17f0645415e82b89d6913b08341008d269127227444984d1110d47b643b8489110d3cae6ad8f2b040e3c128f5c08d081547961858c9b05f539468f28e50a3d30c2c17b51e795f2136c58151e58232358a8b6d16d124e136c48e511b9a1a446a8f1c92d23c313444924cad9dda32b46a051df809a03e28eec3171449476e37d87c2a3b318dc8ea51d781ba037c30f51d5855e0b8a8e9c175064547468e28eed041635028e7c17d09dd473634a830b1f1d472e0d28150a00b40147e151c980b6029419182e0a38f114c26147b7860e1eda8e2c2090426349a8e1c30317cd47064c78977092622da8dfc92d09322b828ddd1bf237612642458924a37f2c0448c8493159546f68df91bd0932122c47751bf950e29dc24988eca37b23ac2468a78a3772b5c246890aa37310b41f44b8f971e102a8dac48b0932232a754cea9056546ce01287f8a35b026c04c8324a35714642da46678856199a8d4cd171d5a081c75f4fe389b611247f151a785de19128d2c0ef0da9457631b9080a2a318ac8a8865c848745741214b8f88522e3a8d1cfeb0cbd46862718740a33f18d42519024a33b128c289519b8996297282dc1d320b62fda3f7c5290fdd46661be8406a3270ddc23851878c56040c5f69151a2a212128c0c0c5204145ce7ae8bf68ec71cb47f482b9056603b4302917308e112d63b184b48dc71b8c38b517d818e10e28bdc71f0d111a4631a86908d7330f423044df843e1ae426f44598a32188422186090ef61bac5fb8459056d2d0e5a18b108ccf01e43334fcf85463f3a8bcc2a30c661cda8bbc4cd09922c223cac04b0f293b060e889528e9f1284321466d892e03bc33690010e9e3b028bac4cd01de333a8b9c3690a7d3eee7dd8504a2e31334864516f97da4016802906ea2db134c26a891aa1e3134c8784def9bde459628c85b6a2c30a8c8a94c4b83a2312a8aec6e70f09456e26684c9160927b626684c913d9312e8378c531895) (ReplayFast.packedGroup 6 0x5c2f281e7107e3d4443080170162032c6be84351e2613a402787da90c3127c27744e989d247d4200830889d30e341ac840a802f005c014921909d20e320f3c80f1f1235f45c183c10be6179484985fb0302060c0bb817d1caa39bc7a8843503ce3c4a21ac64b037a119416a41e78182056c7b28ea3023a0354036826f057a079c63d90a7086a328242ac64b16e5203e2f985e70bf6222c32583c1101e35dc1e48d6910aa13c46a88b731f6241b242ac85510b717ec03084e51f7a032c200840a90ab17cc2f391cf1087100426390ef0949203e32586570be6179c1ea8b83101e210c23284ef09ce060c0be8f61098e39b42df82f31e45210e2f990930bf617940de8f0f10863a9c027824f03c30e3401781e0908717ec5d8824f23ea100427341bd8c9606f2407c5f3212617ec1ea8b830bca192c24f820b1e1e06f66138bb1037a07fc00dc01b005e0e320dec6370c8a07e40de801b11cd1e9e02680d901f10186012864b0cae21b42fd886100c2192c3d3849f10851e9e2f985e510d217ec407851710ce1e9c5d8480f90aa2184436885b0886188c31585f30ba619743e087a3054a203a421c2890c86192431b8b7310623fdc421486180c22184322802510b621b431584cf0c9617ec2f9850f16e6174c0c391a310852186267860f17aa0094436885b09b62182030c0611c761fa2531c38724ad01de039807714c5027e051809f00f201d4915457f8c22186c2bf4c37854a453a274c0a3013e30dc24f84e89977082c10982111d5532e65c68694996f32e47ef8cb7046632ea7efc235047234521ebc61107ad34d618b867c9a27074468c4cb99972344c11d8d348143028c050866b0bdd0ac6017802d0561312e2e68c4a89db023414d82591f62042c84380ab015e0a042768fdea43301dc03c883ca3470c2c8d1920e81ff30bc07f85c48fab1f54302853c835f06a40d782b2a3fb105421c4e4d9c9a1a028fcca0f039a252a3dcc04f0f720e328f6c1d1039626828f1c53d22c318141595149839a251289cc1df036a0962390d07d0e412d2e0608b4a9f9317347e450f9815a3ef287acef50be540e68b691e3126940ce31c82eaa05318c48a44e4f912631b42fa44bb9e0a393c15e8f3e86cb0d9425d8b9ca04f0b8c173817f23fa043a7f6cd1d07863b6a7f0c38708d93cee2ca85f29deb10c492d4ec583de409a6f4cec51bd2348a762cef5040e080c7624ef59d6e083477a40bf817e3cea7b6c65504ae48c279dc0c3018e34220cbc4fd032d2e2e0d98b8a9c8703440af90f49c7348441ac80109c6f01342364e2fa092110c7f64e1f862e0aa417b4e1b8c4618944644dd38a4e47e26e4c5e51709371679b85531ded28be55d8317145d370e140822e99c718c40f7925e99b33e8c1839138998f127c321411f823e04a408e8e42823f047c67140a9998e04a4054411f823e351a663cd1f023e337a16ac1fd03f20b540df4c3d81aa041a619cfc5171530c606a813497e700cc03342f985520be25f1c18122110dee027803106f607822a2c54503c11b1e36386928f6b233c46584d511ad09f606287b4837706ec13e81f6971343e40b98152914b109c1af81aa87df0eec1f74893850a07f2443c0ef1fc121f62688bf290f3104c21c41e1809e078243bc1f303b121be618866090a71d5438e906706611f1638687c4908f013c6d848358946190a415c62d17c5205e3168c3320251fce01a80d3017a04d492480668fcf05b423b92188d4b106c1aa839c8aab034c0ae8134838708ac11381c30b8513ee3548b8902750e6629085c4834b498c38b40a9823a38ba010d14b187a209200ac4fb0fd201840548e3b0042005425080f8815315543f3855500c2205c27d87e9015203bc443886e815315540308879102e13ec05480a509de0e6402e81a5004a216c3528deb0c8a167c81c46a58aaa205c1cc80a9014a13bc27d806110f2069464982ee834b1fa405280970d4a19041768847034a06346e946a580ba016c17082e7054a0c1430e84c3025e2f6417c45558fd215543f9882a8aab336441a84fb07321fa402f805d00b6189435286330546040c012806109aa331c2508877088603bc6018dc51b92370c3a586410c1214542aa858511491a9666c883509f602943f4809700c2135443e8893034a214c352818d0c8200946638dd3094203bc43b48938d060bb44494cd989f61fa4010801501f20184443c4a11c75220e3158c33226d20d641a87e889f70e6427d8646906b38e403044fb89f60e6441a80251fe6216a41ac7e90fe7135403044fb89f60e6444387e9014a025c02d87f3092233640d2802510da221c3f4806105da190c43e859f1c3513ee010801501f213ec43c806089f701843f4844b004a1bfc66343998fd2324c1cc848700c218dc933887910fa13ec5f88e3901da12444438817106a458227dc06110f2183c81984c3025e1fa431b887d073213ec649926723da42b453a8717241d21067f5920e8733018464992670fd2029c052805f00ba210431b8635064a21f44418887061e009466383991e763d8c784863d0aa63db21cccc930fd2029404b8021002a128431f80f9034a0e6471c4841992621049334e1b89aa229402e805b1c6e40a2420c6370fd2135442080a5012e016c0d28e39031a040c70d863f1c3d499e3f4806110a613544235265818e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331415c4243848614ea539cfd514e6374a0f3c5a10ed6013c5b441bd99b606f40f38ceb09fa3ac2675ceb5041634820dec1bd0422081469884fd1a59336e66d8e7f1dd213f47724cdb99b633ac1018e8909fa3c7a675cd0f09fa364a66dccab1e3129a62f48a6882a70c0c0a94cc598a614f265dc07900ba0a148314c0d80f210a46064cb39c9237ec08c8d54967f2c8c26a8b3e9943183c30e82e498f70a6c1a24c579b1a364432d8d6286b701741ad4c198ba60e62608cfc721c5301e1108e1e980b0c3c8804c01830613ba5edc4010b91211e04b9023108e102a171c61b0c1a0b8a5b7c28718211f6e7d682a08d7f3eb4839468f81862dba14fc29f062e1f6a004c417017612bc09a86bf0d7a04c434783f3001201fa5bbc0c516ed2f261a88bda8ce301246d84083810619c21adc1b306b52e1e1d88658970706fc0fc4b6f84ce432a3e5c3570f9516ee0b18c18845f0a0411740e981ce03a42ba457d8b7619922bcc4a709e115d62ba857d0c3d15ce2b985789203058c480426d817a04a4033422584da0892537c3b314dd29ce29385bf0b0108be2df822e94e30d842384a2f819a0c321fac41306a20fd24e1c0e323f5240620b8c048f67060c2df87b291fb05841328674914701bc13590ca86b70d6c45148e78af617ca433c0c708790d9621483648acb2f64930455f8aca157a3e5c3dd0f95020e181808302b12186880888f21d5216e42d8cdb1add216e1d983b91b0d215e517830714e521565388307156d210e18583171459203e1858a2e8fb70a7c18388fa853f0a7c47446d1862e28aa313c627047208cc6ce46279b3208d4714457b885e42f42bd802f03550fbe20a83ee8bc7034463d44fb88721d0427183f489d3104c5e644b9811a0552259c0c116dd120621781aa88fb178c21c4435801e0e721e0c3c11da23c141018d5a87830f0410582051a2d0f0675682111a4d0af68e88f2a853f0c2c46c41f1837a079e739820b19fd06f610882051a0104ce2228bc9096501866f48133197601846f48133197634520d8ca51060e2a4a0d7ca5b060e2a7a099cde9041e08441028d2480c30824688401fa44e17a42fa401780c217cc2f390930bf6005c3218c57181e183c28984e709de05f45f04017803e17cc2f285e70ba617ec14484cf00c2192c243801716d206bc24f8657036206a432e87c10f921c740de81331c42079c3818a7713920a9444341e78e0623aa099c4cf0cba1f0c099890711fa241446d86230886145c8bc88c6837b2afc56881bd0eca25d4129840e837b132c7ed8acc8267133c32e87c30e661f043be81bd10ae2b1c5628a351fc62b04272883f026506f63a6844322a2040c0de8cbd136d06f62658fdb147106c65b485f30bca2b2c5798ad715de110c48589e903a2163c07782b90de21bcc37487131076194422e41af802e3f6c27341a98c56444a099cca512e503c60c68c070a09005e2f985e7212617ec030801701e205f405880cb02660ccc205413381e205f400b85f30bce216c27840f180c217cc2f390930bf6005c6078369090e007c2f285d3099e06a424f885b09e20604099890711fa242c47f89010c5e03c2099c64b02662b2c5708ad7099630fc4f44133890e0a240d781330c8a375431380ed0cba1f043a680411b5e117a099c289090e06bc5b981330cba1f043e4874d0e3a01045668a7b08860cc48a8811708bd06be5638abf158218bc224865d22a21f24081871d146a38843818a768353210c27341338c5218b45638add147e0104710875524522a02078c65d0972010200fc5f30bca22340f383c10fb606c409983c5077a06a40c1817d1ac233e400f849f08ca139c26385bf05e634ea00fc5f30bca22340f381a9030606c409983c5077a35842fd909307821f6c0be8cf9037a34b42a982bd053e0e44240847d01aa01b404c8369090e01642e984cf086a29cc526826f0cba1f04376874d138606bc22f80f1003e07c221ac5fb2126192c7108dd6853f295c59c8e2106162a6a0d4d0930be6179c2f2888d07821f6c00b8061035106c60d885f30bca22340f3829f078a0ef4675429f836217cc2f2888d03ce21541df8cf0836317cc2f2888d07821f6c00b85e7212601840c081a9901e02c2099c0610be6179c84985fb0bca22340f383c10fb6005c6078855077e343c0998d671122060c14e829f019646b44308cc5057613a402684fb19b904ce2f985e5111a079c42a83bf0fb617ec1e0909302660af469984351ab504ce2f985e5111a079c42a83bf1ab617ec2f985e5111a079c1e080610bce424c3ed8017181e21541df8d0f02be03145c3841500b20a2421a8d3304de04cc67e817d10c202c441f80cb198a13a4035804d21963374853813a826709bc02c806d0266432c1cb847d090244640f881a903621b4410c485580c217cc2f390930bf6179444683c10fb6005c6078d8b1d4a3d6c4338fbd1122056c0c0817d1ed6396c7388b8311ce36f442a90731dca080c21a8f1891cf035408e80bd0066239c03e8231228a458a5c1c2bb057a393c78c48e78d1a1a3c85386af236e1a62433c5fb0be6179444683c11eb6179c84987db01320a740658861086a13a478c804f1965203e184885b09dd1f6e2f985e5111a079c60087db1efe0ee46c547db877e0ecc6b941e7901e01842f985e7212617ec1e08d7d1706) (ReplayFast.packedGroup 6 0x2a32711cfa7182937766ee88631c453c4e311862513953c3e1528ee983a2376a762c92f0b9a24ca75ac9130b9a245a2e0ca8f0baa2a42193c0d1064d09be2e0861e84d709bc1358eea90ab071c4ae484390862152615c6110c2e1874615410d81c60432241c44909b6120a692c317226d02de0ae80b6891718a469243d189160f423f9c15d0fe50fbe06283ee9d6318ac8524133899604ca743c5cf1d0d382620c917c999318646644a6f840e305a2a2c41514dd01ce03991ae837306e42a24bf3816a2fca16ec29b05b91f9e08d87e69bdf05e482a4c8199021934008864b1fa937a62e68dee9bb717348aa4d358c463f1a664c451241131f632a8dda987b173c8ab42418ba20902613c2ff242d2dfe279917094e30d5c5384ad9959a2b8426a8ad89443012c80b40b7816e064a50ec16518791fae20e84fd0fd646843ad42df805a465c16d82df16fd284e18192248d9b0a042df8b9e82df05bc32d86cc874b17ac1d28e9690b7284c42d83c307760ed46b64a139992284c1e683c71aed284e7b883d31ad11f3e3e78f4a9417127c2854a018c1a186c3098d0081ef03dc07a87ee93eb0dfc2034283850607f2281c4d50a05275e315915f2149235618388268a7331f43078ba2849714e4509824b13ae23540c689f51441279e1c3924d0a9218642928471177e410a4e2d00b094926ce3188ec492a31684710471583f2309c292854a89db135469a424b8a72284c1258a0109aa2882125ca01060214e4125886b09da288219bc10313cd092e29c824b060a26cc5098a210c5644dc3e187150df638844e285fb1d8a0cdc6318a1c84970c0429c8a1304960d1c17689c51bd22352125ca0b1366061c7048c7b12a214e45098a2104961412704c8d50a72284c17689c51bd3040c4f38a2099cb0a6c8c79216977318d474b8ca716f60a146614a1987d61ea41f44a0b8a72284c24888d48e2b25443e087650b422862125c7730ee21d947d38a19226e092c38a49f593ae14e450988411bd1279e18b82a911050f4626683d093670c0429c8a13099221ac5054875994a42dc89e4829831a125c41941c583e60712413c2a918891d76315830b0e063fac330474b893e11ba398c49f021e0364072846e8e2b0c5c4e240fd820203f45dc45398eba14e4285849f13ea23545008a1d0a1e061c243874b13ce1c5467289d68e2b28841cb862f061601942c8832f0e321c543988fa707b2197c1b685d320d628623aec539104e20a42cd85f3212617ac5db474b9bee14e62678a011d62127c25189f513ce14e42cd85f31442174c3ae88750e9638247eb9103143121d631588748ebb280429c8a210c563ac42cd85fb051217cc2e9849f13ea133c265865d14161f24326865706021c744d9453994023ac424f89f50886128c4f38487099e28743178397203e1d643ae877d0e9a1c3475a906b0be628642c5851706da382432885389d6b287425189e70ba63ba475a8a189dd3145c2c685589d6319ac7748eb113cd3ad62d08eb520d53ba62d385f31d6b10c48484eb18cd6287450083b1072e223446a849300ca35e263dc2ff18f514ee3be874d0a7619446214e3d871a01242054d9b8b9a17444b74d258a3a17542ad497f86fe2f924bcd0f50bf51fee88d911d158624442498af88ff311ac698462780de443a172cd250c4e366a09bc2b116fd01164ba804512aa250c15180ed1162452c37586f7188a0c5c4c0404585ca01144b085a10b3625ec4be83011d6101161728981008a250c3fc85a10b3625ec4be81d10b9a18a48e6897f026e3c5a3fcc94301da162c2d0859b12f625f40e8909510750b964c080450c6e250c458854b12f6074421991d705ca45048ef840e85cb38844b0863701da331c4bc8215831a30da022c5150c6e250c07687fb0ff20b9433586432032162c2d08961116225ec0e88cc505720da437886ed0dd237c44bf852d0a5e085406c80449a2b106471e42158a5e1c5c30d80a9042a0cbc144830505d647cc2fb42e5890e250c07682e50c8234544bd854d06d211ac4b9914b0de61c4c22f844312e9345675a89430c3203b40e882b90de21ba4787897d0b1e37c44bf80171dd2260468a8bd512f2134c4bb4f0f81da250c293897f21aa0da40a7840e9d6b184c32b4eb1928603b40e8858f05721bc43748df117ce25fa172c9430c36184c30c86370c8a092c2cd897b05ca03640e8858b0a2a03b43fd87f9198a0ae41b486f10dd237c44bf852d0a5e01160188045081d0b9617282e705062e0a755ce811c6a04746934ea9893e19225e3c623178d3a9e80682c0842b1b4c38b8215065a079478d4e738da6085a736c2a90f45396e01f83710d8e01fa62ac6250d36194c37486f518a939562e881d30efa1bb462ad1610a7517f628a85fd18aa171271fcbdb0c322f8271dc71d241d38a631291748cdb1334312866c9c4f03bc4c342e385c616026f4ca0113ae375e18591369b7b0d242e44745882a1d126d7c15f03251fce09187f29b3b0a947544d998ad2224a6b7c37f0a992f2620f8bc89a6301347e0838c9a4b01ec3138e27047638fa690cb7f1fa134565f390930bf6005c28783411fe930d62d08f308f570c1c18b8a84824b049413e90610f552ffe20e8bfe85ef16dc61a82f69a032dfc1d54ceb8616289a66dc4d31f7509c60178227045a0a041384cc583a2)) (q (ReplayFast.packedGroup 6 0x27470c45238a464292086c2d902192ee6226919284b7195412e83f904b503f602a80fc908f02144234b778992336a3d9c4310f65298e1338d1491fb165c5dc471584ee1c522bec0c311f905a60b18b76801305a4004436786ce15f20cbc163032d279e53189e69c33028c70c4e6b8c1e39aa87cc659002143d65ad84cd163943ae58b84cd16a92d064d084cd130d2c1e5bf8b0704422d02583c221160d433686684cd2335437e8ad8b0a960f2c1c58750db871e3c42806ca11099a27ca645c8a507cd215e30e861119164032407c80f10ad391655584cd15192cfe59f84d31c8942a655884cd152505be212816e9b37366c8548ab4a1af173c5af50d59482173c4aa45eb8bd617e2184c3090a1d43260d981d88fdf1fbc2c04b7f96fe4324265899aa14b0de42a44047808e012c0ac50a38156025a84ac51f194e0d5c87440df81be477a7ebc0af03552aa65be850e84a317cc2fd8251155210ac8488bb1049e2f9a554c29b0816479c55442518bf60a6c2f9889920a617ac7eb83790cae0944908508386162742831cbbd0a9107d631c85ed03ea1602240c4810be537b66f68047114a10225e9c61b20c515362a6837917a5418e89d854aa0bf13445ac5055984617ea191c27705a9094689783230bf6102c128906c994332845c141c38386171a807c0992221339617f8ce4a0072dcc2fd43e386fa0f8a7edd1650f813f262f285f29f7b162c2fd4fa5871236c27cfc4e709de05f42634e379c9204746aa42e39c6e11ba13dc88b0b16142c4bc851284f318e413c827b05c5223e34a888f0e05390e08b8e429ef3174462646b98996111435c914a959f2b6426984db159d3b4e18184b885f3040c154831705f23112441c10311050be637c881714ea133c76982f89deb040c26d88169da704bc4114eaf97ea2b8a2c1c1bb0b052fc60468bf08f573abc3d58a229d5f0c1c1858a429d1b17447574e7f8b1e3c3a60cc2b31bb61bc42c5870f183246aa73dc77b0dca3dea5f8cbf108de113c14e4e17815239fc73d81211c2d3a260e581cd13c539fe0548cfe853b0a740ab4c95860e063464a8826971303845c442b185623482735c6190c3a3f22643cc531d4d1dde0e68ca5051e1e1436c8776802b00546434e4b802a418a228c01508a1288600a8a2081ef005407b4979802a25e24f3c01513cd36f600a8dbc981b00546064bb7802a2eda3f7c0150fdd29a600a8a688ce300543384b6f802a2dba71ec015240d2ef600a8bbc9c33005487c437b802a0dea6e2c0151de936c600a8db09b5300548d44bd3802a2f4a681c0151f490fde00a83f6981f00546074b71802a2dc241fc015107d2e5600a8b94912300544484cb7802a3ef2058c015016100c600a8030995b34fc65e4c99894a4062649c2a510c225ea615c32d04360a2412c4c198ba63f324e1c1d10a2e0a8c8518e4a90db1cb465248698f9a314c65247e98df231123f0c30117cd1b9e183920c8d0737c437387848cf33e047bc84af1cd50fee71e8fda869300541a4433d84363062172c44b17a90aae33c8506853b49140ac411f86ee11b2053c015011a3f9414b829d110a055c64391eb07fa0fec638802b2489025e4e1810e802b324c00a408f869e0dc202fc443178d016e18090d6804b0aac3d140239a5a34741008d44802b00940478641002a169c047401580be00543f480a7012e016c15091b3051e047c0118d031c3204847464023812e46cc05382a1002a016c011833d193205341138cb71b52048417241f183e239fc68782031d11017e3418fb0802b00543f09081004a1f84251863d00bd213e8a682c287d30a8c841405f80be0fa2418c307246a3e8a25dc30304ad0c9628b8cc4814b11ac8ef4025995a009202ecc2b1d9500963f480a7014a12ec418832510da166c012830f201d0096012805d109e21a2436d05f1063169c25dced3014e029419287e900be0174012883110da0c3c25d86450c6a37144344ed39f6a0052615c5571da512ee02e805b09751fa67cf8c2b0fd13e7e2798014983f307c30c8bd49e6308346974c2ba006169c2518f308aff186c30886170c3a161489f857e84ff09fc6154ebf85520a944df4dcb9d7e19047614d35870e372a5eecd35056a181c5ee474f8b4a1d3a1ecc5170b260f626cac6511b291dde2c78f9e870718341c145258eee0b120d9c5250366152a385c70b1f993da61108b529b9f47b48fc4c8780ea373a502cf6920aa2812373c6e71d0d10ee643843a8b7713f42dd5073882644a2831c64d0c3e114622984510061418620c843c96d316945b447018a2605dc28543d98dd21c04386853d07b2080c2ae478180da1e022ddc413018a16ec60d4ea78a2e07447535055942a136c4fd504389a6134456b4ec1839a3b021a3c17f02e60d1c8364f39863e3ce280fc06f04c2432a5c6cb8d0431090e2e8828f039a090a80bc17d085240dc016912ea01b184430d85809fd707447f1c7cd0b1e437a7efc1d10c563c5a7ebd0530b2a093c2fd4b8588022e127e4cd210b113a9e2c7853c834b04bc0d2432f9d4e0cba7e3c643090e3caa7ddc6211f913eae24d90da9ed703bc7954b6986fe2da22ccc59916f53d9606186269b8f14543d141a5834a0cba669ccd30242371a191d16b06453cc602f83e920051e6e02785470f353cae7d58c469e470c1c17c4f1b83a2) (q (ReplayFast.packedGroup 6 0x1ae407788fe9beb326c1188876993737cc2f685951132326c0ea81f70c6a425264dca371be62b5c31685e515aa174c4ba8c07062e326a6f9cdf30a4f149c6e48659209d37ce2cd8df313ba41ac56881d115ae388453c907b111d37ce79d86350b36469c5688a3715ae277456a91ab12ea41d437590f3180d34ee0e5831b9d0e0c6c8bb4d2b8c4218944f14c679a763fb41e983bb1a352fde18589c8973b18dc1774aaf89aa1d723f4cd4d1dee082c79f4793910e1fa2396cdcf031a13d684189d3039625aa25fc59b0b050ace4c381cb13e1022600e8089081648748978df321b2103c6fa8b9d0a62327c1f690931fea4964633812f097e143c89883690be6174c84886390e5a092c77182b30ae60b2c32242b38f263dbc27a860505661bc437485930a811e4e29885d1037a34aa27ac53f0f2e1dec87a84f521e648e4557472d8c4217347e687930e1e1cb45fb8e7d0d3544c690e90911ef718d48d34f6f837a2b9a6a9c0f708e133ce6a98d59095e33ca648c5170b1e3bca240c48107cd1d3e64885f28dc3088474386e11ef517f6302874f0bf93c2e24484d5099a110c75891510f821f1c3a687292262310a643cc870f993ace2f883c085630ac47e84ccf8c4a333a741c1d3054a45ca605c567181537fe209875a997f0ecc8fe4435a12e41f423f8421086a32fa673c03900ce2d2c05e8e82847b0a3c11e4cd39bfe046e66981270236339a0acc15922c6055a00cc0191d6535967858d6504163dba70ed23d20d537666ec8d09023238728cdc05300b235428c9c90b127a0e5c492500792d6401c4d04e2f8c1e38ba8c7cefb08423c0a8bec05704d145e62ce8584a2eb196c2d94dcd875a302c6e64269835a09a4313517186063ec48b5c86b204d4026326902e97eb40245fa516382e248b2804d009188d41168228c1ca2bf10048fa4ded914a40f42034cb18c6e32c25deceef06fe168c4bf8b931bda2ef28adc5d5142921de31c88990b2a414c84a804f10ed455e311862513b54556500903d0a91450e83291429d1f3a3c219437986f20e2c6d4514f9b62102a847c639211d453626481348ecf30748f5836907da1d9a8a4c1d31c5145160e89148a27f0c0c435513b83a2412a813c4e70b653b8e0e8824a9cfb07340e8906e89ff07440e6894889eb13fc27b84f51cf113fe73e84ff1dc5328631b8ca105c13f6e0e681d111550e061c0808918e938be30c861d204d2e167ed8eb0892b1254314839709aa38ba3f8c6210fe10ff65c2824a83870ff40e150ff934e13344c6508fa11e03645a34a89a1fe2a22894ca15099a27da1ffca91099a2aba1fdc3ff07f51c86390808ea15f02ac05685ee9beb02246fa5045811a0c0c44280db02a937ce0448df287f710041fd4a899512132454549eda15e27b44f745898b120f7c2c04e8f9d1e0a62718d24708e1036e06d91de9c4700bc718425584aa490a1c6c5d12089022e045838c8347068c2894cad9076388c3bd4bf183de285a3a7c21b23d114ae0778cac838b14ac0e2436788560d9a08fc44d023d0e0e1c1874e89db18ac27649c386062fc20b7c27302dd240606289008a0718944e143418c56140a0d1c341034541ce05d9072a057110c3a246e3815e40aa19fc33f0dc6346a0e2c2ad038944768ea919505c129a61f08512834717dc2898701034629a221dc0bb087544660d787ab072e203a88acc2f1139350e9208ec69a5726942e689a08dc70cfc69582011a8508f611e86e3220139ee73d8df0a08b07347794d9983f636640d94fdda37228623cbc6210f2d38567ee8e14a08704746e050398a2e156a74ecf231ba23e8a6eec21b1c7d1b466ee830b0da138060c682aa9ba3086c0978e3e90c737444318cdc9acf359c74e81231c0133ae60585f284eb09d42fa43a991360ea40178cea97772eec81c5031a44a17d2296cc8f034d0ffe296827107fd3776558830714d533ae29685c2835f06bc18b8cea967f2cfc6ee41b183620c2c8ee4f318c42188c4894ef38c4241121d4c3a91922226c05781c28b8747dc2e145c9891e238a1ffc3ff0b913b0e88a84c2967f2cfc5a684d11671377659f8b588267134c0994d85895e36126e8cddd024604746e84eb3805a0e32431c86319e1160e2f28dc90b06374a6ccc1bb1b320e626c1cd831a4d048678081211c69360e77d83bf1dfd34f669e90311a3e081c7614d3d9de63cc47594d3b9a3e3b841df8edc993f01341c64ad99d960efc76641e18a8e07822b5c56b1a412b3e5678ad920862ba2385c70b1be116c669e8d910b62360a11cc2391a75066605e81988f9f138425683b309b1018e3e78063193e3552341c1cd0d05444e2cb8c6280c7018c1d98d4ea1db02bc876511189ce31e2742c6d30431342e6878e851a1541fe28584070e0241fa3c8c77d0f2231048938fcc92b7255c266895a88c3180c23050298a3a17548144b4583de2d1203bc077107e46c405850dfa1be456c2658b3ca21f0304033506f928a13344a54d6f83a241ba2d1c5a31add440e0f789d4a14b081c793508383a207344a05061844217547bd4e43a106285270cc0c51c851106220846c81d7465c88480e301d534561d5883786c211b213cc27704f11d163128836814f0c0c05340c7818e4182241c62b09050d9e30c8366832f03140cb4469817a1d1206fc46901bd0e0e2d2838299b7) (ReplayFast.packedGroup 6 0x14c404f8a8916860c1c31682a9038a387c791806f043a304c4f6881720ea074c37782910dd645bc415900509ee1bdc21284ab00aa1da446a84de838b08ac54480850a2a29d438b8c04813f021411585150802372409c90a9013e3a7443687048273100418b838b0ba6307c2e384cf0436404c55e8e1e810b021428a860102720c2c9068858827302141158662813f2d642668b1a811308ac1ff408591fe09c404f863702720214115851521ea42a40ea9128810b027c138863702721454118822b010a0de470e4085813e09c431b81390a2a08ac42e808510aa3914905854c810b09c431b8643070227141158515046241b413881db013e18dc09c8275243e2d940e280850112408c20584510dbe36c21c0ce05094909d611182748273190c28a82310456100409c8381003e1294702916908150e0629785bd206104e609c840117b636f430c8381002e2f52138c58b0b36169c2d0885d045614543288969108239148bb82a51b3a1bc461e83690dd20bc4652814704e125a6328896921d644a47f58d9d16360db457949698a2a0a3c4479201201a15344add0b7194923fe5a1822b1512145491b89ec828f21ac63a807b028e377412048918456210242ec515046239f46e784cd056521664df84cd137121565a984cd162908ae180886b045509c65ab84cd163108ae28a823104560c043f08657242a2c1c006422b93da14540e5830104621f8432b8b07184209c482c822b015e48423c7c5a50f1d0d1684283448a9b283c26689f08a2b215428a83010a99215628a87b7a05e114e046845300220a6c63d8e051c4a0bb4014912e88a70a6c84341398272114c5f04663944a1334515460194a2133453542f78a3219446f4860105ed145628a854d1f6219344f68fb10c9a2d0c54485a3861606922a6c86b16fd1456328830320de14542cd85a10a9a3fac5a04515860614545a088550ba641bc4b48e7d0f9a1bac3768fa70e2e43fc1858f17241e198c31584f7132115364d184cd1311145642a830312d214540e385a3094a2fea28ac30316fe457c42c85d320de194434a86f10e1e1edc8b386190a2a49542da854d07da47c23dbc30320de2e4c4458d970bf6418c144837f0f6e42344ad4859934a13344c54855860621548358b4090ab0c0c8378b7f12d243fc73e8855239a2574144821b025e17d471f859b10b1215642a906e90b341bc15286510b1639f47f58ddb135d215673e888e871718b418b865f0f8229d470f8dd121590de631b864d11323bbc28f838b06f2187c72581b3199121064e584cd13a1205e5bf90df151227b486690c316851fc631a86428f9f1684128470b9e5e40da36fc1391d8506960d280ed22961bac37690f30e2e30ac3dd41a5811a0c0c4428157030e069225cc30b011a12e438b86ed14ea452c7cc92608973483c3818187051212e47f2812f10a91b563118bdc88c31c4c230469784c2240211ec30b0479011e0d08301184e011c6724255989e011c12a914303bd12ce0778d950da9095612a81da840f3c5479982071b0d12c672989e887f300d425942f589aa410475842958e9a2f42142c35117fe45ec03f4225894607de7ee8df6832b123424488ce81ab1b0c84580d5026a061625384e682f710c42874131808e0762040d0d7135900a60168029005e192c326800b010206142548057032a004401b8e5f063e411c876921302f601c414c8329001a35247b681ad1c4640ec1188131050e22445b78b750b664284873841d052904c6118800d021217d411285470dbe12b40988bc8832b1934325801d005a00bc7ea8db10f9d061634b81f7050a17da040c3f1005e06142c582f509521934309860b0c9612c451883f91cbe0204088800d1faa19bc3d582f30b0a154c14d8195044225f2258c18504120a6217ac697217207da0c2c64d0c9600b40178817074e166c0fd84a9108228f45208a43147e17342ea8629021217c46148dc3053240dc0068201030a0bd43f8870b096228e2420c02f03f612a432581ef15d62bc462589e4902f16841d346fb9f1e452a220c103188a205c37d84cf0e322ea215bc51903a6188415b905b0dd60da422086088d7318b416091db202518e6151830f22a5149615181ef0a4a438a1a9d03b04b3147c2cb863521d2330c05782851fa23a5a0ebc6ed0e9a075a119c8411bad014602889dc8353173c641410b862e26ca028c1a914f20144568810b15a60c044a885a1146e393c7ff41d7856a181c85d41d5851e34ea0d4cad7021606a4152830b03aa3c5c32f81c70f821f2453a871d23d21c0c10d8289046612ec4ba41d580a22b440858ad30ba6175456a85210732086c8e681c722cd014656b82a503aa0c2c430810b15a62b5c0d481d506160a9428b862510b207442c78c870f9a3c5c4ae91cd111e1bbc6ed86f10dd6176c0ae82930e1a1824134901f06a601442ae41d594f207440ea810b15a61a5437886e90b1e37c45f38ad483ab042c56982ff10d225d2085c63914f227740ea8ad715a2042c14481d1111d042e6f985ed03ae0c0c04686570216096231cc59b24ba075e0ea8ad715a237cc4ba89dd03ae28dc83a86eb21e617946038ad483af075c53c85958b3638820ebc97513ba075456881d31d762b5a0eac59513ba326c31c851f10ba37d44ba854b03aa15240eb83690ec20de455f8e4b159a)))) (q (q (ReplayFast.packedGroup 6 0x20c780850101ce3bec1ab8fd107ba021c34286af0745039e23c84688107024474081391c6a057c04f805300f63bfc0598cfb1df6105410e80cb00923bb40cc910b203e3bac0e0808300e201b477e8e6301ce19c2041c07b01223a0467d8efb043a032c7768053027238d40af8eff082a02cc04f80490332442c80f8eeb038218740b48ef70d1e3c1c13f87b30286020a0ccc07b113a021c0db88a682d302447408cfb1df608740658eed1dfe105409c8e3502be027c029832b0afa1b040cc84f3201d04e603d80e32329027e048807b0c36184404c8c3b012e3aaa048c07b0c36184404e80991876349c0488097034e0482048c09d013602645ca8dab1a4e0ffc5f9868121ba09c2044c231047608d47568eeb036e089a043cd2707fe2fcc0b4407b9dfe027c77d8415010e36ac03d8f011a4e032474080cb1dda02441ff809d027209b400180891dee144c600408980a615f404441399dfe027c77d8415010e36ac03d8f011a4e032474086870d9621ca04fc09f1df2021c6d580cb013a0d5c7e883dd0579027e03d8f011a4e021c6d580c91d0204a477f850101963bb404883ff06d2027c67386870d96031c6ff8f071dfa0d7c32c88a90ace0faa043cd2700f63c0404c813903ba3be404a809d0122026c0438e81181e3bb4693807b1e020ffc77f8bf30e9219fc3438231047608d438f86cb1d5a3bac3cf8b9f1e0e16a42df83f51df9077604a809d0122026c0438e81181e3bb469383ff04561d24118823b046a3ab4775804f03ba151c53741398242049c09c422b9a4e01ec7808121024e37ac04c876e810f349c019807b1e020ffc136868121ba08aa03dc0871b5601ec77d8d271dfe10541ff80b308fa09c210ecdab1a4e00cc10e868d0455021e03d809107fe02cc06580c91a4e3bb4145809f1df2012419e889d00ce084c01a8f051bd60f84235808703c10cf677f807b1df610541ff80b31799027e6938efb07fe02cc01c809f00ce19fc343910b0d963bfc0648e8101963bb420a805907fe02cc61d8879087a3bf427983331cc601b40ae857d0d1e407c77b8f0706ca3baa145ce81067a349a04fcd270196305c776407b8122027461d809f00f605a66d580cb057901ee0488cfb00f6103a04fc3df0ad62232048ceff013a30ec781809109fa13e47408f01019a349c776809f1df629bc1ef8c0b075a39ac7e5409f9e06027c77e80990136027477f84fd1d022e546d5806b1a4e014c0668eed082e0ffc0b48231047608d47568eeb0d9a2e7c78385a904ce298c3af84d70bbe1d1a0b4c0990136027477f84fd1d022e546d58d27082e0ffc059847d0d4d027e77f84fd1d0203347768099013602745ca8dab1a4e105c1ff8355013e1a9c3468689218e1c7c35284d107e5027e77f83ff0166026c118823b046a3ab47758b9f0b5213ea048cf0301223bec0b48dab05163a04066809f09563bf204fcd27019a3bb404f8eff082e0ffc05984370e82227486e86a7046208d41c04291a31238d2145cd271dfe105c1ff80b3043a1d0c21b421d830e0ffc04c821c813f3c1c04f8eed1a4e033474083ff1dfe02643a98743043b442c148409f80d6016477f841707fe02cc13380c70e7e19d43c0816d013d05a60488efb00b23c0c1ff8eff019603247768e8102d23bf4038821d1e0e099c480421d9dfa0d540648e8101963bb469380591dfe3c0c1ff85d30516087477c428b807237fc3a187410b764714106872509c609841b98e7b07e9087677e807101923a040658eed00b23bfc1ff821d0d2e3baa10ec0490196026c44e824d173e07742a391f482d33bfc20b83ff016610f40648e811a4e016477f841707fe02cc39f828b02d102467818451043a3bf40488dab0517032c776826704c23c1c77580870d9a2272048cf031dfe105c1ff80910d1a1a4c88586cb0a2a3bb40668e811a4e2fcc29781231bd5024678184511a4e02441ff80b305163bb40668e810a9a37ac091882f17e50a2e14586a68a9b3bfc20b83ff01662dac297c3ff0132157c5f9421d9dfe105c1ff80990a5e1d0c3a0910b0e4a138c86e854d1dda032c0668dab1d02349c354821d17e5157e3b78eaa8a9b099c13082891a4e0af478383ff1dfe162c3e58ef900720d441fa8373041a39ea297c3ff1dfe02cc21b44519dfe3c0c20b84511b56032c0648eed0a2a349c0298e811dfe105c1ff80b30e7e05a60b4878109be3aaa0b4c0530e861cfc88581690006019a28ac3ff10ce3bfa228ceff1e06105c1ff80b300d6114471a805502da3eca228ceff1e06105c0598d2700a6114427bc78109bf038473144ab9a4e00cc7768eff07fe026c8398231046a22746048eea88a30ffc77f80b318350ffe77f809d07620ffc78083c707763be43d88efa87ff360c04e83ff17223be21ffceff07170f2c69343658b7e09fc1b2855f19190e063668eea867b3aac09187111bd50a465f982759d56048c09c4271806608ae059807e843b3aac09cc76f1bd5027e73180e11c69022639f8872810b02140448515013e08841478cd881130224448409f8112027c12540898a2a027c042822b027242a404481c5980e1c147f49176827314543738084813f021428a8231013e0714200813921d6148441e8c350b85071604f8085045614545448b4321be0c1c316828f19b20cf47f7409f8456021415d85150462) (ReplayFast.packedGroup 6 0x1ac77f80391e0a0244047841508263bec77e83dd0cb1024669380b505ad023e0b28009212e19d434c825f062a0aec18e8ef6807300cc00483d50005003e0048d2712be3bfa002ca9b0b1e2a62001cbf3016a1db2000c0991df23bfc0478039000a1e9c71a8001082a104c77d8efd07ba01e403e82bc800302cc781800500063c0400084791df610b40c84001800a003c77d800102ca026a007c0b31e0605dc77f8009009610b4693888b018202c412f880b013500060018f011dfe023c1d880090002003c33f910f1a4d003e83e9097073a003c08340059a4e3bfc74080b31e06000c780808f076200240488dab0286398c0ae827d000a035471a4091818a002404f40059a4e02cc78180031e023bfc04783b10012050c731815d04fa1b1436186c92216422c365826d000a04d42538fd3012102ce01c80b31c6a036404c91df1df102ce0018f0108ee02cc77f40bb96961a1c365875a816713e4004891c813302cc74080991dfd02ce6938eff00063c0428080c5011e0ec4004843f1695000e77f80b31a4e00240018ef91876257c6d5814f0cad000e7408003011238d2001c08f07b63bec20a919b1a4e0f8406283b1001230ec0af846908fe3c0c05d868517e6019c6d58003057a0f0410f825f0d7d02ee27384a702be00e435e8c3101b6398a059c08f07623bfc69380c1001205246d5809f80662d8204ccd27001205244af8daa811f023c01c87fb1e01023e01c84a4807f168483580170862444c848403980123bfc01c8f01007e027c48180991df6023c1ab8eff00723c0401f84f90f7e3c0a047cd271dfe00e4780803f01323bec77c82fd011e02560048b4b0d0e1b2c6ff8094813f0f4c693409b827a398a04cc0391e023bfc1dd803f0132014201fc0391e023bfc22a83b101360df477c82fd01663bec04c803f013e36aa059c0091a4e2d2c34386cb011e37fc77e88a50ace3c1c20c875a813f00e41be82fd1df20ec47808eff08aa002404f8efb1a4e2d2c34286b7011e127204fc37d1df20ec401c8f011dfe115400485450e5e1adc24e850102923a0201fc545007e1c8204dc03907c600e41be82fd01361bfc3078a73080d026e4529198813311d423c8f030e2238d2047c50109f23a047dc8f0280733bfc22a846b08ce3be404c8d270716002461d80c100722d2c34086870d5a1b2c047837106ea3bec1a6835107be3bf47828079114a1dfc29b8f071d5a15c42bb8a2081333bfc2358ef9071611540048d2700722d2c34086ad011e0dc477d8351012b196477e407b879600e45a583511c99002677f800900f601fe740814d007b30ec32b402796e217e2004c07b1d02002471a8d27023237ac61d814a801302540048d8300f63a048c48deb1b5605cc087802700fa00ec03f400980f63a048c48deb1b5603847318173021e033c01e8ef900120f6c04c8f008013200c32c8f0300123bf204cc1271a4d025644e803d1df2349c7768a6f009e151c89c81da81130364052407f817611f403f403d871636ac1b4803d081a01ec740807d017611f45fc403d9a4e36ac776803d0e4a349c7768dab011200f6346873b0e861a9c01e8e09046208d47568f071dd606d4366828104523bf42d483f481133bb46938053007e01ac03d8e81218e29bc109889d041a02246f580951df646240298e3502420f7c04c8a6318163c1a04cc10100a102566f5807b1d020d3c20a839f011e15141b9862f0a2e462429d813d1c6a1e24731816514c640e2044c07b1d0230ec09381191e0238d40448efb07be031c8c5802d01ca3f2c1d54089869e0dcc2988c4f2315021e8c58e3481071ac4096407d8832105c7838dc51e0501ee693818702463aac6f580d905163c0c03e807b232e043c070908f015a398c3d488a51df23bf425787eb1dfd01ee0c381291e02048c6f58eab010e022406c80a51df231bc03d9141081d01ee77d834f1cc602f422a807b1cb636aa03dc17f1dee02ac0a7808300f606d444e8249068d02260c38274810f061c0708eaa80fb061c0948f0105163c0c0918deb1d56036405e8c3b0c22186c0438dab0066022416c82ad1dee029477c8095231e428c26f80331e06058c05e82851dfa3bdc0198053010601ac113822f04623c1c03e8273230902560708e63050a3bf445286590b1208bc0414089830e048c6f58b631d55021e0c381231bd63aac04f8b6302f2398c0bf8ef701560ab403d808385e63baa03dc2270492093444e404b8096021c6d5404b81063c0c0258e811dfe13f420b83ff016610dc3a090dd00fe00cc693404b80f6027404c809b172a03346d58eed0112012c3468099013602745ca8dab1a4e00cc059807c8097012c6f58099013602745ca8dab1a4e01ec1ff910b17e604640638e348097026404d809d172a36ac6938033019a01ec308861d07fe3bfc04a8c3b01ba012c06481b714420d3415e81df03b214c42a382311df22e0436383728193033444e404b819a012c44e40c781c6462a04fceab01c6043a043ceff01063c0c20b807b0166032c0648d271dda3a040298087021a3bdc1958265032e13dc36040879dfe020c78180c91d0213f40658eed1a4e0ffc059809d1c6a3aac6d786c50d821b2488584350d96339c0438efb018e3be45bc85671e0d020e81180831a4d02461f78efa810702447408eff013a027c09c8e3502be)) (q (ReplayFast.packedGroup 6 0x116a06acb63226603aa067c6230c4a26e2064cc6b1979031e31584d508861224311904d00be1dd4355910d0cfa05840628723083209cc2f18484817b063c932922e8177235c05d85d30baa41a446940bb817a030446780bb11ad03062c988c7094609ea05dc5cd0c4202ec34e87c11d62232a05ec6551f6222ac1108fdb1cf502ee32a83011f622314455822106160bda05bc24b11a2235c2ea86290f221e2484e88ca816b07bc000403d91ae0aec2fd803d0c16191418b8a31022100f64658633057617ec14485f30ba600f4462833516e61a4463683170fd1027e28f8549172223f204dcbe507ce0d8c240407f93ea0dfc6348c8a80fb41ac4684049903a3572019c9ef0092009c5458033034a2612024c02715160c2c5884027804e2c2c4a88048804f2c4403e8027009101f65618593006626140e880852096470c587404980662614524807f05fe026c586921b013e2c2c2c789ef03a20a6c0248257016206ec2d38ac300fa3442058ce4f1d6d027e4f7809f161e24440588af88167178463682568163026c586851d14920a8c3128631243600cc4c2807f05fe040c16286f90f4611244358b02813f2da4524809b243636644888b0d1586164403285a11a65026e03f8033130a0a6c08940998b26312a03fc07f012318d42cd91a680ff01fc5858a4901221be43768d6f13dd02465458a4919c62c3203fc09100fe02562d08f7a812316848b3808f8c1a469a043c3a70cad01fe524888124360bbc000404980923264029c2ed009718dc62f40499492486c4408ffa806700cc0248a8b046227bc0258a491c42166c586917718a6433a025c0331616012c561859313de07342e882bb21c6312c3788b0f0dd212fc41d8b0c809727bc0198b0b0ba2012454580850b4e38840258a48806727bc0248a8b0462014c0248a8b12a229240198b0c80fb0194488405392a200ee31a905300760d4a025c6251821012614789ef0396223c588403d861e3fba01dcff30b4a414c44c851f070a0f6c864858480672be4319852502062442013c5a71c422a2c4f781d11c0a0a24447400f87ba40f2004c1cd128d000e45d81cb11a100060008e811876000c1748daa8003000477f84fd018a009c77e841d02c600245cd4001804e3bf400084131dfd00060078f01000237ac0048eff0a020fe4693400f9e06003c6c18f031dfe003c77d8009000237ac6938035017a019c34386cb004e3bf420d8438801f009c77e800919f63be477f80c5001e0ec469384e91695003e2168fd100022ee400784a4804f01240138e8100663c0c0b18eff007600ce0258efb004e3a0477f80c5000237ac32c803d0762398c69387f3094e2964019403b804e3a0406280091e0600ec029403d82fa00f2025c0271d02023c731815d00da01f40438eff00fe3be403c804b183a024412f80b103063bdc139826b1e0e16fc11140918766105402c9180811f30ec8e4407d9dfe009c74080c5001201f2043ceff004e3a040628009085201f6781803b02c6014e27e8192807701fc77c80090d8a442c5a58d26804f01fc77c803b00f200240258eff1a4e014c0608b4b0cfe021c0478efb084e229432c83df1e0a024471a80270162303400a815b02ea3c0c73181051dee105c18a8780804f012c004807900763bfc0478efb084e229432c83df012238d403f8ef91a4e2d2c88580ab1dfe349c06080530096009c77b816b249e01f41fb88a31dd5009e1438026812305cc88480910619023e004807f1df2349c5a586870d96030403f8cbf1df1021e0008deb019e0344043407f880a01260018daa8077000c6d584051df201fc0008deb1e0200ec73180d302ba049477f403b9dfe3c040018dab080a3be40008deb08ae010c01d8e35027e3a042808e18807700ec0248f0280773bfc0018dab1e02002427c813f1d02058c06281930d921b2c01d8752809312f46f74033885a19641d884f1006605f40c186c91cc63bdc36582f31dfe3bac64b843708323c1a01dc3bb170e3bea001c0011bd600ec0048d2700063bfc0048d2712be3be41d88d8307aa3c142cd903c801f003c1ab84f31dfe00046f580091a4e00d4060808f1fa210440248f0507aa2db2024ceff001e0d5c04786591dfa3f442168f0300e243947838411207a153c69380c1000237ac01a805309e61e6c0b78fb71dee1d0486e889d012a36ac0248e32812b00046f5843b0d5208c419d8e80811f3bfc69380c1000237ac01a84f30012012c1d883db00ce19fc34286871116425c35786cb011e10f420884190f5202c42f68f06811f3c0427980011bd600cc78185110fce05cc71a4033801206040bb8e351b5e3a02007c4f31dfe002477c8033001e056c6938b4b01821a14357808f082e3c0c28481931d01023e0048eff1a4e2d2c34386cb09e61d6a007c0331df213cc77f808f0a123c0c20b800f1a4d023e0198ef909e63bfc004804b1d0203146938b4b011e1a1477e86af00f2109c32c88a501620f7c04891091b5e38d2048c2790579023e5a590711bfd00f621684bd09e100ce77c8eff09e6002401940398cb2101a019cd271696025434383eb0d9637fc77e859d1149003e00480ba800300046d5814f007900060008e63028a00f2000c00f1d02349c01980b5000213cc004892b016d003e0078ef9000204f40cd81a11cc60a4469380b500a6) (q (ReplayFast.packedGroup 6 0x240c48585cf1d623e9c01e87ae832b00fc06b808483271df40e887d4831f126c24c80328307168469a417f80fe42320bec18d046505e6326870a82eb467c112409d827e456432692450c9604440169211015e02740b880110cce042480b917480ef0c0c03b416f809e07820b5c8830c0e461a0b4c62b08860c2c6eb867d02c321bc3e0853522c904964588061a46e23aa02dc0470b42016c46d803f14761f3c06b8a35222e38a417787e121a9016e0e587cf12a9011e4f18047147a018453f830105da40640b484870d2a1bcc394805b03b6309432b405b95de0a6c1a58cef00b6061c7578ada80c32bbc185920d034a25ea023caef062e011c53f81250dd61a540e380610df229d43dd821b05ba0582030c1250dd61a540e3804714fe2bbc18b862d054a0b040f281cb021625ec575829b0b360182092caef062e1bdc02888271209011e57783170c5a011c152862510ca049432f8bed084a24140b5865302de1bac37686f721e61c5c16182c11f4648cc381920f02ca06b413182370b563d920b7c125120a2bbc5f68fcf158a014426d82f915b505ae18b862d054a1c7437a867b109e483a092caef0f821f243768a750e3a1a547d18703038e20c40924169838e3884176859b039625ec14d911505b90586744897a824b086c14484bb12f5011e577804714fe0c2c6498aef008e168c53f4047824a0bfc32b864d15b61324571808d008d04964bd8125147a05843f08aec82c30714577412592f60bb40ed81cb0249057e14d8e04807700ec181886b140a45c2058cad91a2d00ee01d85a1141e05a4508894b194a1e1436c8dcf0b4e27842c580b113a20a3c0af40b182d200ec2d385a113c2283c508894b02c202c4632416182c20a240b4803b0b42076c50881e503de26fc176889c82c300ec2d08a0f02d228444a58ca50f0a1b646e785a713c2162c0afc21901630194467403b807605a4508894b142a18a40b08bb103ce02c44e89183051e0e642e98e431fdd02c601d81611762148400f81691c42078c4df80b113c228440f7815f002505860b08169142202c44f08a0f0b1a00ec00b808513f633ac1cb8f9305ca28120b0c169142202c44f08a0f0b1a145c4a585d11b9e3bca058c1691422252c058813b010a05845078dcf0ba23242058c03b16d205a450889bf03de283c6e781db0b1e02c20b4c03b0173166c7e4403b849602e4508816b02d2188401d8a0e82d7252c110859b0c6a19142e782ed13a205ac5079053038e08f450a416b9296166c31a864505da274414781cd0d061b842c985d3201627820b4c0b91422166c0b480330d1600ec4f08013141e373c0ed80650b26348a0b4cebf137e092c05c8a11129608844fd84430c6600ec50785190e6e1c1470f8a148173153c125894b02d227842c880b90b4208840b5924d0e9e27ec1cb8f25186a08b20b5c24b0a3a252c2e780850066188c8ad8bb28173092c05c8a0e82d3092c0b08a0f1b9e163c82581678a7202120b0c81f1779057e2c880651a65056e31785911c1902e64a582210a62373c2c7915b1cf5010e0e985190b9e0a941108695174e45cc37886eb00860bc438790f304823a1c2db85b90f7602e4139841f02ce434a0a6c86305a2359a0a1cb8d0d2904ee31b8ba2827337ec3208e0e826b35043208d4a824b30947d6412183a20a3c72a8e848183165c335889911fa0f6c1ab825916f502ee01980850a5501fe2d0807e816f1bb46b7407d9a7e117a01ec62500250096692893a8027235c03e8025119202ec463836d0a62232c00991b50c56030401e859b11a60e5c05b83d90c961d4402088cd1f620fea01ec03d0be617ec46185d305123884462830b1fdd02ee3ec85a7002646744bc8df680fb14e403e88c681371794293407d80fa1ed404d824b01ae234405d916b0cad035e2d089e68137192c03e87b51196235c7d688c51f6222ac147875c80fb1f6401f88d1093e144c060866b030e234c05b864b17ce068c46288751f6222aa012c8d1007e004e04288c91c36233c46587b5032a110c03e85a701362344009829508b5004e2d383b1088618ac3eb87d306d60dbc8058bd10ba61d3475882f522a220943e187c701ae1ccc3948f110a0a105406284390e86429c009813b0a36009204dc8cb17a21d34824836918d2026a03ec8c91196021446788c7094a0f443e38eb10ba619ac469849506da01f208ccb9d1f6904362cb87f0820f31d42258bef02862f82075c5d520521f147e140a19a0e045c674409fa446152a01fc0a10a26143c44580eb0b424674835803f0a46424c218863f1fa217bc65390531132027c82e82cb0f9e2e4c71c835a820b088411e40cd8a3a06a2050c5a1020e1524075906b0bf6041406680a112f2142a082d079002210ac71c40cd8b4214242fd80cd20d6041432b8aa9049e2d92083c5a1020a184c30686450bf6424c32b824f184504162d08bfb0bf6033428491670c262aa48358fb116c904063148fee81d7039c08280eb0c962df4290923f1fe903ae0738521247e2f9c32580eb04a6032c3ed40eb81ce148491f864b01d604141508b73020104165f3852104a2091c2f885c48203143c290897f007d03ae20584010611039e2d085fa81cb42946a6405d84060172071d0b30f8a122a06ecec1135a072c50d40039fb6000a06dc22921ee34e206cc6090a66) (ReplayFast.packedGroup 6 0x91e88189b484870c5c4f4400d801a178a063c00d018d03f600680fc848300343c6423f801a3a5211ec00d190908ee0069020846f00343344235801a1a7a117c00d219508b613b82e084570d2c1f882e8816722040594161862e0aa4310862d0886135489b848902c213b2114c6911411089e2e88c54844b259c89a899a84470084163421f9cba35e210ec499032d086e24f80208407124c24d8b1e83c30ae432881e10de1079e34d81e18dd201b204dc09b15c214e458481e1169200fc5848a0d010a2c9c61f892c8137080c04d8a0d125a079c10d8b0901de2c9c2219053038e22641b4807c8437080c04d85970ec1026e5a482030b260ec404d8a0d1e1e2d3a05bc1ef0b2202dc0e88e728407080c5a48a0d03a2283410d899f04062d245a685910d2a1bc43748df123862d3a10dc20316922d3465287850dea45dc5064135826a351a101c92d00ca16845a6859107622c9c8aa87e483af03bc0eb41e7925a124c59341e1941a074422a889703c219440428179125a46fc8d28ae083c30744593852b125907762c9913a83871e545fe40719ebe154c7a7406f87da47aa036c58f20a101a61ca839b00a100de80a8702801b00dc006806880d703bc019406980e201a4036806f00d62fa41858a750e2e0cb4907828f100a06343e8406b80da01bc035880880e301a43fb806d00de480c406406ba40620b2034c08d00d201ac0388ba11f6101a6046806900d601bc5cc8fb080d3078489f808d00d6325c0e186370c6a0c7c11f88a50bc2079c0ee8def00d1070e89f8c9704062f140f38baf0d46070c325826e83cf078489f808d00da01ac6d28da703ce368a101d13f23863cba034c20300d201ac0f38dbb08fe3682101c06b1b6e36d46cf847f10fe2224269887a83cf196c034889f09a222520f0d13f09cd01a6424830b11110036006806883bb36b46df85571b71070e7978ff9206901a601b806882f3128c0e1406982f2128c03481c38a2637dc380819f0b4e32da0bcc1e702f2203440887f500d600fc410866b047e145c2c6824282f3079c0ee81e102f2080c03680710ffe34dc0e1870901da1c9c5d28801176a133c285420380da01bc90141e7890e127c0f381791029079e036807100de079c4068811103200fc410836d096e206c416862b17d20bec8f28707099e174c3878c1f172e092a0f3c1dd03c303bc0e141dd80d601bc3e88d370e0e0bc4120803f0fd905e6036806f24061ff201bc30103ba0036038806f23863ec43268beb001a00dc7fc817883bb195c0378beb224600320e1cbd91a6d06ee2668c3e834f15a48f940d9815e070a04cce151bb101768c6825c809343440ef4031987200c2022c05d0091010e28b858f071900a61ee87be804b33341028cca8043406401480250042004c18081a117be195a014c0290042004c0ee803a80433fc40104025848a2f8c2864021813201140dd8301034e00844429009011a0d0c14e8c4f1fc9008602281a7203200a418080d50fc202640428625004207840f382a50d2a1bac37990f30e2634dc0218443004a22e445688bb117e122431980d91bb5009634a86eb1f4e3de44728025125d010e48988b3122e1f8c02141e7808a069c80c802901320c0406a802101de009c0eec49103b907860e581d11c4e000a010c1db0042379463f8dc10ff611dc6f3842d03c20d841af8f9e83c310b4454859f1f7d026602281bb034e02640f0802901da00840f1c4331f5907867d8808d1fca30741a18c7c8043072c0e891ed0042261a0d3c1dd0f1e1fea04ccbfd17261f3c6274045808a3ebc2374045a03200a418080d5034e1f8429c80ed03c218cc15181dd0132001c02381030922100c573902f056e076c02240998926123c49780991265078629c8029203207740f084930b9107860038491147507761808fa8834f195c30a8fe0805319ac7d680290c163fca0c7c18f15ca125c5634009834e00244fe41a783a2069a014d0191f5a00a42d68051075613641dd84e0838b313c5fe41c19d9e080c6ac41bb8c8e182c7d641b789220d020dacb3506162a620d6cb9d198d06a60149210834f072c4c941a386d241fa0ccc2a322de0c3c7fb82010d71065e1b684b282bb194c3cb86f522c1049607786d4823f18d4812406792b64402030c2ed07e100f6003803d00c2166c45e8fdb116a14c40ed859b00ce3734605888d0bee10cc5544067872e319c3208eca80c3001c01e88b500c222f4675858d072e14c40e881db1dbd018601e80070c6a026c66388bf116617341b68fdb0b26367201ec03d093e047c28584cf1f621ce48f5403d8a620c0c435808d183a0064698829c803f074415c8cc508c21bca003c03d1212019c02385210c96168400f800712a2236c2c181fd120e07bc8018000800f23ac01e890900ce011c485876b038e001c00980611215019e03388eb007a1f8448440678652242c0098125032a242c1188007802600f448487df054a0c2c4478695239a257437782890de21bac10d826102ba030c36b8fa71ba6241c3148c150cc2174c2ed87810bea189c134867f0b16001c0338216832b074400941058b9e041201ec03d0ba6242c2ea9069120d00f601e80471216065447580511fbe004a0cac195007a011c00981d1054a30648939172832b00f40238519116206a4009403d80a21f3c4588195007e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc09980910b363884542818f007e011c0c180e301720144541862b09aa17343b187c30cba3ec42e989610bea0a2418d418f8b3601bc225813300a200fc02380e3012238845428a7b099206ca0c1c1c720a6060a099c2a501c601bc02d803f008e1f3400381d10de21bcc376818d0e1e1ca438b920f220e2bcc144859b0cd602e42fa8051090e2bd42e9887d0b9a14648b985b501360da41f6923b10d5038e048805b15ca00ec01f86910b36011c57482ed00a2074453e862b018f223c84d8f1680df01bc019803b031e00fc02380850cd6001c24380b901de2b9c2e6824880df063c01f804700de27a456580b915ea001c05ec5cd0cd901be0c7803f01c60214048806f1582134c2ca8047002e455c05c866b1592001c24385cd18b901be0c7803f008e038c042809100de217c2ca8a7b017219ac56f8007090e173405e406f8476031c0c7866b000e121c077806f026508ee0c7803f008e038c8ab808513be08ec12784d30d3a1dcc4148006849f173405c824a84770244127818e818f063c01f80e30122021411d89db1286277c063824f8b2a2722063c4d3008e174415d87650ee620a4063423b808e08ec4b9824d8ba2074c626423b808e001c077849704563cac4bb422b8ba245220c7c00700b6038c56e8ac713ca063c7b540e3a13e0244071800705da016c5798ae513ca2b1c540821581de0852071c03f01c5031e063805081c7011c042805b01c61a444f240e3812218dc02d86910c8a162c43580e3060625f2048c09103cf33bc7d68acf204d06ce310859b01722a0c2e6912a8307074402340918122060a05ec18d0c421a743c387a518ba1c5c3b983130622105c05e823a8307016c5728a3f15e6014419b80068167008424f800700a230fc565405b83060944127854f0606016c0f380b30baa492c25c824a8167093c128805b03ce00fc023858f030618a40d980b303a244ec78b8a8283cf0c0c14d82ed045502ce01f8d2b008e0c0c12585cd03ce02cc14d822b84560d120f3c03f1a560bb4059cbf70f79016e2a7824f060602cc02d81e7136d016e12881b304ae2904126805a84af153c12783030166079e0f784a91f61060e0c189e90c4a094457a81b30b9a079a128c64b1f62093e01f81b3008e010c4a181b3008e093c02189810c52074412890c51e2d09460e8888f1301093e01f8047049e250c0d98042849f093c01f804703b607440f1424f8366258401f8043008d0766010811919de026a08cc4cb0992046456541b383b206cc89f809b099613245658ae9093e02348e18b8e836707644c081b313d10766128824f03b2250c4db825700c240ba12bc24f03b2250c4e4803f008e2fdc12b85d504b3470c12542578b1e18a4100c651182a32b47f787c304021cd481c4251807e193c02380510a2e0c5c154862903de163c08586b90df21bf4736870d08f61572127c03f008e0a94328806d03a23d720ecc1b3007e011c0ec832917ee019a0ecc03f008e32943bd86e5007e011c4e490610fc2092a0d9c03f10d2011a0d6d1ff0f09060e01f804682ff04144f4412b835a3aa208cc49f15d1039e7f48b6680ff1294010403f80fe00fa06bc085187e009a01fc0d7007e0944010408f810a333a01fc03f01ce1f3c2d0808f0e2a06cc43b889920a60e140ec408f807e1f3c04788771132147c095408f8b4200fc31b87cf17a6039c836808f1726043c5eb82ea811f039c3e7921d02fd00fe2d0803f011e152201fc5a1007e0dfc1c3811882ff16843b5909082b718bc815412b874a18d40868b9122f1016e02d89b681f727fc59c815b1536168c07d8b31132a27fc0e9815b1536076c0958e5502421c5c0bf805100ca24820bfc15b15360a3c2d38ed112420bbc883915d165504ae07d8b31132a056c54d828f0b260144490812b0e2e0cc40c39107233a2caa095c9ff01f62cc44ca86ed1ade295c8ae813b010a1d9207dc92102b62a6c4ca828f007e2cac59c818d220e1c64359807f00a2126c0328fab025603b407d8183094a423418f830b19a5056e0ad8b31007e2cac12787cf02fd056e0ad802104b22bf4250825684b3115412c8085004212940af817f8fc205fa12cc15b0042128c12bc59300a1056e3f089ff166e056c0bf87cf22762cc20bfcb3702fe27fc31287dd1329056e4ff815b039607444ca87cf1661056e0bf89ff1bb62cc40ad824f899233bc59142279972085a0bfc2a513fd056e01f8b2a82330bbc88b40e383a6089a00bc017151a095c12c40179526046401980e3049e2a3c00b8a910a3a2a4c2e090b30f861cd403f8a7702b62a1a071c4d5150d005e00b8a25023205fa00bc76b038e093c54780170b2201fc53b401784b22a342d082bb02322a4c019824f151e393c0f78a8709aa038c78f8a9116d2005a12cc259152217341278a8f1fc6272a12ec7850dea1a5212cc24f151e470c4b18ca50f0a1bd48bb89ca84af07444e5411991da04642d38a7700ca00fc546824f151e163c54391bd072e37b4129c21f1aa1046612981192101094e54388ed007e2a341278a8f0b1e29dc67580650fc9093e12788ed0c6a272c8408a7701722a4401f8a8d00ca164c0e88df10f0a1b6410c81138512044a127ca93139600cc2cd8253049e1a52129c9cb038e414c78d4251807e1292127c6ed17a22a1a126c58f227509268008607178d) (ReplayFast.packedGroup 6 0x44fc013407fa33e01be00280fb1532074403f8027012a161c37c806f002e127c17e8369064901be0e88a9f021601ba04ac0ed174a005c07788ee80ff03ec54c81d100fe005c24f809501da11cc1b4825d1d4d025654c800500fe005c24f84a701f6068c192407f81f60744222850300df289c31b88ef043a420400340618c423a32029c2eb0ede043c2278470804f00fc03780611546018403788f1004e001c03280531452273c17780b70d222a92037c06f0042127c03f406380c6001a03fc027007e008418080531f5a0fc432083a700fe2eb40d48a3106721edc12a8e8e80ff00fc0298027000e393c2c984a9168a297a037c02700fe00fc7d6861500de2efc0468ce480df076c180865703c6026c27384ff1b9e40fc2d94053813e018401389cf000e23c404a8aa10936014c059801680a7009c003806111e20254550849b00de014c0308027000e23c40328aa50b222a541cb80c90c82087c0138cea819335e46c783ab001e20da04ac061004e001c478806500a62a9404a849f152a124c1cb8d79111a282a04ac061004e001c47889cf002e1264059406f80c2009c00388f100ca014c55289cf00de2a846588017152a03bc1cb8cd11f820eac6a8406f80c2009c00388f100ca026c27990f109ce3562029c061012a009c03089cf000e02e455385931e1d009e01f8027094642ac01384a30042457417740278136014c01389f90076004c19b89bc804f038c01084a100a601bc04d802714ba294c4708a471e1608ac2e98bab12b1009e0718021094201bc04d802712362c7c57b822b02be263a013c02722da135406b40278c5a0214010848701ce009c49381030191039e0b08337121d038e029809b00c22a545508a29066e23c2029c06101c6014c47840e380c2038c0298a9481c701840298aa1139e06ec09d801680df01845518b210042128c2508929160a021461f8a0680c3038c037806081c7038c04d806f065226f4073915d0026001c2c98065061603ac4a491c31f62092c1d381110b3640b4728832081d7016c33b920081cf01bc04d80e7049603ac4a484ff020903ae037803b01360c0c1858657011a139c4fc8a05155e3224144908681cf01bc32580b91412039c7d8894881cf026c185806681c7026c07580e701c601bc12540e3a386038a075c0eb00de2822075c79d0d21038e03780e31291039e2c780ea81c70aec3bb806f06520bbc114406f81c601ba047c45501de023a037c10d03a2039c037818d24a2026a089c2a3061e1bba037c06f02262c7c01f8113167a074408980e701761284003803f02262cf408c85931f620fc432083a680df044c08c803f01ce01bc59e8b1f028e18dc0e880bb17463ec400382030b59051e089806f163e00fc59e809b01ce297408181d1105501be04d811309ce0ca408c830301ce0634037814714a60a8c18786390dde03b40e3808d02ff05647f241478606124426a8caf0cad01be04d811309ce039c31b810d028e3fcc003911b00ca01bc7238d8c828f046407386370606195c5d185ad0267126c00341198226026c194899b044a08cc4c741138226263c04d81130232256418782a301ce1104622849f0df2221c4c14119807e044c0738637133a42040ed800700ca13fc8e0806f1a3e127c4c141138606043408980070232195c2cd8593074d0466073810d000e470c18186570b260fc41d386410b5a124c5928e7f01f5044e8ae83291f62175c18f811081cf026c0739237116d043601f80e3133a039e2d1809a81c7072c147888f0135031e1b68006816701bc04ac03f1545024618382aa80fb075c3b9406f83a2065a030c03f140d016e0e6922080a31b3c35d8235047a015c15f4047878e001e0378091008e008424f800700a23eb418081a119de182c1f880610846190406a84030206045c51c8fc71469011e02d80470166166c028862b0122060c0634047908a0244152805b0c6a02cc0378007012a060c34a86f10de60bc438980e3198e014453b91bd0c5632f40778fc7088601f453d83690c9a0de47d8804712c211640a38a8281c7166c02d4095800e0244152805b0c6a1eac04a831f1446011c071858b05de060c7878ec71506470c0ed40e380de331c028879314ed016e02d8a810166024402d830b01c606944be40e381660c2c90680908167016c57986350b360244071806f234e076405940e380b6038c3488af281c7016c579805105da02440718a850b36011c0e8805100de001c31b8cc70c8646ec56580ef088614ac15c807d02321bc41b4809b05e219347d8898103aa051c57a40e380de001c31b809120a6165c44c810d038e331c1b48487159603bc221807c812327a4028805b13ca01bc0488ca913b5024607184430c4602444db862d0962272400388d50df219ec53a8e6d0f923e8c2fe8fc30b5e092a071c091136e090c00382a91dea33bc4ef40918122272404fc0611f59024602d89e502260144315832900b6279431a881317ee1d747f784cf09b6174c4ef864d0cae471c18189430122414c2cb851f1132027c5e9835b0fdd024602d89e51d1205fc1fe406f81c601bc0f389c900a2001c0c6823313d201be048805b026601bc54082ed01ce193459f911081cf016c03781331f5a2a02037c09100de0184037864d0c9604cc01f8047030618940718a8314f61a542e680e680df)) (q (ReplayFast.packedGroup 6 0x2adc68f8d1704521904691412d8a720894032812d0d621ad4376871b04ba44f4010920513b109768a58952849f00fc5aa8229004224d401f8b5500762ac40328121134e3c3c8e18b5a845f40f468a4225844a24940dd8934844b07740998b2e843f0194685421d851238120e0c251067d05b6527913b137104c67648d17047a3b3200fc0c7003d045e314862b01f5015613f805504ae0a6a02ac0551af504260c282fd038101566ba84af19ed008601080551f590356114883880ab0ca402a408799a2090c6fc406b80d600ea02ace2102621954305864501aa063c01084a3030a021c1d385b308060bf402a8423022e0ebc7e08109002244b427541098caa44bc05684270bb2298202ac18f0042128c0c285b302da015419c83430222004414c826507da4264337842108fe08bc863826904c60d342a8921108560422098c2791c42182c322819d071e063c32a802119f619bc1f684eb00224194518833908a604c491841a997263f141bd416184d640f418e40878042128418083311c420cac04380ad007e1edc32b81db035228c47474105840608746bb409f813e08ec11282571ad1027e19a8d7304ba35f2043c02109420cac31f83311c420c84243808718b204140b0809f0436097411e821e84373e241278d8a813f0084250832106623884195863f010e316404f41619ae63dfc121809f1ee904160438c5900421284195863f06623884190810502c208ec12b809f1ad105866b6820b0422084c7868ed7220a3cb2082c02109420c84198832b010e316431f8e21040608741128d77013f19640ce809f026e0ac43df83ab015e039c04d8161248e04120cec3a7095a0894270408786560cc47108c49033a0084250863f0642086c16e8185010e09c42bf8279020a18642c28e571976491c04d427984f20e9a138c21b05ba061401084a106620c8432c809b064204f4718409b84e209d404d82a104060a6e14d8cf885433ddc2578e68813708ec112809a84eb09d411d82251ae109d66c482031ef909c613f8679047a0a82043c21b0042128418083311c42021c01f827504e10b76190821b05ba041a19ac23d04863dd2198c0210c820cae1f88fac86430c04010865706420ca632083f086430c0432b8021094238841d382790cb22e448768010863b354417fc26b05fe3d4218ac1d10a55020e07781d701050c4e8eb91de862300042d381e50fd10bf617e91e112690bf626d82fc861b01946a843099a9a3b1c1068f2685ff08ec7a542fd89a6247217dc4d109a6280a17ccf871f2e09046c4428580ea0a1217bc06504310bc632c80e685db00442149210834343e463940d98342179c06c40378eba00dc26784db025e038a172c53900c90b76086813d033a038c0d182d718190b660c28f58834304340d08f9f0342039e08680e685af02ac80d42c78342102a161cd0b1a120944683408b8cb20d5c04542c184f633cc1218f4f1cca12bc7a442bf81f6136c82f426b84d608dc12b8d5484d709ac6ad42b7856e353c1218f40856f097411e8d508557186c3088581085e0f5a154c1a1080d0a867388f9b095e3e5214eccd71c2208dc703429b9b0212bc6c4429583c63542148cf431aaa093c7a5428b8e3a441a143cb5f135648dc55a428580f2068a140cd0d0ecd09ee13d8f5284ff364c6c28cfc84fb09f474f8ea5046e342213ec27d0486095c687427d9a0e08ec75140a18476095c050427b9eb212bc733427989b2095c270415d8c4205720b5c49109aa0c3c0b54275846608a407d803f16a22d7419b893684e704342374271846608a4536426f843604aa136c13d01c509ae1218f5a84d30ec41ce426387620e82003c391000d09861c9800684bb0ecc0034257877a001a128c3bb000d093e1dc800684870efc00342418786001a11ec3cb000d08ee1ea8006846f0f140034235879a001a032c065000d08ce2c880068453164c00342258792001a10ec3b7000d080e1e7800683e3126400341e7876a001a0f1c3d3000d0776249800683b30e5c00341bb891e001a0d9c4a72069009e2618026835b131401341a3898e009a0d0c401004d065e2728026831f193401340d78606035a0c1c6311ff9059e244816680530d5c0144169891205a20b3c4cd1709058630b885681a3372c7658ddf1c5639d4767842101a211fc120415f93aa2acc7878ab882ab3a443208ea080db366c4b78ab9035a01b20a3c01700c22512012c1f110c60094091811719be08146704025804a084482140b183b6001c3fc8dd5000602c2024cfc5009104ee1f88fb08233471c013410d8896009a085cb5f135a2adc0ea8a1a820f2fbc01341059aa6187a045c40b0116101a075c6151c5d039e260802681c7208c01340d78c9631c48328154819316b47d84037806e48e205bc5630ada187a059c953138e27643bb8a1e813f10bc158409b99ea12bc6b5407f90b60f94003404f809e00648a7406f846e1caa002c03f00de01fc4e6800501f62a64021913b12ca470c54e407f807e2a644e681d100de02e42cd8a9d11de026c54b812b00fe005c10e8006813717340e884f303ba023c0038539002d01be01f8a991096026c003859300dd026e0bc816680df2734328803f153201bc01381d1013501be26484cb152e005c24f866b00dd026e01f8a99054a36746ed836906da2a740838016812b) (q (ReplayFast.packedGroup 6 0x84143406d804201b20afc02102bd02ce01080b286b70084396435580424462123c021048d0d4e01086e286a300847094031804200c20acc02102b106d601081b4869f00845ce434d80423c821a5c02116c90d1e0108dcc868b0084803434380423c4a1a0c02121050cf601091688673008436841af804206ba19ac0211b350cc601091d28657008442143298042203a14fc021053d0c9e01084f4836300840d8432180423fd218fc02124390c76010906c860300847f342ff8042469a17ac021191d0bce010905685e300843cc42ef80421b72173c02120390b960108aac85bb008455a42d980422ae2150c02110a1005e0108016853b0084426429b80420c7a14cc02115550a4601088f484ff0084479427b804223e2138c02111f509ae01089d484cb00844e942638042276212ec02111ed08e60108ab2846b008446c421f804226d210ec021145908460108940841700844b54205804222ba101c02112d9070e0108a32836f008455b411d80422aea048c03f171634746a2820f0b4e362a02fc00b1f62008408e80910b4e04e4836921d007e080c24384a309421dbc277922d010a070c0db81bd125e00cc48e88b90ba2017a101c66b143106de01084a3094248b40e180930409047610e80911de2169c1058f34812308740058139006a06dc101809105a6390408e814b1d15080e010803505de169c0058139006a0b2c101821101be15cc83b42118b4e239c1f342059c5a047473c420384ee080a0dbc5a7001604e401a8e0504ee06dc101c32303f2037c8a384a107d506de01a81391c0a024416781f30f421cf42cc8303028a284c0018e611daa0bcc75c417397e2270209cc1390b4e38440b9803f19ae08440ed8de282e72f047d8416f966a134c594413982de384409c81731c0e090466b417382e640f40b7859b1c2105ce0b78e110272380c11a8cd682df05bc2c5817302ff0d5c87285f282e7162c14e416f9c06080c66b416d80420bba079c18f007e3ec44c34073807e292c2e885cd12ae470c5274043890e13cc042803f0cd6292c526858f008605b48e18956800b01cc009800502de00840398173000a03cc00b830b1ecd03ce0108013002e06342798085090e2f0c71d8778800b004c0b9807309e6021424b817f036e03cc0c385070ef21c74010920f000905fe0108073006a0244009849709e602140bf8641061600145e782f483730084296417f8c6e3fcc0098497002601946c34165804205920b9c30500e613cc0428013036e008400984f3010a00144f584971c0105be24889ea82cb08a401f89d2820f008400240f380420d0474c818d0009034e0c780a5828a195a049c0931f423c62049c205195501ce01d80910c6e4204009807300ca00fc4f884e11f6245140ed8d1c80e7024c0108013007e01942708fb103b634747de921d20da08a41198205129a285c69680b900e619cc11c8cc08127004c0f88065006a362c3208d8681230084177803480970084157802b0c6e07e417391ef23b100d601a804b004205fc14f8f38806b00d47ab809301223d2a049cd55012600d47ab8235207a3d0a049c0350cd502461208d54806b00d404980910b360a4444d888d014a1022049cf431eb6080c6aa4035806a35540498f5b05fe08441ab8ecd007e42d2049c03518ee024a052c13f043d024601a80910d22143c4468f4b014a31dc13580939f62024a052c0910d22143c4468062812705fc0b78ecd007e000a048c4a5006b029424f803504ba041a01ac0210d22098c7a5849f08aa02946fd848702fe099431d8d55006a09c40c381b903b224c447b827b1cce034c07986a1212e024c0b98e4902ca1a648a6809082e700848e58e13191e31dc0b941b98042472c7098c8f1bf600d422a817f18ee09ec73380d301e61a8484b8a1d1c9205ce0b98a2f1712025c794830303720834766427b98ee050432b42719aaa3a4c0528dfb006a127c22a817f04e2399c06980f30d42024c12e855484e3029422a827118ee4722138ce931bf605fc6d9815101c20c9c72442658d22098c1358f4a84bb05fc17e82d8814b0974052826518c6098a132c0a51f82318c1d5825c814b097463b80a50b36494a131c659093e05fc4468bbb1eb1097663b8f4b04d6018c052c0a50ff218ec2a191d6843f09ec0d6417f9aaa01946aa804b043e05fc74941eb804207aa0bfc17f048a32ca10fc1231c6e2d8c6fd417f98ee2d8c71b814b1d2504b60aa858b043e464a06cc80305e100a60148273020e12841b48095007e03740ed80d90b16190468b80650026230449d85d11b39036604a802904e61284086803f03b603743a5810706d20364085c021021608a4691806500262304741893e82570084181817e8053063c7d8802101da0434096849f0a1611b4095802906d2162c12e826313b23e1401f8ab684bb008424f810d08da04ac12e858b06d2254c132919f070626c419289ac84cb00844cc810d050a063c0ee80651aae35e45ce81d9035226c468f859701b9098e010849f025609742c5828f04c6280c13281dd00ca35e40ec866b143d0996010812b233e0e0c5348a1f1436061c43a426383960ae437886d705ca086212ec58b06d2004c4608f85007e24ea096c021025a23ec00988c103aa036449f412d81da04b429c824f044a01940c6803f004227644b881cb03b6) (ReplayFast.packedGroup 6 0x2bc1a882d7075a018c3fc84650092007407080c0803b0554298802d00c61fe412f8cb5090e02c46ea829701a2004a000c3f1006a00b4014853103f200740ef802719420d4c00083ad056d009e016801d02aa129402580e1021e465405680e3075a018c6d882c0803b0554252801d07560e24031400182aa00a429887f9005a03ac000814f1baa328408482e70602009a014c03f005a18dc62f804502aa129422a8029123e24ec49781d909aa08cc03880731ab23d3c7af8659001e3d547a3807b006901ce0aa84a5005a18dc0c282d7111a04345c180491aa2328c000407198f20b9c0d0402980e62cd40db824f031a0554252806500ee01c405b802880ef05540dc8d0480e701140398107053201940ec84d51ab222346a8407382aa1294016863700e6061416b818f021a2e0c173911c80e705542528045005a18dc243807100e62ca40b7823300ca06340c7810d01c6342c02481711a2e0d4417a8077001101ce0ec80b701ce226c186407180ca3562022c0fb16a208e45ae817d126d00b60aa8073008a465c5f184a30d2200b403882bf023101c601680450f162f8c34883291e7900b60aa8073008a465c0158691221202ac0ff8001011202b401681ab0f162f8c2d384a3062201c408c84d106710226039804522121a448cb802b015607fc3c581af062101ce022869100e601140aa803511422f8c89982b701120914060c035056e05440138405058102d600c806281370154121823b1f063e4c2578e6e8127026c0d6407387560eb401680ad02290116348804480d7029c8f58c1d06b2327a022c09302aa01142508085016a01ac0398107002e03040678013066e098a067c0c10546327412e810303de0a7c35c40c1846a30fc10f40738126011405a806b02aa128404280c100e6039448a80fb13e605ac0e0407382aa128424380cf11ba01cc62e40c18126011405a806b02aa12840428487018203ec07288df137601f441440e58126011403580e5036103060498045016a01ac0608137002606640d8413788861d5c41440c18126011405a806b02aa128404280c1002620a43b9874d188603b46ea81b91bf903060aa848702c223a40aa848702c2188c1528169007e2392035c15509420214243803b0066070c09b81fb11c601ac05d81d1007e03020fdc03b07d207ec49a413781f629540728b2e816b024c0aa80450942021409b8033016a070c0fe80fb01ca29520fec085007600cc0e181fb187e238a0fdc03b01ca0fa449841c38076041c61f827e816b2cbc0e180b511c5070e0aa84a1007600cc04283e914d504de0aa8045094204dc0d8c155008a12840d88107002e070c081c26304e20a8c3198103110e1be416281ef023906c60498155008a128404281b1016a070464a8a02838306340498155008a128404281c101f60fa458d41c1854618c40f78307065d02d649e80b5050631b4440829f061106c647481550942294452d8487138e05860c68c030a56020c3aa820d051504de26a810701f6039452289bb042a237a072c1ef061e0394000404587e200fc7d881db1796227418f83ad1d660a6c02240d183a20342072c28318da220418440c194ca31445944093806a024c060859b05360554251903d01ca35441aa8d4c81cb0a6c0aa84a300ca090c14f8f36818305542518c6302c1024e01a815507e2128c15b809318c60eb444681b1015e143c0f582bc812705542518035056e0a6c1f8849f0c7604dc15883ab0f7e02bc060856f0a1e07ac00080e501260a7c0328d4e82ab42ac0aa40458002350c022832882ab19ac3248155006906c60fd81fd005e3f5a0aac1b102aa003c14a8f4c836306c402381e31a9d06c67a2823d1aad055612882431aad053e19882e0828b144c28582ed181a0ba42054105828a04140f182511abd05166b08f6104823d9a082cd6304863d8a07cc58b0586078c121815481ef0be4065c0cb1af609446c640cb83c6090c7c640b789a2136c12740238046070469e404d9dc2090476d4031806201343354023840e0cfc120802280bf0b2c05b404d806a017c026816d0062032c1a7813909c21904235846701ea037c32c80f7055603e47cf80e681f300d402f804d02da04e4270834f00621904235846701ea03dc06580df055603d432c84e11f3e029404d40f79a42187c05180f6809b017c06584a5009903d6082832a81bf0b2c2ba404d8cd600c602f813901f200c40d8807e806304e4026803500be0d3c06580f90c86138406f827700620d74445865701ea3ec40a781450692102c10d85f71c4a42bc277836684370c7c18e84ef0cc900c602f8035069e032c07c86430272138413b80df02da01348eb861f055a340c1bb804d0062053c20540f9819600d409c805f0c82086c44683ab113600b400e835701f20eb407380ad0366026a10dc0350c8204148c8832a8197017c09c80cb06250416082821a819700d432084e1007e3ec42fd87f90be6103c065834a865735b47bf82371ee10c4e09c84e11ee509de6988543062507162a38c32836308bc7e083aa812706c4063832a80bf14e402f40919f62076a02fc0910272017c01f81c51a3a169c04941f3806a3b943208ee0828f0d6c00140918272017c29c8091006a05b401a814709c20b2c0f990770b3e42f42b980df07cd051e13b914703f100860108146850f)))) (q (q (ReplayFast.packedGroup 6 0x12c7c3823b1af501c67cd8d9304863e4a024c2291dd100be24384490c5618dc1c78b91207a0344241842f0b02371c3ac4011802209d47cd401184ea3e0411e8d92800300042798071030a0244045801108d60674052809280230124045802b000201c4048802f14e20eac7e880ad06a6004402a815300e9015607081b301d20abc81940498002024403b846b04f200bc13e808b09e601c403980492392102a024c1850092015409182fc8117000403884c9012200bc27983ed0cb201dc13e846b011204bc070808b080a0264026804505fa12d43754099838e04ac0a3408b8122279a044c46b18b501c60008091005e00ac31b818f021a0a1403880e70cb201dc08c8095035206f40df8fa480e3000404884f3021a01b403b846b005e01c41998c5a80e3000404884f3021a336c7cf406d885a19647cf406781a6038a000c02b005e13cc0008133037643ec1128107054a0c2c43088b5012a13cc11281330376041c1858637030a0bf474d85b301ee02241a98d20800300ac31b8643005e019c015802f000216b431b8643021a09cc23680ed01b200c407c84fd01ee10a405281a2800316b403686370c8613cc086828504e611b417180ed01b200c407c84fd0196300416b8f9f0e220d646d482eb000202c2036c6370c86019e33584f3030a08bc03180f7020e134c17e818d025900be279804f05ea0d340c883ad00ce00bc08280f700fe018c26982bf06d2280c643803f0369019e2798091009e0bd41d6835104f207ac2fd40518122038c09e8141027e05642fd404d809a01c404c404d84fa38540508862805b127c289400983a240141878003054635bc0e881990dd6044c86084250dee058c13380c31fb201441048ee90bb9000e0018bcf013602441114003979e162c2a7802d00da022c02f803f03b60ea40048013000601340338d1b03ca07640f382170da6064c48f404d83b602440f1804c8013153c5e7802d00da017c04583a9007e076c04881dd0012027c09381290482378403c8e76813f2f3c036802d0116017c01f81dd0012174c2a783a903b6019c07f85f681172f3c2d3806d005a2f3c048854f011600fc00181db1a3e027c1d48edc813f162c12181f2811701b401f81db179e00b4048854f0752022c185832701be3b72045c54f075202442c5806504a6358c2ab809f1a5d01b68e1802d979e169c01685d5179e022c054806d007e076c12580651a2602aa036c03f01521754125808b179e153c055830b00d902ae03281db049602444d581cb1666077468f40a98baa092c045827b246e22fa045c02d0baa022c05482ef1f6102a60888fb0811700fc0548bcf005a175412580910b16176c032808b1ac602ac08d8b8b1a32074407282dc8153175412580650152079401f8065179e162c2ea830b044e074416e40a9979e024405485571a5e094469640a9805a2f3c048854f0ba602a462b888d1af102a65e780910a9e02a411784d91f6102a60f8830b002d022e032808b19023ec2045c5571a51019e68885571a3500b62ea8bcf01160c1412580910a9e00fc016828700da02a403388be805b2f3c2d3803f0baa092c048858b0bb6174c016827b05ba01940e8911f028500b6118803f0496022c18280e5127200f40e8834d005a04bc76940e5846200fc03280e503a203ac61b80ed01de270c58a40eb830e2f7c7d840e5911e47349288227052606248be40a98496076c77180a924a101f60c6849700fa20ca06fc1d9020d017e2e9900a8003017c00040d181be0002067c14d000103061668000816b0c8c00040b185aa0002055c2d30001027e1678000813718f400040918c820002045c2d1000102261648000810f3fcc03dc637005501e603c83ed029616b427082510cdd01e60a4840a80c7282c05b80f6809f166c02740478b5a138402384ac809f0004027835100c6415203bc3e70039018e02782f5069a307471c8fb0809f00fc31a826f106a013c031808b033a3ec2031c66b009e018c03a8b9080c719ac31a8835009e142417f806300ea2edc7e8852903e901d618f85ea809f18d41378835007e007402785fb22fe0c82039c13900e301c412b823b19a901c666e82431c15018e03a80790125013e00d8fb1011a013c12d404b84ae08dc6c4404980aa026c7cd82371f0d011634a8012806b313401d402f84da09ca016d125002500ae0b68000804f128c2508032803b000403f8641013e03d2007c00100fe19041f3400182aa0004251801d00c6003c00e800102aa128c01f87f9010e00d200ec00102aa128c34883f1075a0eac500801d05be009a007c02d00020554251869107e218dc007802f0056011416d8d0100c5011601783f1007e024444e402b800200b40aa84a3007e32c465a87b9005500be0078001005a05542518691007e32c409d831d068e02d4087400f81da0fc47d8801d000200b40aa84a3007e32c465a81db001e018c017802b80562272017c02d067608b4190401d80020554251869107e200741d6402b807e006c0d385f6801f00fc01681db000205542518691196a37540018131001e02c2013c02d0c6e02b41a980268053074c6ce40018d220002013c09705c1007601680af06a63282000c02d0c6e317c0168155094a18dc1f8801d000200ac01782ad07562d1c0318465170500760aa84a507e200b401485310c6e) (q (ReplayFast.packedGroup 6 0x234053888502ae063c627819b0365006e00d80030c52001400380ef03a2011478b86f1217e081200dc00701da0c0c7d8808d110a02740ab4007800a006c00f858f03a2161c28b8325000e0ae41b5836f0dd61bcc3898023124a145c0ad40238f821e2431480030cba156401280230886201a012c625054e111c304401b800a007c03d80130035007e0e881e08037006c2c781d10b0e145c00f8ea71be20da41b5836f0bfe0ae43798713197a311c22e844700460aa459d40238f821e24001865d0ab2156c210805903d201bc134401f8f061e1438986f52111006e2c78517018e3312009c4871fe607c2002c01b000a007c011803f142e467c01d8a1b13fa05f40094023803e001401f8a17009e166c0098023004a00ec00cc00100ee143c00c8d31232a0132012c001003e001401f8a170cd613cc2524023803e001401f8a170026166c0278021800200ac01f85f302fe15ec872819d1f82388c0608024803f00142a780210076007c04884a30466004c01f806513fa07646758d7c803f008401d854f003e001400d8023007e286c2d3915d210227040b9860f0c16142c2fd900b061e02d41788f088047006c011828f003e001401f80c91299008e119854f003e001401f8a1b0006008c0098065026a17c46c84023803e00143218f9d0c6e224c0b98f1c80430004002803f13e2286c4fe80031e16004a00fc001000a00fc4f88013091a27f2002c0010a62008c0108229000a27dc50f80c70a2e007c00981f1005a1d44374853d038e01aa016c001006227da00fc001004200144fb80c70036254c0168046800b000401082290046006c0098065003e00144a289f3006e3292002c023003e006c010801300ca031c023894f00060c2c0028c14808f08a406a803798c2016a00fc001004208a4011803713e6007c000804713e500de00d830b006d011e0638fbb04b100de3148003006e18843de85cd04b1001600080210c52145c00182290f861cd42ac80690ab607b402b80130036468c0c68189031608fc0024037800618a400d802104520c2c10040218056000402380370046006c8ae8013010a00ec0108061129e251c0018f0a808f00042988037004603744a980b3143e17448ae85170b1e021477940378b4e05d4009807b1fe6121c12c80010076021431085cd0095008e0008621003602e4335824b090e17340118037233e021401d8013031a011c025c01b18ba0bec04a4047800200ec0428953209a251a01bc001004602e4125859b003608a4017894512a6031c62087850bf61c741448702805f166c00640238b3614c411881cd03b6008c1148d23005b019400940238002006c8cf808500760184009401b80020d0c0168211003600fc13285d10046167c8cf80850076098c89581068047006c01f8265005a084413585170b1e32943bd8fa70db6098c083811700be3ac42ad803b22ba091a00dc01b007e099200dc00102ca00b410880170a620d0406381db004600bc76c80b90036092c06d82211d7900be2cd802384d6098c000851702ca005c063802d042217441a085410f0a1b643bd86db0a62076c31480030ab2156c1c781e50026019410c82891a460244011402d807e470c0008265049600b41148017018e31043c1871304c600dc335826b05e600ba01bc001002e121c018c041012900be00082650452005c0638c410ef61b6c28c862901be1562016c263010e000400b84a3002600ec083805f1e15007e2658094802b08140e9815c802302341818885014e055c0ac835105ea313c02e8847002900361d38fb0800f08a400f40018a720004015863700220434017802d049e001c3218031003a11ac00684cf008e013448e803704fd011e070818121fa068a01bc62b0c6e190c01d810d061619843e08a75247204bc04481a2801b18dc321801d08d609f4016803b0576038c025812f01c2058c026891d04fe1374185803712ba159405f828d041a083c0068cf08063043432c806d01cd001e000802f005a093c015803b002204340c78637012209cc23680ed038a036401880f9018a011c1738711020a0c2c18c810704fe01940ee8e1719da35e40e481cf000e098407e40478122019c139402f802200bc048807904e500be0158637198e190c0dc8050802300ac31b8011009e00bc0238cc7030a0bd41d6804a808f014c023802b0022013c0488079045e11bc0318619089e05dc087857906a610c421481050f5a30bc2e5805500e20c2c12e806503ba16c2038c30b05b101560ec80031f223e2c0f18d7e80a70044000824f093e142c380819f00f215e423780af06a6113424f8144808f00ac008804f020e011c24f850b0e0201e411787310af211bc1a984310852185430c81050f5a30bc2e5805314062cec0ea8fb11331014e1858106808f000401d8071049d00be00084cf141600ec12780b700e1004601681850002093c015803b0c6e01c405b802f00220244236807f008e18741178d210ade02b41a98052805f00b401580010076093c03880b7030a18dc017809100c616cc11785610f620d5c2b780a3015a0d4c02a80970f5a496471e4071820e0c2c90681a5132100be0158001005a093c31b864321de11ac01780b705fa041c18580cf045200fc594402f807618941528185049e16cc0258b91207a03440178353020e0c2c6b2404b80e2) (ReplayFast.packedGroup 6 0xc8cf80010016072c10691071f622682004c00d007e001c0028003233e0004808832d1652083402c40038022000c0048055003203ec00b801f007e2d4400b80550035007e01f84d5000a01f40034017802e05f40194019801a000c07d8009126200dc244800f010d004600c800c8013000c006800500120004005801116b2006625180188023007c2668fb1049a26c2004c03f16b9000601f800d000e000c0028011090e047c7f9801901f618dc010800d007e121c08f800116a200245334001891213540cc800080430034243811f003e12245ac4019801a047c2d381f6802300fc003800d007e008400c8011094601540488023004e06340028025008e07449284025831a135428280f10ee20a247d389d68047003401f80190022128c02a8023005200945944029801a006400884a300aa009400680230032004425180050006074404780fb0b9a02e45964023801a006400884a300aa006c006803f09460154002800302c214ac5a880830046051a010c00d007e006400884a300aa00840db8015166a2d540b08004804300fc003800d007e188400c801109460154010802700260634002800303a2007c02780b919fe00740ed85cd22420252010c00d00320044251805500422cbc012c18d01060012010c00d0022128c02a801900370c540024019801a00fc00884a300aa003c49d80050006065449e80b9003624fa007c003001a128c00c802101f624c402f800e804300fc02a80b9004200944978ec5032a00d2012c00d2162003a010c03f000a247c491819500371734626400f801a18ac26a81671d620da43e1800f0e66436a00cc00d007e128c02a8091004e00dc01680b9009600fc026912a8023021c006c03f000a001c00d800d0cd602e42438021004a004402a801901de092404082a5061630dc37d91531ed20d1200cc93b127230b445d40118042006c335859b009e001c2fd850f0512133c008801912761d7448f40258036008e02783031f62023402880d68043001400680c7003619ac2438021012a01043a886e90eaa1bd411481d123c500860028007004248dc010801b001a166c00380050046015401e80ef22961bb438b90670e05008e00d866b090e02e400680c7000a0a9423180ef009222fa010c01b01720034063859b03b63b04085400d8036001405c800d002a00741148f0e801b006c05c8007000a003401580210072014c147831a8043006c2cd804f000e0c0c04a8fb100a2011c1d3843309b6083c3ae400d800e006c05c859b000a008c1148065024200940068020804b08a478780048047006c05c800504523c3c018401b8006006c01b80070006006c00f8023000a08a40328121004a168c002401b800a000c02180c700b624f41148029007a22f400d8930805300142e8802880b7010c063800503e203bc152914b08c61bc437986510dd21c4c22f860303a214fa021c005000624dc0f880ef00863cac04a4043800a000c5ae8007246e26a2000c0010085016600080ba80af00048224033800200ca02ac0010109014e00082b280a3000412a404d80023cc2025c0011d69011e0008afa8077000457f40178002005a01cc001130d00de00089148063000448b402f80022462016c001121900ae0008b14804b00044c4402380022c4a010c0011315007e0008b1a803b000458e401580022c5a009c0011601004667d8038800f000400980070172013c00a8e052016467c8228335069600441b49022802b00040038013000a02e40e88017018e08a400a83351b3900560038229005e004e0008003000a001c0e880170d2a1bc437586e91f4e004c06382291072057c8e1820280270474150900b02f2174c0838eb105c9004600080850002005c00281250029001e0db82910002001400b80ef000608e40278635053a166c00380110bf617cc287817b107e3f1c0cb401180020a640428007002e000c11c8635002600140eb801d0035001e0008017000608e431a8013017200140778335000e02141244007800608e42cd804f233e008400c40038002001400380110006005c01f8291036e03bc3148fb10002005c325818f05ba11148a5851d0e8a1baa00ed0810b4e0a645e88106800700040028011000e01ec01f801d003e02140018b1716aa125c0b08b348007000411886290006008c019818d004a2ddc0794025890e3fcc099402380260004001808503ae1f041858c14803f007401f802b00f60014008800700023ec48ae8233074e02442d680130b462c5a00ec03f000a004400385a31275006e1408094802300040038005002200ac31b803f135a24ec58b81b701ba03bc14782b90de21bb436b8717220e2d54840823305ed004601f801b000a001c008830b000618a4080865f051e1f043e188bb0dda1cd407782b5057218141078e58803700fc0008007000a0c9c008801b043a0a4407782b90de61c4c31b81db0416000c2a78013188e063c06682dd003e008c04885a71bca0ea413b801c804717a462385fb067a0b1a00fcee7012217ca00dc007000a0c5c00182a303de21c40c186f90dda438c01f820a8023000400b80030c52001c0028f17007e0aca003c001000e005c00880030c5200140e88f168023001c0028011000221a44c640118002470c2c78f0f1639001e2988005000e03b4077801b10d2230418180111f62))) (q (ReplayFast.packedGroup 3 0x3400280090006467c02a8001126a00cc18a8b2e800300340028009000602e48cf80550022000449f831500390006006803f000e001400486210006467c02a80010b9a1a7438b8013005e441c109913a8027003400486210006467c02a80050b9a194c37a866d032a0112008c0050012000c05c8925002602f459d400f801a002e001811f090e003a004c03f001a000c2cf919f000a001c0048b55002a24ec59a8c03031a214a004c00d0006047c243800f0012003401f8007233e015408f84870b3e00cc01280468013003401f8003023e121c0078005233e01540eb87170012002c29581b48017003401f8007000a) (q (ReplayFast.packedGroup 2 0x1c00080090c42000c2cf80b9233e015408f8487031a009401d85cd20ce4382002c00d007e00440038001000a002400180b9233e015408f8487001619b400f818d01de08ac2e68bf5012a265a008c00d000a002400180b9233e015408f8487009e00cc00580ef049217342e880571349002e006800b0003) (ReplayFast.packedGroup 0 0x1001e003401f80050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36903 : (runProg 6 (evenMask 217) (s36903,get4 s36903 0) p36903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h76 h78 h84 h90 h93 h102 h104 h107 h120 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s36903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4223,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z971 20),(R (R Z5386 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1905 102),Z6288,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2941 57),Z7143,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4598 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1171 71),Z5593,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,Z6576,Z2209,Z2209⟩,⟨Z3352,(R Z7413 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z500,(R Z4841 u76 76),Z500,Z500⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5760 u107 107) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2472,(R Z6780 u68 68),Z2472,Z2472⟩,⟨Z3589,(R Z7593 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z749 71),(R Z5257 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1751 102),(R (R Z6012 u68 68) u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2661,(R (R Z6869 u68 68) u104 104),Z2661,Z2661⟩,⟨Z3780,Z7815,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4291 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1032 29),(R (R Z5414 u90 90) u127 127),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1995 7),Z6356,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7199,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4675,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5625,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u124 Z2282 124),(R Z6656 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3412,Z7470,Z3412,Z3412⟩⟩,⟨⟨Z555,(R (R Z4871 u76 76) u107 107),Z555,Z555⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5790 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2538 121),(R Z6803 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,Z7639,Z3632,Z3632⟩⟩,⟨⟨(R u78 Z800 78),Z5292,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1790,Z6080,Z1790,Z1790⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6916,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4366 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z5450,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z6424,Z2083,Z2083⟩,⟨(R u124 Z3117 124),(R Z7243 u104 104),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4783 u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z5664,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u110 110),(R (R Z6726 u68 68) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3469,Z7515,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z681 78),(R Z5195 u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1646,Z5819,Z1646,Z1646⟩,⟨Z2586,(R (R Z6829 u28 28) u68 68),Z2586,Z2586⟩,⟨Z3690,(R Z7741 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R Z5321 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R Z6152 u104 104),Z1826,Z1826⟩,⟨Z2764,Z7039,Z2764,Z2764⟩,Z3882⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4482,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1132 7),Z5484,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,(R Z6496 u28 28),Z2161,Z2161⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7315 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4805 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z5686 u127 127),Z1388,Z1388⟩,⟨Z2425,(R Z6751 u68 68),Z2425,Z2425⟩,⟨Z3527,(R Z7557 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),Z5235,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5874 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R (R Z6851 u68 68) u104 104),Z2642,Z2642⟩,⟨Z3729,(R Z7777 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R Z915 u90 90),(R Z5356 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1858,Z6224,Z1858,Z1858⟩,⟨(R Z2850 u56 56),Z7088,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4251 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z977 20),(R Z5392 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6304,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7154,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4619 u107 107) u127 127),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1182,Z5609,Z1182,Z1182⟩,⟨Z2243,Z6592,Z2243,Z2243⟩,⟨Z3372,Z7421,Z3372,Z3372⟩⟩,⟨⟨Z518,(R Z4845 u76 76),Z518,Z518⟩,⟨(R u29 Z1555 29),(R Z5767 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2487,(R (R Z6788 u68 68) u104 104),Z2487,Z2487⟩,⟨Z3595,Z7601,Z3595,Z3595⟩⟩,⟨⟨Z764,Z5272,Z764,Z764⟩,⟨(R u102 Z1756 102),(R Z6024 u68 68),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2665,(R (R Z6875 u68 68) u104 104),Z2665,Z2665⟩,⟨Z3786,(R Z7825 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4300 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,Z5435,Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z6372,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z7204,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4718 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5631 u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2297,(R Z6680 u104 104),Z2297,Z2297⟩,⟨Z3424,Z7486,Z3424,Z3424⟩⟩,⟨⟨Z564,(R Z4877 u76 76),Z564,Z564⟩,⟨Z1606,(R Z5796 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z6809 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R (R Z7692 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),Z5298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z6100,Z1814,Z1814⟩,⟨Z2719,Z6955,Z2719,Z2719⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4435 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5466,Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6444,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u124 (R Z3123 u122 122) 124) u128 128),(R (R Z7252 u28 28) u104 104),(R (R u124 (R Z3123 u122 122) 124) u128 128),(R (R u124 (R Z3123 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4789 u76 76) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1368,Z5668,Z1368,Z1368⟩,⟨(R u62 Z2351 62),(R Z6733 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3475,(R Z7523 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z689 78),(R Z5200 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1656 u128 128),(R Z5827 u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6836 u68 68),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3696,(R Z7748 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z866 20),(R Z5340 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1830,Z6176,Z1830,Z1830⟩,⟨(R Z2770 u118 118),Z7046,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3886⟩⟩,⟨⟨⟨Z194,Z4494,Z194,Z194⟩,⟨(R u7 Z1141 7),Z5490,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z6516 u104 104),Z2171,Z2171⟩,⟨Z3319,(R Z7372 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4812 u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z5692 u127 127),Z1392,Z1392⟩,⟨(R Z2449 u107 107),(R Z6757 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,Z7564,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),Z5240,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5964 u68 68),Z1712,Z1712⟩,⟨Z2646,(R Z6856 u68 68),Z2646,Z2646⟩,⟨Z3739,(R Z7788 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5362 u90 90) u127 127),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6240,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u120 Z2855 120),Z7093,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4267 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z986 20),(R Z5398 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z6324,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z7165 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4636,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,Z5613,Z1196,Z1196⟩,⟨Z2249,(R Z6612 u104 104),Z2249,Z2249⟩,⟨Z3378,(R Z7446 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4861 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1562,(R Z5773 u127 127),Z1562,Z1562⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6793 u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3611,Z7614,Z3611,Z3611⟩⟩,⟨⟨(R Z779 u14 14),(R Z5278 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1767,Z6040,Z1767,Z1767⟩,⟨(R u20 Z2676 20),(R Z6880 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3803,Z7829,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,Z5439,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6392,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7213,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4772 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5637 u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2313,Z6704,Z2313,Z2313⟩,⟨Z3433,(R Z7496 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u29 Z615 29),(R Z4884 u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5802 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6815 u68 68),Z2560,Z2560⟩,⟨Z3651,Z7714,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),(R Z5306 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,Z6116,Z1818,Z1818⟩,⟨Z2735,Z6988,Z2735,Z2735⟩,Z3874⟩⟩,⟨⟨⟨Z88,Z4452,Z88,Z88⟩,⟨Z1114,(R Z5472 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6460,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),Z7261,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4793 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z5674 u107 107),Z1373,Z1373⟩,⟨Z2402,(R (R Z6738 u28 28) u68 68),Z2402,Z2402⟩,⟨Z3508,(R Z7529 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5204 u90 90),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u1 Z1666 1),Z5838,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R (R Z6841 u28 28) u68 68),Z2619,Z2619⟩,⟨Z3712,(R Z7752 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z879 20),(R Z5345 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1835,Z6192,Z1835,Z1835⟩,⟨(R u62 Z2790 62),Z7051,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4562,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5498 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6536 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3325,(R Z7390 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z460,(R Z4830 u76 76),Z460,Z460⟩,⟨(R u29 Z1458 29),Z5698,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6762 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3568,(R Z7583 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z733 71),(R Z5246 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1734 u38 38),(R Z5980 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2651,(R Z6860 u68 68),Z2651,Z2651⟩,⟨Z3758,(R Z7798 u104 104),Z3758,Z3758⟩⟩,⟨⟨Z943,(R Z5376 u90 90),Z943,Z943⟩,⟨Z1888,(R Z6256 u28 28),Z1888,Z1888⟩,⟨(R u120 Z2911 120),Z7104,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4279 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5404 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1987 7),Z6340,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4654,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),(R Z5619 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2257,(R Z6636 u104 104),Z2257,Z2257⟩,⟨Z3385,(R Z7456 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z548,(R (R Z4867 u76 76) u127 127),Z548,Z548⟩,⟨(R u29 Z1568 29),Z5779,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u57 Z2512 57),(R Z6797 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7625 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z783,(R (R Z5284 u107 107) u127 127),Z783,Z783⟩,⟨Z1779,Z6056,Z1779,Z1779⟩,⟨Z2695,Z6903,Z2695,Z2695⟩,⟨Z3823,(R Z7844 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4350,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5446,Z1082,Z1082⟩,⟨(R (R Z2053 u38 38) u56 56),Z6408,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3059 121),Z7223,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4777 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5643,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2321 u61 61),(R Z6719 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R Z7507 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z632 78),(R Z4890 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1638,(R (R Z5810 u107 107) u127 127),Z1638,Z1638⟩,⟨Z2581,(R Z6822 u68 68),Z2581,Z2581⟩,⟨Z3663,(R (R Z7736 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z5317 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z6132 u28 28),Z1822,Z1822⟩,⟨(R Z2744 u61 61),Z7019,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4477 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5477 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2154,(R Z6476 u104 104),Z2154,Z2154⟩,⟨Z3230,(R Z7284 u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z415 65),(R Z4800 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5680,Z1379,Z1379⟩,⟨Z2412,(R Z6744 u68 68),Z2412,Z2412⟩,⟨Z3515,Z7544,Z3515,Z3515⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5214,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5846 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R Z6845 u28 28) u68 68),Z2634,Z2634⟩,⟨Z3718,(R (R Z7760 u28 28) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5351 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1842,Z6208,Z1842,Z1842⟩,⟨Z2840,(R Z7077 u104 104),Z2840,Z2840⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5589 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z6560 u28 28),Z2198,Z2198⟩,⟨Z3337,(R Z7406 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4834 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5754 u107 107),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2459,(R (R Z6774 u68 68) u104 104),Z2459,Z2459⟩,⟨Z3574,(R Z7589 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z742 71),Z5251,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1744 102),(R Z5996 u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2657,(R Z6865 u68 68),Z2657,Z2657⟩,⟨Z3764,Z7806,Z3764,Z3764⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5382 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z6272,Z1897,Z1897⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7130 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4224,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1923,Z6292,Z1923,Z1923⟩,⟨(R u57 Z2945 57),(R Z7147 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4602 u107 107),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1172 71),Z5594,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z6580,Z2210,Z2210⟩,⟨Z3353,(R Z7418 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z503,(R Z4842 u76 76),Z503,Z503⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5761,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2475 u64 64),(R Z6782 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3591,(R Z7594 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z6016 u68 68),Z1752,Z1752⟩,⟨Z2662,(R Z6870 u68 68),Z2662,Z2662⟩,⟨Z3782,Z7821,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4294 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1038 29),Z5431,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1996 7),Z6360,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7200,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4695,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),Z5626,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2285 124),Z6664,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3413,Z7472,Z3413,Z3413⟩⟩,⟨⟨Z557,(R (R Z4872 u76 76) u107 107),Z557,Z557⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5791 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6804 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7668 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z804,Z5293,Z804,Z804⟩,⟨Z1791,(R Z6084 u104 104),Z1791,Z1791⟩,⟨(R u120 Z2704 120),Z6923,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R Z5453 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),Z6428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z7244,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4784 u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5665,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u110 110),(R Z6727 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3470,Z7518,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z683 78),(R Z5196 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1649,(R Z5822 u127 127),Z1649,Z1649⟩,⟨Z2589,(R Z6832 u68 68),Z2589,Z2589⟩,⟨Z3691,(R (R Z7743 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R Z5322 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z6160,Z1827,Z1827⟩,⟨(R Z2766 u118 118),Z7040,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3883⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4486,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1135 7),(R Z5487 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,Z6500,Z2162,Z2162⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4806 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5687,Z1389,Z1389⟩,⟨Z2427,(R Z6753 u68 68),Z2427,Z2427⟩,⟨Z3528,(R Z7558 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),Z5237,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5918,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R Z6852 u68 68),Z2643,Z2643⟩,⟨Z3733,Z7778,Z3733,Z3733⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5357 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1865 u104 104),Z6228,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2851,(R Z7090 u104 104),Z2851,Z2851⟩,(R Z4009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4254 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z980 20),(R Z5393 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6308,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),Z7156,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4624,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u20 Z1183 20),Z5610,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2244,Z6596,Z2244,Z2244⟩,⟨Z3373,(R Z7439 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z519,(R (R Z4848 u76 76) u127 127),Z519,Z519⟩,⟨(R u29 Z1557 29),Z5768,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6789 u68 68),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3596,Z7602,Z3596,Z3596⟩⟩,⟨⟨Z775,Z5273,Z775,Z775⟩,⟨(R u102 Z1757 102),(R Z6028 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2666,(R (R Z6876 u68 68) u104 104),Z2666,Z2666⟩,⟨Z3787,(R Z7826 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4310 u90 90) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u93 93),Z5436,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2019 71),Z6376,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R Z7205 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4768 u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),Z5632,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2299,(R Z6684 u104 104),Z2299,Z2299⟩,⟨Z3425,Z7490,Z3425,Z3425⟩⟩,⟨⟨(R Z571 u28 28),(R Z4879 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1614,(R Z5797 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6811 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7695 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),Z5299,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),Z6104,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2723,(R Z6961 u28 28),Z2723,Z2723⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4436 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5467,Z1107,Z1107⟩,⟨(R u121 Z2115 121),Z6448,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5671 u127 127),Z1369,Z1369⟩,⟨(R u62 Z2354 62),(R Z6734 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,(R Z7524 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z690 78),(R Z5201 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1658 u128 128),Z5828,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6837 u68 68),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3707,(R (R Z7749 u28 28) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z875 20),(R Z5342 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1831,Z6180,Z1831,Z1831⟩,⟨Z2771,(R Z7048 u104 104),Z2771,Z2771⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4495,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5493 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6524,Z2177,Z2177⟩,⟨Z3320,Z7375,Z3320,Z3320⟩⟩,⟨⟨Z436,(R Z4826 u76 76),Z436,Z436⟩,⟨Z1393,Z5693,Z1393,Z1393⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6759 u68 68) u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3563,(R Z7568 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),Z5241,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,(R Z5968 u68 68),Z1720,Z1720⟩,⟨Z2647,(R Z6857 u68 68),Z2647,Z2647⟩,⟨Z3741,(R Z7789 u104 104),Z3741,Z3741⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5373 u90 90) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6244,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u120 Z2857 120),(R Z7097 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4268 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z989 20),(R Z5399 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1981 7),Z6328,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z7166 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4646 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),(R Z5616 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2251,Z6620,Z2251,Z2251⟩,⟨Z3380,(R (R Z7448 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4862 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1563,Z5774,Z1563,Z1563⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6794 u68 68),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3613,Z7616,Z3613,Z3613⟩⟩,⟨⟨(R Z780 u14 14),(R Z5279 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1770,Z6044,Z1770,Z1770⟩,⟨(R u20 Z2682 20),(R Z6881 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3805,Z7830,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5442 u127 127),Z1077,Z1077⟩,⟨(R Z2024 u104 104),Z6396,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z7216,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4774 u76 76),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),Z5638,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2316 u61 61),Z6708,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3434,Z7497,Z3434,Z3434⟩⟩,⟨⟨(R u29 Z618 29),(R Z4885 u76 76),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1633,(R Z5803 u107 107),Z1633,Z1633⟩,⟨Z2563,(R Z6816 u68 68),Z2563,Z2563⟩,⟨Z3654,(R Z7723 u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z840 65),(R Z5309 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z6120,Z1819,Z1819⟩,⟨Z2738,(R (R Z6996 u28 28) u104 104),Z2738,Z2738⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z5473 u107 107),Z1116,Z1116⟩,⟨(R u121 Z2128 121),Z6464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7270,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4794 u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5675 u107 107),Z1375,Z1375⟩,⟨Z2404,(R Z6739 u68 68),Z2404,Z2404⟩,⟨Z3509,(R Z7530 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5207 u90 90) u127 127),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u1 Z1668 1),Z5839,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,(R (R Z6842 u28 28) u68 68),Z2623,Z2623⟩,⟨Z3713,(R (R Z7754 u28 28) u104 104),Z3713,Z3713⟩⟩,⟨⟨Z882,(R Z5346 u90 90),Z882,Z882⟩,⟨Z1836,(R Z6196 u28 28),Z1836,Z1836⟩,⟨Z2825,Z7069,Z2825,Z2825⟩,(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4570,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5502 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6544 u28 28),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3326,Z7398,Z3326,Z3326⟩⟩,⟨⟨(R Z462 u14 14),(R Z4831 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u29 Z1461 29),(R Z5701 u127 127),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2454,(R (R Z6769 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3569,Z7584,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z736 71),Z5248,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1735 u38 38),(R Z5984 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2652,(R Z6861 u68 68),Z2652,Z2652⟩,⟨Z3759,Z7799,Z3759,Z3759⟩⟩,⟨⟨Z958,(R Z5377 u90 90),Z958,Z958⟩,⟨(R Z1893 u38 38),Z6260,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7105,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4283 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5407 u90 90) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6344,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4655,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R Z5620 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2260,Z6644,Z2260,Z2260⟩,⟨Z3386,Z7458,Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z4868 u76 76) u107 107),Z550,Z550⟩,⟨Z1578,(R Z5782 u127 127),Z1578,Z1578⟩,⟨(R u57 Z2516 57),(R Z6799 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,Z7627,Z3618,Z3618⟩⟩,⟨⟨(R u78 Z788 78),Z5285,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1782,Z6060,Z1782,Z1782⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6905,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3824,(R Z7846 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5447,Z1088,Z1088⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6412 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u124 Z3105 124),Z7224,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4778 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5646 u127 127),Z1341,Z1341⟩,⟨Z2332,(R Z6720 u68 68),Z2332,Z2332⟩,⟨Z3445,Z7508,Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4893 u76 76) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1640,(R (R Z5813 u107 107) u127 127),Z1640,Z1640⟩,⟨Z2582,(R (R Z6824 u68 68) u104 104),Z2582,Z2582⟩,⟨Z3665,(R Z7737 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5318 u90 90) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z6136,Z1823,Z1823⟩,⟨Z2757,Z7021,Z2757,Z2757⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5480 u107 107) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2157,Z6484,Z2157,Z2157⟩,⟨Z3231,(R Z7285 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),(R Z4801 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z5681,Z1381,Z1381⟩,⟨Z2413,(R Z6745 u68 68),Z2413,Z2413⟩,⟨Z3519,(R Z7547 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5849 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R Z6846 u28 28) u68 68),Z2635,Z2635⟩,⟨Z3719,(R (R Z7761 u28 28) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5353 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,Z6212,Z1846,Z1846⟩,⟨Z2842,Z7078,Z2842,Z2842⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4591 u107 107),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5590,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2200,(R Z6564 u28 28),Z2200,Z2200⟩,⟨Z3339,Z7407,Z3339,Z3339⟩⟩,⟨⟨Z493,(R (R Z4837 u76 76) u127 127),Z493,Z493⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5755 u107 107),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2461,(R Z6775 u68 68),Z2461,Z2461⟩,⟨Z3575,(R Z7590 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),Z5252,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R Z6000 u68 68),Z1746,Z1746⟩,⟨Z2658,(R Z6866 u68 68),Z2658,Z2658⟩,⟨Z3775,(R Z7808 u104 104),Z3775,Z3775⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5383 u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1899 102),(R Z6276 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z7132 u28 28) u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4227,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z974 20),(R Z5390 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1957 102),Z6296,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2946 57),Z7152,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4603 u107 107),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1174 71),(R Z5597 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z6584 u104 104),Z2212,Z2212⟩,⟨Z3355,Z7419,Z3355,Z3355⟩⟩,⟨⟨Z514,(R Z4843 u76 76),Z514,Z514⟩,⟨Z1553,Z5762,Z1553,Z1553⟩,⟨(R Z2477 u64 64),(R (R Z6783 u28 28) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3593,(R Z7595 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z754,Z5270,Z754,Z754⟩,⟨Z1754,(R Z6020 u68 68),Z1754,Z1754⟩,⟨Z2663,(R Z6872 u68 68),Z2663,Z2663⟩,⟨Z3783,(R Z7823 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4295 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5433,Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z6364 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7202,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4706 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5627,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6668,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3415,(R Z7481 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z559,(R (R (R Z4875 u76 76) u107 107) u127 127),Z559,Z559⟩,⟨(R Z1604 u127 127),(R Z5792 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6807 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7671,Z3635,Z3635⟩⟩,⟨⟨(R Z809 u76 76),Z5294,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1797,Z6088,Z1797,Z1797⟩,⟨(R u124 Z2706 124),Z6929,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4424,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5464 u107 107),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z6432 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u124 (R Z3119 u122 122) 124) u128 128),Z7246,(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4786 u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),Z5666,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u110 110),(R Z6729 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3471,Z7520,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z684 78),(R Z5198 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1654 u128 128),Z5823,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2596,(R (R Z6834 u68 68) u104 104),Z2596,Z2596⟩,⟨Z3692,(R Z7744 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z859,(R Z5323 u90 90),Z859,Z859⟩,⟨Z1828,Z6168,Z1828,Z1828⟩,⟨(R Z2767 u118 118),(R Z7043 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3884⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4489,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1137 7),Z5488,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,Z6508,Z2164,Z2164⟩,⟨Z3317,(R Z7355 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4807 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z5688,Z1390,Z1390⟩,⟨Z2431,(R (R Z6754 u28 28) u68 68),Z2431,Z2431⟩,⟨Z3531,(R Z7559 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R Z5238 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5956 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z6853 u68 68),Z2644,Z2644⟩,⟨Z3735,Z7780,Z3735,Z3735⟩⟩,⟨⟨Z917,(R Z5358 u90 90),Z917,Z917⟩,⟨(R (R Z1866 u68 68) u104 104),Z6232,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u120 Z2852 120),Z7091,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4263 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z982 20),(R (R Z5396 u90 90) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6312 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7157,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4630,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u20 Z1187 20),Z5611,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2246,Z6600,Z2246,Z2246⟩,⟨Z3375,Z7440,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4859 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1558,Z5769,Z1558,Z1558⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6790 u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3609,(R Z7607 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z777,(R Z5276 u127 127),Z777,Z777⟩,⟨Z1762,Z6032,Z1762,Z1762⟩,⟨Z2669,(R Z6878 u68 68),Z2669,Z2669⟩,⟨Z3789,Z7827,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4311 u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u93 93),Z5437,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2021 71),Z6380,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z7210 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4769 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5633,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,(R Z6688 u104 104),Z2306,Z2306⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4882 u76 76) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5798 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,(R Z7707 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z5302 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),Z6108,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,Z6968,Z2729,Z2729⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4448,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5468,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6452,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7254 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4791 u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,(R Z5672 u107 107),Z1370,Z1370⟩,⟨(R u62 Z2360 62),(R Z6735 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R (R Z7526 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z692 78),(R Z5202 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1659,(R Z5831 u127 127),Z1659,Z1659⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z6839 u28 28) u68 68),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3708,(R Z7750 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5343 u90 90) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z7049,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6528,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3321,(R Z7378 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z440,(R Z4828 u76 76),Z440,Z440⟩,⟨(R u124 Z1427 124),Z5694,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2451 u127 127),(R Z6760 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3564,(R Z7578 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),Z5242,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5972 u68 68),Z1726,Z1726⟩,⟨Z2648,(R (R Z6858 u68 68) u104 104),Z2648,Z2648⟩,⟨Z3754,Z7792,Z3754,Z3754⟩⟩,⟨⟨(R u20 Z924 20),(R Z5374 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u120 Z2858 120),Z7100,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4275 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5402 u90 90) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1984 7),(R Z6332 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z7170,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4647 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R Z5617 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2253,Z6628,Z2253,Z2253⟩,⟨Z3382,(R Z7450 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),(R Z4863 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u29 Z1564 29),Z5775,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2507,(R Z6795 u68 68),Z2507,Z2507⟩,⟨Z3614,(R Z7623 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z781 u14 14),(R Z5280 u107 107),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1771,Z6048,Z1771,Z1771⟩,⟨(R u120 Z2693 120),Z6894,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3806,(R Z7835 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4334 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5444,Z1079,Z1079⟩,⟨Z2035,Z6400,Z2035,Z2035⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7217 u28 28),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4775 u76 76) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5639,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2319 u61 61),Z6712,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3437,Z7498,Z3437,Z3437⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4888 u76 76) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1634,(R (R Z5806 u107 107) u127 127),Z1634,Z1634⟩,⟨Z2566,(R Z6818 u68 68),Z2566,Z2566⟩,⟨Z3656,(R Z7725 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R Z5314 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,Z6124,Z1820,Z1820⟩,⟨(R Z2740 u61 61),Z7002,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4474,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z5474 u107 107),Z1119,Z1119⟩,⟨Z2136,Z6468,Z2136,Z2136⟩,⟨(R u126 Z3199 126),Z7276,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4795 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5676 u107 107),Z1376,Z1376⟩,⟨Z2407,(R Z6741 u68 68),Z2407,Z2407⟩,⟨Z3510,(R Z7534 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5210,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5842 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2629,Z2629⟩,⟨Z3715,(R Z7756 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z897,(R Z5347 u90 90),Z897,Z897⟩,⟨Z1837,Z6200,Z1837,Z1837⟩,⟨Z2836,(R Z7072 u28 28),Z2836,Z2836⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4571,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5505 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z6548 u28 28),Z2194,Z2194⟩,⟨Z3328,(R Z7401 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z473 78),(R Z4832 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u29 Z1464 29),(R Z5704 u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2456,(R Z6771 u68 68),Z2456,Z2456⟩,⟨Z3570,Z7586,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z739 71),(R Z5249 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1738 u38 38),(R Z5988 u68 68),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2655,(R Z6863 u68 68),Z2655,Z2655⟩,⟨Z3762,Z7801,Z3762,Z3762⟩⟩,⟨⟨Z961,(R Z5378 u90 90),Z961,Z961⟩,⟨(R Z1894 u38 38),Z6264,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7121,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4286 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1025 29),(R Z5408 u90 90),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1992 7),Z6348,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7197 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4670 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R Z5621 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2264,Z6648,Z2264,Z2264⟩,⟨Z3388,Z7459,Z3388,Z3388⟩⟩,⟨⟨Z551,(R (R Z4869 u76 76) u107 107),Z551,Z551⟩,⟨(R Z1600 u93 93),(R Z5785 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),(R (R Z6801 u68 68) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7628,Z3619,Z3619⟩⟩,⟨⟨(R u78 Z798 78),Z5286,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1787,Z6068,Z1787,Z1787⟩,⟨(R u120 Z2698 120),Z6906,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3825,Z7851,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4353,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),Z5448,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),Z6416,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 Z3106 124),Z7225,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4779 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R Z5649 u127 127),Z1358,Z1358⟩,⟨Z2336,(R (R Z6721 u28 28) u68 68),Z2336,Z2336⟩,⟨Z3446,Z7510,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4897 u76 76) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1643,Z5817,Z1643,Z1643⟩,⟨Z2584,(R Z6825 u68 68),Z2584,Z2584⟩,⟨Z3670,(R Z7738 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R Z5319 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z6144,Z1824,Z1824⟩,⟨Z2758,(R Z7029 u104 104),Z2758,Z2758⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),Z5481,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2159,Z6488,Z2159,Z2159⟩,⟨(R (R Z3232 u61 61) u64 64),Z7287,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4803 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5682,Z1384,Z1384⟩,⟨Z2418,(R Z6746 u68 68),Z2418,Z2418⟩,⟨Z3524,Z7548,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),Z5218,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5856 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,(R (R Z6847 u28 28) u68 68),Z2637,Z2637⟩,⟨Z3721,(R Z7763 u28 28),Z3721,Z3721⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5354 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1847,(R Z6216 u104 104),Z1847,Z1847⟩,⟨(R Z2848 u56 56),Z7080,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4594 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1167 71),Z5591,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,(R Z6568 u28 28),Z2204,Z2204⟩,⟨Z3341,Z7408,Z3341,Z3341⟩⟩,⟨⟨Z497,(R Z4839 u76 76),Z497,Z497⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5756 u107 107),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2463,(R Z6777 u68 68),Z2463,Z2463⟩,⟨Z3577,(R Z7591 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z746 71),Z5253,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1749 102),(R Z6004 u68 68),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2659,(R Z6867 u68 68),Z2659,Z2659⟩,⟨Z3776,(R Z7809 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5384 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1900 102),Z6280,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2939 57),(R Z7134 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4235,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z976 20),(R Z5391 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6300,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7153 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4618 u107 107) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1175 71),(R Z5608 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨Z3359,Z7420,Z3359,Z3359⟩⟩,⟨⟨Z515,(R Z4844 u76 76),Z515,Z515⟩,⟨(R u29 Z1554 29),Z5764,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2480 u64 64),(R Z6786 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3594,(R Z7596 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨(R u102 Z1755 102),(R Z6021 u68 68),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2664,(R (R Z6874 u68 68) u104 104),Z2664,Z2664⟩,⟨Z3784,(R Z7824 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4298 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),(R Z5434 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),Z6368,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7203,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),(R Z4707 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z5628,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,⟨Z3422,Z7483,Z3422,Z3422⟩⟩,⟨⟨Z561,(R Z4876 u76 76),Z561,Z561⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5795 u107 107) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2544 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3641,(R Z7688 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z811,(R Z5297 u127 127),Z811,Z811⟩,⟨(R Z1813 u107 107),Z6092,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6931,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4434 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,Z5465,Z1104,Z1104⟩,⟨(R u57 Z2093 57),Z6440,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7249 u28 28),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4787 u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1366 u28 28),Z5667,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2346 u110 110),(R Z6731 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3472,(R Z7522 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5199 u90 90) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1655 u128 128),Z5824,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2602,(R Z6835 u68 68),Z2602,Z2602⟩,⟨Z3694,(R Z7745 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z864,(R (R Z5326 u90 90) u127 127),Z864,Z864⟩,⟨Z1829,Z6172,Z1829,Z1829⟩,⟨(R Z2769 u118 118),Z7044,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3885⟩⟩,⟨⟨⟨Z163,Z4490,Z163,Z163⟩,⟨(R u7 Z1139 7),Z5489,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z6512,Z2166,Z2166⟩,⟨Z3318,(R (R Z7357 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4809 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5689,Z1391,Z1391⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6755 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3534,Z7563,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),Z5239,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5960 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,(R Z6854 u68 68),Z2645,Z2645⟩,⟨Z3737,(R Z7787 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z919 20),(R Z5359 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6236,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u120 Z2854 120),Z7092,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z983 20),(R Z5397 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6316,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z7163 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4631,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1193 20),Z5612,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2247,Z6604,Z2247,Z2247⟩,⟨Z3376,(R Z7444 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4860 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1560,Z5770,Z1560,Z1560⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6791 u68 68),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3610,(R Z7613 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z778,(R Z5277 u107 107),Z778,Z778⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨(R u20 Z2670 20),(R Z6879 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3801,Z7828,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u93 93),Z5438,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2022 71),(R Z6384 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z7211,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4771 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5634,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6692,Z2310,Z2310⟩,⟨Z3430,Z7494,Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z4883 u76 76),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5801 u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6814 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,(R Z7713 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z825 1),Z5303,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),Z6112,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2732,Z6978,Z2732,Z2732⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z5469,Z1113,Z1113⟩,⟨(R u121 Z2119 121),(R Z6456 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3189 62),(R Z7255 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z387,(R (R Z4792 u76 76) u90 90),Z387,Z387⟩,⟨Z1372,(R Z5673 u107 107),Z1372,Z1372⟩,⟨Z2401,(R Z6737 u68 68),Z2401,Z2401⟩,⟨Z3505,(R Z7528 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z695 78),(R Z5203 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1663 1),(R Z5834 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z6840 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3710,(R Z7751 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z878 20),(R Z5344 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1834,Z6188,Z1834,Z1834⟩,⟨(R u62 Z2781 62),Z7050,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5495,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6532,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3322,Z7381,Z3322,Z3322⟩⟩,⟨⟨Z456,(R (R Z4829 u76 76) u107 107),Z456,Z456⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5697 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6761 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3566,Z7581,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),Z5243,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,(R Z5976 u68 68),Z1732,Z1732⟩,⟨Z2649,(R Z6859 u68 68),Z2649,Z2649⟩,⟨Z3756,Z7794,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z926 20),(R Z5375 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1885,Z6252,Z1885,Z1885⟩,⟨(R Z2877 u127 127),(R Z7102 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4278 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5403 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1986 7),Z6336,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z7188,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4648 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R Z5618 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2255,Z6632,Z2255,Z2255⟩,⟨Z3384,(R Z7452 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z547,(R Z4864 u76 76),Z547,Z547⟩,⟨(R u29 Z1566 29),(R Z5778 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u57 Z2509 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7624 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R Z782 u14 14),(R Z5281 u107 107),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1773,Z6052,Z1773,Z1773⟩,⟨(R u124 Z2694 124),(R Z6896 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3818,(R Z7843 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4342,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1080,(R Z5445 u107 107),Z1080,Z1080⟩,⟨(R Z2052 u38 38),Z6404,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7220,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4776 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),(R Z5642 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2320 u61 61),(R Z6717 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3441,Z7499,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z626 78),(R Z4889 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1637,(R Z5807 u107 107),Z1637,Z1637⟩,⟨Z2576,(R (R Z6819 u28 28) u68 68),Z2576,Z2576⟩,⟨Z3661,(R Z7734 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z5315 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z6128,Z1821,Z1821⟩,⟨(R Z2741 u61 61),Z7006,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4476,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5476 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126) u128 128),(R Z7283 u104 104),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1377,(R (R Z5679 u107 107) u127 127),Z1377,Z1377⟩,⟨Z2411,(R (R Z6743 u68 68) u104 104),Z2411,Z2411⟩,⟨Z3512,(R Z7541 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5212,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1689 65),Z5843,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R (R Z6844 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3716,(R (R Z7759 u28 28) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z909,(R Z5348 u90 90),Z909,Z909⟩,⟨Z1838,Z6204,Z1838,Z1838⟩,⟨Z2837,Z7075,Z2837,Z2837⟩,(R (R Z3987 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4586 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5588,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R (R Z6552 u28 28) u104 104),Z2196,Z2196⟩,⟨Z3333,Z7404,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z484 78),(R Z4833 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5753 u107 107),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2458,(R Z6772 u68 68),Z2458,Z2458⟩,⟨Z3572,(R Z7588 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z740 71),Z5250,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1743 102),(R (R Z5992 u28 28) u68 68),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2656,(R (R Z6864 u68 68) u104 104),Z2656,Z2656⟩,⟨Z3763,(R Z7803 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5381 u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1895 u38 38),Z6268,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7123 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4288 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R Z5411 u90 90) u127 127),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z6352,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7198,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4671 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R (R Z5624 u107 107) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u124 Z2280 124),Z6652,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3390,(R Z7469 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z553,(R (R Z4870 u76 76) u107 107),Z553,Z553⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5789 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6802 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7630,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z799 78),(R Z5291 u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1788,Z6076,Z1788,Z1788⟩,⟨(R u124 Z2700 124),Z6908,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4354,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),Z5449,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6420,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u124 Z3107 124),Z7227,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4780 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),(R Z5663 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2339,(R Z6724 u68 68),Z2339,Z2339⟩,⟨Z3449,(R Z7512 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4900 u76 76) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1644,Z5818,Z1644,Z1644⟩,⟨Z2585,(R Z6827 u68 68),Z2585,Z2585⟩,⟨Z3689,(R Z7739 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z5320 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z6148,Z1825,Z1825⟩,⟨Z2761,Z7035,Z2761,Z2761⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4481,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5482,Z1129,Z1129⟩,⟨Z2160,Z6492,Z2160,Z2160⟩,⟨(R (R Z3233 u61 61) u64 64),Z7290,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4804 u76 76) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5683,Z1387,Z1387⟩,⟨Z2423,(R Z6750 u68 68),Z2423,Z2423⟩,⟨Z3525,Z7550,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z710 7),(R Z5221 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5859 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,(R Z6849 u68 68),Z2640,Z2640⟩,⟨Z3722,(R Z7766 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5355 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1852,Z6220,Z1852,Z1852⟩,⟨(R Z2849 u56 56),(R Z7085 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4001 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4595 u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1169 71),Z5592,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6572,Z2207,Z2207⟩,⟨Z3351,Z7409,Z3351,Z3351⟩⟩,⟨⟨Z499,(R (R Z4840 u76 76) u107 107),Z499,Z499⟩,⟨(R u126 Z1541 126),(R Z5757 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2469,(R Z6779 u68 68),Z2469,Z2469⟩,⟨Z3579,(R (R Z7592 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z748 71),Z5254,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1750 102),(R Z6008 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2660,(R Z6868 u68 68),Z2660,Z2660⟩,⟨Z3778,(R Z7810 u104 104),Z3778,Z3778⟩⟩,⟨⟨Z969,(R (R Z5385 u90 90) u107 107),Z969,Z969⟩,⟨(R u102 Z1903 102),Z6284,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2940 57),Z7141,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4219 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36903 ok36903)
