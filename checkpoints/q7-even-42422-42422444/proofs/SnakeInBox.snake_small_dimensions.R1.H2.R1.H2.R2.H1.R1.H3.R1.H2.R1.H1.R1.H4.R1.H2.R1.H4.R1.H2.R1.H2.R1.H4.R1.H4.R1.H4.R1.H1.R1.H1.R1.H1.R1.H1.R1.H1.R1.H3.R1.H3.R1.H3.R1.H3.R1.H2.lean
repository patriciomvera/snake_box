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
private def s41220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195179) (lf 101166881472560) (lf 90117)) (node (lf 2886000675) (lf 116554004594699) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 7822320312737077985344) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134568224772871192612) (lf 693631312992616460) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 11610988677) (lf 3473749) (lf 11610988677) (lf 11610988677)) (node (lf 129205167022243) (lf 7822194192156302082076) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 119860995244116) (lf 7449731143) (lf 7449731143)) (node (lf 58830516477995) (lf 6493992585651732906004) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10537312403) (lf 3441021) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 1116987273641377836) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 1103473177566429196) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 7969714100451206758426) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638235) (lf 116553870131211) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893935505438) (lf 1053952271081603126) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195727) (lf 972874284790382640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 6494019616045590200356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3359031) (lf 8560262124484747264048) (lf 1204359)) (node (lf 6778298403) (lf 119856096297046) (lf 6778298403) (lf 6778298403)) (node (lf 5436416069) (lf 8412724209487914467392) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 7305649320498383061004) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433739) (lf 3277151) (lf 1433739) (lf 1433739)) (node (lf 11068262641749675245580) (lf 1116978477548355612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513262256791027728) (lf 1053962166686400598) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1941613) (lf 936830091722784788) (lf 1941613) (lf 1941613))) (node (node (lf 86871553228934) (lf 85771235541020) (lf 86871553228934) (lf 86871553228934)) (node (lf 20669939748) (lf 7822320301741961707564) (lf 20669939748) (lf 20669939748)) (node (lf 12691900403601495457864) (lf 1103478675795738646) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775456473) (lf 7674611231267590848538) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228128799) (lf 442379) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421881) (lf 136347495612470) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517712) (lf 1103500668712976446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 8560145024297365651492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 1044953873154637912) (lf 4630618117)) (node (lf 3691372583) (lf 1053962168632688730) (lf 3691372583) (lf 3691372583)) (node (lf 127557846040777) (lf 8412670170690432434248) (lf 127557846040777) (lf 127557846040777)) (node (lf 135805726941383) (lf 891813890684928012) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 663569) (lf 3457383) (lf 663569) (lf 663569)) (node (lf 6936768500368374268044) (lf 8412670146501176623132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 8486511200076538052698) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994831) (lf 6494001593950499291158) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118759605141652) (lf 981870490002604060) (lf 118759605141652) (lf 118759605141652)) (node (lf 34638576050203) (lf 1026915279752052780) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278171) (lf 1103490771094913056) (lf 51133398278171) (lf 51133398278171)) (node (lf 208915397443676) (lf 6272640670563140157472) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14966579351) (lf 1035930177937129530) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 15704342582) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564843680) (lf 1103509466550960216) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326229) (lf 101166210383910) (lf 3326229) (lf 3326229)))) (node (node (node (lf 614411) (lf 3162443) (lf 8191291226307494019142) (lf 614411)) (node (lf 860197) (lf 15301640203) (lf 860197) (lf 860197)) (node (lf 15906463885) (lf 125357748158536) (lf 15906463885) (lf 15906463885)) (node (lf 66527500738633) (lf 6272586620770541846548) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 125354795368476) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 126458870415456) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 1044936278686892054) (lf 679987) (lf 679987))) (node (node (lf 8043618172539944263818) (lf 900814492534374444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855786745484361882) (lf 128654404042796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 101166210834470) (lf 120410617757850) (lf 120410617757850)) (node (lf 16577716415) (lf 7305766425083811184672) (lf 16577716415) (lf 16577716415))) (node (node (lf 15100813471) (lf 1035933476472012864) (lf 15100813471) (lf 15100813471)) (node (lf 46734143692867) (lf 1026922976333447226) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 7305577262904345001996) (lf 15772442787) (lf 15772442787)) (node (lf 3522845) (lf 8191246172719034187814) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286731) (lf 3326251) (lf 1044936280431722544) (lf 286731)) (node (lf 11208532131) (lf 981901276328181844) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 954868679890862144) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130307766132901) (lf 8559982881516640485388) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385041) (lf 3408215) (lf 385041) (lf 385041)) (node (lf 8633913990596238000266) (lf 8633850931400998748188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 8634085149367948017748) (lf 14966989007) (lf 14966989007)) (node (lf 109412288167125515646877738) (lf 6494001592850987663380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14295474325) (lf 3383707) (lf 14295474325) (lf 14295474325)) (node (lf 97318457409680) (lf 8412553061706957799468) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 1103490769752735756) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7305649328194964455450) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223348365) (lf 119855827861558) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 1008922871206674486) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 16443179076) (lf 15101321375) (lf 15101321375)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3359035) (lf 111063023042628) (lf 1335435)) (node (lf 3020201989) (lf 125353654517846) (lf 3020201989) (lf 3020201989)) (node (lf 5973352521) (lf 9150593972437638709312) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 747674508521160716) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1695879) (lf 3440993) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 8633913981795782049820) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 1035951066443415638) (lf 15101206729) (lf 15101206729)) (node (lf 1639370194860933164) (lf 7969885233938512265236) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12416458903) (lf 864776899422322716) (lf 12416458903) (lf 12416458903)) (node (lf 34638307680295) (lf 8633977040986658373676) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1103500666028621846) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956054201) (lf 855785094605422618) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375596059) (lf 864793392096739386) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744825) (lf 14630469686) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944727638820388896) (lf 134704133701700) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 7674737351848366751806) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 1026943869671735392) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233317385788735498) (lf 981894675970048072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394278) (lf 7305766414088694906892) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3457387) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 1026906483659030556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 8634103167064992415834) (lf 14295916691) (lf 14295916691)) (node (lf 16040911055) (lf 7969741119849947774998) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590831888008332066826) (lf 1026906486276390940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 8265123224305089069100) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 1103473179177041956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007277) (lf 7305658338692754096160) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293663) (lf 12483387450) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 8633941019886220738618) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1103512766159634536) (lf 7181475939) (lf 7181475939)) (node (lf 3277079) (lf 972878685722574886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1663115) (lf 3293515) (lf 8560289158177139441734) (lf 1663115)) (node (lf 58827831877675) (lf 15435874315) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756332376204) (lf 9150639012831959007304) (lf 129756332376204) (lf 129756332376204)) (node (lf 136904835916005) (lf 7305604288900155785236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 9150638988642703196188) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429617172) (lf 136354475212896) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2007251) (lf 7674737329858134196246) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 981879285827190828) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 981886979388424246) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 1103500667102363686) (lf 6241869853) (lf 6241869853)) (node (lf 140753998954686) (lf 7969885240535582031904) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 15100813469) (lf 954873081225707592) (lf 15100813469) (lf 15100813469)) (node (lf 11953868501719538221060) (lf 8412697184591615311930) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731139264581) (lf 8191020978444014092300) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277089) (lf 8191327237512327004198) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3506477) (lf 972874282441408560) (lf 548899)) (node (lf 11476983971) (lf 1026937269984591883) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 9150539929242110165056) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008066820260004) (lf 7010483400919983849484) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647215) (lf 3277145) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 900805692213346332) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 125358553464916) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 828759098391920660) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 9060401163) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 864785692227010604) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1103466581033435156) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 828753601236353050) (lf 16712130791) (lf 16712130791))) (node (node (lf 720662262378037388) (lf 123151745204235) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325103) (lf 14227767350) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 118759604838488) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7674638258362913259556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3506491) (lf 909835988728627270) (lf 1597603)) (node (lf 94569074278532) (lf 1138774) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013063) (lf 8634112159970596012096) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805726957799) (lf 7453250294686092181516) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7600842271574581133446) (lf 3375461) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 8412580074508629049372) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 1053967664244621398) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941733) (lf 5903651740395191353366) (lf 1941733) (lf 1941733))) (node (node (lf 14563942549) (lf 900805696709787676) (lf 14563942549) (lf 14563942549)) (node (lf 65425170161703) (lf 8043735273822407524396) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1103469879971020826) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 7674737332057157451802) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805829787) (lf 954865384644313146) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171361) (lf 1053965465221333046) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 1103500669249847366) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 8560262117887677497380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3342661) (lf 936857579513495620) (lf 1237127)) (node (lf 126455515504774) (lf 15033171979) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698504387) (lf 1117002666804428872) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 7674737324360576057356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 3260783) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 8412697168098940895260) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 9150621008329054142554) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7305676347593705472022) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 1053928084040663068) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 8412724198492798189612) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825607806998102042) (lf 134702523777060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249001711) (lf 828755800662294560) (lf 17249001711) (lf 17249001711))) (node (node (lf 10625612834976808796176) (lf 954868683179196480) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 954865381355978810) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779)) (node (lf 3195163) (lf 7305766428382346068006) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9887580933094851559428) (lf 3244369) (lf 8781695136252470034526) (lf 9887580933094851559428)) (node (lf 102816082665643) (lf 15704342539) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 1026937269984608340) (lf 5436465227) (lf 5436465227)) (node (lf 1117020816129425608) (lf 6272613642368306118676) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 900814488306368556) (lf 12819226791) (lf 12819226791)) (node (lf 134154714497172) (lf 136354743648356) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023603) (lf 7969930271034297679894) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 11543830572) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1116994970222805046) (lf 1564735) (lf 1564735)) (node (lf 12839366271999406669852) (lf 1103478677137915946) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105569) (lf 6272640672762163413028) (lf 2105569) (lf 2105569))) (node (node (lf 12953329809) (lf 1026930675263766600) (lf 12953329809) (lf 12953329809)) (node (lf 47834058006599) (lf 9150593969139103825978) (lf 47834058006599) (lf 47834058006599)) (node (lf 55531981545509) (lf 7305586270103599759372) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211559) (lf 891813892698193962) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 8191246178216592326704) (lf 1204357)) (node (lf 15235113123) (lf 14227767307) (lf 15235113123) (lf 15235113123)) (node (lf 5973286983) (lf 12885606464) (lf 5973286983) (lf 5973286983)) (node (lf 61029942616103) (lf 8560009903114404757516) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 3440987) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 1008892084880850972) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 9150639019429028773972) (lf 1712209) (lf 1712209)) (node (lf 1071986469458690218) (lf 891813891221798932) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1252030385236402194) (lf 774704906874748956) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 134702523645972) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161192) (lf 6494019610548032061466) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 846764701413179532) (lf 126452897726518) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 125351037157430) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 134706147819630) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 891813892295540772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3277119) (lf 1044943977549987910) (lf 303109)) (node (lf 1026915284114751620) (lf 1026940570868416602) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118761216090310) (lf 136352327729216) (lf 118761216090310) (lf 118761216090310)) (node (lf 135805324288167) (lf 7453277316283856453644) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473613) (lf 3506533) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511117) (lf 8633977032190565351452) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933443) (lf 15704342614) (lf 5704933443) (lf 5704933443)) (node (lf 1648378493627121710) (lf 6125057705276382412822) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 118757994446996) (lf 85770967367708) (lf 118757994446996) (lf 118757994446996)) (node (lf 93696104730988573316399126) (lf 116559775957036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885001) (lf 1103478676466827296) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 6272631663363885400096) (lf 1007675) (lf 1007675))) (node (node (lf 10671579287) (lf 102260353220619) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 1053967664244621366) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 1103509465611436106) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 7674638259462424887334) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3260743) (lf 972891874627551300) (lf 1138699)) (node (lf 401447) (lf 1035953267681312868) (lf 401447) (lf 401447)) (node (lf 129207314768067) (lf 8634085142770878251080) (lf 129207314768067) (lf 129207314768067)) (node (lf 7047274597) (lf 8560262104693537964044) (lf 7047274597) (lf 7047274597))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 8486511165991677591580) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 8486529217773582450784) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 8191147084731138834454) (lf 1007699) (lf 1007699))) (node (node (lf 120409073901723) (lf 1116978478555529244) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221098) (lf 8634103141776224976940) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 1103509463061299236) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248936127) (lf 7305703374689027883040) (lf 17248936127) (lf 17248936127))) (node (node (lf 10805829789) (lf 981890277923356683) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 8634031091878768312378) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 6493920523659648335884) (lf 15772475619) (lf 15772475619)) (node (lf 3375389) (lf 999890383050145830) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10537279629) (lf 3277139) (lf 10537279629) (lf 10537279629)) (node (lf 129205167038635) (lf 16644137080) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 1117009263874195540) (lf 5302214727) (lf 5302214727)) (node (lf 136355080077512) (lf 7305631310497920057364) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5704425491) (lf 3219847) (lf 5704425491) (lf 5704425491)) (node (lf 1450033) (lf 1008900880973873196) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 134701181263908) (lf 52232775720983) (lf 52232775720983)) (node (lf 1108019663920054450) (lf 828750302701420570) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10478164980977407000588) (lf 102258474139659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356211759) (lf 1116998268757737526) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909938767) (lf 134701986119728) (lf 52232909938767) (lf 52232909938767)) (node (lf 17248821441) (lf 7305658340891777351716) (lf 17248821441) (lf 17248821441))) (node (node (lf 8265006124671624773776) (lf 13422362635) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027664488512367419458) (lf 126456320278586) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 59930162274341) (lf 6272586616372495335436) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408169) (lf 972870983906525226) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 891813893100847152) (lf 155653)) (node (lf 3422871587) (lf 116557561380948) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 900825484362317888) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13134568226422339960868) (lf 7305604284502109274124) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 11611119757) (lf 3490133) (lf 11611119757) (lf 11611119757)) (node (lf 6862972516324592599178) (lf 774704903586414620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 9150566961834990714964) (lf 7449862223) (lf 7449862223)) (node (lf 109412288176133265261609034) (lf 828752501322055700) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14295408787) (lf 3473789) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 7084387488397454164012) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 1103475376589717516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 8560009910810986151962) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 116557561364534) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 13422362678) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321435) (lf 1103503966308384816) (lf 15101321435) (lf 15101321435)) (node (lf 3260675) (lf 828755800930730020) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3408183) (lf 891817192172601406) (lf 1335431)) (node (lf 368677) (lf 123154362794070) (lf 368677) (lf 368677)) (node (lf 57730333745221) (lf 8486511185782886891584) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 6272640659568023879692) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695883) (lf 3318163) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786292772) (lf 7822257242551085383708) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448521) (lf 14630469718) (lf 14027448521) (lf 14027448521)) (node (lf 7315742821) (lf 972858889278619668) (lf 7315742821) (lf 7315742821))) (node (node (lf 10805764245) (lf 837755301658050588) (lf 10805764245) (lf 10805764245)) (node (lf 20669939732) (lf 900814489246040108) (lf 20669939732) (lf 20669939732)) (node (lf 12691900407449987498056) (lf 134702523662358) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456441) (lf 8191120065332397817882) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375612447) (lf 1138742) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 1008926169741606966) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517664) (lf 1103509464806129726) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195149) (lf 891802890871013412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 1071984267011932264) (lf 2483200005)) (node (lf 6912663591) (lf 1053962168901124186) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 8634031099575349706824) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 972878683977744396) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 116558702215196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102157552558725185994768402) (lf 8634085152666482901082) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 131407411994799) (lf 828753600967917590) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269787) (lf 1008892087498440732) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1053936877918928940) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 1103496268653133856) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105589) (lf 6494001599448057430048) (lf 2105589) (lf 2105589))) (node (node (lf 14966841503) (lf 1053944576446644282) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 1117021358502264886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214162190496) (lf 1044953869060997208) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155211) (lf 3195211) (lf 8560226107782356140102) (lf 1155211)) (node (lf 860209) (lf 15301959780) (lf 860209) (lf 860209)) (node (lf 15906513037) (lf 9150611991234194735176) (lf 15906513037) (lf 15906513037)) (node (lf 8121032805) (lf 828747003763834900) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429731908) (lf 9150621011627589025888) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13651140118577370775602) (lf 891795194289618966) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 8043618171440365453450) (lf 954857688062918700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 9150638997438796218412) (lf 12953559227) (lf 12953559227)) (node (lf 999919527894007962) (lf 134701315031078) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16040845503) (lf 891800691847757856) (lf 16040845503) (lf 16040845503))) (node (node (lf 123708011454623) (lf 12886007872) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 1053944574500323386) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 7453151215494289850380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178785) (lf 8560181054193896308774) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3391789) (lf 7305766433879904206896) (lf 548875)) (node (lf 11476967587) (lf 1008922873824018516) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 8265096213702441074752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008067021611234) (lf 6125039685380314759180) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 647185) (lf 3424599) (lf 647185) (lf 647185)) (node (lf 8633913991695749628042) (lf 94568469331996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 123159530176596) (lf 16040730831) (lf 16040730831)) (node (lf 131407546245323) (lf 828753600833699860) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295408773) (lf 85770966892555) (lf 14295408773) (lf 14295408773)) (node (lf 864788446912544912) (lf 8633913990591875072044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 891789700288266252) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 7453223280784909303834) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638229) (lf 119852807667723) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575611) (lf 1026937269984591926) (lf 12953575611) (lf 12953575611)) (node (lf 14967070927) (lf 134703463465030) (lf 14967070927) (lf 14967070927)) (node (lf 3326211) (lf 792723698934480932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3391803) (lf 114361557975108) (lf 1597579)) (node (lf 6778363941) (lf 126452897726550) (lf 6778363941) (lf 6778363941)) (node (lf 7047094345) (lf 8634103152771341254720) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777123) (lf 7305658327697637818380) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 102265050841116) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 1053965465221333078) (lf 14027399313) (lf 14027399313)) (node (lf 15906726117) (lf 8191246162823429537812) (lf 15906726117) (lf 15906726117))) (node (node (lf 14563942551) (lf 864776894657298443) (lf 14563942551) (lf 14563942551)) (node (lf 34638307680279) (lf 109962706092076) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272277) (lf 1103503964563554326) (lf 15101272277) (lf 15101272277)) (node (lf 136904835801273) (lf 101165405077530) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228112407) (lf 864793387331960843) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 1117012562409111606) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179345) (lf 134704670638148) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 7969885242734605287460) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 8560181067388035842110) (lf 11074117765)) (node (lf 95668720124038) (lf 1035951068658057312) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198019) (lf 1026930672914841672) (lf 13893198019) (lf 13893198019)) (node (lf 8781695141208057757862) (lf 891789696731480076) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 3539307) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 10469687324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 125358956118106) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 8191102048734865047574) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590957989897410068490) (lf 1035913685262712860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 8634058105779951190060) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961242) (lf 1103475378200330276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007229) (lf 7674593220167616217120) (lf 2007229) (lf 2007229))) (node (node (lf 53328528777233) (lf 1116994971229945914) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 105565599039546) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1071984262918291560) (lf 7181492323) (lf 7181492323)) (node (lf 3293463) (lf 999900283486847014) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155085) (lf 3342667) (lf 8781650087062056714310) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 15436177510) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15839346828) (lf 136352864600136) (lf 15839346828) (lf 15839346828)) (node (lf 128108608659657) (lf 7969687075554907602964) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 126459138850916) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007219) (lf 7969885235038023893014) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 981879282806915083) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 1008908577555300406) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1103509463195516966) (lf 6510321749) (lf 6510321749)) (node (lf 140753462083774) (lf 8560181050895361425440) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 106113677893777) (lf 109960223178824) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940559313576148996) (lf 119859250413626) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139264549) (lf 8559955859918876213260) (lf 57731139264549) (lf 57731139264549)) (node (lf 3326241) (lf 8560262118987189125158) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 9518817198302440800260) (lf 3522861) (lf 999895880608284720) (lf 9518817198302440800260)) (node (lf 12013854883) (lf 1035944471588290644) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 981890277923536960) (lf 4899528773) (lf 4899528773)) (node (lf 1099008067021611172) (lf 720652910756888588) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9961593105864873607178) (lf 3342681) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 24741897609229) (lf 954848888547098652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 9150611997831264501844) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 7305703368091958116372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 47830836371475) (lf 123154362793995) (lf 47830836371475) (lf 47830836371475)) (node (lf 450611) (lf 8043645201829859950636) (lf 450611) (lf 450611)) (node (lf 66526963769431) (lf 1103473178103300116) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023655) (lf 7305658335394219212826) (lf 2023655) (lf 2023655))) (node (node (lf 846764701413228692) (lf 123154631229494) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819325087) (lf 1117009263874179126) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 134705074077790) (lf 53332690051153) (lf 53332690051153)) (node (lf 3547567) (lf 7969786163542802956324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 936857586492899398) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 136348502523990) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035271) (lf 126456722931776) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 828759097855049740) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3391845) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 105563585773596) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 15301640278) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 828747003898052630) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139157) (lf 954848891969896476) (lf 14564139157) (lf 14564139157)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 134702523695130) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854496202495295672) (lf 7969885237237047148570) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805829783) (lf 954865381221548043) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 15033172022) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 1103509465343000646) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3162439) (lf 972886377069330500) (lf 1368199)) (node (lf 1035923583015338118) (lf 15033524320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772246211) (lf 119860189937736) (lf 15772246211) (lf 15772246211)) (node (lf 1908841) (lf 7969885229540465754124) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3285391) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 119857237147676) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 128657491050586) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 828759098526138390) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 10470088732) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 8634085127377715462188) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 134701180813348) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249001695) (lf 7305676353091263610912) (lf 17249001695) (lf 17249001695))) (node (node (lf 10625756950164884652048) (lf 954868679756480523) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6644359235) (lf 8043735281518988918842) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235)) (node (lf 3244315) (lf 891803990382641190) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887652990688889487364) (lf 3260753) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 15704612970) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 1035944469373567060) (lf 5436465223) (lf 5436465223)) (node (lf 136355080093924) (lf 828750302298767380) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 954857684640120876) (lf 16040452263) (lf 16040452263)) (node (lf 134154915848340) (lf 128658296356966) (lf 134154915848340) (lf 134154915848340)) (node (lf 1859795) (lf 8191291199919214952470) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521685) (lf 11543085067) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356244535) (lf 1008911876090232886) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1103509463463952426) (lf 1826911) (lf 1826911)) (node (lf 2105537) (lf 6494001601647080685604) (lf 2105537) (lf 2105537))) (node (node (lf 15100813457) (lf 1053952273028038728) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 8634103149472806371386) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 7453160222693544607756) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227943) (lf 909828291207708714) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 8560181059691454447664) (lf 1335429)) (node (lf 8338730055520019054755) (lf 14228217940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1116998268757917760) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 6272631652368769122316) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 3490139) (lf 1433745) (lf 1433745)) (node (lf 59926672416805) (lf 1026906483658768412) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 136353669906516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1071986469458493610) (lf 936849887495585812) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1252047977422446610) (lf 774704900767711243) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12550824099) (lf 8633941012189639344172) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 1103490770289606676) (lf 66526426865737) (lf 66526426865737)) (node (lf 206716307161176) (lf 828755800259641370) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 128651921014838) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 126450683002934) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 134702925643838) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 936849888569327652) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3309887) (lf 1071965575314260038) (lf 565253)) (node (lf 125355869642884) (lf 1026940568519524363) (lf 125355869642884) (lf 125355869642884)) (node (lf 127557309112518) (lf 954873077937373256) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608413863) (lf 8560081960708442816524) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3539301) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1117021358502264918) (lf 5704933395) (lf 5704933395)) (node (lf 1648378493358686254) (lf 6272631657866327261206) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 972878685320429716) (lf 85767678558219) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 792721503602212896) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007725) (lf 6493992592248802672672) (lf 1007725) (lf 1007725))) (node (node (lf 12819095707) (lf 981886982408585274) (lf 12819095707) (lf 12819095707)) (node (lf 7121298999747529801888) (lf 15301640246) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214564909264) (lf 1103500669920936016) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195157) (lf 7969786164642314584102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106507) (lf 3293511) (lf 1044949469739221060) (lf 106507)) (node (lf 7046832167) (lf 1053967666190827620) (lf 7046832167) (lf 7046832167)) (node (lf 8634058124478159274122) (lf 123158724870216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500755017) (lf 5682272796012252938260) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 3359091) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 123155772080156) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076869) (lf 8634103170363527299168) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007667) (lf 855785094336987158) (lf 1007667) (lf 1007667))) (node (node (lf 120409073868947) (lf 94567060127788) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 125355869110316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489244874) (lf 1103512761596231716) (lf 122060489244874) (lf 122060489244874)) (node (lf 17248805055) (lf 8560081971703559094304) (lf 17248805055) (lf 17248805055))) (node (node (lf 106113677910173) (lf 981890281211904064) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 116560715481146) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 828743704692031500) (lf 15504007363) (lf 15504007363)) (node (lf 3391773) (lf 1044926379994939430) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11611021453) (lf 3375445) (lf 11611021453) (lf 11611021453)) (node (lf 102816082649251) (lf 774704901438930972) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 8265123246295321624660) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227))) (node (node (lf 5704491029) (lf 3375485) (lf 5704491029) (lf 5704491029)) (node (lf 3288719405) (lf 1026915279751790636) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 1103463281961631756) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 7010483408616565243930) (lf 2040053) (lf 2040053))) (node (node (lf 10478164982626875768844) (lf 105562176487478) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 34638576148527) (lf 954873077803057206) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 1103490772168654896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162371) (lf 7674593222366639472676) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 13422911560) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347394) (lf 128655343566906) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 13134568226422340206660) (lf 6493947545257412608012) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3457321) (lf 7674737340853250474026) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 548869) (lf 3260715) (lf 936849889374634032) (lf 548869)) (node (lf 6644097059) (lf 981901276059746388) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132963) (lf 7453178237092054122508) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 8412490002516081475612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 8412724220483030745172) (lf 14027448523) (lf 14027448523)) (node (lf 109412288176133265261609002) (lf 8560027921910960783380) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 117108525670547) (lf 3506557) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 7822257251347178405932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 1103478675124649996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 6272631660065350516762) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186389) (lf 9060401206) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732412989545260630046) (lf 116554004594742) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195679) (lf 1103509463866605616) (lf 123710025195679) (lf 123710025195679)) (node (lf 3285391) (lf 7010528450110397169700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3424567) (lf 1044939579503476798) (lf 1597575)) (node (lf 6778363941) (lf 123154631229526) (lf 6778363941) (lf 6778363941)) (node (lf 5973286981) (lf 8634085138372831739968) (lf 5973286981) (lf 5973286981)) (node (lf 108203214755541699262988326) (lf 6494001588452941152268) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302663) (lf 3375457) (lf 1302663) (lf 1302663)) (node (lf 11068532857727317475340) (lf 8043618171436002656284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206735) (lf 1117012562409111638) (lf 15101206735) (lf 15101206735)) (node (lf 7315742765) (lf 999880487445495828) (lf 7315742765) (lf 7315742765))) (node (node (lf 12416376981) (lf 837755296490422283) (lf 12416376981) (lf 12416376981)) (node (lf 169328146415636) (lf 8043681230626878980140) (lf 169328146415636) (lf 169328146415636)) (node (lf 12691900407449987481672) (lf 1103490770423824406) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141303956185305) (lf 828759098794573850) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2080595991) (lf 136348502523958) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1026940568519524406) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600452128) (lf 1044939575409836094) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244301) (lf 972867685371641892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 891817184522174526) (lf 4630683653)) (node (lf 56628540137507) (lf 14630871130) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256455500754599946) (lf 116561655005256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805189808295) (lf 1044936278015803404) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3391851) (lf 5436088337) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 9150539909450900865052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 123159932829786) (lf 14698586323) (lf 14698586323)) (node (lf 16040943823) (lf 747680006079299606) (lf 16040943823) (lf 16040943823))) (node (node (lf 50031738724379) (lf 1008892084880637963) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 11543429164) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 1103500666699710496) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 8191210140627843104918) (lf 12483354682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602263833815416992) (lf 16643981366) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 1103512765085892696) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 909828290939273254) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1269899) (lf 3244363) (lf 8191327255104513048646) (lf 1269899)) (node (lf 1333122667527847972) (lf 1117018060974129252) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15839396042) (lf 126457259802696) (lf 15839396042) (lf 15839396042)) (node (lf 7047258185) (lf 7010456383720266088468) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013707411) (lf 3539315) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 126454307012636) (lf 11879702695) (lf 11879702695)) (node (lf 12544200349672429731860) (lf 128657893703776) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023669) (lf 972859988790247446) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 954857684640038923) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 136350985551916) (lf 12685107373) (lf 12685107373)) (node (lf 6510321755) (lf 1103490771497566246) (lf 6510321755) (lf 6510321755)) (node (lf 140753999085790) (lf 1044923081460056096) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10805813393) (lf 12885426187) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021381) (lf 12482953274) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 7969930279830390702118) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 891809487940780080) (lf 286739)) (node (lf 12013838499) (lf 1008922874092453972) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 8412670166292385923136) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 6272613637970259607564) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 385035) (lf 3490135) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 837755296490635292) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 9150593983432754987092) (lf 13893198023) (lf 13893198023)) (node (lf 131407546245291) (lf 7305658332095684329492) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117108525670533) (lf 102263641554955) (lf 117108525670533) (lf 117108525670533)) (node (lf 105564995960976) (lf 102266124582956) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106603593) (lf 1103500665357533196) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 7674584209669826576410) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914654638221) (lf 119856096297014) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575599) (lf 1035944469373550646) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 134704134553680) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3440955) (lf 118759604551748) (lf 1335443)) (node (lf 125905692565667) (lf 128652189450326) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 125357211287616) (lf 7047159881) (lf 7047159881)) (node (lf 128108608643271) (lf 8560036924712169029644) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 130304007577771) (lf 7822284264148849655836) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206673) (lf 15033172054) (lf 15101206673) (lf 15101206673)) (node (lf 1941739) (lf 8560181044298291658772) (lf 1941739) (lf 1941739))) (node (node (lf 14564139159) (lf 864776899690758172) (lf 14564139159) (lf 14564139159)) (node (lf 30239992635415) (lf 9150485875051465343020) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026697) (lf 1103509462121775126) (lf 136903762026697) (lf 136903762026697)) (node (lf 9445854497302812360920) (lf 891813891624452122) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6375596055) (lf 900822189115768890) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 1026943867054456886) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490649) (lf 134705744511044) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162383) (lf 7969930278730879074340) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 7969930293024530235454) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1053965467436007520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 1053952271081717832) (lf 14698537163) (lf 14698537163)) (node (lf 9076843046387410583718) (lf 972854491232108556) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 3178861) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 1116978477548617756) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (node (lf 1076488969238724782) (lf 8560036930209727168534) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 102815008792731) (lf 1035913685531148316) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 119858310889516) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 1103478676735262756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1941693) (lf 7969741125347505913888) (lf 1941693) (lf 1941693))) (node (node (lf 53330676293661) (lf 900825487650652224) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570601027) (lf 9150449853951027707962) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 5534689831825006821388) (lf 6913024067) (lf 6913024067)) (node (lf 3326231) (lf 1044936279760633894) (lf 3326231) (lf 3326231)))) (node (node (node (lf 24740957921293) (lf 3178833) (lf 8191327260602071187536) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 1117019160485757030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15839395980) (lf 981901273039814740) (lf 15839395980) (lf 15839395980)) (node (lf 136904835915977) (lf 8559982885914686996500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 837764092583657516) (lf 12819226795) (lf 12819226795)) (node (lf 134154915848402) (lf 128658162139236) (lf 134154915848402) (lf 134154915848402)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 1008900883591462956) (lf 51129505521691) (lf 51129505521691)) (node (lf 12684992669) (lf 1026922976333217846) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1044926381270302758) (lf 6510321693) (lf 6510321693)) (node (lf 135255903944894) (lf 7969930276531855818784) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 123705863938193) (lf 981894678989979720) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940565910847266820) (lf 8412724206189379584058) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 59930162520133) (lf 8781316788803793485836) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359011) (lf 7305703380186586021930) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 7674737344151785357360) (lf 1106053)) (node (lf 15235080355) (lf 1053958870366240852) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 1008911876090413120) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7305631306099873546252) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 3359067) (lf 1187979) (lf 1187979)) (node (lf 59926403964965) (lf 85767678771228) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 126458065109076) (lf 16040714439) (lf 16040714439)) (node (lf 129207851638955) (lf 8560081965106489327636) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47832446984211) (lf 1105931) (lf 47832446984211) (lf 47832446984211)) (node (lf 483379) (lf 8265006130714777223212) (lf 483379) (lf 483379)) (node (lf 66526426882121) (lf 1103475377126588436) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 7453232287984164061210) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228684) (lf 125351036895243) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864796144299262110) (lf 119852807929910) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690051105) (lf 134705745166440) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 8560081973902582349860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3162431) (lf 972886383511928902) (lf 106501)) (node (lf 1026915284114751620) (lf 136348770959446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 128655746220096) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407277777063) (lf 792710504794947596) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 139277) (lf 3424613) (lf 139277) (lf 139277)) (node (lf 97318390243469) (lf 8043681221830785957916) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1117018059967332438) (lf 5839167571) (lf 5839167571)) (node (lf 1941677) (lf 6125039690877872898070) (lf 1941677) (lf 1941677))) (node (node (lf 14564139169) (lf 954848888546885643) (lf 14564139169) (lf 14564139169)) (node (lf 11437512784544503578646) (lf 8412670155297269645356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272265) (lf 1103490770692259866) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 8560262112390119358490) (lf 1007723) (lf 1007723))) (node (node (lf 12819112095) (lf 954865384912748602) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 1117015860944044086) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441489) (lf 1044943973456347206) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1630343) (lf 3211591) (lf 999907975236206660) (lf 1630343)) (node (lf 3288653861) (lf 1117015861950873696) (lf 3288653861) (lf 3288653861)) (node (lf 15772377291) (lf 9150566955237920948296) (lf 15772377291) (lf 15772377291)) (node (lf 66527500755045) (lf 8560181039900245147660) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 936845490254913676) (lf 3309935) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7449485359) (lf 9150566931048665137180) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 9150639022727563657306) (lf 51132995625029) (lf 51132995625029)) (node (lf 974899) (lf 792716002353086486) (lf 974899) (lf 974899))) (node (node (lf 120409073885339) (lf 10469212171) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 123156845821996) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1103490771363348516) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249001663) (lf 828759099197227040) (lf 17249001663) (lf 17249001663))) (node (node (lf 87046201075363972919820304) (lf 105562176667712) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 8265096210403906191418) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635)) (node (lf 3277083) (lf 936839987327434790) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887652997285959254020) (lf 3293521) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1053958868151484500) (lf 6376005711) (lf 6376005711)) (node (lf 128108541542600) (lf 7010483405318030360596) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 94563771793452) (lf 16040583343) (lf 16040583343)) (node (lf 48934106587207) (lf 136354877866086) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 6125039693076896153626) (lf 1859763) (lf 1859763))) (node (node (lf 10478164982626875818004) (lf 11543863340) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356244527) (lf 1026926274868150326) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 134702523875376) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018081) (lf 828753601907441700) (lf 17249018081) (lf 17249018081))) (node (node (lf 15101075617) (lf 1053952273296474184) (lf 15101075617) (lf 15101075617)) (node (lf 56630687883331) (lf 125356808634426) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930430971941) (lf 6051225687487578062860) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260711) (lf 1044936280029069354) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 7969930285327948841008) (lf 1597573)) (node (lf 1351717) (lf 1117009264881107028) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 8412697187890150195264) (lf 48933703852101) (lf 48933703852101)) (node (lf 56631493189671) (lf 6493992581253686394892) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695889) (lf 3539291) (lf 1695889) (lf 1695889)) (node (lf 59926672416781) (lf 1053928081825644572) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010252492816) (lf 1008926169741606998) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1062978719843958954) (lf 1044936278552674324) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1252047979033116695) (lf 85770967105564) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12550824083) (lf 105564659515436) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 1103496267847827476) (lf 66526963769417) (lf 66526963769417)) (node (lf 206716307046488) (lf 7010528444612839030810) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214846491) (lf 128652189450294) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 128649974693942) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332555735073) (lf 1103490773108179006) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260681) (lf 1044936279626416164) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 972891881070067792) (lf 1409392645)) (node (lf 1368103) (lf 1026940571136852058) (lf 1368103) (lf 1368103)) (node (lf 127557845983430) (lf 8043735289215570313288) (lf 127557845983430) (lf 127557845983430)) (node (lf 131407143526599) (lf 855785093665898508) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 270353) (lf 3359079) (lf 270353) (lf 270353)) (node (lf 103915460010125) (lf 9150485866255372320796) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 16643981398) (lf 6107619411) (lf 6107619411)) (node (lf 13503516619794991923246) (lf 6493992586751244533782) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118759605059732) (lf 981870489734168604) (lf 118759605059732) (lf 118759605059732)) (node (lf 16644571321) (lf 981879282807259180) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 134702523744288) (lf 1794139) (lf 1794139)) (node (lf 1007709) (lf 7305649331493499338784) (lf 1007709) (lf 1007709))) (node (node (lf 14966579355) (lf 981886979388424203) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 1117018059967332406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1013431976446263456) (lf 1103509466014089296) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227925) (lf 8560081975002093977638) (lf 3227925) (lf 3227925)))) (node (node (node (lf 221195) (lf 3342663) (lf 1044953867785797700) (lf 221195)) (node (lf 860199) (lf 1053967666459263076) (lf 860199) (lf 860199)) (node (lf 15906513099) (lf 9150593976835685220424) (lf 15906513099) (lf 15906513099)) (node (lf 8121032807) (lf 675621312529612820) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570207763) (lf 3391859) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 9150593952646429409308) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076821) (lf 125359358771296) (lf 51133264076821) (lf 51133264076821)) (node (lf 811091) (lf 101165136642070) (lf 811091) (lf 811091))) (node (node (lf 6862900449933387776138) (lf 94561624227851) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844155546) (lf 9150611975841031946284) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489244826) (lf 1103478676869480486) (lf 122060489244826) (lf 122060489244826)) (node (lf 16577847519) (lf 891813892027105312) (lf 16577847519) (lf 16577847519))) (node (node (lf 123705863954589) (lf 1008911876090232843) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 9150539925943575281722) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7010429357724455305228) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 7674737338654227218470) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 6862963500321660567580) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731147) (lf 8412697198885266473044) (lf 7449731147) (lf 7449731147)) (node (lf 59930565173291) (lf 8560009907512451268628) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5704425477) (lf 3391869) (lf 5704425477) (lf 5704425477)) (node (lf 4362477615) (lf 1053936877918666796) (lf 4362477615) (lf 4362477615)) (node (lf 52232641470487) (lf 1103466580496564236) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007269) (lf 720660607338283034) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397525) (lf 109960223064118) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148511) (lf 109956934729782) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 1103496269726875696) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3187075) (lf 7969741127546529169444) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 1117002667811340360) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511682) (lf 9150639005135377612858) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13134568226422340206628) (lf 828747003226963980) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3522857) (lf 7969885246033140170794) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155659) (lf 3309867) (lf 999900284157935664) (lf 155659)) (node (lf 87650737709102135901454371) (lf 981901273039798283) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1035937878814244998) (lf 109964048269376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474425509) (lf 7969687071156861091852) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 253969) (lf 3359063) (lf 253969) (lf 253969)) (node (lf 8633913991695816810634) (lf 8486276978811053899804) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 8486511196778003169364) (lf 14027448519) (lf 14027448519)) (node (lf 109412288176133265261412394) (lf 6272640663966070390804) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10537312389) (lf 3539325) (lf 10537312389) (lf 10537312389)) (node (lf 105564995961004) (lf 8264979109117012951084) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511405016791359471638) (lf 134702523580428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 6493992588950267789338) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 9328836662) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 981901273039798326) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 1103512762401538096) (lf 15101321423) (lf 15101321423)) (node (lf 3293443) (lf 828759099465662500) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3522871) (lf 108863999754308) (lf 1204363)) (node (lf 827429) (lf 125353386082390) (lf 827429) (lf 827429)) (node (lf 7047028805) (lf 123158187999296) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118569510) (lf 828753600296828940) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433735) (lf 3408225) (lf 1433735) (lf 1433735)) (node (lf 11068532859376786243596) (lf 8412553052910864777244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085573321) (lf 1026943867054456918) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315693613) (lf 7674737328758622568468) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563860629) (lf 837755301926486044) (lf 14563860629) (lf 14563860629)) (node (lf 20669825044) (lf 8265042159511796252716) (lf 20669825044) (lf 20669825044)) (node (lf 123709622493385) (lf 1103496267982045206) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956185273) (lf 7453277323980437848090) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228112411) (lf 136348770959414) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1053962166686400566) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738332016672) (lf 134703462531140) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260685) (lf 1044925280483311652) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 999903577189679166) (lf 4630814725)) (node (lf 56628540203047) (lf 1117012563415990362) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 9150539933640156676168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266394310) (lf 1071957875780075532) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 3441003) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 981870486714236956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 9150593986731289870426) (lf 14295916739) (lf 14295916739)) (node (lf 16040943791) (lf 7305658333195195957270) (lf 16040943791) (lf 16040943791))) (node (node (lf 85231410240267290920763402) (lf 1026906483658555403) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 1116987273641639980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 50033349713947) (lf 1103509462792863776) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105533) (lf 747685503637438496) (lf 2105533) (lf 2105533))) (node (node (lf 1318945) (lf 12482723851) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8265006138411358617658) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1103509466953613406) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1400971) (lf 3260747) (lf 8560262136579375169606) (lf 1400971)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (node (lf 13960298636) (lf 128656283091016) (lf 13960298636) (lf 13960298636)) (node (lf 8121032777) (lf 693635711039127572) (lf 8121032777) (lf 8121032777))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 128653330300956) (lf 12819243183) (lf 12819243183)) (node (lf 12544200348022960848916) (lf 9150639026026098540640) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007267) (lf 1044917583901917206) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 94567060389932) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 954865381221548086) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1103496269055787046) (lf 6241869909) (lf 6241869909)) (node (lf 140753999085758) (lf 7674737335355692335136) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 12953329821) (lf 1116998269764829248) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565910847266882) (lf 1116994970223034426) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 59930430972003) (lf 7969660049559096819724) (lf 59930430972003) (lf 59930430972003)) (node (lf 3244321) (lf 8560226090190170095654) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 936845484885573680) (lf 548883)) (node (lf 15235063971) (lf 1026937272333533268) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 116561118134336) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099005867797004452) (lf 828750301761896460) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647199) (lf 3178841) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 864776894657511452) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 8634103163766457532500) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962059) (lf 8560036929110215540756) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 954848892909928580) (lf 109960223064075) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105564995944592) (lf 7822284272944942678060) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882133) (lf 1103464382010146836) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040055) (lf 6272640667264605274138) (lf 2040055) (lf 2040055))) (node (node (lf 103914386137229) (lf 123154362794038) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 1053958868151468086) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 134704671424600) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3449251) (lf 7453277329477995986980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3473723) (lf 122058139484228) (lf 1597587)) (node (lf 125905692565637) (lf 1106006) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 9150611986836148224064) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608643239) (lf 828755799320117260) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695919) (lf 3539297) (lf 1695919) (lf 1695919)) (node (lf 103915460059301) (lf 8265006121918684200988) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085524113) (lf 1117015860944044118) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906726061) (lf 7969930269934786052116) (lf 15906726061) (lf 15906726061))) (node (node (lf 12416458901) (lf 900805696441352220) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 954857684774584364) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1044917585177280534) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360888) (lf 891797393312874522) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375858207) (lf 900822184887795723) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 1035951066443415606) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179297) (lf 1103496271203270726) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 8560226089090658467876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 90169886736517) (lf 3227973) (lf 8560262132181328658494) (lf 90169886736517)) (node (lf 126455045701766) (lf 15033491552) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 13422477384) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 7453376395475658784780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 3162479) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 8265123215508996046876) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 126458467762266) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007735) (lf 828755799991205910) (lf 1007735) (lf 1007735))) (node (node (lf 120407194837147) (lf 1053928083772227612) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399583387) (lf 9150566939844758159404) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 792723702625468452) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140753864851644) (lf 8560036935707285307424) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 53330676293649) (lf 900825483422728203) (lf 53330676293649) (lf 53330676293649)) (node (lf 6644342851) (lf 109963645616186) (lf 6644342851) (lf 6644342851)) (node (lf 6913024035) (lf 5682263784414951669772) (lf 6913024035) (lf 6913024035)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395)))) (node (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 8560262142076933308496) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 15704580202) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1008922871206690900) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 6125039689778361270292) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 864785690750533676) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109332) (lf 9150639028225121796196) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023635) (lf 8560181045397803286550) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 1026915282100977708) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044787617948) (lf 12482723894) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241820701) (lf 1103512761730449446) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 8560262115688654241824) (lf 2105593) (lf 2105593))) (node (node (lf 123708011454621) (lf 1008916276754251848) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 59930162520101) (lf 5682272791614206427148) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162407) (lf 855785095679164458) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 7969885249331675054128) (lf 1138821)) (node (lf 12013887651) (lf 14228185172) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 1026926274868330560) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616135) (lf 7969714092754625363980) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187975) (lf 3391835) (lf 1187975) (lf 1187975)) (node (lf 59926403964941) (lf 981870486713974812) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 128657088397396) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458690250) (lf 101165002424340) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 47832447049751) (lf 136348502523915) (lf 47832447049751) (lf 47832447049751)) (node (lf 417811) (lf 8412580083304722071596) (lf 417811) (lf 417811)) (node (lf 53332287332425) (lf 1103478675661520916) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264484952) (lf 8191102050933888303130) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 846763051944411276) (lf 125353654517814) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 123151745466422) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 127555697860712) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 101166076166180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3244351) (lf 999907981276201030) (lf 172037)) (node (lf 125355399856260) (lf 1008926169741606923) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668971721) (lf 9150639008433912496192) (lf 128107668971721) (lf 128107668971721)) (node (lf 135805324288199) (lf 7305703363693911605260) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731789) (lf 3457381) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 8265042150715703230492) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 15435874390) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 101165808402580) (lf 954848892238331932) (lf 101165808402580) (lf 101165808402580)) (node (lf 11437512780695877238806) (lf 8634031084182186917932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 1103509462390210586) (lf 16711950553) (lf 16711950553)) (node (lf 1007707) (lf 6125057710773940551712) (lf 1007707) (lf 1007707))) (node (node (lf 14966595743) (lf 102263641784378) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695665) (lf 1035953265466703926) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622460577) (lf 1103500669518282826) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326223) (lf 7305703377987562766374) (lf 3326223) (lf 3326223)))) (node (node (node (lf 145140366835716) (lf 3227975) (lf 1044943972181000260) (lf 145140366835716)) (node (lf 319525) (lf 1117015862219309152) (lf 319525) (lf 319525)) (node (lf 129207314800843) (lf 8412724213885960978504) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273498697) (lf 8191264172823892541452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8412724189696705167388) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 136354072559706) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007715) (lf 7969786155846221561878) (lf 1007715) (lf 1007715))) (node (node (lf 102815008776339) (lf 10470121500) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 8486529189186280128556) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1103500666968145956) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248936159) (lf 792721499911225376) (lf 17248936159) (lf 17248936159))) (node (node (lf 10625756967207516225552) (lf 981890280943468608) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 8412670162993851039802) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603)) (node (lf 3326235) (lf 972868784883269670) (lf 3326235) (lf 3326235)))) (node (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 16643981323) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 14227783764) (lf 7449747535) (lf 7449747535)) (node (lf 136355080093896) (lf 720657308803399700) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1946329107) (lf 3187075) (lf 1946329107) (lf 1946329107)) (node (lf 8781505959783715651750) (lf 981879282806997036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 136355146301546) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 6272613645666841002010) (lf 1728691) (lf 1728691))) (node (node (lf 10478164982626875817996) (lf 102263641554998) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356244511) (lf 12885426230) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690001999) (lf 1103486374122078256) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249018049) (lf 7010510435711887654948) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454609) (lf 13422878792) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 9150611983537613340730) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 6125012663782550487052) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 891806189405896746) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 8191327243009885143088) (lf 1138823)) (node (lf 303139) (lf 1117009265149542484) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 119859653066816) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 7010501415318493364236) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 3178845) (lf 1302667) (lf 1302667)) (node (lf 59926403915789) (lf 10469425180) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 1026940568519524438) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1071985919098699946) (lf 891794094777991188) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10256777044239291965458) (lf 85765531074571) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 102266595197074) (lf 9150449846254446313516) (lf 102266595197074) (lf 102266595197074)) (node (lf 12691792317210438565960) (lf 1103509461987557396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956300009) (lf 7453250302382673575962) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214846487) (lf 1105974) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 704566) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 1103496270666399806) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 7969849213937586257956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 1044949475108126800) (lf 2483134469)) (node (lf 3691307043) (lf 1035947770123173978) (lf 3691307043) (lf 3691307043)) (node (lf 1044953874766045382) (lf 8265096218100487585864) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 127008828350631) (lf 101164465553420) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 401425) (lf 3408231) (lf 401425) (lf 401425)) (node (lf 130303739076749) (lf 954848888681562140) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 8412724223781565628506) (lf 5839151171) (lf 5839151171)) (node (lf 16040943847) (lf 738672806824542230) (lf 16040943847) (lf 16040943847))) (node (node (lf 118759605141654) (lf 981870486713761803) (lf 118759605141654) (lf 118759605141654)) (node (lf 1531963) (lf 1008900880974135340) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 134700912377888) (lf 51133398278219) (lf 51133398278219)) (node (lf 893021) (lf 8560027928508030550048) (lf 893021) (lf 893021))) (node (node (lf 12819095703) (lf 1026922976333217803) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 15435874358) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564909216) (lf 1103512764549021776) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277077) (lf 855785095410728998) (lf 3277077) (lf 3277077)))) (node (node (node (lf 352267) (lf 3457353) (lf 7969930297422576746566) (lf 352267)) (node (lf 401445) (lf 15301927012) (lf 401445) (lf 401445)) (node (lf 14027415693) (lf 8486529204579442917448) (lf 14027415693) (lf 14027415693)) (node (lf 7047274569) (lf 6125012668180596998164) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 8634103132980131954716) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 891813891356016662) (lf 811059) (lf 811059))) (node (node (lf 8043492070650799079562) (lf 837764092583575563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 846779546229620890) (lf 126455380754476) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489179290) (lf 134702523793446) (lf 122060489179290) (lf 122060489179290)) (node (lf 16577847487) (lf 1044936279357980704) (lf 16577847487) (lf 16577847487))) (node (node (lf 12953329823) (lf 1026926277217255488) (lf 12953329823) (lf 12953329823)) (node (lf 1017928978064261315) (lf 1008908577555529786) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15772442819) (lf 666609715228344332) (lf 15772442819) (lf 15772442819)) (node (lf 3490077) (lf 7969885243834116915238) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10537246853) (lf 3424597) (lf 10537246853) (lf 10537246853)) (node (lf 129205167055019) (lf 7379472334386467536924) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 8634058127770183745620) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 6125057704176870785044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362477613) (lf 11543167020) (lf 4362477613) (lf 4362477613)) (node (lf 47834326425623) (lf 1103469879031496716) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007253) (lf 7305631313796454940698) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397517) (lf 116557292929078) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 1008916274136809526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 1103500667773452336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 116557292945492) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 136351925076026) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134550210374361710628) (lf 7010456379322219577356) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162411) (lf 855785096081817648) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p41220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4442a521380a610cc31d8408a3db0f448f6521190aa218e47c8862a41f019c17180b0a2c7024c8b1811aa41b015c00283f8a417032c903445b80d2116a904c06b08d1481e02982e501614816210849aa40702740578308a4031c3484951f5882e12723d6d1f508b51df6049877d0f5947fe01a8072a3fb228c46a86baa3f7027418651f988e20f448fbc41707f547d601280b0a3e716dc25847b78f6e024a8f8c0e1021d47be04c80ab061147b633f8448a3d702ac052824aa3d31e6c43851e78f5a024a46ec8ff11ba1b8a8f2c4310961478e01d842700ad20e64698838a2a3024c8a881d6a3c30a3418251df81be069402f8341065e051c8e291650fa54556009809322aa1dfa403c8a3100d455e0339156a3bb02bc25851db8b3611d485351d990da127a427c8e7109d475e10582c690bb20f442e516fa2de024a8eac04b0562474e1058230a3a31ebc04950a78126127c85387aca39f46a41cf51cd81960c128e5d18303a1472605a806f00ae471e3cd87a4a38b037c08c426b868209aa8e1c565097a15d42a5519980a646628e0c0ab236946fe02f826aa37b0bfc1cf51bb819e0ed48d6482b91fe20aa8dcc0bd033e074408c91b7a2ca1f9a8dac0990619469e06591a6a367033c18651b190ee20f43d551af900e228c3d451ad85ca0c328bbc06301960ad48bb51ab83ea170a8d4c8ed1085469e15a8308a34b0b9412551a38e3246863a088eb11fe23f28cfc265233b206c3fdc8d90ff5466e04181988f231e44441519985ca450a8cbd0f30b45225e47f8896a24f1c1c38c833304b60e6a414d127105123b647788ec8f6b1ed4049487d91fe21f28cac31506451e561cd87951051464e0f783c0a3230c54190515d819245723ddc7bb11f21e628c7c4b72125463624580b0a317082411851478132027c8a3517f862a45fa8c4c26d230f024c8aa88008fff23dc3ff51858402187c12447f391ce1fca8c1c7e70f37239c3cd51818126458c08f517f864244741a3517d921220a28bdc32122f344cc38c47a391f21e8a849c6e30e82424c46d5177809602128bac8f9100145ce0f783c4a2e3024c038916f8f5a23dc3d0478d90ba024c3c687b68f631ec4049485b81260fec3d8885791ce215a3fbc7f71146216a8b6c3d10a020ff28b5c06922d312140585167a2c6024a3c2c7850125459647387c6a2c71f1c47387b08f0b1e143d95161800a0fea8afc04b046145760318189228d1f0e47b87c2a293024c8a48796a2b70bc43eac05304951f2646987d48f0b1e143e48118a2b3069408c47ef91ee1fba3e8c8f90fa1455e105828a90a723dc429515591f21eba8a9c7e303a545468a487e282c301940b0514f81320c123fac7c911a61fd28a6c7c311ee1e5a8a5c7e511f21eea11dc067047542fe03490be8f131e243fb48c591fe231211dc2ed050d08ce119801b0475059603280e902c9452647b87aca28f0124042514580a60bc48a1c2090495450600e8031046123ee47d8740a27f01940b24827892616ea276c6ff09d91e4e3c98826a23b4474414513d8426085437c510186d6440289dc6fb0a5a19b439647918f2223ca89cc07908d944de0a28174a26b03d409c5111a22220a2899c8eb102f23fc40b478f91da1e3c421839aa2630be41cd477d8efa44be436849ca25b1c241f98502a23f1d042d2911f11f920fe10780328f2b1e5441f512b8b4612d4454912990fe1392893c795107e0e72892c39d066a20fc410c9091041448e2d0912190fa447e47f88a6903320641ce878f108544764848814a2370c8c861c7412186206288cc31304860cca46fc8df0dc521fe477887e912b225448487d8a22f1c3c3b35115913622b4418511392122252888c90911d1443e0f785c2a21b21ec443c909110d442e1ad835d06360a12884c7dd220f23bc40c510580f207b40ca510384320bbc142510183d601e40ca50ff8dce426287ec2ed050543ee3588464a1f31ab487bc45508c943d638b85a121e723b447788a8a1e31bf427650ef8ede1cba876c4b509c539367268299202143ae106820b06bd43a61ad835f00ce082c1768284a1cf082c1578282a1cb124c85a50e387160d6a870c069091a0f5422d50df86ca0d7a86ec099013a163a86dc49321b307042c7483591ee20d286bc77321ab0da43a7440380aa100a869c85921a3234c3e450cf880a433631686370df1432e0e08120a193028c0548032a18f180c862c741116a430e4778900841f083410786f8a18301542468402a17f123c22d50bd80aa1cb4388840aa1772d941b28bfea173125c05850b7891242d60db858e8e671ddc39950b3812e02940fc50b18df61c3c39850af8b6242b624484b0a15702ac0fc50a9819e0ed418650a791ee21b2852c70f0e2619c2851c5b90e9d42863a0839b11fa23fc420509f8d6a1ba484ec36d0e9d426e374909986d61d3a84bc549212b1d0444a9093921223ea848c68d211f0bbc143508d84220a0a845c7190bfa422647588b391fe22ca843c6e9210b1ad43a750838aca152a253c4a7095e02c2840c0f102bd41fe83f8c8b0a1e32b283fc5130a3231da83ec7070e3541ee26384c9006541e639c831906e60d12129c21105d6094a83bc5650e6e15d425e8548980b41dc2898515180941de601851d182941d683a8b7d0a3a2e5a83ac5130a2a2dfa839c24304c9) (q (ReplayFast.packedGroup 6 0x4b6e209841920214b6617492d789161b3296ac1b901d20572969c6b508d54b462aa9080a59f14d42de52cd85ce0c22965c06f24fa074a964c1ab065e0462963c0e3036205f40ae52c58176010403952778d5649da961c15d02c203c42ad5083886e420a960c0d3061148d62f09234a57f14f42c74641805e0394073840b0c7b18f432086f887b30f641eb86f8a11f017c16c8341211d4af617383a525614aee95d83b987720ecc3a752bb81060c3a95cc48708094ade1b682c8a56b12dc2a452b38f921e9c03852b181a60c32957c16b03a14ab623a88aca55702641ca52a980a206fc05852a7875e1d3a952c03508424a4a951c877093d4a860b58070a53f1ab434e51538f86454a94ec5d30c154a6e0df82e7074a0e5294cc565113d4a5e1748304a52b0ba4184518780a2461a949d26b00ad4a4616d87b0a51f16c40fc528d83860e52484c2b912114a2e1d282e706194a261c480b0a50f0b9c0e19222a173070c85c52858bb21a72941c3c907f14a060708120a47b06fc028923ca4ff01c493ec7a30fc949ee249840aa1730bd485c52798926102293bc5d30d3949d63de87a4a4e747a424d52718926100a937c7cf029149b63d28070a38b00d405a91c4a4d71e643d18070a4d30c541a25267a32244741a25265890e100a931c7e303a24986190881710820e6a92fc6330815497608d87f50491496e86887829213032448442bf857e0af43a75259a2fa23ea1d4c3a90e9d12868f484a0a4af140408f5255915a454a929c4df01fd43ae8758230a4a3070c2c746b991461ae2912d2250729493e07f924d8f7e1e0a925c0230461492619f8394a48f18542055245867e051a921c20f0471490605f842922d948c63c58814a44b0bd43b2520587920fea8ffc48708150b16057839485830b143a682c0a3ef012c06482bd031a02128fac6ad0e9d47b6281888d10f1479e06f819d0f421e9c3e787e9028e074419f83970729472635782c6a38b01bc8d7826ca2ff1d04423839ca2df06a4456516d88ee1272858c76f2161433e19990cb9042205285ec8e111561682841c72b0ced24268e284b0812706b4049490780b645ba482c055219d240e06391f48f1b11e43c6426b80be09aa480c0c1240923fe03091ec8aff120c2bf48fd88f645b247cc05b239123de37d90bc91df067c91848e780aa4892472c19f0235238e23991f691bf016c8ff48db8e7245fa46cc04d0461235e02890ca8d0f1cd434346898e6a1a22342c7350d091a0e39a86828aa31cdc2a8454d8e6e15322a4c7370a91051e02e814680e7016c039407580b601d2136c05f04d9052602e8148829701740a5406f80b601ba223c061088d1116030844480e3016c038426f80be09ba224c06108910d1639c83448a9f1cdc2a7454b8e6e152a46ac73721050d2639c8348868f1ce41a348d391de237a445c8ef111520964778824916b23bc45a48cf91fe236a405c8ff10151f6e47f87da8f03239c3c047bd91ce1ef2456c8f723cd1dee47b877a90c323dc467484991ee2182423c849108d20ce4248832903f212440f48139092204a3fec8490ff91f8642487e0915722b4455489b915a226a446c8ad1119220e45688828fbf22b43ef48c991b22322460c8d91181217e46c885e916f236445b478b92121e2a103c909040d230e48488c2917b242445e483d907a235a449c83d112521de41e887690a320f442848a391462352261c8d30985228646988a09123234c44847e991a61fa23bfc8f90efd213647c884c8e83241c3a048e1920a1d0246dc8fd0e8123364818740913f24043a046e391ca1b8a43cc8e30dc51fb647086e28f17236c37146a9919a1aa22b8c89f0ae1130e43c84c2840f1fb410340138f16004a3c3c78700251e0e3c180128f031e04009477f8efe004a3bdc77b0025456606f9158a46f067491b5213890e484a8d2c0532349470e39b91c2a2771c4489d510380ce440a87ec06721f943be37d90eea1cf019c87347338df61cca857c0d1215d183637e860c849f014c127424d80a60932128c05304a10a2e033828a8507019c141428580ce0a12143c067050d4236033908c8513019c144472d8df61cb2848c0672121101602a840482430144090408580c60212305c6fd0c15184e37e86128c1f1bf430746118dfa1842279c6ff09e513be37f84ee89e31bfc278472f8df61cba398c6fb0e614206032908082bf01940af415d80ca05720b1c06502c5101e02a84068813015420450c187aa4302129c05304a548fe3b8874ea47b0bd48c6523b8d621d3a91cc5d507bd48de02e80db02d2051a91ac5df00650bde36382f6a467206c407c8d9101d471623190a2a36f1ad416150b78ef220ee1b490849003069c3d791b703a11f1e35a84648f5f069c19791c48af316c485b40939006200447388f90f8e1ebc049811a8817015420540938af2024a1e1c8a310750eee1e18747077521ae41e886a8f9f23dc3e7424b80a600b4125523181b20462917c2c9245b032c186522b80ca06f4911514380a6450a914c20905e61f528c3c1b30161423e8c3826e8a8f019c84745438a8e150c84947b38f66024a913c5350b85489606984870161488e0699221891202c290fc02d004604828b7d16f00e54876174830c8f7f234c3df521b8732074290cc05f2301485e42987968f1b01843c691f8a42b) (ReplayFast.packedGroup 6 0x29124ceccfd04d2088c4ce4cfd8d5a1dcc67e499d933a4fc4383940b27c21c6c782c8eb102e4642730c28d002e00a473094111ce208c46fa4e6181420a3404a806300ce01946fc8eb11e0a0a641848f189a23018c0338065075e344473094031ce3018c0328293051e37ea730c3a1075e387c0a28e711cc234c2688c3a1075e387c1468017005208c46fa81451a2239c4730c3411c21387e1468017005208c405087d500c6019c49082231bea3aec1a08e1b9c3e0a447c44a5d9f0a255c14680170052297411883af07424ffc7c28e611ce234c470883411c3539c61468017005208c41d783a101421f549f5940b1eee2632730c28d002e00a411881451c37088c6fa4a5d8ef23e1467e8a5d12ae34c413486ad14e538362e485fc9a9701a403285830abd34c60338e611a6205ac0b78e709a63398403180671bae05a47064d1180c6019c70d816b1e7133f6034801700ce00a4032874f0dd21b9c9f292e70ac21a746988cfd1a22290a698c01700524b9c03389511a23088c1348d4a99fb018c032814519fa34440b88d3094bb4faca058029051a236405087d514ba028401487d5051a025435886ad132e0c247b84a5da7d6502c014828d11b21de418c8a5ca8230a349ed4a5d851a028404a86b10d5a0c241e083711ee2252451e8a5d0ad20d127b8c067044a37d49f882691f0209647b853f1a7e22542a07c1ef03294cd62b5851911c2227c44193349f0b028c050809f003e01940f392f49eef019c1118df51d760d047bb82591f113aee7c28ebb065e3dc2a06c4b709c9502e03480652801502627294078646501640f8884a80737e414c8f189beb018c03380651bea3c141488f06a80313142b04eb1802e00a41184e5b9dea0cbc72d8eb102e237ba9ffc09f004e04829fec7730ed118ae31586f89deb018c0328ef51cbe05c46fb52598e7249641a453fb86d2018c00b80670052435c9fcd2e7059120be352826906921a14464882e9cc3018c03380651bf23bdc0b88e60a7ef232434253f5802e00a411b531ba6361a129f9c3350f271e4c38c53f1828a290a9f6ca730d4a25d21a2c7390689399653186a314e5384603180651c2239929ecc70727d938469ec8e7502de384277dc82b104539967328efaa7df0adc18453ed866a1c6c3c9c79311e94fae0138017021d4f8e03480670d4a1a9c9f1899ca7d312c423453e7862a446a9f2c027002e1bfc08749db86e61dcc4ed51c7806a015c8e388dea7c749dc4cb53e1942a146452653df80c601949eec1e903291e463c884e4a7b7028404a8308a25344a444f5357a6ae138a732ce6502e237fa9ecc16902d6377270bc16f1c2d4f5e8f1914d02314f5617293c8a7a7205c467829f064d0d16352826911f645f41a253d1842e086437c53cf8e8e1d0c18d93cd8df208641af53cb80be0b3c3da53c9841209329e3c47d07a2187c1fe53c581be458a9e1c06108f622b29e0c2631f994efe16e81af0f614ef60dd835502b94eee06793b9836a02c29dbc3b5060d4ed606793b3836e02c29d8c49508114ebe17182a9275b082c14143438e720d0c46e53ab9c8a00f474e53a98cc231929d3c65b0caa31829d2d0890e3118062e48600a7474e4c058806506bd4e868d0907ca5bf4b7c1fc539f81a203246f2539d8a8a11128d7c20100de46bc8df539b8cfe111a0a3c1a501be051a9ccc2e707294e5e8f4849ca72b22ac4705253808a494a9c9c06705da02c29c8d0e1271f1ab434c538d89be147a9c5c42509be1eee3dd8056a713036406f8dce8f771eec07f538781de44fa9c2c77f0f314e0e0ff8293237d4e063b88764a6ff0c0c1b486b500f60b1a9bec6b10c214dee0dc937981d204829aec48d26b9459e0cf916702394dde0dd835505da0e52187c35521f90c1e187809b060d4dd68838842a6e7171c2fe5371896a142c272536f8a6e16fa9b6c7770e9d4dae071815ca6d313b49b3c6f30c154d9626284eca6c70bbc87353618eee4d7e19d8730a6bb0f5420248c7916a231a9adc31326b3207c1905357910623829aac4c509dd4d4e3519306a6a321f445985fb0dba138a9a7c083269b05540cb534b905a441c8ca534984f2437a99fc50f267e13929a3c5d30d2d4d1622a855aa687229c2d0534182aa157299fc883267b23cc38d533ba252226299cc6a50d114cde475871aa66b23b427286d30e354cce08684f0a663175c2ea803282ef15b40bb532f8a32139407a819908da071c24c85a8a65b13142ad532b8dde156a994c3650e9d4bf62b392fca64f46a41ce41dd83da07740585325821213ba991c0fb02f14c8640982a4a63f143c38d531d8a1e4c1298dc8c911994c668be87d8a62f09e434c53158266064a989c7410d9e1c6a988c8fb062a45f41a4530fa3421c5a986c27906b14c2e18a8348a613082c142530780c2017c97f5305a3421c6a981c76106b505de02e805b039a05da980d1c3113223b438d52ff8b921a2297ec4b70a9d4bee030847d11594be603180c901614bde00c8230a5eb44041b580b125e7018c0ca52f18e9a1192977c62311821fb293ec1d124fa01ba1c2c34107094bb60268236a51f034494752eb892606c4968855503da163a910c1b701a24882974c50111fa434c08f52e78dfa08da972c5d90d2d4b8e05c8041120d4b8601d841307f64b7e90b8056a5bb4b6c80b84252019))) (q (ReplayFast.packedGroup 6 0xc4c2d088a7115222bc40b888b108e0c8412a839b145612d4386832f0a0950de02a80530ba21932a18c0a90ede1bec04b94310962029c04b825904ae40147cd830d06120da415b874ea86b015412b8f98a867015412c9002a86302a404b805309623f1aa17c015004608daa16c56b096a44b42d08887114950ae054809709614fe63a593f8a41b1e7442c8417241944960d281a7224950a637986f70435509e1b2835aa84b0f2420883f8a847213c4325421a1921012a0fc49508093d6e7ad82591e9d507636085d90c8d506e16a80b90f6115562aa913ea83344f43ea541786ce1d3aa0ac5450295504e0d280df023d50461ee86f8a81f0b5c124540381da04829ffc18326d54fc60268610a7db4c9c38e53eb89ca21fc42153e583ee12b42e053e386da4f860ca819901c644fa9b1cc330d7e30d298fc7050e0e2e7a977c1f30b814a160a184430abd49660ee85c0a3ff23344648682a33f205440f878b11ea17a438b519380a6093401480b0a1ab0d8c3a750c38e261d927f9c77921a93e1621e91ff08813d4629684ec9e371b7c1924ecf8b9217ea759c6d30daa5022731c74d0e8a464a539c3e326a1298e2e9927726c61a5a529c45508d529262e88a489463174c139869894370db435a8083058d0a9e353822505fe0a9a399c06900ce4a1219cc733139201b44c983391cc5268e7e084131f850ce63bb873906d201a403389a314d60c64121870b1d66298c19c85c70d5e1c3c34d8a530e621adc33a852d25de28c425a8a1a8673298c5358e65067222c445ec22726e50ce65358a730b96028c05086cd0e16090c3bb8821117a1e2c312911706e20ce427f8a309d67018c03386b3058e0b2417c821d233e4642731c0a100521f544c980a300d2019c731867324ee1b344d18a6b14e6090c7d98fc50cfe3f3a731c733014200a43ea8993134629ac1218fcc8e67398c329899314d6197432f8a7913f614e43994e638e26194c036899314a629e43318a630d6638be2e8860a99fb1c44529c7770e5d293644f91070641255e3bb85310e6101b64e4899312ae1de4036870f0a6e1cc2036c06d14f12926335860a9487172c849495780da255c53c4a2d844a180a510c6cd0ec9285603480650abd25d616b88ac92af1c3c4c9895712e927d601487d492eb028c04a806900c612c423349578eee14e4398429f863e1be214bd3950b4501b64d193ff132625d4036829f13ea255c67e80a100c6019c01480650ad2051418c87391e3637f475982970e8220cc1a3832f0faa3c424fac97500da264c14f895713ea286c13486a50632018c033856f24b22854717816b03ea3d4250ac6a50ade1ce446788eb0e0e4c7c51249f592ea01b414f89570e7201a403389f5141a29342b7927714921a9c4a0c741103e25024fac9f513b628524fac06d053e255c39c856f13b61c1c9f688cf11d61c6c3bc85090a3627d40fa8a098952170a4edc06900c6261e356846a930721e449bc88309c50a7e70d8a5280db018c032898312ea01b44c38937053d25061159190926f502c4a085650e7224dc46788eb0e82207c38391950e36254607a850909e524de03480670d4a1a9c4a8927712910a7e7c28993130e1c1c39c806300ce24dc2b585190e3623ac40b88cf23220a7c14a8e2e931b23ac83e498780c60194490898386d6079c0ca406d92ea1ce42b68e6300da4f8c4c188fb2816444c4c681452386261a036ce630ada25d439c899327fe01b435388cf11d6276c83e85131405276e9ff899312ea15b439c806d0d4e233c475874110660c64a0589db068e051483e85131441276e1b8940b27fe264c4ba8e6313b61644051809f00d2019c2c787730ed21bb494f49db8ada1ce403686a711f6444c18c870702ce1644504940b13b6290c9f891c31459276e39c86a711f6230c18c80a3013e09a42e4834524b21a141b881450d6e276c739c58f0ed5282639c86a711f601a40328a1504d2172492c878b028a12cc2b08a0880db1c1c2b6873900d2018c02c806700ca39cc47088cf115623ac38d851300da28b493b8a2880db0c642b68269068a3c6c7678e2f1fe60df41bd806d02d64f14238847b0b4939ce03480630d4211aa731c975132615b428c8e63110613440b3873900c6009c00b80fb021e1394369871b1bb64f4c4754e638e7223cc470907d27c534467398e6302d6376a4c9d3ff067629e44c989c91a2225d27bbc3231e73207c47a871a9a233ce405080290faa0edc1b489a31a2234c635986fd0e9d34461d283b51a220da403180670052298c9768f770591344603180650322255c6988e11068234427bbc7070d421abc5398f71844e1724331908a9e730da40318067058e0b0435993f49d77149c2764e718bfa396e45b881a9c3f0c4c19149939326272270dc36b00c60194a074dff81ea065a6fac66314c537be6f78df7065e37fa688c06300ca396c708499d902e0c824c9d3ff051a26741da89931c3609a47388d111be9386e05080290faa019c0328f0f04b23c624c9cf8503ea264a688c069002e019c014823524ee29ca4c9c3a7076a028401487d5051a018c00b82311c3e264c68883410446386a4c9c73913264f8c2b682231cc3430c8c84d11851a005c014823100ce088c75d4a5d8dfa48ea4ced3ff067629e47c28a5d1a2239844ce89571a6205149f58cfda816) (q (ReplayFast.packedGroup 6 0x4ac2a2bc70f0e5951568bc8e1ea8a7029c04b8308a81b159ca065037a25a0814a29841308420154a2a85ab206d515602a813321dd514e896820500aa514c2d58133203240aa79ccf39232940de0999036a08f411c95e9012a8a704cc81754518d6219e2a27c2571f3544b68968a4ea89b1b54191544b91d6205c70f5069865e4122755c05500a63f7c2148fdc9d433a84214842b20cd3a8682f842d20c508167508055040a41a4753420580aa3a847558051040a3a96206942a9d431034752942b0826105c7504ea58826105c7528ea100a208162d585b10271080e10282030f1551263898650a25b1644896544790b2215c86887b1000e046aa21c5c90d4617f2a1ec5d10c1950e64ac81cd13cd50c633c86770ba218429e2c0a7012e19e43598308a25b50c48968133278950ce43187f0a25b44b420c84131dfe1034054809709624162896c239225a3bfc20680a9012e0154258905e8c9f205c193464b8c9e1bb432554319dfe1034054809700aa50c42588ea6a8633bfc206841328563a829e2c0a9012e103402a8eff096243be819841320553bfe02a9019082e108402a9055081a08e420b93c5286214ec05480a521dd380e7018eff02de3852701c17102d2380aa18c4210852015482953c5884210a420b80550266414a970c4550d2d49d615c8304a2cf0cbc16e9166a25b14742888a32a1df163c7f4c4c509e13ad635a808308d939d6262858e94df0f4422249f1834a4f124f7c10f026d263e4ce88ea921f089c8c8483ba4ea03fa11cc98f1d6a20ec11c872b121e029c04b805500a6105c7e1830d2865243e75a853913ed16762b585a2847320ec4f1898f121e3fa405480a51d6a163c4f08135026614c4394883b149e08e424c90f914dd08e637d80a7012e16743a786b50d6208e41868a1712e225bc52f82ff07c63e2a2cec735014e025c4f783052862267c4b8859d0626088c3528a4c93df029c052836506da0e5450b899f138a254c1b981cd01f639d24f0c70f21dd243e41d8eb50a12263c29c8531139a27bc4f4897d13d615ac18984b513c20c8440e88831156138c2d18815018a0c4c190881b0ff61c344878821110e140c2828473022e0f24970824306660de41cc88ad20e61e5c8f149e1843a089c11189f113c22582895c367287120ee19d8eb50a621ddc41d870f0e5d20ee75a8539107627da886c03b00ae0fac4268798907720ec334912b01ea285c75a8509221920ee89580f51d6a1ddc29c8a4f0ca6142437d89f7142e297c517856b07c612d42728881116e28b441d8970945b1a9c516512b9d6a14e4a1e898f20d244aa886ca4f14ce28bc2b584b5225a44349b8512ba87a3ad4284805113de27a409b856b13d6071c895543d80a204dc0f38eb50a72263c02a9019287a27a2930c9e9026e079ca1e506980aa105c2108e9ea033105c21090269fd3015420b842b20d13de611b86b30e9d3ad675a898f21621c3c19d876f0e5a0154029801500463fa420b8fdf1ef2095c11b8faa9fd33fa433789f69fd3029c04b8053002a008c11b90191efa097c7f45019814e025c12b8259061a3e4a21fc66d087d3ad675a8fb9867642c275ac98f0932015475a8fb9087e19b480c4fe1862649827dcc98f085227da7bcc66920313ad64c7805500a610a475a8f791f861c3c3b7872d1f7227bc2cf8f49025e3a3426f8fd29f73029c04b8015004619bc11b830d1db13de624c8055289210fc3378015004608dc04b80a7061a014c0288f791d823dcc27d94429ef3014c028825f145e3ae627d8eb89de70f249704eb5931e126438a80a7012e015400a80231d6a10fc3378237061a3b64239842900a601440608ef31d7213ec290889124193bce029805104be00e4760805709f61e7444885209db301540298ecb9ef2097c7db4eb5931e10a405480a500aa014c4f789e90b3e3ad47e18fe11db23d2275ac0a9014a014c02889eb09f63b0c7658eb51db3163c0979354931f263c76c8ef3288e512c05480a50b1e131450b4f7b80a63dec12f8fb8a89713b450b544993ee145c5275447949e142c5175443844e289a80fd231064140664cf824314cd3bce387898f0ede1cb4a218015004640643378237203e095c779543f9cb60c8280fc015004608dc04b80a7061a014c80ecf7d04be3eea779cfad04b23bca80cc0a9014e025c029830d09623f9412c901c9de7029c00a802325623bcc11b8f929fd30c347dd4ef38152025c33784b09db350fc19d898f1db2014c7f4906d014e0964958901e9db3014480c8ef3288601440298ecb014e4ac412c8ed8a88b21341f45443867650fa80cd43f06764062830c6ad0d99406602a8a2f09f6418402980551fc2029c12c92b1203151063378236a87f263c85850719456090c4c2506ba0e241a430c906aa0e3186c30f9070a87b03ec497543b872e50da11cc01500461ac435a8238a3370db48cd543982aa064aa1bc0a7012e0c32a18c0531eb6014ca16c25d04c63d0a7f3c38b1f5f0d8c1e0496f8446089c4b74e959d2a09747444f91a80a4652525c25904ae3e1a4c7c539286214c429c870f0a1202a4053809700a61cac19d898f09620c347f382631f7127863598612931f292c4f0824312fa263c4c2942d12fd292e05480a7012e00540119437046e12c418682571f5e098c7c849e19496284c4cc89e10ad6) (ReplayFast.packedGroup 6 0x21435a8913026e01547509464922738ac6858097002a021435a80a50042057c0ae833f084201542ab8ea120aa1d3c2cd847512da1dc44894e2b812e00543e380849a17015401082d105ba0b5c80593bd1fd925b604b8015010a0a340cf80d9017a01548e8878522ea0964217823f1fe246fc7f6491182d20154797485f87c2081402a874710be17047158d0b02d225b421089111e5d25b602a8e5112da3cc2685c85f07c21d1c2e185c10ae6241c1b5836d014e025c68549118e9a44b44b689109c570f843a3885f0b8215cc2e1874d040a03d4052802100d605c44838367032234d689f89118aae11a2483c5090a5614dc499893912b212d4446c7050a06223499e485f87c2081401b885f00d605c44888d351dfe014c02a8fdd1c56096481882b32029217e1f08df1120e081407a805510be06447018e5112873bfc4a1485f8e961d1c3a68ea7085e4a9c42f4e2b80aa014c7ee8e2184ae3ea2483c05500a625b44838e2b1c4238de12c8e369c43014c02a8e2b0e961d340538097254e0c1412b82b31c4137c610280f500a204da483c20502e225b4488874d006e029402a80211a6a3bfc6f8815d06ca0d3c48c89071ff537c602980551fba029c04b836d06d6096418290149a6b067c05e80a7012e4b2c4a1828d06d6342e1829031085d2446102805500a23b7c7748df11dfe24424b6c0a5012e008400a818728b60212488c74d014e0154028802302e2250c1b3836d050625b4768890785220a4c48343e187c2067c028805503463bb410280f51d4a16ac09c43e1881a02a404b83e10961241e3a5805520623c4c7c6485f814e025c93a442fa8c2015476c43e1840a03d472483e11a6a254c053809700aa0054011919b061208c492543e1840a00dc3f287a3093203d402a805300a224440cc8907121604e4284852b0a6e24cc49c8959096a1c14333871711e223a442f8887085e141c1f080d91d5a1dfc7158d0b0405244610280bd006e1f943d18f0900e22442925d4611db33b64826c2571f1940c600a924a9e27029c04b92a7060924463a5874d00aa029c0298e411c5609644888e369e13029c052809700aa014c010816702e2380c715815d04b20d8c1b28f089c93164410280bd014e029404b80550042074c0eb816702e20e5c69a8e0302ba241c1b2834d1c920e64784c3051c6d241e02a82051a6a05c472080f5081a3c247258425084e394c4838e549e13014402a8d090e9e16d409c4d3582d2059c02a80f5014a01440108f091a6a057c8188da71e2540c622f8055084a40c43748db10b56156a818c0f500a23c4e72e81389a6b015469a8f2f1cba10947994f09812e059c00a808502d2029402a805300420af41b2815d1e12095c7894eff8b363bfa756c1711d593fc604b801505620212756c0b700e13a9e00a8023057e08c274fc60b1d271bcc2784e5d8b6a118c3a74911a54e4ac2102c91100aa014c72e82051f8604cc74642059cba244402a82051d3e3a9c2da8e931d32362c3a78ead00420054295810e9d5b0054011836d046250d2749c0a700aa04cc7568d1b254e3a4a756d2b11d2709647494ea79d4a3a7e74f84211cba244402a903302663a9a102ce9f084e3974488840d040a4b6c02a8ead120f1caca2842059d3e00ec2108e5d1222081420680a7012e0154028802321de3b7c22e904d035a40c47ae86b50d5a118c23d80bd050a39047f882d7120e0a441849002a8d30a64039504d8b6e50aa74fc0551cba409c48881331d3d3b76478871c9cbb104c1028911209a014476e81331cb9519e9e29465a86e4a9e1db92a6a8bf0e94a1b52db826624428b3c26920f144b60528021227e417e1b3815ea0a7207c193503d8e0a1c6a81ac1cd0b513b96212842920a13b1e12c90149d47417c210905292230144488841308323b94102904d1223081402a805300a224447ef8ea31d8d244602a805112223bac2128ee292230814488805504b23a8c80b4ea98e3244cc1914ea389f228ba488c9111d52104c20c8ea29d533aa4053805500a23a6409c83b525613aa602a90351d5210a475350358832105c7574911840a244481a903d075e50da81ac74b0e8e1d342b9840d0152029c04b84b10b7e0ee49584911922201548969035084a409a896c413083240b281ec055225a106420b903ca25b40d421490329223081448883b7286d41362808a2e9edb3db4829842d20ad3db6212842720cd24462b9840d0152025c02a8911025e16fc2588f6ca06f104c20d841920b93db67508ef1882e104c20c90589d4336bc2108da6922315cc3a7812f0b7e50dc206942b074a3a8423f805300a2105c20c8f6d1fca3bc482680bd0a0224448b34ea1881a50ac02a8ea106764f12102c0a7225a40dc3b88205082e106496d945f207a42a42e1545f882610643b8945d9b56029c04b946720594b6e81b82050832104c0298fd711b3096496d46039cb6180a102c205225a40dc3b8805511b2517c214945d2065517e02a945d2069236681b805528be44b41028db100a63f7c81a8771014e008c12b8fab04b2236497692dd0d6651643a7545fa25a40dca2f85b100a204fc212912d206e1dc4053809700aa369ca3292dd28cf4ac41d79085a10a0c22a32c05500a6518e12c8fd2a8c30be412c8ed8a8bf0154832842520a9517609785c2a8b70d940ae5459875e)))) (q (q (ReplayFast.packedGroup 6 0x1c2834c2e7277541861b3934ea0ab02ec952426b85b209aa47fc47911fd15fe0d7857ea0a30b6c8c248f9806a23e2765c4711d9541361728eaaa09706f47244ead807a3ab2518c6af14611806351860092af0cec4ab50498ad64dc2823c1b7251d237e05a88dea08b0d8c87150318d564d1a2aac1bd0aa938d61768e34a0171dbca2b4ffb837a4b427f8c69122053fb63b791169fbb0bac8464fdb82aa157a7eac1550aba1bdc1af4fd380ba017c9854fa9892e0bbc0584f8d8de20d627c5c2f907813d8e11582a49ec3149c2dd4f5983de17027abc1551dc5183e334864905e2450c30748cb8d622984350805b00be1ad43568a7112e64c1c115932111953d4e1c587669e8f196411286a726e53cf617282509e6300b400c82369e5f0ed40fc4f138412093a784c6f50c993c062e986ab0c193bfe8a680569ddf4a040a04eed89220bbc34986cc9dd70804a074ee98ee21da270bc04d021d141e28784b50a0d236646c8e171e013b9e20b885e9dcb0d7c15490e898bf318c9d38c5e8aab03c42aa4235841608d2771c4c50ab93b660de936a9dab15a489b4ed18bba00ca765c3cb08893b1e319941e9d8b06ec9bc4eb79d9609648264eab8c6a094220fc047083e17dc1f54ea78d5a177c22986969d4b088c1138a849be309e41614d0983ce0dac3b983be9447017406f81a522a9282e5118a0b0a2627fa511c5190a1e288a488c313212516e62e386550e3223ac45988dd0e7617ea120c0a9014e4182102c5b9040a24441208d090836104c206805300a23b147738df104b23b524b6c96d0e393a8e2b384b709c53a8643e88a70b5125b64758567096e25b272ad3950b5139462d592be9c93155c0af4e379c4212c271ac34b21cd38ae3a6846a9c5308c43084e218b6a1d3a70ac0b724f9381e86983fc9be302a405380970e564ac49e284b10cf20c2437e8ff2840b081412084130b72244409a80531e8e081468482410836104c2dc8911026a10340538df11a7e3d9439592b1278a4a9a6f8c2050482104c2dc8911026a09647ab42059a12090420982050b72244420680a9012e37c412c84b1017a036405385910b5616d470a819f01b2381c8b287e703a6075c0b88397256238d270ac591033e02f40538097002a381c8b287e703a6075c12b8167072e02141868d79057e3e2a703c7a92592411a6f8c19f017a3424120841b082608142dc80d9081a014ca1585ab0b6a14dc6f88e070f523f62703c591017a025c029801522ca1f9c0e98167010a118c7ed8d63057e50c26f8c5b90b5616440cf820501b209040298e291fb205c48a987a89a13090420b84130b7224440298d091fa9342e209905a9a13104c20b841b20b6103420984171b521caca338259201d25b643e84e28b73090420c8413082e416410280f500a216e409c48d982e205a470345b992da16e412084130832014c7eb945d11b125b620680a9012e12c47788240928716dc09e4913882e43ba488c241082e015487782410826103405480a7012e014c6c48fc104ae09647cb900106124ac415b8ff30961241e028813c8f5306b4280811a84831034054809700aa09043d48907203247cc8194907840a01443d480f502791ea612087a900aa014c09a92dd120e09647ef490780aa014c212946290bf217c210842720c5217e828842b20ad20067728ea28f530ed4a1b43e1831a1d3a1bfc4271b4d0906102805504823d741f08f5906fe514c15d80551a8251921bfc055006e385405a837f24da01540288eb701b2014c7a4916525923d8495e8f6308423d9a1bfc0551c2a014475b80d900a63d2405380a5012e00840b38e0302ba0cfc4008f6103560b7419792c90f96095c1e18f3d06fe0e5c182828d05521ea47a94801804202940ae833f014e025c02a83a5277a3d4c8f087a980a601547a4820105ae02d48df88070f52237a1f0c24100aa014c12c8f4884830f84120805500a6244402a80530842518c02a900c848337c4120820501ea029c04b8801074a466c1824801881a081442f8801084210ac1f089430852244c06c943b120d250e02a840d00a6342c755491380aa01446928eeb12da3bba483c05523720cbc822480190be0f84102805500a601448198fdd1dd20364a1b8397074a41a48dc424185f2217c1f08205017a03d402a805300a204dc09c891304823f747748f31120e051c19f8943072e0e944009048928700dc02880551dd2014c7ee80bd014e029404b82571f520c1415a93af051a39447fd806f23be479c8244907833e036405e87d30f9e459412b92c911de0c4c93142418a12242c10280bd081a10ac4a185910a5614dc4838933127225640d18475096a1c140e987170fce1f8c4749165115a221c28388ef04823882489c90b040a02f420689130856388468489430b22241c0d1847524a9388602a80531a1735944b68fe29a130b74a2f80551b3a412c4b6c72b28cd244e01080a502ba0cfc02a80531fba244c16e82d720924ef47fd491380aa014c7ee80bd006e005401182571f5208c414682b5055239448d78ffa90bf0f84102805500a6059c0b8885f1fba394448991771c41244e02a805312233b1c7ee485f80aa01442108ee3084201540298fd3040a059c210842b122210a40b88055081a217c7208e551a12394c39594671c6d217e42f83e1040a03d404b8051002a) (q (ReplayFast.packedGroup 6 0x1254201558b8156070c8854a498d622922ac4c6fd0d62505aac3c0f51eed52aea5584f0a9c353843085585841e08c2ac1c1430a9d5606298956aaa1354240584dff913e2334883880f064a0a940358dfeaaff071c0c9557d844653f2a96c7372a5955ee467957990820e7aabbc1cd2ace05ea863c22b218d55d614c8326aa3b53f45e155058ede5412988c36326221dcca8e55738a2632e2ab8cced0d4e2d829b8c7052609422e9b886cf0db63dda4ced08b11d61b7c4ce556f8daa50faab6c0490109519ea33871caad70424279556981ea14c49aa55678fba1f8488387410db60c8aab2c6a72ab5558e56f86a71511558625e8548aabf2d3ca7f8baa9e37441c78d555d821213c2aadc22b29e955662ee86f8aaaf0124065808495bb555c663856915b9555e2b2856d15a955560c184f0aaa70d7c1ad82ed050955461898f76aa9f2eb42b28ba4aa9b1474625554b8a1203d4a5e51a9839a46a2aa4c6f506b1551e8cb871aaa8b422438b5371a60a227c36a9370aa872c9c28a8b3eaa2b54543004a858d461a9454255218d465482aa0ce71064d54fe29784eeaa7b0134278553ba20e53f2849d093050954e65988565166554de25e8b2e8f1f1e3c38c53a58d464e94767550785f2541aa9ac4bd18f154ce35388ce926f3b3c49b88b8a99312d4652540fa9921c5a862d0c51d9d424e2eb940e8bd317a4849552b903e54aaa98c5670ad6330a271c51707c6138aa97c6a511c154b625b9356a66f0c4c46e9336aa571b541905529805a0a12a93c5191759549611594d0aa47032404255218d4a2c5aa8fc6e50dce191aa8ec38b1f19501ea0384e8a9cf03ec2b794e70c01546e0ac83930aba1bbc3b4547b8a1a12d4a3d55198ad62a62a8bc3130e161e2a898c3712261527ea4f8c84aa2b396c193551386ce05542ae86f30dee43a430853a9a7524122a88c4b528f6387aa87c6f50c15543611594cda99a41f2a85c22b131f0c4c4c7871a89c31c6c47588b3102e18042708326aa1301e40f28194aa0f071c1cf55058e1e1d92a81c50f1731536638194d8aa0307d42df54ff845653f618983209fab0d9c7ea541187b65042829d0530e8153ee1b1936ca9f3143c28c8ca6a9ef1ba43a754f5a6b61d02a79c491016153c628c94ef81f651f2a76c1cd22fd539e45c88bb103e220ca738324a9d70be416154e98a3251f6759947ca9cf1b8427354e59c3e44cc38b54e390420ccaa70c21d0641537e266815b0ab953762878ac8a9b71bc482254d98caa1c629d3c0fb274d479e8f384e69f1b3e343b454d78d46233aa6ac3590376057aa69c33d026d534639a85c90d46533e86285fca99b0c4c4c751ff8e6a172435191fea997205ca6154c991d6225c83b54c7890a12c2a62c09d08b5530e8ca832306262db2a60ccc3297f144c65054bda8ce1c6aa5dc661157552e622d848508d943ce2d190f30e2d52de1b4936ca96b4b1c2df54b386e64e52a58c76f25a127f610289fc939b08144e649f3840a27caa18d4310c2552be3829184a91b02ac056948ca687225c9a154ad8a324cbc38e54ab81ea0c8aa54c4b511a5529e1898324a94b12ac058549b804a526aa51c6fb0eea1d3aa50c2f9073d473e8e7871aa93f144c63852ff8d464bfaa4ec1d90161526e054845aa9330f7422d532f91d623cc43e88ab265d525e3b890c2a92b1dcc3b254738e6a172c38188dd28e5524e25a8ca2a9234474934548f8e724f9aa46c28b0062116aa45c50f0a363132a44c5190a1e32aaa43c50f0a36313aa42c5192907146c62d5481862648c470f547f837203a40af547d8e364836475881710fa4832a3dd40509c951e610e8610a8ef03442585475931e1c72988c38b262151ce4758718a89b233c44f88eb220e513438c546f8cd21744a375471839a05ea990d32109c938be3348e2ea8df1c44323546d95ce03ec64b546b902a0c82a34c5130a3a30eaa33c64f11d5518e07d81cd28c3387c9ba839e9ee31a8c7b851a9873e46a438c53bb896a4eeaa2fc6a31841517688988a4a8b70c9ca2bd1071131514600e8236a8771b943a7543583620f0299fc4b5267d50b6777813ea857008c053828aa8370c0c16553118ee64c429b6c6fb26d95056985911d2321503e1058610a7f31944324866d08053a8628580fb039a3a8482453c5814e00ca9ddc0fb267f1c1499f53afa89641f29d4c885274f207c70f5395a64e41f29bcc22f0c214dce57580fb19354dc68838322a6df06c4058534fa20e387a631c5170a32318a9a3c2e30619455e177915705954cf607d84e92643501419349e9840a27a2983c437260d4c463b587690e263bb2983c4310c954ba621986510ce54b6e04d8099051600b40ae52d18e1e1da2965c0e3021d4a960e68c3898a3145c28c850b18a14a3e93a8ae6a4fb06c40fc52758d462b82936cd471b8e166c6de52638d463372925c6a31921483627291e78dc20c8a8dcc739262146868d0871ca35f0cf46c751858a264c1272ac1cd1ca9454e05b92caa11f069c84751378e924fe2896c0c124193d6ea168f5aa22f016ca0d5103817a074a81bc1ad25d10e1616c83848c831254320490388ee240a3c6c0c10f193cbe0678f2e8a0f1c142834ee789323b9a6f8c6af1be100fe01f94689edb40dc7b64a638e9a298a877c1a92829439e0f4936ea1c719549d4508d8176) (ReplayFast.packedGroup 6 0x159c645563d8b921cd4b1dcbb3198a32b4b1cc22b062612f4918c70d246253f2b1bc78b11623832b1ac76f25a257cc2c7563391a6227ab18c70d062648c2b17c07f0331588e37b9622ac5b1c3c3b78197032a04bc09887308f5b01a43d655b982aa0d9c22895b92b8958ae5a69629a9fe2ea26ffc22b062637fa469c3130e1a234aa54c3130e1a52a2b13c143032555c6ab886a50d462d6ab12c56b2a71588e084853109dd1a162e48684ac431594665561f844e57a29e6d3cd2aa5586e2b58b38a18b1cd48624813845628b415288131175311e1b88c46ab73041c03f819687bf0d9cadc83deabcb15acaf256178ad6159463e43df8ede1beca0b86a104f60f7c7d68fe52c2e2d6c5dd8ccb0aca1d0440f957cac2f089c7f296170ad61594ac08c80ac2f1d0444f881f116a53f45e08b832b021804b09c3e317213eb63b786fb282e0d9c0aa96132a121bdc7d6856126820d7403484610ae616341c88195047207940585605a9562372af4d4fd1cb63832af3c7370e6a2d2aa92c3132a1f08ac9fbd43f1c193f9639b873519a5332639b873519913eb618d83512c092c4e1778fec95df172c5ab48d5919a17249fb43df8ede1beca0b86a104f614e4acd83df02aa05340a1900b0cda194cb0b82512c36128caf983712a1e15ac46a8cd30e6e579a46ac56b04661cd457790a111c2227c3a0889b220e211caf4839d11aa166c2cc8fad04aa3f92577c56b16265494588850b15dd549639a952511c2305c44d91c295df08cc58b8aef1632089c1218f7c96272c4ca928c1caa1f5744af288e11136543ab0ed095238558661218622aa5f470c44d952eac2f1dbc057961eabe71dbc7f6849725a10f7e3b786fb282e1c3c1b385392be619b4b0b959b2c320f7c04f80a10146586a1efc76f06ce0f7cb0e80ab2c3f0e442c792d0ac3b442c1c9961a87bf56c425180a90dea1bdc233807f2b8a0ffc1ef561b8b1e1b34a82561986ce581ab0bd6132a121bdc2b0845108ba58562058438aa13584c1b390932aa60d7c1ad802305da0e4ca8456138b1611342af5611891e163ab07c4912822116aa52c4a3294929361158a4c90ff21fc46a560d8642194c738540182aa5002b05c53120152e061158b4c96532e04aad8b28a4030c4c25e9200ac0f554c1af802d2c0d58261ec840aac0f00c426793d0ac0b3fb41778284ac070bcca0c56018a7257fe337900aaa5f1cd4a97460f8ba2183aafec0af05de39caafdc4970b1d39ce3b98e72abf31c4c3b355f78d6e0dc47f655f5a226152a891d1231d4521fe44c887f1d4557ce4f093152015145e28b95f18a16313aaf7d57d165557b62b995eb86e252c2af4cba92afa2d32af3c741103e2d84abe8bc0abcb159464055e3805a00c426755b9ab6e0554adc427babc609ea98ac1352629578e3b79588a90700c4a4155dfa0fe577aadbc38b2b6d578661a95d916ed577e64b95d917215776189911a8ef71dec42583eaa63b1c1498e55db8ae61da2aecc7352741235625b88d499871cdc39a8cc2abaf4c4c40f83210db61b5498255d5840a27b2ae9cc970d4a2ce2ae8c7370e6a31faae4c7070e062e32ad3c6b12b1701fc23653f18d62007403f94b8a1d30c4c3838332998f15ac2b38cc6988f0d9c1ad835d188e0c6c87453e985fe0e6a9e2ccc7096e323213dd5890d620d9c13d815527d21d6c1ad835d0dee1bd418e80670ac24f1403f93f1032d544e04f958aa8d3113423253e98d62544a628c06300d2025405193e8988f019400f95ce987f30fc6289469188d543e64091c318ed520e01684cf2b493176ae28358987f30fca418c5ca937159464150e9aba2572261fcc6f191a145461f509380ca00a4aa94e2981a244e213dd5890d62569c3b990931c5209ec358949b08ca01440118e2929720cf41b395d322ba05fc09e9553086e543a849c6b12b4e424c8744c5d98ba14346575093812e424a874ce2904f756243588367297243a4031807f0de21d5413d8358aba70d9c09f8137086e060c30586f52aa543a635894b921d2018c03f95a52b91311e63c8511188d424e054949b0962119213dd093014e09ecae450e986ce1bcc37b84cf0c2205448744e29806200742ea8e28ab731c3c1c595ab1fda125c2c7809f2b7156c624784912a09569eadd955d0d620d9c37986f72b62569aae8c0a70509573e1ad835d00ce5712ae6c06500ce0d72ae5c497216957261b395c50066571e0a8955293ef08144fb55c586360c7401955c380ca018c0cb55b786ba0d6c03386f12b6d536ea6d95aaab830e2c1df55bf8e6e1cd466a531391ea4c4aad3c6112b4e43a2a5cd4b908d556f623595a9819a12c2ad3c10926f656243b786b10dde56acad495a708d556ee262955cab7306f4ac555b78ee60e2c885835d2b6b0bbc3b353cf8e0a1c1c5cb53c582aa0d9cac484510ea61d6c9e793c5221556ce3a28766ab631bdc37983670d625624308875b21d20d640de90932b5f02bc2c755ad86b23fc437c514b81fe452c0e955ab8ee60e2c3b455a98d62042427884c72b121dcc22d937b090a11b4ad3c17f29a5569637e831b0bae1be29a1c575268641daad1c73526e1568666986a51699567e67b86a516c956763528afeab370424accc52f09e5565e0f583c0a95712cc37094aaab2b088c19055938d4a2d52ac8c4b309d9563e32686492b1b))) (q (ReplayFast.packedGroup 6 0x9ec3b88367212644140a1814d0a96153c2b9844324621384a7f89a4a4630e441ac82ef0ed54416a84870f2b7e4c0413d877106ce424c1ad955306e20e441c98761004648c24b3c27b0ee250fc4b39301220a2ceca9683e3279b2cb40f492278952489a882c737260223ec88988cd101e4dc413d877106ce424c11591050286152c2a7857308861da41c8814d14ea1382882d50904f61dc41b3909306b6554c1af91052c0e0e441c9802304ce4e4c3a483df054a161c0358765092211a24b3c7372a1209ecae3836721261becb038b592ae21be42e294c12a164f344b3963312b54f361b3827b0df655c484995c72a12581c5ac86f90b8a05343b8919f072253049e6950b896e54da9e6c1430e6e23ec88993cca9831cdc11588cd116e17f43298537201550fea8495a119a61cd43a0881f2c554f362a7844309c14dc625b9534a46348c41ef81c70b8148c68bf8c3887bb0f74270443f8a6612a421f519fab5a1d9a768c70f19ad32be27095b108b52d660a6877106ce1bbc267802507b6138445ac3912b6a0d62270c77107be119c0bf80790b82161c05843df895a1294058427b916a545445a83df04f613846778b590a2632c25acc27b07be22d42708cef16b22ee45d3c2232999138613d957109c22e9c39a88b52c4252bc65944e1ab7613825d3c27b116a467a5a5cba72a1a2d2a5ced313103e0c8411595e72461293639a8a4c916b22d437b955d09c122d645a8b9d19c92ec6ab785fc973b172439a84e1279a22d4b1d4b438bb63b4259ec707176122d69b888b5195e144c59e85650e6e2d0c353955b17394dc645a8caf0a3a144c59e85650e6e13849b8959b16454dc635185090456227c88383271c1b03d42794caf995e2cf445a827b1c1948c69d08afc9c1b159439b8e0d168655c49b84caf967a22d4351856524621a8c65752318e6e48069b893a115e94616b1391c29bff03143be4c6f98de17f25cac5130a322cba59ec4e1116a4f34ad08b3d0e7a2d34a90822b021237fc2e48b951eaf12cc2784601a87e18026ffd521174e5304a854b95a03e2ea259ed521172a579c8c28b3c972b383428994c1172a1cd4aad49a784560c4c91848b59eae0f7c45a81431bfd22d62b287370a7a4c044d3920104562d1c25e88b4934f4c0436e85c9134e32ea900c5650e6e14f4980889f2a7654ba6ffc3df1eae159439b930106ce0d7c1338dff0b9254741158b0124022d1a6ffd30116c637fc5e1551d8aca1cdc1ef9301113e441ca8e94fd1601547644f910719113d5e7ab81552a393d5e27083df1eae335a9e6c1551eaf0d9c1ad86ff098a3d5c3b093cca1131a8c84455218e0a1c1c5ca551d87be335a980c6a70d462d8a270c4e12602545613d8cdca6034c04270827b192215aca8a8b590e6a54745a05515a60209ec2708c910a3215aca8a551daae24c72a8acced0e6a1a949e2d3a126e22e62980c4e104f6467e1ef8cf0a31f46c424d4edd818e1272706c6a7195f08acaeb4c89a9fe2f1263dc8490f4131be45b8edc988f383438e4bb186261e2c4c1919f11d20c842fb871689c331bc1b384e12b6e05546238cc318f64f3c5d88cab172e327435185c90626159c8c74bb189c2311c1b395b702aa31bc63d8cc30a1e12d46448bb117461a8c2b3931c9913330c99b85c916a654c435393a098f7330c1ef827b19ce32bc9e28cc7176a55c42e4963298df0d9c27095b702aa311c66183df191232345998c6f18f62e242e493cf097a58f2623c4e106ce56dc0aa95df0ad6311c28c93012a2a2d0c5ce8ca10d4e1cdc9d055158e6a1a8c2e49515096e2e7c99bc707266d54569d08b94a60314642b583672b6e05540a187052602545435386a316955456ad18b4b174e08ac1898321103e4c4aa54c47d0889311eaef856b09c20d9cadb815502860f7c13d95bf2ae2311c5a3955b1741311e2b584b5134f56fc45a85c92c3a335245ac89f11c2234c44d91c31755138645a8c8b134e52a439a86a309c2311aa54cb5319562ec4115850f2999138639e93cf0b92136c1158b3f15f2143c25a933689b7138426d84dd2a29311e44f931d220e2cfca7f8b96934f0f7c67448b584f655c4a9095df0ad622d428c89a72bae08acaf3931d1689269e28c856b06ce0554a3e93132a1203d442386f70326065c2b081c700fe1144623839c916b577c2b583df134e56fc44f9107116a52a42858cbb168e08ac30084df064d52a62b583df2b7e0d9c44f91072abe52a4a9685c90be25472a54c56b2b7e227c88388e11106557c25b84e501ea52a4a7e88d304562d1aa54d5bf174254bc2ba81432afe0a5a4d3c3df19ee0f7caef856b0e6a172444f9107134e08ac5a394a91601269e1ef815529fa269c4d295090dee56e42b0552184f65784353952116355786aef96490a3215acaf05649abbe15ac1ef8c1b186e12d439a86a30b92227c4698b78ac8f1a9c3518b36abbf0f7c64d827b2ae2591caf295deac8f0554a8486f70ac201a450b95b8aa130554a8450898e2e38368448e0caa5f2f0c5808ba12a5e2eaab22d40509cd590eafa8814ab2f565c058563bac762d52b20c22b2c815836b06900aac830c4c2e484b524613eb6244858e87bf0f7c13d8cdd07be3eb4672457b8f6622842bd563d8456407e189901e9f5b0f7c7d6963cab8f0d9c01695c6ac7b58f45aa563f998a) (q (ReplayFast.packedGroup 6 0x41eca498032ab73175c116860cab6b039c0cb55a382a604040cb557f836a0642ab7c03302a2573a601c26905452d665ac850f0a36300a80ac2232029557e147839aa68715949a1555b898e13c2aa9c06500ce0d7aaa0c747033154ee89f8194aa6f070c1ad5535961e15ac58a55318ad616a299cc5cb04d24ce263cc15318f154be17182e90d31453e055914ea11b0104846552d837644faa92c26928294bde01692f6aa43036408d551d8cfe09b2a89c52b09e5206640c8320aa130bc412649f18a0227c280ad3e926ea4642807d00f08264052a64c33d02794dc69b894c9190552760a7855ca9274d64082836702a203cc0958192a46300dc02b4a4ba462292c7ba548b85fe0a82a1fc22304c94f7e1119190a463097c91853dd85e60932820c33d20814f3680482591f994d6683d8033020a13ba980c199032e076489f5289810611a2918ca4b1f69439e07280e70df1431629c872ca1270794a4e4f8b84c609747da4ed198ca19746354e4d862a0c4c5b54ce38402423a657c24319c532960ee80b100ee4f8a63cc4cd0ab931d6080819298930dcc7f04c4382fe060c0a04c3b9876174c35782790d3a01a434c836d01064de450d845305920ba4116830d012e033c0198151032930f63af86f898771bf4609c6af21ad0e1e1c3928898034a543b34b7b85d21d9a59dc22b2a810f76012957107ba1424ab5827b0ee214240f492270b7e300460985830e6a2cec5bd851b0a1e159caad8b7c96f72dec33085152a4a2e12609cc130a36143c5914c13965e14545904c01a916310c28a8c7496b3300428a8c0896772cec28d850f18912cee6368515187927ce22e874e931f0f8c8624601896e159ca8a43dd804a142413d83dd0c02263c3b88b3b168e14349e6460187ba09ec01285092a163e2c13d877120160d9c5ac43ddaae200941ee8cf704f614244c78c130952326c3b8836713e61bdc18886eb18aa1d3c300822b08c64dc42b381e90b7e06540cc8573028603d42a59457064927ce13d8509131e1cd460984a913fa12942568c9b0ee20d9c8499509220a27cc1ef8601028648c49b885670ae65452609c27b173b1dc42848ed093e70d6caa98caf06bd263e652898e87bb09ec3b880250a120d9c805950b07ba27cc5acd0e727be544c609867507221b2c7f643dd804a142413d900b0ca6542cab88b9d16b20f7439a820512fa59044f54b9d8a12588c4c7cc3b131d2d66012850904f6402c329950b2ae227a41eec3dd0622543a1eec70f0df60d9ca848b5907ba581a5acd5092b8e0d9c849827b0dde2d64b0346038c060c82012c02518f21bdc5ce932498f32e7463c802504f654249ac93011c994d661b3909304f644144c7839118254c0625484ed09e6131c3b885c30b76062485f8466a40308ac5b04f8b840a2582726c20512fa54344b0468984ce1a2266ac1550ac132be01193928d13110c3444c79973a009463c898f194b1bdc276498f84f61dc41b39093220a0d644c782ef0ece322637784ec931f263c6094c79804a2e7461d86f7264930ee1c9839104f61bfc1b387710e9e424c60980232aa630ec0be84f298771a843b885bf0b861d8425489fd09da1cb42598653040a27cc4be89eb12c21cd4a8e4c138ee20f7c5e1c5bb0b86161c0ee4b9d804a14ac13d4b8f8b921a0a3d6c4910f59195e32b8cf4969712dca49498f80460a1226dc3711f15009601284db171e0c44ab88bc316962e742b3898e971f2e3c0128c130d461cd461d8b4d0ace480261dc6a30456575ca6685671751304e26d8bc38dee315413d4b8f804a136c1888b390d4608ac33193f6931f2cdca868b8e89b75424ab88025263e3f944c78c1309b62f0c6694c13969a2f0e2b3930489b73f9411584db2609263e98f8b390456263c5c84b29896e12d46094a4da6b22212012c025149a1bdc980827b18aa56fc5948c3b16c633545e185672ab530ee59495bf0b9230ec9b88c889877329425a8cae965356fc63c8b3b19322e4c64184bd287d2936526827b06ce528c35086f718aa542c64b8cd30e6e159c25b8b2895e350147514a4d987609ec1b394a30d420c4437b8c552a16393452684b70ace172439a952d113e0f8c59188d315e129362b38a4c9c9b2d342e4822b0a6e583262ac583268130ee62a8b391902172439a8e4c96f7172439a8c3b2c722dea726cc772c722e4262ac27b06ce528c37b81550ac211849ee4b4f9c9a3e92594d35707c62ca2300cb4f17563154115831307c61802a8ec70d26bd544e1b3814d2a255456afa88faaa1707a427054c190c621ba8cfc711233d4d7e2e4822b062658da8cfc7750a66178e336872c89c31dd42998a08887f1dd429b935e804b1384012843f0ace326a21fd50919ad0096a84827b2b8e0d9c84986fb0e1e581c5ac86f907ba008c01280550bc610fcaea856713d10f761b3827b0ee21bec387919f07220f7437c543f8b92269a882c367072605341ad4c8999ee2d9465e8c89178a1724b184caf975658c4aaf43dd829a54241b3909304f60f746574ed183d2170a4b3c81d110643b2270d50904f61dc41b3909312ce1c3c768937109c207bcadb838b077e0f040a6835905c60a1401183df1eb2170c2c380b100f204cc0cc44e1aa121c3cadf93010e0213845b18b011223172448844e1aa121c3cadf93010e82207c47d91131da2) (ReplayFast.packedGroup 6 0x80c38d88f31156589c340890d11d6205ca7e821d01ea23d4423871500a2246449e94d292970dc41b989b106ce0d6c0a181552386281249ec053038e04d4491c39f05f2292a48cca4f00aa014409c81c70b4e126421c490d8e3623ac43e90491eee0c4c4bf468180a214bc99290b3123a04e418995868b2728bc52782030e021bbc028897b139a0c4c2c989d10a5e4c9485991351eed164e38a871b11d621f402890492a8e0f4e07a83d289fb16741e9c1c729a50906415966c84070f4cb2f86e5149e02a405287732cce080c2c78761048213f4b2e86f1208a1c04389871b11e622ac47588c5102e1b943778097002a1584221845521ae02142c9856d0b461e4c467868113361a944ad46818d02387a3c9c7390e6a270a2c9c9231296253c99c891889fb080c3b08a4f0e02597cb33871b014a02a42c7824111d61d3435087010de21bbc05380230d5a1ad41428359133e0c4c4e28f770e7203d446784f10ad615b44994241933e1b941b587730e9e1d74380871b11d6205c37886ef0482158466a8143138a1a8441588170dda1bbc39c91952616233c07a82670ad61a7c35a82050d6213f4a86826914b513f64b0953f12c509061b58557208a27148ca80f508c2065a101c7012cbe293c38996670e3623ac415877307a61b9437784fd0406156c2ae965d028659943b583712cda2712101c7010e3623ac44b8097002a09041b4836b010a080c4c2898912ee247419ac1452385080e10287010e3623cc45583350b46168406280a5004244fc4748887072e0c4ca668f770086080c1b881a10d0224f449c84bd0a0a0cbc2c9468180a601440b481711bdd0cd62b2856d1279080e38087130e3623a441088f3115623ac48685650b42031410142418e021c4c38d88f3115623a441088eb0ee609041b8875f0f2616842d180c5121a080c39b889710561c04376898512ee12f483b831524d22374221868104ce1a7c4cd42038e6e221c41088971056205c1898333066a090c51589c1097a41dc8e19195232249a4281820307a211e402182d7144524364c49119147d1e4e38086e500aa1cfc2b2874f131228fc18983330d5a1ac435a906b148228e44b486532a1d09063b987130dca1dac120874e8d1b514c1e0459380a63c5c02b8169239513f63b987130dca0d8c1c58f8d0ed602a405390d50d1a1b321e9ca4f2cbe1e4c1e987010e26144c38d88eb10fa205c27e85750ae61bb42c98999147e3a344e089ed0e7246445099337043a15ac87685f1295e296435086108b2b03ec70f45938e02144c38d88eb0a0215d43b98573121a16542b5856d0b2641c42b986e50dde01544dd89ed0ab61574499965d03ce11747b3490d8e02144c38d88eb102e13f428085750ee606b42b986ed121a41c44dd89ed12fe26c4189873923222374a57821d0b8e1a843088a0e93db1bbc05280210aba55740ae49bb840a205c37789bb13da28148ca852f01ea13ba838c2050dde029401094db1d1a057c4f68a05021254fa746c6ef2622156a486c87d0a26412407d8e8d20e1242e4858fd326822432838c6e50dde262448e934106d61d3c4bb86a12cd53a36102839700aa014c83882431d1a3f7a838c2432cb50f4e3b98713149e1c0437789850626599c38d88eb11e223a443e88c1104259bc4ff856b040a261451581ad0ae641c432e833306e21dac35b86270c4611fc36e83d309ca0fe48699520acdf08147a489eaaccf1bbcb3349bb936e15d44dd566d862a0d1ab35c739295d59a62979354accf14242768a0a8f27597c38087132cce2614515831320e219743c98336accf1c4c527965f0e02144cb338999062640f447588e9102e208419b82570641599e527965f0a261c0438d88e91042267c1898243066d599605480a70d161b32b31c3190665598625a85029e9314bc2764e8d80aa014c09981351d1a3d2407d80fd03a302f40e8918300ad597e3878a74acbb029401090d50e9e0dac0ae55478ad61464aa344e98ade13a2b2dc05500a63f0c2808fcaacb314bc9b25657843a519ab2ac739062a1e2ab29c8170e720c54a55878a8f231e4438b55c186320dcc199530d86ca4c32adcc6b31d261842abcd31704f2552298bc6af262d29565058a1d0a1629521c2c1a7070955d63b995c0a6f3020c9694b8f8d462e3a342c6a30d093d663bc8f589d9f1ad49bc4df18d463b3a05cc3651be100fe05c803e94a71ab452952d18ede4b4296fc6b32b71150e39b8542a24b067489252bb819a4aea307c7110c1d44b60cf952091cb108401d8056800744b420b90d111ca003c00192dea7a755d414ec73b053a4f4cabc5575919e227c42091072aea0e7ab28c303060202c2b15c7712c55593e2ed8402a5a31c3c3b282f525a1593638986cb0ecd592e96c876aac9303ec8ca56418b121702884c0d123193b5676a9109232958f63b382ef116a0d74077815eac7714ac2775327a64e1c62b1cc44d0ab558de1de963385d24ed2b18c38f071a02c2731c771071a1d9c1748e62aa0314aca80562b8b061702ae0c3632b81589e0e6856d0b45506e03b941aac47018c034846aac4301940348560ac3b4d7495c8464ac0f11ecafac54514dd579e37786f101e557862ea860aaa7702640f2953aabbf1f443cc55d786d607bc0cc5493ab8a524aaeac4c5099244faae3c3731031570e08495c2a927))))) (q (q (q (ReplayFast.packedGroup 6 0x598a7bfcf7f04b2095c7ca4f7f9efe097c7de41d58b36075298ac0bf059e1eca988c20925d94c0e37f874ea52754149438feca1eb1c142ba90f4a29703640cf914aa2d30f2c223942307d52c261138b089cfb1abc13c835d06b21bd4077904b0d3937f68b48e7d1bf9496e3588612a4af038c073855ca3971d2c0c9516982e237f26fbc17102d237da8aac1a1018a1eda8a8c6cd092e1da277ec2ef05153be638582432b8139ee24384088f2b41e41b987949cdf1dccb1887689c2715bc4674e019c0205bc0b48e129c0338040b88efc9cd339a46f04e5f9cbe37524dac0fb136939ae6f38e6b02d639ea734ce7902d639a272fce5f02d639ba6fece0f02d237f273ec16f1df139b673e8deb02d639b2899d13522653c0e0b8816f1e0544f6113822315f544d632e866319d544ce678865919e944563328cf093eb27d40584e2d84b238b2881c03900ad434e06f811aa0e3083c976506b81be0522361c6c304fa1a627b3c36b03293c5e9e882829ddf06ec1aa92c29dbf145438286670e2e44ccaca4ed7833e07426fcd3d121f937be38a8678976304fc0e08eee96fb0b4c8a84a6d8c5e1be2532c2dd1159296e27d851e94b30f4423c83fa948f00d402b4a418e0e1c145be4a3f8ef214ac2df813909de0704a01434786320d1a51cd195161928ae0de815c944f14ac2e14a2380be01746fc4a1390a21eaa502c7750b8527f654c824315b127b62e886690c19279e10882eb0fa9277e24683d50815169e35585a693af120c35e49d5a4b626a24e8c4550ac127362c1855c938b0bcc128499d933a1b445d8499d933a1c624e1c0fb0ade51f24e0c471093926ee3a28e2e936f15b414b49a986660cdc0d5811a93371ab49b64229845246424ccd1150a9526262b995eb073925f67c593cc92f7151478849778c3e186481c496986ce0d6c375835d00ce505c35686b52215258613f827104f5256e0d8806501a245a24a7c1b102b9252e35a8306927b060c0af492fa27a093a494c03701b605a405e81492bbe015a491c1ad09f2548248ec47f2849246623984fb2849245e23c83d107f1243606d819d0291242e212929291df0a1c14182190d2d21fe2cc81a322051df6074904a8d0300dc9c543ad875a0e8c3a74629835a495a30ec3c90822137c1f445a78ba61a62122c629048a0cda120c2411081164e29c90b08aef465427ed40520910f4e1b895da848f02f447780371dfd091627f878a8407176498b41cf9dae140480b41c98dee0d6a08ac56b29d103e638780f92cce080c07c850900a20454859833d027d045607c86ef146614249928a5481f3080c37686ef149e029404b80f90aee08e42d389fd134a0f4c7a48a1d0ad604540e381f90b3a242c45388cf102e21f4a7e868121d9045611c86ef0e02293c27e871314da27f44d283131e92287425a856b07ea0fdc48b86ed0b2650e40e481cf0efa208c44488a70b42242c1238505022a0912123c239134a245c38086f1149e570419989cb06e20de41b387bb115a0d6c52387970286239443f42458626091c122861d22aa1b8c4c1804726b51eee37886ef0f75242e37886ef0e6e1ce452389cb0f7705549a0836726051df61898051102e21f4a7e832321da03d409b81390d02233c39b8739148e272c0aa836726291a0610e86a10bf2184453245938b3a229c4578817108e53f412f839e87a703e42bb8239040627f4377859301f215dc11c89a50626080c2d38a4f0e02014450e856b096a140c444888b102e22a419183d30b45169e07c8577047228ca2bbc0f90aee1c3c51945778e1e03e4101871314da1bbc19e85768b27293c02a852f264a50e48598f688aef26945278575148e15cc05380a500aa014c02885771dbe3f0c1978593072a4d04a1c90b31eb915de02980510a02090c76144fd8e1e279a07cc20301f213f42b98a4f0e021bb4377857713aa25ec4e694cd043a1c6c475887d062653347bb80f50b4e59a44e845a78ad603ec8768929268226a439c94af0d4217e430889de8aef293c4eb857513a903e627e8a4f0e021bb4377871b11d6205c43e80f90e6e15d42b29305130a1a84a7e966f043a27fc75185f90c22289a07cc0f90e021c6c47a884711d6205c38a820313120c4ca7e8f77043a03d419e805300a204dc0e3892281f3293c27e870104061bbc2b9855d02861df40d181cf039a03e41898f7701ea071c38a805129a503e652786ef0ae61c0438d88eb0fb620ac2d38817040a26142bb897d123a1eec9a0868112ee25fc4868739062a59b48c88375261612d407c80fd0f6207fc46e85cd0f011df64cf84fd149e1df42b6856b0e021c6c47a8847073a23ac44b82050ae61bc437783731216246449e892f268226b249ec2030e021bbc3404919929624ca485c939268226da3ddc71313311df63808a4f0e3623d4423839f11e622ac2d480c7073a0b4c0d784750dde15cc47587db1056169c102877c8b4f05dc485459380aa014476d8501204513f652787010e3623cc45585932c4e28bc474888711d6205c102871500a213f44be831329fa3ddc07a89190b4e1eec268859d0a76071c09c45a791ea211c47988ab039e169c063839e9233036426085048f77010c10287ba89fb293c3808a2f0b261bbc101871b11e622acb138681121a03d438a8051123213f44bf4919949e1c0451785930dde) (q (ReplayFast.packedGroup 6 0x1e3442a81130efd5b861048dd32dca00c48d896e11bc15b6e1088dd70412374c018802900460b6c6f696db217237a42808de10c8646c2b6dc2db1bda0b3c6ec96e52db506fe0df8120ade313ec08c8de7033e04d46e856ef83565b428c3c0cf230d5bb623883cb088d381e703811cadd7001c08c56e985ea3b1c24a802b01614f2e30a82eb1bae0b946ec82f31bda0b348fe93caa4bb0d040a5400d83560cbc00487b123021fcc00682488013001c004925cadcf0b3417282e71baa3774100832f282709243fa9412adcb18d4b71c2611bd55b8628096df8ec637a2b6dc0d31bca5b7c12b8dd501365b6c6f096e104995b6e0678dd1033e017c0698de50166105c0018501220637a43cb879b115a5b4416d96db1bb95b86018809d08155b7e23884732dbb378c4ef8de0adb71d8c6f656d99bca10ccb6bc2631bd55b561548306ada7068416988acada3017c16c87b0ad6f11cc238847508ee37846f18de91bda01a44ef938b2d6e3762b67d2bf1d955abe0d681a92d5d5b360958de6ad97084410483650d6a0b22b64c3a51bb55b1e0908dccad8b11dc6f656c38062100ab60c3b51bb55afe063849e8d7709646ea82090d76185412746bb882e1aeab5ec48f2b0d5aee6eb93771b9d5abeb578dccad73155c87056b78c6637ac321825b1ba921861b381988d7711cc43082d508e61aeab5acdcd2d62376a430c86110da3b72b59c12d0832379ab58c1291ba20674b57d37b1b9d0ff630f83c909020ff2318d34b2cd918ae318862aa7d34fa49ba95949bfb04249b54d119bfa344271dc3651c755a2e0c4967ca38f02d48e3567d8092043ab33c9c10cfe577e4378863088d46be37d91aea9db03042149666a6cf472c99dc6fd0df64cecb3e850f044e337a99dc6fd0df61bfc28585132d1534ae27d84f71a5546c624a840a9897143c6255111a362127284ec6fb067a365280fd163288e003e00783f89eff3d047ce82571f993d0612e82611ee93c3e29b872c9c77437c0dd83589c5b07842df4e259c5a09741318e249c5b38b471d4e9595f208ac5d64e23896e4cec2a44df59d2a388c12c8e8e964303bc0ae4a7f9d0e3dfa535cb210ade29fa512c707203d007e00f8df5144a292400f865d14d528964fd8667003d283610e90529407280c28785191449280e501851314193c2625a850f09c93bd6034806700ca0d8437b85609cd703ecaef4e65a0fa444483c48d991b239aa72fd3671d751cce35087331cc9007e00f8a789c4709741318e88803f028c015801f1c16100a708c063004e005c032810f025e0652705c653136b14e4805493186c6554a496c6af0e65249e35a909c924300ac205485f8de21bd432343398ada53b2182c6530836217a00fca791e1e0ce4329825d04c6098480583050142027c1ca801f014602544fa806300ca14c40998135032224c4496892718922482498c06300ca388c7088ef51cbe0d044da43058ede194c805870f04ba3c3c00f809f0146025405089f50672018c0338065218a04cc09a8191060a437c7848e0b12610c160508095002e00a418282311d0d3c3e00f809f0146025405089f50672194c0508095061a25f219cc6531e1e264c67e83389e1f0e2cb544e8784ba098c1308f728a9712f42a54e2380c6019c0328f0f1c4605ac0b78f41025e3a1a734c6b12c45382e77a8e5f02d205bc7054e55902e53f2701ce031cd125362b68e549263253432f8930ad5b028404f806d07293c263788f08ad5705ac0e956a980ce019490a56a780ce01941b2835ca42b0d8c1ae48fd91fa485487754db8e261764a6d56a58a5a13cab51c031005e0c7ab0fc6b10c15576e2e895da9d273a4c9be55598d46587aaa2c7132ab150ae16482cb2856483a556cc0b0ada2ab26f8d5451be15a8639f93cd8cc64f32b4fc56d0ad62b02acbc36d2b2d5a767a884c729715a6e0f3810923355a6622685810ab55a5e033806924ed0c5e2eb822d26f903de18b80f706455a0e2b688ce856b1bf415a4dbdad0636f2b4ac44f0d2d5a4e248855aad07105c6d9566b8dd61d2c0148067002e018caa9913700d9472eb4191cb0df632f28e5d1cb0a3259aab48c55721695a3e06080bf1af95a369038648ad17089c6495689891e125c34b56878e0e45e4a7e5667a4e6015a8e5c50901ea04e4b33937b23952d46113822316a1599eb339682856b0ad411946df8dbe0c82b42c22711b55a0e37f8c76ad031bf437d8678acff214c447567d8dfa1bfc1138c84ab2f5944acb5217a42e245aa9bc6a72a6d59ee0f785beacf31e8c7565677886636b2b3ac0c111c94c9e3839326ace7282c5194c639926318c66f56718a3659c262bcc5718c63102b38c51d190959be0cc8aeaacd732b40f4966781f62b2ab32c663196512be257966383e6170a30ec0450c39597e3e5832f07860e0ab2ec315069309a41a4565b8d5e58de2ec8698ac331c2cb0c543f9f9a3b841979024a33b4674a1f5633871657cca588fed06c61dccb1b9574abd7176435f8698a9d70dcc83c839b04ce53aaaefc56f2235244639a8910abb7279c328558787b6154c22d553f87160ef276cc5611db2156aa9bc22b133953a613a90dea9b71afc3235439828a236aa12c2f128314f36113899c8c1f183c7f6538b892e58ca9adc6bf2a093f6e22a8fdaa67306f4a9b4fbd8e261afc3244f958486) (ReplayFast.packedGroup 6 0xe1413586f9211e052c19883290b8a1a942a1469199f619ec3ae86f90d22275a468c1cb0afe03a46e7805d000a069c1258dd5005e03ac07688a10f6e21ac31f87c906e2035c0168de9278e378c2a290ef0682375c0fe867b08920f4446853c79b9e338c8f5c55d08b5338e33d869313af338c6eb48a1914237a423f88d1a3623782450ccfb2362378445084791bc518fe0e5857f01d2373c0d3805d01da03ac0028cfb0f6618fc23984711bc2378c31e89de8c7f00bc07580ed039603a46e781a700ba00141258dd50afe1ecc0138021023a11bc058863f1bd2379491183c291431b34433c68f0c8b1d7437c463f99f611d423f8de51bc2034c31e941f2db237622bfc021004e047405980c10162122c6f241cb81d2373c0d3837104963754075800501ae0084013802d023a37b431f80b3018202c46f28487091212146f08de91bc6187c2a2857f09ee379c0e588d110ce275c47f857d8cf607f46eb41cb818237942448de9090a378c2a2808b0f9222840a4857d039604ac6e8457fa78e47ac2bf463f9bda19140748dcf00ba00140d3824b1baa509c3db886b0f6a228c01796b31bd218fc30f86191bc237ac4ef97011bc637942a28ecb1bbd18fe00289d70cf618fab59d427005e49ec6f08ddb0496375430f80e91b9e017400281a70f621e6c42b96b322c1509e240847d2db9191638986448c7f03a46e781a706e2092c6ea80eb005a07f46eb8201068218fc135828d04ae4bdc6e946459bda03a46e781a706e2092c6ea805d01da03ac00280d7005e00b467d86f90bb207f46eb8201068218fc137867f1bc619143d987c9029614f485f876c8c8b00bc0108027023a11dc2408de51bc25294932463f80ba001406b880522ea1f248e8814b090211f429e8de121c2378a0fec28b284e0a12046c63f0c8a1be2002c2cd005a1f5401780190042009c6ea82dd05a20b5c6ee8dd91bae07f4ae283550696001477282571ba500166ea82dd1bba0b7c6f696df1baa0b5c6eb82df1bda1a4c6f1867b05ba37740fe83551b9e0cfc1688dd9004e023401090691ba2024406b802f0a8a43bc3e987d70f3621ac224800507a23784ac6840d07f907f66ea82d11bb2047401382cd011a0b746ee802101620b5c6eb802d21fa0c0c1ca408d9baa0b7c6f684911bc612546f083d1092e37a416b8dd705a2376416e8ddd011a0b3406b802d0d8a0a1414582a9067e0d546e98dcf03fa43bc3e980390f015b8e3b286ed0d2d577e23a80c12ded0846018840b13be46c4203846f0926378c6f68de92e0637541088dd70cfe5b8c21a8de71bbe165c1e595df12015b8e10496e31ba55c0e2498de908de5c0cb82c25d1bd5476e0d191daae0710d46f38ddf0b2e0f2c480886f04ae218c6e98447041619fc6eb570188664992a09c2df0a02187ca0956ff88ee120423e8de51bc2378c03488e6adfb0304b6d56fb88ee0b843d856f99bae017c3cb88ad1bb65bae6ee81ab1b9a0684a8ec1291ba14636174918c8fef0f2424084110c2a0fec42e879f00760ff46e887f71baa09241e147f780760f2424084110c2a0fec42e879f0fee37648ddc0bf00ad1fde208803b07fa46ec6e843fd817a015a124c6151baa0b7c12b8ddb1ba64af49db82a91bba375c10081291b9a377c19784fb04921fdc1fe54478cfe1af29c4c2db2a3920de30a88371e7a375241bc61508e6030408e861f1bda125c17486cd0ec619ec6ee8383241e02c46eb80650402423c6e7438385ba01446e681ab065e50dc1cb8383106e20e48b296eb0f652396a2383f8842b1e24775411d842a04746f284211bbd085608e8de5018208546ea88e508ea37a40e081c3037a37346ee8dcf065e456477fd0d10f3a5b6a472c11d1bca030410a8dd511ca017400080071b9e06e40dd8dcd1bba3bfc96448e5a712374408e8de5018208546ea8ddf2df20b746ee81c31bd223942cd9272adf3377c08e8de50182066cb7bc7b10f362392b7ac7b10f365b6e4728ddea71304746f280c1042a37540cd81b3036206d49c48dcca2c3458402b53899bba373c9c482dd065e5b6ab79d0b70961047610a8dd5023a37746ed92bd078709646ec411dade637ac10a8dd5033602b404c80ab05ba04746e681b9038206cc6e78de91ba2017405e96f51bb25bdcb7c87e307855be60cd93c3115a378c241847f1bda378421983d51d8d5bde1cb92b0adeb0854a2cc2591ba90f0e0eb85910b3212c421b8de6823b08546ea832f033602b404c80ab19f60f0c3d7811d1b9e06f412c8de904ae376427c85011bb6374c96094591bce378415b84311c6d0f0e10a8dd5065e0b740cd80ab0f960f0c12c8dd925620e5c1c156f3842a09746ea56e5a3c6377ab70d3d10515085604c80ab0faa08246e9825f1bb20c346ed825f1bb20ed41d282151ba147ae4508858876f10c48604215a3d637ac05e8ddd033602640558cfb22861f544f382511bb6374c10a82131bae18ec31c863504be1be46f08ded1bb21204b68879b2206105c6f292b128b20edc8438308adb701743c2554585520c228f5d1eb04c208246e941138422375c02f82091ba63734b6d82f10a0237a40e181fb0c2a33ecb7096e52a8a378c0898de501a6097c6ec5545813a084410985dd2a8a561e9c79586adcb374c6e685011bd207ec0148023016212242478de51bc6044e1e8803923f2))) (q (ReplayFast.packedGroup 6 0x69c6e6800501ae376c1d293771bae017c05e81ad0a02458a314c2591bb202346f0857d1bda187c3c48543811a37840d38dcd01ae0b8c1738dd71bba0cbc2a186288f13069c6e68789018218fc6f2832f065237723c4c08d1bc215f46f6861f04b237640d38dcd0a0200142bfc00d1bba376c1d291b28afb09646ec81a71b9a06b40468de10a02001406b82e90afe458c224c0f31b9e00bc016805f00c2375c6f184910d260a2c0ad845a81e703cc3c48dd881e715f46f680f31baa069c6e681a500ba02346f0800501ae0084013811d05d215fc3e880b101a6379423989f10f0a11246f447d18afa37b40d38dcd034a01740468de1000a11bc248849709161edc6f18de91bca21741e88501082e0fe23c4c0f328b115f60798dd5034e37343c487d11bb202fc2be832f0fe31a446ee47d18f1202bc0468de101e6375430f81a71b9a069406b811d05c60b9c6eb8ddd04025b9c1a0832f282613ec828857d1bd2379c3f880c10fa23794728814a8f1302346f080f31baa187c0d38dcd01ae0084013811d0f1202cc06080bf0c7e02c46f28dd9065e12242428ddd1bb637a46f183a5249223f23c4c0f31baa0f0c0d38dcd01e637542be8ddb065e37740468de109020694002805d0f6e21743da88a323a21f4430f80d7005e04741d28395067e1af40a5867b0a7a0c34958809d1bca116c8fc8de28afb02342be8de08c7f02346f081a71b9a035c0108027023a02cc06080b11bca12242428de9206e378a079c0f30c5b00b412741cb891216ac2c740f3805a456c30a8ddd01e637ac3178635039515f624081a71b9a01740d2824981ae00143c241cb811a37846f68481034e37340d2805d000a035c017802d0662376405f87d513ce47443da80af1bae1f444518341029614f49c7845b039503ce0d3808d0286194c07982f3049503ceaf3885f0c8e1bcc079408d811a069c6e68021004e18fc6ea832f1bba09240d6819f1bd237442499069078509260d38dcd011a18fc6ea8ddb065e37742be82490c2a001401780190042009c08e8cfb0d2209646ec88e7074a37941ca80c10e26571412e82571bd6374c31686330df237b40788dcf00ba1ed445186bd0cf60c1c1b28ee48d230b9c1e1463f849200b431d91a51bd618e61318dd88afb11bc124808d034e3734013802d023a15f404d86391bd6098c12e8dd9240e375231cc63b0c6637546f6832f04b211dc6ee8dd9065237922bec11d0faa375412e82591bd6376431996ff1bd9112619787631bb90e160d38dcd0042009c08e8384849300bc124840a870b4a1c0698ddd240e0cbc6ea4249890e379406081a71b9a11bc2498de9035a00142468de300c25bd2046c08d092637a40d38dcd08de06b42438de50182035c002848d1bc601843c2408d805e100c04690d10f3a11246ea82491bb202fc1c28de5017e5b6a1c2c4332dca37aa124c02d023a0924172838488930234868879d04b211246ec808b0491112612e8deb08665b6c6f2408d889237742be808f04923764a2c82f1011915f60d38dcd01ae0462224c1a71b9a035c0d581188493069c6e6800501ae00bc22482e905ca0b9c1718ded1baa37746eb81ab00be09243d880c11bca100c2198deb0c323bac3c487cb2591150e3fa8eea8893069c6e6800501ae00bc0108027023a33ec05888e70166033c6f28dd1033e04643c290d100ba00043ce8dcf00ae03bc078840d085624146f5408d804e008408e80b1034e37340168cfb035a067c0d28de91ba2373c97580ef011a09321c2d6ff1bda190c126433185ca092a124c7f3248e3baa0e5d4471bc5069e0e581a71bda0ba46ec81fd85e651620d3c1a7039603a46e7805d01da03ac0028cfb03fa37641728dd506620e1412e8deb049243346f042498902474406080bd1bca374412496cc870b0cc40748dcf034e0174002942723a2376c05e951c866303a46e781cb03fa37641738ddd05c6375c1a082e51baa08040d380af000a035c01791750fa209bc0a5867b0cfe14f422d8de283fb09646ea802d01d603b467d82631bd6093c31c8a6c834f072c05780e91b9e0084013819d034e37446ee906905e251646ec41cb804e008408e81fd016202cc0e58ddd049637540748dcf00ba03b40758005005e33ec12e8deb06623784482840d0866377c6f2803b04b237648348dd1033a0ff4aef87971bd222b43b196c48663009c010811d03fa02c405981cb1bba092c6ea80e91b9e017400280d7005e0cc46f6861f04b212046ec906901a637446f2819d1bb61ecc3da878d25361f244518de3067e052c29e86bd0cf6116a198c02f01d203ac07681fd004e008408e80b119f6092c6ea825d1bd618ac45080b3039637746e7805d000a1d7c37c87631bd206a43db886b2bea378c34791ea86534af46ed41fd813a072c6ee824b1baa09646ec96c90619072e0748dcf00ba03ac00280d7005a0dc40d381cb0afe18fc3e481fd08de125424b84910f6e37846f48de310d6151487783d1068215f422441fd8396092c6ea80ed01d633ec0fe862b2e0907f631f87c9039615fc0748dcf034e0dc41258dd501da03ac06b802f005a228446883291bc6338c0fe90bf1bae14f492e4329805e072c468857f01d2373c02e8005034e092c6ea80eb01da22843da88070c7e20e43e4837101ae00b467d869103fa375c3ae82010682) (q (ReplayFast.packedGroup 6 0x374417180bd042907fe6f08639023e07f46f684811bd607fc0278cfb04ae0ca41838dd31bb6377415b82b3214612c421b81291bce377c6e684fb07920cbc0d58e06823f07fc6f0804f023a379416f8de30afe375c033920f240e37541c180511b9a047c3c682dd0c59047e0cf81ab023d15fe6f0804f1bca0b7c6f186950f12375416b857f2d6a1e323c4c1ff023a014c17289f48d2b0b7c6f18de11bca1a543c2d1ad1ba91a5602791f910aa45d410082d70f1a48746ed8ded2dd64e2417391e085bf37846f28473018207fc002811d00d2481c6ea82df0706375c186921d1bb60b9c6f68ddd2dd65b443f990510d230cbcb634383823a50dc90742df83fe047403492071baa378423980c1009e0b7c6f682e90162008c0288dcd0afe375c349828b07160e0c6ee457f88e603046ed83a51bba5bac19796d10fe63baa16fc473082e030402782df04ae374c6ed83b5074a37446ee81a10afe375cb7c96d110ae4582316d6c91bb90f0e4f39199059107fe057830908de02bc002811d051a18b43a6830d055a0adc6eb8dd300be07fc12b8dd51bb642a41d28dd10332377405e81a105b21ed48d288072d9609ac1e1462d815e0c341ffccfb254e376a08fc62d1bb9013e31f8dd50c2a013c90e8ded0c3e378408f935d25a60c1a11fc67f08fa00ec21091690bca19d208fc63f1baa18e46f5804f243a37b416f84331bca377c08f811d00aa483c6eb861513be379423b80c11bc60f2c11f411f892612346f48de300c20842027c63f1baa185431c8deb009e4a541848ded059a0b9c171861f1bc2377c01d811f0cea4d74358846a847f1084b33411f8c7237ac20684331bca030423b96f907fa047a027c63f1baa185431c811d06021a546f28691047e378402a804f1bae017c16b82111bd2124c49080b08423377cb5795de809f0154002811d0552483c02783ff0422432211fc6910c7218fc6ea83010d2a379441b8de91bca11cc1f7840d0182095c6e982a91bbe10e46eb83c900be5b246ee93bf10ae376c11f83f88d2318e431f8dd506021a546f286151bd619dc3488de1106e5b24a5846918c7237ac30a8677023a1a442498785092a37b23c2c6b72a091a4602a869101611a5630a8deb023a07f46f6861f1bc2121c47384330d2300ac202463f8c2a3cf231cc25d04c237548cc8dd28c5b0eac6e846299bb2374c2bfc2e32a8915f616a87b088930c241469388878705746e7438588e6103c902424b8926092c205433181820bc417582f31bba375c6f681ab00be5bea125c24b1bce10a40608031078e0f546f1847104a64f746eb96671bd9092e93c84351bd63cf431c42498ba6184210acdd703425b420fec21503fa37646f5945901363aaa10ac1fd1bb208546f5423f8a0204b46e642158916047412c8dd505e618d48c941fd99f60ba40d3cddb01a64ac495386b50611047eb608dd0822f068c9e140f3886637ac00f8055023a529206bc0d32319023604680d71bb2014c6ea8ddb014e025c67d82571ba60c2415b9464811b03cc08e808d05d2488a079c0050052005c0158069003e378c6f584791bc218cc219942081af014ca2c408d9bb209646ea81fd001b450c004c25f1ba5001667d802f011a37840798dcf01de03c4002846f090211fc23c8ded1bd2378c2ab886708b5001608f8ded049637540048de90042009c0028dd127160f0a002c00d023e37b422480091bd20cc408b81a71b9a001406b819f22c5047e0048de9001a0cc408b80f31b9e02346f081a71b9a008408f8dd92456379410a80031ba1085600680091bd2047c6ec8117034e37341258dd5066200140468de10c3e15fa08fc24b28b1003608b824b1baa02346f081a71b9a001408f823f1bda187c00687f0823f02bc08b824b1baa00246f4808d1bc2069c6e680d7010e030405f8de51bb20e1417482e3023e37b46eb87cb0c3e085211fc117049637540d38dcd000a035c17a82ef1bba375c0d5832f2431045e1258dd5001237a40468de1034e373408e84fb1bce045c06080bf066237946ec80af0b560e1417482e30b1e37b46eb861f1dd650cc2be4117811a37840d38dcd09f6379c1258dd5001237a40798dcf01ae0084013823f033e06ac08b8dd11bba16bc3b185431bda378c30f83d1049248846f288e310b24344b788dda849316bc04d80af216a0e340a9927c847f092c6ea86951bba1a4411f84490c5a37b211fc24b1baa09246ed86951bba03cc6e78005023a47448ba823f04b237641d29377072a375c19f91bf051a0c1a124c6290c7e37b422482488d2b069c6e6824b1baa001406b832f0c5218fc6f684490f0918fe0d38dcd000a035c3c2862d811a37841258dd50c3e1adc0048de901e6373c017805f00c229a46eb8de3091e155c22d8695289118a61258dd5001237a40798dcf011a378401780af0492017c0308dd71bc60bbc2ab845b1bda1a5430f944914d109260d382491b99092e125862d05ca376405f81a71b9a0bc46ee81ab279515f60798dcf011a378429e855711fe378a2a1c48f2d210cc60108027023a02cc06080b109123792004c0091baa0cc46ec80bf034e37340d6802d049e4f2c3ea4009834e3734004832f0c523772004c2591bb202346f0857d1bda187c2a181a71b9a06b4280800501ae18fc00491808c5318a46e882591bb202346f080f31b9e) (ReplayFast.packedGroup 6 0x3cde3588f36a3130bc412851838b42152424c9181888611928bad0ef04f545a61218624a1df1ad4a0b45cf8b8e173c3bd50e391d620ac1a350c983d60f12490c77312413e563858f949d8f10d476350b78caa1a9c98750a9a32e40f2851c20b1df9423e3368cfca0bf14b49b250518a5213ba81bc52b26493d0e2b481452a293cee1c8835c9e6f12a42324eff8ba24df2772c1e90b813aae35a93289ca3171cb0c4e0786e60d1c0b493949bdb122c11f4deb80f611b2274c0fb09d137a6a6c88eb2ca623a26eac5fd1cb637526f3c6b108a211aa6f2c48b0961378e22a87450d3a1a6c37987570ab537866ef80b10b1a39ba6efc58b0d8a525234fc6bf25ca1a7c3578fdc9bbb0b2c16083651df9376e02f91889bb34bdc70b4dd78502086a6eac31506490d067d983411f7d374e3878956924324843b44dd18d5a505a6e7c707234537361c589212b550926355824899f7089c36f4ce38ee60d8ca9f4cc78e720c6446e4c8d88e6127236fc8cd0e8222dc40f86de98bf1a9c11588b3102e1b7e36f85fc98130ffc37989d0956b144c81e400388e6000a536c19f03a5180e18a860293e3131422a8ed909e1263e351898e8707174c1ff86b10492294c105804b05620e0a4ebc635138924f638985870d921d92490c773077e0ef49c5876691ff05740b181bd0ab5044e23e811291fb0f6420148e385e24a3246ac56f267923463bc90d487f311fc2cc84f707f259fc28f48a38e261da242ad2250ed1022e42a879907f2022c02b487f884a21fc8c183fc9143036c340486788f64e7241ec1950092064a41cc04d0096065a41bc6af296d1fde071815e8feb038c0d8815e8da71b4c98746578b4651742a440f381e6195c330865b19d5195e32b8cf08b0b1614a4e47f38d5a4b823f8c6e5216d1f4611385ff064d1f2e28c930e8f6b1ed412f82571e851ed679d82591e6d1e3602080b702d64acc0a4478986aa15523c2c6af04f20d9416446bd8d4623522ffce5b0bfd1aee36791a08d2b417c1ac46918ade2ad233fc06900a60bcca79464380d2123c9d94639895211b2316c1bd2c2118a69ee86988c030dac1b1815c8aff0a8491983208afb1acc3084543843a4df2224c6af04f21a721ffc455253d0e0e042809b019a43e414243318d5a1ad413d4329998e526c64642eb819a021216fc07f08d50ade39b860085671ad4944424b88ea06bc456423f85ea4ee210ac0e312790846061857c83ff0dac1e041fd837655fa08ec0c52559044e1e5939a81e7317c8718c6a811b113c004c6ad25c9001e19e872b0271001600380051baa0b4416e82d704ae37646ee8dd71ba6376c1d296d4800b001c04880051bba0b4c0ff8dd8800b001c0488004800f002404b8007011a5adc9cf408d800e047400480d5011a378c0898de1013603cc860408d88fa11ec046411d800e044c6f08009013a026c08e80d32dfe37946f6847103fa378c6ea83d504ba497c6f541fd8226378423a84771bd237b4321824a822711cc240847f1bca02366f6808d1bd1001e00381fd1baa00160028dcd001202cc04d87d504a245146e9825f04c237646f580d3019e18ec6f28dd11bc2044c00141fd800e00146e68009016609646ec8ddb01a6033c1d28de51ba2067cb7a805f00ba5aea003c0051b9a00240598ddd035607f46ec80d31bca08446ea832f000d08460fe8dd91bba07fe00480051b9a034c6f281ab0166279c6eb96d10f365bf20fec25f04b207f46e982091ba907f6004809b04b21f546ea41198b5e150a003d6f50012034c6f280051b9a02cc0038eff0231069e28985191811013e20690c0800b001408e8120801b16ac8564009809e5164027800d05e637b40048de5034e378412f86bb1ba5069e0d380091bca00341758dd705e637b40fe863b1bbe4d7411f8de283fb5b5c02741a7809e003416682eb1bae00246f2805f04c637ac0fe81a71bc107f631d8211049637a20d3cddf009e376c006825f1ba600246f283ef079210e4789861511c604b442b83311b99047e2d885428013013cb6b800924263782004c11f009e3c4c004411f801a0bcc6f682eb1bae017c1788ddd059a013c6ef83c90c2a120405f8ddb1bbe104c3fb83fb1bce215c09687b103563732006c00d009f376431c8deb023e013c6ea863b1e79013e0d38de51bb2047c02a811d03fe013c23b84711bda378c17480690161013e0ff8ddb1bb2047c02a811d009e37b4174921d0162264c1d296a8809f376402781fd1bae0b5c0d38de50182085402f87b10fe63bac0ff811f00aa001408e82b31bc601a405882e70d223772159cdd9009e07f46eb82d7034e3794060821500be1edc41e9446842b376c6ec928b2dd507fe0fe8dd704020b5c6ed81a71bca03046ec811f015e11bc249848d092a37a46f18ded03fe5ac40d68dcc83ff017c3da8807089107f612b8628834f376408e86391bd6047c24381fd1baa069c21984b112960c1c12b8dd30566376ca51833c83fb0b9431d9192834f18e408f848703fa37b408e8055241e375c16d804f07fe11746f18ddf08fa19fc1e5844710d2228c35e411f809e18e467d8de1023e07f46f681ff042a069c24082e31bae0ffc22e8de31bbe19fc209844724220fea10ac3c91bbd07fe3c28de11bbe104c6f08639023e377c1e481fd1bda120402783fb10ae0ca40ff830d1bba)))) (q (q (ReplayFast.packedGroup 6 0x3eec12b825d1f26510481041cf80aa014452782390a16073a291c5a909a2267c052809700a2008400a891514ea14e40878139038e07e42c88523229a03ec4a9514d89a20054010810f014e025c18680530046090c6fa866f04be08dc73f4523814e025c186820513c651848a6805300a2090c7608fbb01b200dc291888f11221f0c3ce811b010f021c02b514d80aa014c02882431d823edc27d8fbaa1671dc4afc4ab5a29a434a48aca67122a2ad48cf8a74956b13440288021002a42cc48349158a7229d2483c10f027117a619e81148b534efc08a459d8bd24d5a08ac11513c65b5c2ce85a9149e27fc55a88eb102e0144483813701ea387c4bf4907838e293c4ff8ab511ea211c5058053073e0be44bf96d5299916a64fb80a5012e01442978907027e04240fc459dadae27dc29a890701ea26144cf89f700aa0c4c7548653087904564fb840d2d9a278c028811501ea03f49cf8a4f0ad604f409b8509038e1674b6b89850e36473c47988f51156211c2d4839d08ea031c0d782d300ae1e5c48a88acadaf5b3453a459d80a6167445388af102e211c1cf82f92a8e2694a7e96d5843a292aaa3c9852a8d4e7e07a8535120d045626889f72d9a5b5c9cf8115149e0144b6a539f93c65b344fb96d709a210340288021146604fc09e939f038e5a2c0b381e9149e29542b58d911c864f4c47c56d5adaa04fab6bc5092dae51f42b58535149d5b5e5198535149e4124442881f1c3e2692b6ac1e9273d5b362c989f6ad97014c52556c98bb21afca2445cf8fe61bcc9a245cd8b9a173ab01c28106bd418e26290809e2f1be41ab8f169b9b0d8c1c595cd1b992616382870713093b9eb1889209a173b9c685906290bf1bd437886f70c9a580c42f56c78d2e1a741778f16a6470bb499156c59f0e1cac7c9460f8d7e183a74fc6b11d3d5b0610e925aa1e319bc296872d0e8a4da2865c65920e52e56377852d21e12cfe86583368c1b175c104860c96672e5459f850f1665231e4638b8ea6df06643a6846ca22b01949b7501fa03e198c3338c60a03f445463548e5a92a0e52274c4e901f60c92005d01f00162392702c05b00c2381234ac695227d5aee2878cb6ad6f0d941ac56b585fe2d92b59c52709e55ac683d84f090b7120442d56afa5c213bab3fd67f0b1d476e06291daad571be4b48c4cd099600cab42cbc518720dcc5ff46398d6a18e2b3fc7710ecd59ee23b849eaccf4ac4057951aac871dc477485bf1bda16eab1ece170c2158960258236ac2307cc06a55fda0fe33a465e850b193557d66038abb039a316a136c20105ae09b2af4c6af0bc209dc34c51c986ca09e48e450538ade03ec82946958d2a0d827d4c0671f5145be02e916e893b103424e55e789f2434aaefc1bb06a62c82ae3c099015a12c2adbc5df0bc24b82782cf050e2d56361c5957f86c60d62ab7d04312ee3f32aa2c5810abd54fe2408ef2aa3b1d9c9c58768aa37034c258521194de484448b55158ee60e2c0ff550f84f2169aa80c0830d6a52e2a79c36d15d5526e47e8650a8cb1bcc26284c725d6116aa2fc4ed0de64df2120c1430481517613b85e104353e4639685091f21516633b9288a80b5014a064efba7363bec77c5447837a058288ece1f223a4e6a414c37310524e6a7a1c315044e571a369c6d31e8550de3838ea8a86715ccb134f038886386635f92e49c133c0c70c81691c11509e381865d0e3150862e8857ca83f0db455d424184820e72a0dc5cb2c31504e19e813aa24f0dcc18c8323102a207c40b882111ea210489353f9836a21529fbc1452d094f9e9ee8138a7cb018c16048278e8e121c41353dd805e0074087539f802a00849cf53cba63e3aa29e3c1452c8646524ccc56f028a12dc4cc8346a77f1c5419e53b9951a03ec5b353b381f63e429cfc10f02793e467c8940ca73b02dc039539b86e60d1a9c4c315244b089c9124aaf8ade03ec9f34aad955a15bc2b58aae984b517c612537797b603ec555535f955203ec5ec534fa69e1f729aecbbb0d462f0299ecc2d0d4630d216cc2dd05b23eca952cce9254a2baa192d40506494c965708c9129de33c2991c6f10dd61bdcb70531581d606fa975c6bf271d4ba602a852f0806563424992eb00361bc4a4a92e90ed94bae02a852f0806028c97086f709e14ba605680af014657141ca52e18206042c019510bab9a442a8c9c19d23251a7e2ec869e9bdb03446f651759ba245d2494c19d125121fe01d887e89c715ac2714e238ace388a73ec3651cf9300e3528c02a593017c98a4a3f83ea28fa76ec4771db94ace1b5941a87bb17941ee40258bca00928fcc0ab23f14ab62b79322a53709649e04a6f88f229ba6f2c0d31bc94a5e3bc9500a52b1de4b3d528b81a64a5a905c06324153ef62ec8fbc8d8717743614a47816a291a48ec4f7123924360b4890c927b1dc449e47f582fa1fd2944c6ab2539288e02d8a2282cb06e40b25287a5d219e292ec3912c794926353935ea48f0d9cab752258d464fda49bc6a3126d486638893f89d4315bc75045b98e0616e2909c6a52a1d481635195e890271a9c4094f638d4e3d8a8fcc38d2bf947ae2c89624a3c30d8cadb51d18b1a546a8d6c56f29e1465e3bc93e48c5b155c316483f809a20fa8c9c0b72d55434e0d290d2a31b155c85f4ef185de1a4c98448019de2200280cd0192065) (q (ReplayFast.packedGroup 6 0x1bb42ad868f12c516a62d485050ee2160c1ed833d01e619c46cb498586ce4d320acc505098a0564278497f90b61be20acc50502b214c49b249718e1e14a44b7485b802a48d20acc50502b20d3e262815b8a5613b20acc0f50a0a13144b8815b12fe05642b0415b802a1414a0580f512e256dc26283af0e9a056c2b0834f0d39056e28280f508aa25c20acc0150a0a502c07a89712b6e0ebc26286ff02b21be41ab83fe82b30054282897f265a162ca0595b702160ebc0ac815b0de21c4c3b0875d250210241ac8697206209fc14082531196429407980b10066372c6b68da51a5e36d405983c705c206ac30f885a92ff115428249718e7a1cd439d8c6918b23134289908a92df00542c18d4b2c86258a101c6bf0405258e2c1938092b31394890962692a7073469d479187221b1c3b345a98b521e442c185048f231cdc62985a9075e162c483895306761e424a9c01507165aa46e68ce32aea1bc49da827f2b191e461d78363120e1dcc3c88c3f12671ab49814791802a0ebc1b1838b2d5216a42c5858d0f221dcc39e873b12a60f04b288c6b262624cc40f8b7f2afa2c9a4a9c0150ee607c409a80b11b86593433b4933802a16a42c6858b0ae60ebc1c596a906c61dcc39e86cf0e7643cc98981c7103e0f04b2895ef1705241e39a8c668f230ebc1c587910e6a1dcc38987670d7e319a3c8c015075e0e2cb548791067658ca3c8c3af06c61dcc39a80f318ce1bf4346c6ab0e9d16a61d7842f0a0b1cdc629442f9d1a56aa1edc6bf21850ee622a86ad268a157c84d84cd02b90ece2c187710b7d0ec6357874e875f1ce45e742bb84ea020c15d83db25a50aee00a8367248e00cc1aa95b4847300547ea934104ea5a42102c5d90d7e1a643a290c281f31cdc84b40a9802a018cb3e907b09d90156067934680a3034c903401580aa005419d8055002a1ddc02885a9149e08e42b980f9040a1cc44ab94b1071614e44f489eb135a15dc07a9260814f0f241f440978d9e1b643c84053896a44a2011c77906d645ca00ac01513ed008625a8cc6802b015402880150046008437f8053012e08dcb65852f027e0ee435a9452814b11cc779409780a6297c02a808f86d21dcc698405380aa254c3b980210a5e03e44d886ff015202949b2858f0ed2517c1d0874f0d6a25c2010c953014a014c047868d0042025c131825d014e3cbc09a8fba814f014c7a08f8b1abe241a04bc96f0042015405383a7012d029e533802100aa5b2c1d5809792a6008404b808f038e1a34527840d01f21da42b985050ada24cc519898521e5025e02a8053002a008c1b483b1076628ba010c9530d1a023c527840d00aa029404b8053004200544f7842f026603e43b98a671416029c1b48601075e021450b87b51d0e0aec28240a780aa1dcc53380a7012e014c4ac8e8704ba09846a4908492b3254c527808f13de10bc099805501f21dcc5338a0b0d1a1034282856d126628cca7789fe926724cc50e89a5127303ec9d449338e3a23ac40b893312fe55f4a668963044e34c450749338ada53ba282c055072e256449989390e0a1c7425a954711d623a443e88872092141401b8ed6941701543b9840d072e029402980210ae656ac3b4815d074a285c3da8a7f006e166c0d1843703a23dec0b482571e1910be047842e93df023c0288021002a27ba4d8ca6712df1dcc02a490780aa029c04b93ef07711a3652a9672885f01440108015120d0aee0b881691bee09646fd408f80aa079c53a805512a61dcc53382bb06d6282c4d881330332020c02a836b0ee6299c0b3840d00a61a341d28a7f0f6a10bc50b8d690e9e1ac4339896f0c2a01541cb8051017a00dc0e88ed7011e3bcc75f4d6980a61bf44b789cb9a9209646a6468d80aa1dcc34649b180aa0dac0b3840d014e025c4d889cb06e20f04493830894cf00540118a670461272e02a839700a601444e58f7d1d923d3401c8ed69397095c12c8f9f074a3e4a4d8c053002a008c9738d6904ae355a15dc05512a61dcc1b58a4f00a6014400a8023027e3424aba81370a120dc407a89cb05761d3c97387939aa2095c6af42bb80aa0dac1e286a128a61abc15d8793032a050c4d8933512fd272e50e8a330aee272a4d8d07d11d620ac99a966d136138963578698942f014c50b825704be3a22533c05506d2005401192e71ef1297e053809700a600540118309145f08c4525497194ea014c0538097061229fc32989712a6e297a50bc0531cfe096474049e38dfe48fa4a9c0550bd31de40fa92268b5314dc02a805103ea04fa270c2571d81073e7ad81711c4904561b9955f20f101564fb81cf142e138408a85a900a91386a1784e080ab0154297843c8b5319bc19e44e1814e025c18685e90b5204544f18053067a138452787b5039a254a4cfc313286d17a608a812f0bd204d427945e9839e285a2d4c1cf2b36285a291c36d145d073e2918115039e04d40f480f9067a045405480a7014a1bec805866d0e4e08e42b9950510aa374436641cf839e0be44cf811513c6014c0288015004616a42f4866d0cde001c11b80f514ce0c4c70f87b50e16090c40a839929c528be04186b5059516a62d4900b0bd124561b686b3294516a608a85390679073e517899f022a029c04b805500a60144186833d0a72073c8cf85a914ce090c76084fb1f6d16a602980150046) (ReplayFast.packedGroup 6 0xb0a7cfd6a311f93e4634885709dcb1bcc37b949a905f3b240ee80b1019a0662348c1092a2515c62b8882f07161a44b54833b1dc91a463488c449f170e2c3b995ab2bf61d9a7becffb02be0c74ad64f7ba52a260c2c48abc885f160c21749b78e0a468a19cc9b72bda0ce23fec2251e8e0bfc45d87fd2195005600a96b09ef300547d44f5b802a4452773c0151dcd3d3600a96aa9e830054b484dcd802a3732797c0152c853c3600a96ae907f005441f4efd802a5472777c01525c13b9600a96329bdb00546f64de1802a3782490c0151241190e00a86429d93005492c4b43802a2d0a760c0152dd13afe00a916a81af005406b423f802a08fa750c0152b2d3a3600a93309cdf00547374e89802a4a4a62ec01518b927d600a89f49d0f0054b284e81802a58c273fc0152211256e00a895a9bf700549c54df7802a491a6efc0152125375600a9492870f00541c34dcb802a4d621efc01507bd329600a8ca49b6b0054a524da5802a57126b6c0152b9d35a600a920e9a7700549da4d2f802a4e4a671c015274531a600a906898b3005497c41dd802a0772626c01525e92f0e00a9220967b005485c4b2d802a48aa55ec015244502c600a80b0894f00542534033802a00ca55cc01520f520be6228c070d221dbc37d857115722af44178c611576316c5968ab714d60d948fa4b2d81f6056447088832092313a55ecab90d221dbc37d857102b2318455d80fb1d562cac627822b096a14dc8058b830cea08cc1838653134e481417f8c5f127a17146338e810ff21afc9ee8265047a486255cc5710d221dbc37d8a2f8be63182505d01f1b9d26c642d9316928315d485446918d2225046358abb235a316a4a0cc4f0ae21a441988c6106ce30fc25a8a0b13622adc635894118b5282e2b58c5a93631a4461f8c6b0e0a26c24a0c083265e41f45c146918ae231844a08c4f14161a445358159096a28bc2b78abd1572143c2e49337152129ae3518c6694170d9455b8a6b1416313a535c56f14d62af4a5d9536956f1a9c5954a0b86ca05645058abd165a08ac82946918d5a1dc43a786e914661a446278c6b27762aea519c583268928be6358a0b8e0a143c4d8c1592609250663087710ae20d9c2f987490dd61b94aa99105116a25024c1c0150ee22f0a4a0c01507be1dc47728587227202c22f9ceab1ba20f722f8c0fb0aed17b686086508b734cac4b14571988a17c42b8870f179e16e452785ed0be6318455d8b2b0d4e250463385c90676278432989b09283377c35684552b7a43e22f6cd4b146516e65e785f10b7217cc4178c6118b657d42f68c071576056435a80fb189e12d428590491d4244a444284990d461f84633817b08aa4822417c56f0ad62ada2f9c5b9179e15c43b786fb124e318462d85ed96561a9c2b58159128116e62b8870f0be214dc4b745718ae231aa2cec6b521ad15c66308bcf0be2056462285710b06316ca428c4f0ad62e0c38284b5063216e42ce85e70be6260a2dcc705096a4c3c38b88eb10fa331c2f690ec8ae316e46228c61179e17c40ac8b830ae2316ca42856b27421a8435386a31656319c86b86e9268915c600a8b8306321dcc4fd9197145e295463285710b8e129473796312de61bbc3b58b2b139a4d1435b8143105e319a2dccc4518c217c42dc85730b06313c25a8705203e316c2b5948502b21c5c98790f30d421a9cafa8b2b06da020c99745b99482407c62285f1179e31845058c5b0ad652140ac930f0d421a8c6338455268a386425985b918c929d6603815920fa0dcc47588f5272a20aca9988472bea41e45958a678736099c17c8a1a9417282c6038b83263e41f4475882b273641e40a18267139a30242598c670b92331a52fc4551c3115c60fa962a82db0c649cd837327b244941ce80df02da05243e7857094ab0054389893d1cdd293e35a94b694670054387858325a252c48cb838f1cde0f7cad895451eb24b0a517c0150dca1ba42c19699232e58c47744a17844e171c189951728d5283e29b81e91409266e03c953a85170a2c77e82ed0ecd26661b6808326f2065c22195828d23159c34845f1988a285c2f8870f02b2314c5e78c61096e266459593610676142462789e117061c34329924918ce283c1b5899a933300544fd870f0ede1bec1b486b5124e48fc55d8c5b0676313c490857506e226645c14a17988a17c4387876f0df6285c3298bcf18a6301c7c880fb1576249c5958b83143b0dcc80a4a178be22f3c50b8c530ace318459586a70456056436f4a1798a61dbc37d8927180e2aec07d8145223a2e0a2f8cc45203e17c2507d3b3157517c66358c61179e314c5c18567096e05643838a0b167a1c5c78288eb0bde17c49a84a0b8a1e313a4ffc6b501060b222dcc703062a45ec2fc85b893d30054490838f1dce594486449b1845603ec6ea495984f255242244907aa5e4732282c50506aa2742282c6ad08aa1d8c34d43afa68a3f6c37989f682b3241c1d785090a0a26c40ac8c5b2be231121d7c159188a0ebc4f445a98e7a1b6407d8958875f0ebc2d4876f0df637424fbc45507fe3bbc2af49e98e7a1b6c36c8abb01f650222d4c9070b5227a438986bf2062169c4f7d0c12bb527a6a2c85a98b52056461f81590b5214ec28289e913d7176435f87f293d303cc3388dc29363160c4b789ad8dde4d124d2c5830de6))) (q (ReplayFast.packedGroup 6 0x22ac81a5313875212a4989941d94924a12989d31328135024561856d191550262b5856f15b54c4e9159312a747522464b5313a7464c4a32ec65d2d763252a03d50317155006648850f19654fde1899392a7df2eb45c594f115354c4e98993050e0e4d1c5d991ad153d4f1e382870717314c4e39a8bc12626325a9dfc65d177d4eee65b851319c14ed60a080e1027d4ece1898b6ea7471c5499293078bea1a8ca668bc099134c1c6448648a72b2ae47a44bb78e0e1c0c5db52f5a32253f45b64bb997d215d45f040218b9600820abc365005e006462e8d6d04e2055c058485f8dd6217a5d7d4f9293d2a1654289c327292e6e3818b9a971b2ebc28c8b8c97134bd45c4856d15252bf65dc8afb0d462bf25dcc6a50d4e2ee2542ca852ac54e7e200858ea72b591c59a86a5191d4536b4f914d19094d1e3318b8a97371c143838b9a87534d1c1d453938ade03eca03538b8b96319a618c56b26092c6661886a51631321e64a8ce1190e53c457253818a26313a9a3c6670ca64d1c07c536184d20514a0a53598d6a4c0a9a8c58326a14d5e6768bbb16b62fd47bb8c2ca6a3577c774534d86c61de4389838b23c210bcad587671efb06f47be53478ba2587a9a0c42b083640ca99ac1452cb94cc637e86b1247d4296852814f0b062152995c27b19ca309c5d98b551eee2fba5fdc7390e6a2fea989c7072742554439a80fb15cd4be663386a516554bd62b7951898e3145428d8c709eef09a47324de386261c1c83e89c3299a3ddc47a8ae1043a03d46f152e7826204cc1df52e5815656ba446c4bd11194b8639c873516154b0e85f8764a3d70db46984b49a3d654e42b38b48a527161c05851b1a36249ec3b246398d661bf491f82bd0c714a1632e8cb7192a45ec57252619d0e07dc1b483c0a4b3012c0268198a22b44542c38f2e97931ce439a8bc89e1b0874aa5468784d25974942868699531de484c4c87992a15ac67043a98cce197463243a187420ea2314c2530c5131ce2978f0c97ab321c5ea851318e5321e28c850f0cba32a2639c65d190d2f5632e8c7297a32f442898bd4834f069c60a850f18153c3632995e1003e182c37985d71e19492600f86532bc23a7c30585d71ddd491e04e80ad03f148d66388567193d2fce39c8bf291df23bc34d522f8a5646aa915d22b0cc6527a915c66329f1488e27685dd898e3bbc27945db8bba1bcc2ed8f0ca443192c32484932c9d48661619625058d483e24388fca413070c05845718aca15c28e7c1f3047d47362b493c6a22b14d43b88941094e44528bdc56f277545ce2b7856715a13cbe3b88f2e93071dc44c185bf0b12129a750c4971d4145ae36586c901612fce39a8bf2864b12d407d832509c94496648914d224a33728a6d69f0ade2b5a892c7150a324c927a1c3652af1312e41090e89883312c6204e2d86da37a604181949bc7211c8344ab78ef207bc0ff4a0b8d82507424692e48bdb17b49724289a7a20a224a0c5891c5915c628989408673171c3818de881f315c419c8dd3067203e42b886ff18c2282c6358abb0ada15a462d8c53085e16746f18b2b0a1254345c14a0b98c22adc0ac8c6b14162e0a55bc339156e0da47a148c3a2a21d9a458c8b111861a12884c7131b993d0e19c87730ae229ae35093028673301c07c857114d60ce455d856d0ad2316c4b88c5286730ce4535900b0ca615c43b78f4302b231848928cfa94d703e42b88abb14d60d3e2b6856918b60d3c6294a6b81f22aec6358c611e8615c480f95371656453462d93cd14d6080c6328b830e064424b43514d82b21dc498f912523454456b3180b0a21308748d482f901713d0e60380f9067244245e78c612bea3d0c5c1510981f215c46f18bcf18c22aec5c18c5306e64fda797cf2f0ec9378e3b884c526aa27342c194b48673301c2b8910918c2378c3b791250a5203e42848159222a57d419c8c5aa24b1a8455b90a986ca4c0a6f1cc612212142407c85710dfe056488a852b18d657d46278c5b0ada52bc85486a1156e29ac2ba836504f2314c6f1874ea2431c4c5a186f8a22b03e455d51098ae214c4284901f18c22f3c635871d11d62dfe40b890e95232a442b68b7ea1571afc753840329b538f68e38e3ca12f026c85540f981f2425c2b887730dfe1a448ba50f99ef21d9a87ac14d1d0d432e9aa84ef09924c02864c77307563bf284bc0f90ae2042484b50b9ad5a3a0285bc19f00760742852d52d227e1624774509789e20dac3b986ef098a13240f381932a5a15543b4508b8ed2572c3b34ca5a27e3d9a53ac5870b1228be1c68ca481f329d42b880f90ede1bfc51740f994ea15c40ac908b0d2209ec842833118c231ac5958c4f18b6314c55b85130e0a159425e8575216e03e47818c64a11715c40848a7506ce422c62d8c6b189e144c830919b18a6071c2b28940a1270874834508b8dfe1ad491f508588aa500283dd4fd1c3e087407a90689f2352ac99b4a758ae2560453a4b258ede249a591c70f1e5e541253ad01f0ae23184aae8c6b1f2215c42628109099229d47ea8b2294eb15c426284c91f22042453a8fd516492c9e2b290f4964754dcaa1851316452c960ac871d234223ac62f8b270aca2c92834d19b2a0e148a7edc6bf0a8d3f561b68083260129d639f8bcf18d629d45c149ff86da27fa0fed54110aa07f43b44fa9a45e) (q (ReplayFast.packedGroup 6 0x308461284b50b92510c663821d178e1a240124541a49a069c2a0541d810650722a0c3a90e0e1cd42a08c0d267a1f2a2a0c7070e2e23ac46288170e6a1a8ca5787cb0a814936926959b1809493692681091d260874a6653a58aea460a926c3a90f073e4461644c38e0e1cd48d140dd9622484c60b40138e0e1c6447588171c3e5a1c0218313118a1cd435185c926a64e9411080dd1c26373c46e80f70ad20f343c180130986214428a83e881bb010c38c88eb118a1cd42e49353274a088446e80dd079a49349294b0b875243a4abe8b0aaa73089ca7e55338e6a4684a3085c90d46089c637551d843a03d474950e98e0e53f43c7825521d1546617f8b44aa0f55f459c5503a33653e6291805513fd53c621b8678820b04340828e8ca9cb1bbc77454e38ada4682a5dd4bb2afa2c5aa5dc22728852e3e1d48afd119e5184a9b8a7a961f15ac74a48098d4a2c7226ac6a320fa23a439a870706261354982480790ba20223c3d4ff0a7d150660694ff161d14fe02393530b921cd470f8221266e0f3406e87870f06201c261853f0a822e3c97f939b05b646faa57c6a3295d52de5c594b5aa6e2bca196c4b50e0e0cb2a57d0890b9252b610e8688a94b01dc0584507818a452a196c5cb28e60fcc312832d0a0d527e25a9472a2cf12a475d874725e25af47b04be5968a459c5f2549b880e0f5c2765485a0be5a72485c0b512153b266a58ec882af009c0ab49418ee2250285cc38b217108e650a8238818f031cb3d5453891e561a593c513164d075606281d4800702f4001532f8de24cba887c779221d48be3bc922e92b30d944ac54378baa587a702c05d1c094c8e1a89322a30715948c1541d8ad652b298dc7352635244635189108caf159432b47cb8ad61f2a9fcc7751e1d4976055925c9217010448546bd8e6a1af2730c0c32da504760d1811c83ab068c0ea4c5d8e72398257ad5cd18b92bb6a9b85c915ea2bb438296528d1327fc344937896170dcc58552138626484a7c8c71d11d6205c39a85c91f214eee38394e49dcb1bbc77253b5a18211929d0c3a92342025cae853518376157a997c6f726a22732995c3a9234531b6a04932b20fe31b226ac5c9274a13543c5532b84f65022942cbb30ad62e427bbcc911c262b82636d32b0ad6303c5c88c9716723ddc5ed4abf957e15a46364b878aca15b45684a93952615bc2b38a9695272e1c2b48a928cbb197466d522b953615a45d25035971615ac5d64af99b9e2eb253dca7b0ada2be2642d6171909338e1c9839119c53c261c993391145397e9fc8ee89bc70e2c4614c7383de575c0718f6698632fe432a8bf497db30b46f18c908cbb15b456f44a7954e15b45f643a9894e31cc25383a914924efa253c65d094e4a141d48f091cbe1cd461886a10e7e55c4331959b06da020c648922b20fa4cbc25a966498631c1cacd8f09245630c481a53138e8a1d1c1615307821228fa942c4a703d20ea492dc771244d197625383a92b360ea452486530cba5b04a664ec98b0624f43b894970d963b22924c569175146ae6598655196d40d63318c909eaf04fc9da81be9e13198c66e4e5f8cc633b22fac5351e11129e3298e5f0bea0ea425385270881397e94283a91492397a784c7792355397e72f8c7306261cfc39e86632249397e639866319222b8407d8595103a220c7848cb299e71c4c4b748e58ee60e2c45145f591ca17d492488e50bea50741d44c89a1da2b2a512cbb30a322e42472c3a9281240d464494528beb0ea44728f571cbe0ea49838c7327424ebc7f280f52cd1129e1d484a90bea4c4c2538653206a2894a428b55043a08ac92d8cdc8beb0ea42548cf30a124c4c32985f526d31ac49b445f599e617d49dd53c581ea3fa2679c5f52626129c67992498d624922679d57119e619549e28f0d8e6a33b22fac4a707522924ab893130bea14249b28f0d1fca50da2fac4a707522924ab893130956128c3898499003e4c7c2fa87731d0239bcb2685731b6a16347f293a1217a2ecaa49ca930a1e2a52a44cbbb0caa2efaa42d4cd28a551aeae995930d4a03ec28c93af15fd51865d6856d153550de9d085091c1a577281ac50926ca40d272fd4371cbd514e5d98f0d14495106b2583c0a85f53f45c85125992239ac5704c738cc62eea253c3a909520ea425386b318e60ea4a0e84a69eaf198ca1b4f0d9766144c5cf44a791ca1bfc2ce84a699e733ccaec8bbe9cbf2eec644d3af0a5e3832472c6632249179e244848b11c9129e1d486532626179c25386b31cbd129e1d491350ee2149c00f86530e263cbc2c484a70d9659341788c890de63aea2f3d3130752194c35a85e71492496c74f936917363c322f3d31309324c7c2f385f50a124d947ab9035a06a2b6c2b48cc4a06b144c2b68aca8beb50bc38d873d11d6205c2fa8a251766339418985c92c0928962b2856d15a62a7c7f4894d81ea4eba2faccdd185a253457045e7a63e1cec99e90350a1250dc27686a30bce17d42598a25178140d639f873b0e3623ac4798817115652ac81a86a30bce4cdc5e0503599ba40d457053bba7761954a1b4f57a86e3d5c39a957319c93d5e2848f571766339465695dd122203d425e935519893d5e2898b9f1972577448880f51ead50de66e8513196550bea1786cf0e0e2ddc5d9894d153d50be982871b0e6a23cc61a8ce515ce) (ReplayFast.packedGroup 6 0x205c4748821161655f458d48dd802613d4459870707521c641898ea901ea23ac40b94fd043a09ecabe8b53151246b47498b3689eb13d4009870707520c4c45988dd28da3aa246ec3130e0e0ea460285091d525474a6648b3802622cc67647838e0e1e0a459c70707521e0e38c88eb102e54e229fc6dd09cd13d638383a9178e004c61a44dd9d260c5c26bc22f00291356a0680f51331134e38c88eb118a22cc2e494ad2885130601a8e14865b12a43b892270b7645742c18b2908cd05b63b890a480873214b0b8567197d008665f856915ad004e021850900261c1c1d4871911d6205c18996871c3e0874010945f02da01542ca851b157505b6383871911d21424a2f86b111e2230439a8a490c2217143c584d318ee325427a916880431c1c01083a90e3223ac40b8e1f01ea5a1c10e80430a12004c47a88470e6a1c54a2f907b02da2c4402a84dd0a364be48d1416d8a12517cabe8b3280ab31dc28a8c4480871304009805502da1c1c01083a90e3223ac40b8043065a270cabe8a8a865b0ea4383871911d6205ca8340438e0e1c6447588171c3e5a1c10e87350086270c26a94210e0e1c64474888711e223045658abb065a2b9226ac6b10e2a14d419e84d48087010c1b2933080871c1c38c88eb102e387c41580431c0e4dda260c05500261ac40b6870700420ea438c88eb102e1cd4b438e1f043a130429f84d7266e1714308453f8e0e0ea438c88eb102e23d4423907b0a7e19f61b3933089831c5402a870700420ea438c88eb102e387c07a88f5108e41ec0f4816d11ba1302021c04315451306383871911d6205cabe84c080ab19f40b680130e0e00841d4805518da1cd498286a528d62a2a02ad6870e0e1c6447588171c3e087447488210e2a0cf4874837106e64ddc3448e1f01ea1c1c18986fd1492321c2be82430de61bd43768337125e5adc0888a4b00aa04da3c0c4b50a8119f60b6870700420ea438c88f5108e23ac40b907b04f631b429fc70707521c64475882b0e6a4c1435295d317ca2c3425a8e650cfa4cda26ac611205a171426c93368983010c58244bf8a561a4435884ed09e630149b2833d098e2ab4a5c422191ae1da20b6c0130e0e0ea438c88eb102e5a1ca8e8e1e81ef12f4a8b40438e0e1c64475881711d2208458a401387521e0c02187070e3223ac40b87150026387c5d780f5008e2c4407b859529b903de383871911d61cd49258f76808f31c462040438f0600842608a850b220ea438a8043008e1cfc99240478e6a0ea42c8804306264492021c7070e3223ac40b8e1f2d0e010c47a8847118a20ac39a86a30b9237c49a980472426088426a9305266e03dc2b481730a7e12fc0b693ed0f020de44018865237e1a14a5492fe950b059c3c180210752011c5428bed2ae12a16260870700420ea438c88eb102e387c07a8167008e07a43c188f5108e1cd4982907b1922159c9ab912b199523761b381930f0f4deca6944c189821e0c38387350f0e45349828bed15091e1e3838f708983008438383a90e3223d442388eb102e41ec13d8b08808f1c1c8448df1008e1c6447588c526a61724351882b102e1cd470f8221260a4cdc26a8787097e130492747838f06142438383a90e3223ac40b88dd09e51e0e3c18c0a81bb04241b2955301ba3bba605c3a90e6a3034ab88c1518163054606827b26ad30561d48f90981b0ea40108f910e0e1c6447a884711d6205c39a968720f6302c931927504be46a2605ccdd29c62b825e3c71911d6205c47a884720f52c26383871911d2208447588172d0e2c2458ac37321d12c26abe8b088d0f2f1caa68ca6804300841d4868716293016734831724452d664ef84389653438421c4b198b06525a343c7830d0d253639a85c92b221e2a3c1c3a90a5638344cf4687929a00841d48687162a1c1c602871711d6205c70f951d29f91a1e010894d07521c1c602871711d61e0c343494d80420ea44a68b158e0e1c64475881715661654607494d8042253438a852f26ca1ac4acc84ed1cd2131c2ee833d29720c5c556d14722ba50b24a6c70707521c6447586870e0e0ea438c88eb102e566446ec0f51c3d1a1e55686870e6a535a343cc21181a46b455840dd863609d41af8e3b0fed00861d4802101ba2c6434881e90e0e25345ac871711d6302c58a86b1182a0c4c34388170e6a1c1c59488dd0b8a5382343c58310120ea4383871711d6231441588170e6a468c6128c23292e2f2c58e86b70d0d309626b8e1e98470ea418994731865305640487070e6a44ac8d18567183d302e3838c0b0e2d25363838715129a2c42605c0f528952c663488c0e81bb0ea40108b030e2a2c4458a80dd16322f1e28a80f896331c1c5818b150e2e23ac459881729752c560f4919a962307a429a941326f6064c3a3922696071c1c4a6c0f528a91a263589430804349340d3870707521c5438b88eb102e008429d8689129a55f458a494d8e2a0db4041894d032e4deca64468987521c1c9268735181e1f2c60c86a1096a20242a0c36d2839009693787b8804300941d48707249a069c38b88e90e6a00846058c15096a292461185cb2a2d008601283a90e0e49340d3871711e622ac47587351492253460787cb0a821a9458c827b1622008458145419d6a466c24c81c72a610096926854107521c1c0d3871711d623144598c0b182a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc4b1581350b75416609081389df7051477d4b878ca64a241d44021970e0082821d1f927593dc63b886bf2cb60f6c85982731ee1403e1028fbc9883310466e4b8f971e403a81dccf70d4633c251acaeb0ada33a250fd41108d5014e51a8a1f1406014a816c01b0109407696886cc96e72dcc07c501997de309c1b98bb29f2314d488a4c23984633ba7bbc4910ec9134e34e86970d8e4eb2126c24d2a12134a7b8c589072939e639c873517f908ee2a3823b0ecd38563a38e150b8139de37687510d2d399e5f883731769385621b85be9c1f05840dd81bd0ed138062c6949c80ab521c02a4a218b1e28826fac2eb08c937c63538b5e91bb23742b7856715a5342e5ac846499fb1bbc96389cc998f492454f42058bb21afc3898fdd040a1a6447195b299831a9c57f4c6f97ea1a9c5864bdfa73631bc83c4bd197a2143c28c8bde971b1c0c3838b8c93ef0c641b993d8934b160c4d28a3313ee5392631c71318c532fe5f7856b17b53216356923e99075794b1f4c7d963a1a9c6164c718ae64cb2637c26702863022636c35f18ae1fda2c2c5850161318e2ec938f1fba192262bc35903760d7a623ce210b5611742ad4bc7978e2d92620c6a716a912be29a8747095d0c2ea97830a904f209c2044ac78ace15bc5634c259d1a1842611cbf704d22d72610d24728ed3056a63846a9167373c4594ac598ae59c46314a419482320c2b48ac4981b12a4605c6ad08d92fb639b873917d1295e39b873917d5280e5018a1f14ae142c51a4be588a64a7a32bc4bd0cad2f1e3538cf09713480ca8d4b738ce22a42585cb73085a2c2a0e7c1cf1be9001670184131c0200145c4816b1ccd2e3e210841720192e2673b84131cf12dce58584250852416a5b4c48709612c2e5858421084e41ba5a9c49529292b5e82e8ad71ed92cde7409440965343049d890308c37279c4eb85a68c33244c07c46178c2e186430d903a8c2f3f0c30b8fce96373f0c20b8fc6962b4304319903096230bbc1414b0f8d321a6c034885a961741742159058961346948ad83c095fb407412b82591f25000e280800295db02d405e8e0e85273dd471382931f652b665cd930e95af1084932906e95ab18dc47e48c7918e510a556c037006a0012551c0bd03ad0c161828d0a95331424212841925ba097c7d14a91a6822a42489c91320312a563589302952340fc20b9038951f49e49d8950495135bcc1844a858cd233f2520c56f0ace2b524ccc2e90d99263e81d8fcf0c36410a46ecc810ad22b0a3c0ce931cd21ac4aad94b90096005418b8085013a033422d90fa865b1dc48b384ed09e6421c19646d5a2e631f42b48ac08a832b642b48cc0804b148c4ff82e32dc1004e0098025178112fe2e29478845312a475a4025897e004c36a8229004a004c1d4854126620d9c5cf87050e3223ac40b8aff27be2dba36aca9f172245ec5cf454186da4cc225fc229004a1c5425f4229802608a45dd44d7a2ba021425685c284535a8411444d385e61d9a114c3a9002608a439a84d309ae1a8c54d8b8b280e53ba26bd1a30a824682269c3a900260094114873503d2134c5cc8b8b280e51f498e80f523362bf2269c7350d46468c26b84d28a831c1436a94931cd62e1226bc71513322c42269c7051482263c5c2422980260ea4012852b0e6a4d74706944c804b150400980250f024a1207fca990ad22e8a012c5410026009494283a900261c74475881701fe08a41bb821d09a62a64a33856901ea3fa45d144d38ada159454b93c528cd0dde7348e9326fa040c0858e8c8453042413d8e931fd20874114856523222daa114d19116d103fe73488eb102e0c5c26b8eef01ea17549be821d064d00962a0873f00260ea426980250f0240d4a5b8b0f1339009626985410e7e004c39a83a90e3a23ac4748b8f04f603fc0129035296e17245878c6e804b059c01288dc81ff1cfc29e85652a9e3a54623402589a220ac40b8aed15f62db4a61965d045209a406d926901fe0ddc01248dd95da2dd2269c5410e7e004c1d484d30f024f3481a47818a121e0446e8a990ad24d945d148dd8a3a15942b68781152e59645484781ab3641d2269c73f2a662a143c0871d11ea211c47588170e7e042446e906909a60874aa7906125e92a1638e88eb118a1cfc5c490350b9252b463748dd8e0a04248348b99043a26723c0c71d11d6231439f8b7316ea15b42e48c6f295a2a3a2a0c8dd0a82004c39a83a9144a4684542878117652a16009959c8f031e045428b85235a2a52542c781172245ec54f47818d622e443c08b9e8a83237400987350752150445986a319f5150646e80130e6a0ea438e88eb11ea205c46788470d421a8c57e8b75175a4fbc5c5854128fa1b8407a90930641237600988dd0e6a0ea4542850920ea30145248b9b2b3a468a542c3a900261cd446e91a12b3a0ea4734831709ae03d4081810b1d1a595c9be44d789ae56e246ec0130e6a0ea446e8a85175a1a8c9e791a2950b144c28e8a850d462e62542c73501f256644ccc0f528992376009873507524d748d048b3aa4e2e2a27ad31f0e31004e45980130e0e0ea418984f52d0e3aa410e80f51d2651b233eca8901f62cda27ac01309ea237445987070752266438c88eb11d2205c410867d1615266658d870707521c6447588172af9237646e801309ea1c1c1d4871911d6) (q (ReplayFast.packedGroup 6 0x1da43b391ef165a11a422a86932b1a44fa660c9e3107d31c687a91c88983466c041828d072e059c2608679081a321c6388cc10d6a4a9c663ca1b0a46082c9764cc191f2390a643c4371d6931c647c8d0c898331c47af902509823912638c1331ede413c72c84c18342130259bc0b11b6a51a2598c3c50266355a57bcea7271e0a040194af3820e58ba53dc45519a929d6356938f0d2e258488a4a5788aa053c2af4a33866a28cc3f8c0830d6a1fc42828a570b5611b2519c3351c361c542f28a3307ba297c2c185870b1231cc03c90b901622adc85282e90ce617a473980f9081229ce23183049467386c3bc836b0d5a47d484d86e51466295c2c3858914e612b489c4a73a1720d247394a5f9c3607bc3bc836b1eb2465c52a84a5166d295e70d8f59232e1294737499daa723302282c99d060214124f1c03128a126760f78e1b252a2adc1d9951514e9195632a8df692a3351c6d690b71a590a2e105828a8f1f1ab41a496948bbb1a9c8344571abd6279c7de451b8a5e17747a443358cc61e0c19a43398e0e1c64474882111d620ac1b995c120f24224993878f04da030c40287e914d90cd628d953700260cd454f8339133a08742b8808115ee1cdc2b4932d12a10206356836504f21e14040807b0bbe018c6d28af518ae338c1a4844f0d352546a9b8af315ee1cdc4a84571aa6e146c00989a50ae20ebc53d4571aa6e1b3c07a80fb1fd20ebc57943398a3654dc54f80130d5a1cfc5bb8aff14ae0d941018ba9177e5364475881710fa17e45c889e3176607342b88b9e866b146c00986ad27662dbc54f8739066a39ac5c8833912a22efc52f8cc6866b146c5bb80130e7e295c5d4931f16de2a7c0a293b30a361c6475488eb11d203ec40b882b112e2e44b369131066a406252bca9f134a11545d9931f173e46b40e68513172231c487940b98f0a02e40408da493e31c744758a7323421cdc598465585022bd228dc51b0752198432985e513e20da407c85e90ee64d6432a86bf0bb21fcc7b046558caa321a4f8c51b07521ab43b9915d21d21bfc86a89f12896295a874c5e50ca60ea433080f90ee61c5497891331ec31afc2ec90e894af194c1d48a5718c63d82978c3a90bca1ab422a907f1c3250728aec5e50cc2510a631c6bf18c531b61408c6c9ec319545df86552aca2d7a5bfc4a91ec2149c75d96b30b865af48ae8466952f0e2c1b187731fd24b9c9b2451b8a361a8c9e6451b952e146c37f859c8a372a5c28d8b7e953b54e454e4b7f8f062f0228dc3690ee64eec28d8b7f0e0e4bd25bfc71925e223ac5bf93768a374f342f2931f0e3223ac2f488172882146c07c53bb87164fba6f0c77306d21ad422a91f514a64fec37286e700f61a741398de0952f54dc3c18afe8cfb1de41b191f50dca1bac356838b208a563445a95ab0ece06f434983df08c911265e0867d27750ebe22a844912b21bcc1d740ff81fe15b454b544ba89615942b48adaa89733142b68ad2a8932d542b68a8a952f159454b54438bd203e228dc8170e7e146ca9c8b90a88354e454f524f87c6493aa10c02f02bd4ece18a93b29baf0c6c6eb51e78e2a50049924951a34225443675131a32a464407a85ef2caa12ccb1d40b9a61a44c405c45f981f60c9c2fc91e69ee3080c7b8541d8caa5224a868b5e8d9f513436786db1d5149863b896409ca319647284dd78bc2375a04bc73d012d39de3a28e7697cb1bcca2945df8bbe2f92878c4c709d92e565ca90f093d30da44f44f7b812a4982054c04901510a7639f829c864b15bc19245059c363dea15dc06705750ebe28283ae8f1b06743c6541384863382a06c36b221e4b9caeb4e7386d61dcc9e2876723de480c372923f1ce5501e45991a0a7e704d41e0451b8a363aca9f7c2791cfa3e329f6cbf32345161670d96990b09355e6bf825f1aad485657091ad192143d613c8959242a3d0c24890f4a7b3198c5ad4e5b9cb628b29e2c1e703fd4e7e17a83c0a7375a8ca085357816207cc09c535384463e1a96bc7710eca4b5c2e04cc38e6e1cd4a5f8cc2a6832fec8d04bd98e721cd45ec4be38e721cd45f15337896a5952082c6f3020a13c2906d0e72c793296201865098e707bc6398ca492db2e44512896d17513ace07d8eb3241a1c5a996c0fb28994bfe07d96450b294bd65d98a9f235a2e42978cea928aa0c545b752eb83be07c48b3464588aa1fcc1ff827700663d042b0934501de191293bc589016149d60a0813d03660482937cc9518ee0fcc62252638532394a928d59d1781493e28d8ea2a49b194c78083a8a497070409c5249a56215641595213ac362d528d4cdb508d946962ec92ea8d7b1adc35e514d887a45325accb5925e145a635f85a6a2cf5a5c1a4514d81f23db495c8b0b01f1451e24584890ed517b62ec85eca24b5ad461c42f7872209fc17b5115889e02c2458c8b128850d2636386c501610c6618c83488d3f1c4c35f83db0ece1a7c92850e98e26430c3b3864703864e7a849d093234142963b9838d2c99424e5c691a2a1131c1c18c93f2840b1afc4f3965b040941d6133906f888649da34fc6bf0bb21a7a58ac66b162941a611294ce865b149c196469f8802123c34f9448a0bb11544e8855f0de61d5c3f94335866a2e7a3c0cfe90f011836355824f0c36183267ec3b319fa25ba617ccdf15c60734617505b8b06) (ReplayFast.packedGroup 6 0x432e1118b3499a313040094bab99a2090c5d550c796164ae47b650b78a26503a638c3650ee60e2c63893ee94bf160c52f5093972615ac5da4e118e7a11549bc8e10944b08b43588a251dde1372840c1550e9e1bac86f4e3ba18239ec2324c3d86ca1bf41d785d32a1e09e476785df15ea36949a48e3b210230f2844c77914b93e7e7cf8402a10b19642e38624a0f340dca608ecaa0d30aa4119504f81364aaa820c63327612a26056809901564ac421b8a88a06f11c44805025881e323280ec8491d9525d602f8974801f1f0c429850108fe003c3d44f4b8076015cb3a80bd1e953ae6af1820e89c3138475b825f04b23ae280cc1b5036e52c21ecc3d92361138675b84fb09c23af2804d39905ce46d27fed4b11fda16241a44ff98b5e253c2ae4ea191fa483c7504fd5aa3230627cecffd08263fe27bbc6bf0bd9238e7f688e32a093d7e05791fa9e930b9cb5b4efb85ce3fb2629cabb18ca2e0c5e78efb18a53a268c489c51fd937966f28e889e373f0c23f8fca9dc319a43974ea785fe2d6a750c4930b813a7ea4c86109d3b00bc0418de71fa93a5680e95049ce7163c3b24e6b857a4b4a55cc6f31d9e2ae2592c6fb16492e3e9da8b8e9cb34f747c24e43843a0922708c6b10ba6092422a84d29beb154c2c745d79bea175cb0f4df5a86e3bbc74f4629841218a2404c8091869195e2ba865695d32ba407d8c989b9733a46cbc56b1935364611394d09aaf309c2b58c0e8f1b037c3c64d358e8a1d341e24ca58d5a113c2528464982301fc529445388a64de2086d0f11b9604342794af3982215ac61445fb86d6079c57944e389c617ea643c04b05d522e6860846a89c71b6427188b8980350a42764b9d9bea11aa5c0c22b18e92d2635390c6895702742559614960f019c03182c689c7220c2714a0b941642aa582c6eb124d29ee05782f5194928962ef8453056211aa4f8d6212d3202c24cec06727c925b629787838212432a331c367180101d6331850900ea130419a87150f06042481b84c9067a49d23c1c0750f0612a402a86628f070cd403a8b9d0cc7130400986ad066a25b41b680750cc646bc91f4663866a25b4041836d00ea130400986ad0e2a17943e587831816198c6ca8e2092db13044b680750e2a17944ce84a90cf2198c820499d866a01d44b681e90b871dc42e1496d80ea130418387150bca14d433c8663067a08cc804825f1f3920ee13b89fe8d7705441af43399b66104c6d640758cc60cd426081670e2a179419e8339051a0db404186bb09a20424acd819726f619e47708e451d3a4eac06c883b00e91aee19a833909821aec5128b050e311aee19a833901061c54260833d002617943c18a530d751e0e041828d0cf2321c20691c71c851aee26087150e3a23ac40b83350672020c146833d1c8a471ca9c961312d90ce638a84c1067a0cd42f2823306721e0cacd8679044e3e7219cc5e50466130438a833d00261ab419a871d11d6205c4ce83392b36314433c8d971f3a2d44467856514f62e0219cc4c100261ab435d84551c32130438a871d11d6205c4ce882b0bca08cc19e8013066a19cc6cb8f9d16a2424c2b5873d2b920ce235dc71d11d6205c4ce85e5169227c407c8b070d76130400986ad1692130400985d90e2a0cf498287130d7e57ac6c889e70c912c1e38e88eb102e17942608715067a19cc6cb8b9b133a4c12512c70714492c1647a884711d6205c0d3907b144929ee37f86ad098a421422a933313a24d140a9885b0fe61d74b6349f18e3a23ac43e8b4913e21a9c5a6924f167127c6a9b89f08f9704d4099919a8e7b1ab41b38d3529ee29ea19cd537098254d439e80130cf60cd40b385e5160a1f2c74a8339160d2c162608013160a2f7ca5a4c0195e6300457b4d3582aa41725a4d5371691335625591388c93194421a86488983198c2604cc78dde5a6263ac89f1e36533a600c15118e92cde2c5963896630dac0cc8f67020254b2519c6ad089e122c23244c1866a1304b4d8a32863f083c41f831f28212af6086962e94670cd40f38a329473190c7bb4a33866a130437f87730be60dac51983c123de1eb2519c33509821dcc37f85f3071e1eb61b581090326575427844c1866a0dac51987730f5a1ad42ce93fb28761bac4a884c103ce27a635a93fb06d61dcca1d859d0dd6254487f909f0106466c7b380e313d22af41e049e9aa5a1fcc3b1934492a31dcc1b5838b220a22d4ad58ea10ecd13061b587730d6a50ec9fd8951219213024a8ca1b0516148a260c36b0ee61ad4a1d93fb0b3a020c38a85e523363d9c071907f098254b44a88d9513d2317c3394951874a331a3d6c33503ce0cd45198c01071a0e3c1c596ad0bca08cc51c871506d61dcc66a874f1a6a50ec87f839702ce1e0c9bd8b31033201e485c878f0bce04e42f2853b081a027459b846512a2112c8c687ad218619ca69ac36b0ee6064c83f8b3098bf162c36490c28f071e0c51245fd844e17f251ccc01066a28e462f8ce381a644e262fc38d061128e619a836b18024b3403c819901ea1ab45198a3898031dcc19a836b0782317c03c8c0119ab1a849e64c01a876300262fc33506d61dcc1df8a3315e60f040cc8f6701ea38440808cd5147341fc38e88eb102e0cd413d8c5f14712af6a1d87690ece06f41748abd1a6933563b986ad23ea216ca1d86eb2a5e))) (q (ReplayFast.packedGroup 6 0x27ac909808f122a0ca4260804295e724544f58af30982372a159c64317860aca579c9eb2426023c48a8cdf206a0ea448a89eb2812484c0478cdf03ce2c0c8cd49eb922a2bcc6cb89ea95e7484cb508e3c93d724549098e3d00ea5024579909317ba424c57983291c7a27aca04836d0e7a05548308ce71bd203d490281c71c3e087440b85231082528271ed40903ca20ea66fcc930ad6337a4f5c9eb1b952f765ee8bf186e609025eecbdd0ad62fc24f5cd57281227ac0f28075008527ae1d494090e7a07944f58c3100ea09041b99034922b24549094de78e56405a0a9c153099a2742576c73d04f524565929408907732442b58cdc8e3f148c8518a1a8c8b1c4439644539d0a095c747422f9a5e3de4b3f4229a2ce1b320f2c6fd124e07948cd836d1bd2038c032808f0106059c14685e508a627fc50d822d1d6a0f1ca1b82292cce1034337833d15da443447c8e3e8453023c2298a1b13fe3d7c1b681e51bd201948e0822f2336038c75a80510c8a3a3411693790106379c06b93910ca250dc11489150ced114e32281e523360db46f480e308a6019404186fd0e3e08b46f3937928220d5ca4693868e3f07948cd836d1bd2038c22980650e3e4fc4746857c8e3f148c171836d03ca37a48cd80e30c8a114c04786fd02aa4924b7046458dda15f432281e523360db46f480e308a60194041822d1bce4de438f948d227d1c7e0f2919b06da37a40718065045a50dc38f86450dda3b3c37886ef0dfa09c40a68e13224219da322c6f103ca466c1b68de901c60194047808313fe286c11691c11d6a379c9588f49227d07960f286450202114e22985d31d9e5a5c116883b006519160f28c3b1d3a0db4041819703620794b4b85d31d9e1bf48fa8c3b0c8a4c049c380f10df21d4473b8a31089e377a0f2ceb5011e39a40f294f901060db411695a32a0107960f281d903d2023c041836d02ce1acc14686fd005650dc6f3937921c23afc242923b182a3b342068a491c7a09c450d9207243a0cf40098cf51c8e23e4720861f1c4d391e47c8e469c7b00bc980812f27361d5400996851c793b3633794771d6938beb248815222645f497e90752615299e25b80fb2901090612080f5232a205440b917d1082299c934424181060db48cd8197038e09024acd30d04f23d0c4ac8e7d0de24dfc2488e6e9c2736d475a4c7b903e54e229fc8830a7d0a5e2ba856511c20a5c44d81c7230931ae133906f0a9d319e05e925498cb45041244c618eea16ea62dc63505e64f22270c4e115f927c64d285830d6a1dc4374874b0dca15744b1876903760bd44f883df00f64b6cb1580cf058d314e1e5886718f601c2622c4892411309602f9290980f2f142608bba979f08cc6ac8abb844e2aea5c1d1ef28692aee1118b5c93f34c64956434f86d61bf45e740fd81fa31ac4fc8055069e2aec3488c0693f327e432980fd18d603e41d48f01043a53345c14c0793f2316c07e865318d603e41d48f01043a2e0c9c094cc89eb207c47a84f493f3301c07c80fd18d627e4124801293f303f44fc8c6a980f03e437e834f15760dac5e7c77324752cfe12493f096571ac461249fb8e8254ac8d149f9843a2caa1a7cb3f01fa31ac1d4834f188a15bc603434f81fa31ac1d489f918c2059c3c080f5069d1b3ea489194869f27ec07e8c6b069e1b3a4fdc9f918c2059c07e8c6b13f62cfc97c83a9179e1e0418b80f5157213b428494670d1308743444c0780aa3aca5e7c0fd18d61cfc62280fb00aa51f259fc9f918c2174c07e8c6b26fa587c10e865316575a1c5c149f982ce03f419a8c6a887f1c44770424d8626090c59f957c82b3174433487112b1e450c05782f3080651ba07ec43f179e1c3c07e8c070676373207ecb8301f203f459581590ca619a4632821f848617c20acc0fd1656314c6228b8301f20564709957d18b6207c2b5874125124be207ec0f90d6638bc38780f9202a4b7c3b7824d18ca402c28489e118a631145c18313087e2f3c0ac8c4f151e04b40998135096a03f413094fd064a205455d951718764e2a07ec243062627e46338fe31d9a3a3c7a7832107ea036407e80bd00ae087c9c25015887e2f3c3b780f918a631145c183130e1e194c3348c6518ce1654ac48aba98cf1c2c121836501f2206c40a88c110420ccc1b88767236a1adca0d8c6698a72e0c21f8bcf0ede03e4298900b0ca619a463282430be22cac35990a892e30d948da88c28be355f417f919c887f2e0c21f8c5b0e1e313c4b8837106e6301c19d89571a1231142f88aba92e303e44b88669087e319437d8f951046209440b882b10864f7c8c88b2b043a1acc62990d7180d314e62d839d29d60734a0f497193c225c419d8c0692e32e0c21f900b18b61dbc37d8373202a313c2988b2b188a15dc07d8927157510fe3878971087e301a4b8cb83067e1c3c07c93f91c2619a45958c65122a3be455d8c53104625c440b96491889384e5c1870f01f255f411182ff27f2206c32986690ff641cc63245f990fa205c709856f0bf146d661d93eea35f0bfc89c515d87525a1a89cc2231807300c91993de9ccf399c6144a7b85e229ea898cea7185908b6117822d00652ab655680569f6f3edc13182591fc53ede80d825d1f6d4456062849ea1eb018423c87b0a1d3181c798502590ee409286fc22704462c5a471c9d711c5) (q (ReplayFast.packedGroup 6 0x3bc0af904b139d240e7e0886903962b547a58797109234ec7a280e91f8e02640b589031e223f14077815f0a7a3b2a69dc1671f82072c7e3905500f2389a68fc1a1033e3efc66fd3151d85240e0b88902997f24a47884c0b81d6048256acfc1012a027404d8d3b1f6a026462c8e2701d21bc437b886903963f1c0598d5f15aa3c4482a91c702de0a3414c8e8b1eea0394026883f24860f1c2f2910c95ab026404d809d18b2389c04a8d3b1f6a21a431e91c6939f14f44e7463d81d21bd437886f70136357c14682910c79273e7658fc48c7b3c5c7d940e99f8218f47e489cf1c4e03247a281cb1f8e167c0658fb501d221a424f8f4b0f3e21dc06390371f9e3f141ea90c124f618cc22049cf9f82025404e80e90136273c7a28d3b1f6a18f47e4886903963f1c52391c70f2e1e7c14682990522212443b8f751f6649049848fcf0cf61a4cb768fc4939f00d431e8fc901d221a40e58fc70b3e0ff43cc879f0f4621dc43481cb1f8e02cc04c8ead00e2126c745847119bd240e65f8e8a91bf1fdc788463d91be389c31e8fc303963f1c239886901664e5c52348df8c7a03a424f8fc090eb0dc41cc8e610776273a24fcfc310d202cc01d80570f2e1e7c3cd887703963f1c0648f4501963ed423988690166270424f8fc50b2218b4788805d033a39841088fbf0ec63f3a35cc43b01f918f6074809d1abe1ae431e8e27019625f231ecd5f013a03a443481cb1f8e02cc46f916d1f9e18f43ae96088c7b072c03580e91abe18f443a846691bf2dac438487598165af235cc43515aa49e2074c1cb1f8e02746af8fcb01d2166c2cb8f451f92033c7da86b91f864a6c21a904108123b9486646b99f96347c7e28099013602740e58fc70b363d1462c8e27019e3ed423a88df051a0a641488f751f663bc49848fcf0cf60b5448186b910e9237e04c809b013a072c7e3859b1e8a3164713847510d202cc88888de9a3f072c7e3859b1e8a033c7da80990136027462c8e2708ea21a41e88d1f11be1e943d088571092245c2ba84449a3f072c7e388690166026c146829905223dd47d993090cf6111c424912e96d721a43cd8a4691630b3c8ed40e99f9603a44588fc516d6389c0658fb505aa0b3c7e78fb300f63bc45254b6b9f96072c7e3847510d202cc9398869148d22c60e58fc708ea21a45b5887110de1e6c427886311623ed40658a471c4d22c616a82cf278221a40e58fc70ca63f0401d83cb2dda0fac12f88b096d721a40e58fc70166126a074c1cb1f8e3f2c23a80e91c4e032c0648fb516d63d140e58fc710d202cc000c87110da1e6c08e800100ad2dae43481cb2d7e3f1a074c1cb1f8e3f2c23a88690166016c0748ec3035a429a074c05b03963f1c7e584750166027404d80951aae3d148c38d1f22de092c7888fbf01d200d47da88690166291c3cc87a316d5355e02d81cb1f8e3f2c23a811d1a3f21a40e58fc70166476266fccbf1f8921a67e081cb08423f1a0e5c0b3019a389c01a886900ae268c0e58fcf01a63ed40668e2710d24a6c01a80b300ae1034820486983963f3c43489a3081a3f0482084271f9921a63cc87a303963f3c0668e2701a63ed45ee8868997f059c0b58f1101c63922641d04b1e212f768e3803f051a0a447ba8ef11f6521a60698fc510d23f0c07e843312f921a64348fc90f2e214c0e58fcf019a389c02d80d11e8a034c7da8479122e398427b8bdc90d303447a281cb1f9e2f7c0668e2719063a2c434843101f9320eb3c879897bf068c0d08bdd9f962c0e3b18fbe90d33f0c3ce87e903963f3c0688f45019a389c0698fb5016621a423c8f1b1f8a16ac3b1862d1f7e3c441cc92ae90d31e5c02d8e611f7e1d8c7e5847d801e049c76141cb819a389c01a80b30396268c02b81cb1f8612045ef8fcb01a63ed416a80cd1c4e016c0688f4501661e5c58188ad033a3c420e5cbdd1f922f7c7e580d31f6a0b5404e8099086249e420181cb218218541e3853d1f8a11f422291fd10d12f7e0688f4503460334713848301a63ed416a8fc1222e1e6c1318fcd148e268c525970125c60a348a04bdd9f82034c7da82d5019a389c01a805b01a23d14059842507fa1e5c5ee8fcb0906068c4564bdd8166033471380d11e8a3f0401a842507fa1e643d18b0325423c42581c7990f461e5c0698fb505aa0334713803500b603447a280b3160639844568fbf033e3b0c0748b6b80e601c41488167277a3eca581c0990136025423e8fc50aae0f7c86e4af39e2224569bd8ec291931dbc3879505251a1d9a41dcd1f0e9d010e021883b1191010ea048043051a20ec13d8cbe9077010c146940919062bb441d8915197d20ee021828d2812320c5769285065232fc6ab883b17be20b488394fe93d71bec3b7917493d3450497b84ce922b174c19480430e7e088c9ef881b101e320c1ff826705460bfc6ab48c9922a0ca402191af1aad0ca646483292d4220ea464c34f28110ca61948dcb28121bf41b5877724750ca6194883a8d0b0194031962c865350241b5832926da372a194cdcb008608ac641828d28122bb43568cbf062a2454134832906e2499a194c04304d25024641828d15da0ca440d88c90d0a1adc7f64329808608ac8c894ff0651245664b856b19c90ca65b3856b16d5010e909940913d6010c57986b513d216749fd81eb03b61b9c1a487f28087) (ReplayFast.packedGroup 6 0x242c7138189027d0f367618415081a029c1e683cf0f2e1f0c86983e6879f291c4be8f7f22ee389a1e6cfc10076105420681671216389c0c481831e8a3c4455a83fc8507060c141411d892e02c2048c0911f8100060d180c510e221cc000879b0fd2291c8818aa31c4e0bf47ba91771f6902460488fc91f8e04747e5859708ea0de6b3a879f10ee2402195c79b2ce907e63ce9674823b01bc0538415012204747a28fc91f8e10e421584932162280c9ee81f924f504767e380911f92167c0628415081a1284b3a40919f8e105420685090262049c7a28ec30a4a3f0c21a8fc11f9a59d43cb884906563f2c08e8f11012225f2195d6750f3e21dc2cd847512010476249862d037a5b3c7e24091acea1e6442687970f86007c01d8fc3033e03140378d5f1ac2017406f90d322b21c34048811d115a3f2c23b84711f9e3f1459e864107aa3efc19583790efe07ec019804d083e3dd21bcc3cd079e47b2048d6750f2e1f0c8ac879f10ee00ec03782cd01220de47df91150b363f2c249920886f301bc1bc82d91dae059c0b58e27055655b2292c1311e8a3f1c0628415081a3f04b3a879f10ee3232215c1670312149220ac415085618f60988f44885710ac05e8fc10076029c9ee863d24ca3f0c4d183c900ae1fae3cc884d0f8b0fac3d9c5e501f11e9622f8e268c7b3f047e384211f823f1cb3a879f10ee02f46468fc3218227047e2442b9f8210ac2908fc68a4b41547134521884203f2215c06f017a1494788852108561e5c42490ad0962117c7e584871f8a581c7e1442b9f8200ec21580568a433f0401d81670a4114967e0803b02ce060c290ce2700e21e943cd8a4708573f04037842113462da47e34415814e3f248588c3e87cf4b2c78841d589f249c47e540a783aa3f1c0538fc9085610547e18fc126ca0f9c1e3d6750f3e21dc81b83c6882b029c7e481d51f8e105407e842b814e3f240ea8fc708563f049b284392cea1e7c43b83e7093f40dc7e289df0c663f3c23b89008857029c0ea844087f311d42cb94ec83f32ec40db80b1214a07e21f3c59f0b2e3d148728fca814f14bc0ea8fc71f821084268803b2cea1e6442680a707d23f0c1e583c7a1823f121a8d675079651143cc42b18832092a141d0d31e21092e90b8a4683ab092c09881d51e89092e08484d11f9243c47e0936504961034141803b0562048c86d8f451f9616641fe87990f3a213444883ed066a1492158c03b1f923b0c09f85790fea3f2c78884f921a61f143e6884d11260d441f642839f9243c47e093650496128c206810909a23f0c1e482831d8613ec1588fcb001e212c44783e706a30cd429042b18af204fa141c1231e8a0fe486c8fca849749947e18411189e13ec27b8ec31f9607047d6420d89f6313a0eac4d100de3f0405e81d5041a2da44d1420d817a075401d80570f32213405383e91f860f1c93241d58076103421880571f86072e3cc884d014d06a61778fb281d34fd466040c9885603f2063c12b1d8501ce23b84751f9e37ec7e5406f80de389c0658fb5018e3f2c0398f4503963f1c43480e91f6603241588a4a81d3017c45840c980de389c0658fb5018e3f2c0398f450346072c7e3859b08ea03a437a86f10dee02cc04d8d5f042e0a0c78b83511e223efc02e839916f901be0638fcb00e63d140d181cb1f8e166c23a88690166126c43987e903a6032474580731e8a01bc04c816702d6237a064c1cb1f8e031c7e580731e8a166c23a8869016600f40b8918f00e101ce0638fcb01d2027404c809b18b2033c7138fb501923a2c0ea87d300e60a34148863d1f663c440d48217050605bc06d924480e707543d280990136027462c8e27006a02cc03941d58132026c04e8c5916d6389a064c0990136027462c8e27006a03a437886f710d2072c7e380951abe039406481d5041a20fc1e38237046217941468fc1258a284c1f541d5819e292a064c0cf009a292a037c0c701d21bdc29e855d00de059c0e58fc7018e3f2c23a80e9013203bcaef815d1f7e0d5c0d78fb303aa389c06580c91f6a3d14964859b07321fa455141d581d201bc0b395df1f7e03bc04c815d06ae3ecc0638fcb035e072c7e3847501662dacb68406f83963f1c0638fcb08ea02cc0ea8e2704963d140678fb5093e165c7e487eb02563b0c037906b10ea3c42037c03500b61f243d387b305f601ba43ac0cf1f6a21a431e88f88fd7031c7e581a9035a2bca24fc0b303963f1c43480c71f9611d40ea8e271f82463c846424b818e3f2c0d181cb1f8e166c05981d3018e3f2c0e58fc70b3611d443480b325461faa0eac1cb1f8e031c7e5847501d221a405980cb01923ed47a2859b093e4c547df83bb07320b4c0ea87e310ea092c96789dc893f072c7e380c71f9603247a2859b10d202cc7618a6d0fce1e6c7a58fc0818f03a443481cb1f8e02cc56a8f451a3e3f047a5803b0f2e1e643ce87cf0f461fa44e78f11018e42340e881d31c4e164406590dd1f6a14f41cc81491f7e037c66f40c79f8221a40e58ad51e961e7c43b879d0fd203a47a28d1f1f8e02cc4818e2701963ed424f90dd0b22031c0eb8fcf07322c0a24fc9031c4e2b547a289cf1e2205a474580e901ca3f0424f886903963d2c3cb88491a763f1c29e8ecb1f8a0f54b3e92e926c9273e7e0886903962b547a58797109234ec0748fc70132)))) (q (q (ReplayFast.packedGroup 6 0x176495c4141833a017424082108277164424285990b1e3f2a091c2e905ea3ed40738fbe8227071c01a85090275039e061921a81c301c47e085911f8e02a41418fc4815359d48f49036812343044ef96b9086a3ef2038cfc11f8e1644b3a83c70f3e110443b849e807f050401ac03f006a024476180710246170a038c0e11f86121c054840301c23f0c01a807107ae039627693dc815312a401f409181c23f0c01a8fc900e200fc6af80a9005e039407380e31e22044c0488fc702d60f3c3cb87c321a612a40ea416b890e10cc4824091815203847e18fc11abe024423b86411f9d044e07380e5005e03847e18fc1006a3f246af840d083a108c0b540a99f8200d47e48425022202a401a813e81533f0401a8071007e01bc6af81131f9616cc0db85b11f8e060c0488e2708ee55b47e782bf1ef25a2c60080a88227044c78880351f9200fc2c884f92bce1f3486888930f3a147c2688071148e59f471341139f8200d47e481131f9613e40d681cb03523f1c23a8090835301c496380350fea4d9419f853d01c23f0c03784871eb6043c166803f0b2201240268e271eea016c52380b50f2e15ec3ff8483270606a47e741cb806a044409f4113822200d403881bd20961fdc7e2853d027e3f0401f85910b6241e47e340e19f8200d47e48071007e164420880e109a213b407381131d8613ec52d888f10a61f0c007891721a63f2c6418fc48227038401a84d11f823f2420881231e8a00ec05e81cb00ad038603881131c4e08340708ec2841b00fc01a8fc91f8210441f784fb189e06262548438822700d47e48fc1082200fc1258fc70952062401f824b1f8e12a403580351f923f04208811308d61ac407c4113806a3f247e0841100e2291c3cb8853123a3f2c3be8112831308347614183806a3f242148a470f3e21dc3ce87e90f321e8c05a8071007e164424d847508ee11c47e58fcf1f8a412c0348bdd1e223ed48c980731e8905ae7e38fcd090e241201acfc1046a01bc01f82151c4e00d405a805b031216446af82911f8e16dc2d584871e8a3f2c0d181831f8a11ec1e5816b1e22019415c8aa305f62194435879b0f560a4c3db42fb872e3f1403884450a7a1fdc0dd8fbf0732453c7da42b9816a00d40b58f1100ca068c0378d5f0fce1f943f1879b0f464f0c149d1e3273a0b3417d8fcd01622a247da416b82d6314a0c1c18903064302148c1830a4108d610a8e27051a08d420691c6846b08d47e290c1031108d61488fc708e208d2148c28d007e01c410a8e27006a06242c88d5f0b6e16ac2da84311e8a3f2c35a81a322a64ca40b58f112182499407183d711fd0856037803f00e2357cab686b5042a3dd41488fc71c420ae412f8fb48523126401f806f00e255b40c487c7050714d48604215807e01bc038956d0d6a357c15e82151c423f2c7e38475046906267e181891f8e092e239823581223f0210ac5ad057d06267e0803f0b6e3d142d58fcb017a3f0c209803b00ae11f43cb41838a6a00fa048c03f0b220de2038cfc101223f1c0388e2703123d140c18f11033a00fc2c88167018a074c093c32b0fcd02467e080711c4e06247a281831e2206740c7803f02ce16446af803b017a074c3f3879b00ae109472e8fc880e33f0405a803f00e23f240488ec30082059c2c890551f8e16dc7a2927f14d90246093807180e23b0c04881139e2200fc2c88425148e1e743f4919302463d12048c91500e300fc02081670b2201c43d387e914da07a47a2403f882a10340488fc1022600fc0b3845f1c4e0104053ca47016a49aa01fc1130122117c20a8e270122044c242803f082a103405391c7051a376201fc40d1c4e291c3cc87a300de3dd48e3803f051a0a4c7da91ef1ad1044e10a8113024f049c7e441139f8200ec20a840d0496044c713823507fa0f3c0c48f44846b08547e08fc507961e5c4248235038206e47e588671e2108d63cb81131c4e029c10a80e104963f3400f806f0122142420a843d090e02c416681131c4e118c7e28fc11abe059c0c4818f03063d143a78f11017a21fc0ce92fb1f961d5c7e740e181c259f2089c24b1f9a007c10a8509082a10f47e08fc507960244206890b148e02d43cb91c7221a212414685e50bee3dd40268123046a3d147d9816b0522044c7888fb51f9e06e417488e6849708547e08fc50796024420a840d08663f0c23c82831c4e291c125879709ee21247e584450912070495f42839f8a105404884331f8611e47e0806f042a00ec030840d00c60a0c0b3818903063d1478880bd07fa21fc0ce87971f9622b424481c1059a02c2141c049014e47c410acfc51f82024420a840d1d860a0c21b84331f923f0c27d803b0496245c713885910ba43443cf90d307fa48447888f450a7a06c410a42839d863f141418fc9079a01347bf42838122105420684311f860dd412589171c4e21644be8f7f21a20a0c8bb4375812210542188fc308f23f340308fc1081a14047e583e702ce18f40a3c48900763f0c00f806f017a067c76b91e31de61e5c30b87cf115a1d8c1668fbf01620dd40de81471e210f9e048841508623f0c23c8fc11f9a0f2c030840d079e1e5c429884914b2185430b87631f7e04c47a28e611f6a4b6433d8446879b3f3400f8ec3012210540538509079a13e47e583e7027e2f0c82390a51cb10f9e2848fc102ce) (q (ReplayFast.packedGroup 6 0x268c7e68487081218cc31b8fcf001223f417082db1f7e4c8c7d9409180023f140dc897b035101c604480351d163f0402280011f8a01c47618091014e3f0c4d18164814f0b34037848724ca1024627802b084e4aa47e68fbf0c660b847e74091806a3a2c7e0804500023f14005847b081a015c3cb879d10a622449418fc308623f242cc938c80e701bc16982cf05aa3efc7d98fcf00ce48f2038c0351d1644b401fd0d10f3a45943f38089059a00d47458fc1008a002c0d1806f00ae268c2068487096216440eb839705fa4ac47da403d8c3a3f02005c00b001b071c01f400b9f96002c0388b1b1f9600f4037800c80e33f2c0378071091200f403984b080e300047e2800b1f860f4401e8fc100e221bc7e380c5138101ce7e080011f8a16442d580a91f8d01c642680351d1601143e2403d881a00047e2800b1f8611e403080351d1601bc7e0803d091210dc7e680bd1de6478c00f86170f2e2f7c45682cd016206f40e08f111d8605a40a3403d9f82002c7e18fc7018a59d4812879e801700047e2806f1f82002c7e380c5007a1034b3a804f8f3e21dc4e0403da4f2124c201806f006a002c0008d5f2ab6038429d871108ce124c201801d08ca1f1c3a2808522ea3e7a005c4930b564792000c0351d16002c01e8f450002389c0b88149076e0004713803d1e8a00d474581711f8201144d180a6800300f47a280731f96068c22f8fc700e601c40b3845f1f8e00f47a280731f96166c23a80c5009e000424d407380e63f0c01e8f45001600d474590c10122103421a89df1e2224a429e8fbd21c101c601e8f45018a3f2c038859b03a501ce01e8f4508be3f1c7e080c71e2201740ce80e701de02ec039806900de0b3405881c31f7e0b8416c82d31f9e3ed434982ab205a0a12077c035007a3d140638f11033a017405d807308be3f1c7e0806900de3ad40c9836701ce0b3405881c31f7e0b8416c8fcf0d26151a073c40f08e637fa063c0bb08c2002c6af80c7030e1d3c2d6862c818f01cc0378069017606f405885572096511c00c80850722055a05dc45f1f8e3f042078473007a3d140628fcb00e2068c2cd81d30936059c000407388be3f1c7e0840f08e600f47a280c5006a3a2c247844d1f9601c40d1859b03a6126c0b3816910da3c44007947f1d8501c60938fc0809f3f04206840f21823f0a01ec03d1c4e117c7e0800b00d201bc7e380c12cea1e5c3e7804f00e23f0c24683d5218210d47e6812b1d8601cc05886431eb6066c0da8fcb1e224f5c7df847522de0b8416c837b1f9e1a4c0a580b58a7a116a039c06900163f1c0388fc3091a430421a812b1d863f04b3a879b018225f4055806f00e60b9c6b48fbf2dde3eca038c00b018e11cc005804f1f8259d43cb87c30f36030403787a91f9616bc31686431e220b3402e81a50f61013e01a8e8b01b2031a01ec03d081a43044d1403d806a3a2c01e8f1102de3f0402280a6807b016c00580351d1604ac76180d902323f2c0d6803d12b60b340278fc31e36140405a9162809f0edc005403d801604ac76181191f9606b401a8e8b01b2016c7e0806f1f8e052405d8167007a11d47e1848d21823d6c2068435059a45241e7403d881e11cc008c7a90a021f3442e92828017002c0278fca801700d474580111e22036c0058e271f9201bc6af845f08c23f1c7e0803d010659d406087990d0221340b4861d1e8a3f0c321807121ae425a01ec0350016389c7e0806f1d16004478880db08be3f1c01e808502ce3f2492987bf03f100f601a8e8b1f92137c022841d00963dd4b3a8799109a089c1f640118016389c034806f009e3f2c2478557037a02c40088167209605840168019005e03bc042918d261a11841388365167a0b9c5189218802300f47e38fc90016389c0278fcb091e155c7e0841d006a3a2c26f8045037a01bc03480b101ce3b0c06c92530f721f043ff885310a224647e196b907d20044089944702fe3d142cf8506822719ec166833f04fe09bc7d940e7809e3f2c0058e2718861df2027c03d1f8e110c0608182807b1e94005cfc9006a3a2c035803d00163d1405b817103963f2c0278f111f82137c0738ec32296164431640e78aae04ea027c00b1e8a072c7e580351d1605c40a48fc90226070402787bd0245013e3f380e680173f2401a8e8b016a002c788816f11423f02005c443035e3f2c2ab8579088606bc7e585571f92013c7e18419091e02d47e3814902ce1df485a800b1d85013e22181af1f9600d40278f11023e05240b3877d0279013e01a8e8b02de013c0a0400b89f611cc0378d5f0b2207547e585570c8616cc8259447059a00bc00590bf035647d41a68fbe83ab11cc00791d88397110c0d7c0b503073f247e280351d1600dc0c183f91f8d06a601a8e8b036606e465f8f4483073f240c18485006a3a2c01b806f1abe117c22e8e271f82109402b80a70f2e059c0b8816f106a1f0c7a28f1112463d6c93e8ec3059a0e5c1d692d51f7e0cfc0d7838083073f242548fc102d7109407e4165a42e015a0a4cfc720aa3f020a0c0351d1600f4053413ba8fe21840b24123806a3a2c0b480db1f92494c7e040e780de3afc24280351d161f4c91b80e71f6a35a4173834081cf00d474580db033a1f4c0a4853d00de3afc0918fcf0186039c0e98fbf05da04ec7e481411f860f5421890e12722) (ReplayFast.packedGroup 6 0x4401a80370e861d1c3b7955d008601bc0f2808326f253e479880e9130a065c2ab80878026079473c903b0e82211c61c917f073e0dc417c871f0ed901c6529817f13a101be57680112aba071c01fc04300de00fc73c91250e82211c1cf8bcd163e44e461b403f80860ea401f934080df55c4acf88092ba60ea401f871d11d623a447a8817108e0e7c8de8fd5161a1c1425a9655097e464201bc0111c02588c0588035038e059c01b874b06ce062c1b6818d030221547f48a5308d611b42b9804305121144857806f06e20bc40098071224a4314b0085392e0255c43988129010e45fc36d8088810f08cc18384e1183101c600984990086071c03896012ae2021c36d8bc901134fa49704087a23e42846134071808639e4acf911f214230a2037c4990886010c18381c70ece0bcc009806f067a39e4892959f223e399c7ff406f8ece1adc02181c7218a580429c86532ae21cc4094806f226201c436f86d700e71b6cb064071a3fe4802037d57104660c1c0378b5117f6447a037cf071ee63e047c491df1d7900fe0d38b33274646bc5e84037816229743a786fb006e59343399133213900de37d86e71a5e0b9c1ff833d143635d40099124806b160c4b182f51dd100460f38773006e588c008803521362cdc84c836b26da0d3c01f83c12172335480f867900a33564027c25f1b0900feb11836b0ee650ec671877306123a045bd4037869e1dcc3a486b50d5a297c01b91750dde1bcc37b823b046600fc8f7920327b601bc37790c905ca014201fc04f0d6a0d3c35680370ee61d2452f917504661bbc11d84c509960dac03881e707820f147b38199071e0e344c9803f1b6a04cc07c901f0cf230fc56b40718dde1dcc031807900fe3d04a1480710ed21d9c0ff858d0b160bcc62c40718ee63a0462f9188809f1dcc03890a518be01cc043804f03d6076c4fa404f86d6013a043c0730ee601c462f90a506d600dc35a86ad0e92297c8ba86850dde47bc864805180a2482c626803f26dd01ce3b9836b006e1ad4356874914be45d4342834f04661bbc11d86f70de601ba038c36b006e1ad435687730e92297c8ba8685069e08cc377823b0dee1bcc744806fa85217ec7a6403fa7fe15642334037869e1ad43a4803f013600f41198036809f0cec1e2403d84a21c4ca0c40378d5a1dcc3a480370d6a00fc04d8287220201e40f58b3714be0d3c02780d308ce11442ab803d2a0a3a54a5883a5216227848478ec70c3100f6233844306d6066407a86ad0d6a1a841a78773007a0e947bf86530ce619e486186b70c6610e4284806f12da0ca2037c06f00e22aec668870527d901c60388bf32342308c7c14071898239e463a406f97c601bc65984c1118e32ea037cabb1b9e44f201ec773114600f2027c03f06d607ac03c8e01069e1dcc1e2809b2c4229fc06a8db5067619e201fd621166e0dac01f870f06763b9a01fcb371c02588405887731d0259343a480370d5a297c35a86a1069e0e5c0b386732266004401f87670e024f1490381e71a121eb419495fd009e2aec03a8bf3261d013e7d38fa11e7e3ec40d0853b02661034229804503a100fe179899914fd00f63b9876b13324f1201bcc5522e900d63b989ff0a461ad49bc8eb52566427c1718e011d7d00461a7836b0ee608cc04186b526f2378484f8b052876113470089511d0e0a2c163400f8ee63d4a006ce8304be3a42005c977131d002604d82e92d1900067e0800d1f92004420680351d1600dc00580091e8a00047e28d5f09be0d447e38433007a1e6452383cf1c4e003c4be403d806a3a2c0068fc909be00047e283cb002200dc2069444801b0044206800b00023f142188fc7001a3f02008c03f007a3f1c0088fc100123d14037842523e63f2201fc03d1f8e002c0088403003a00d474580091e8a357c01f9231148e02fc7138fb508c64aec4849522807f00047e28fc1079600d474580370fd500f60008fc51f820f2c06084210f664432008cfc1001600047e2848709263f1c7e584212cea02a462787970aea4072007c4632575002e00780091e8a002c0008fc51f860f4401a8e8b025600dc7e484190116213401e400f80123d140058fc300223f2427b8fcb001e3f1c2bc80091e8a06cc000940326f61582007cfc300223f2420c800f1f8100460048f450256002e01a8e8b006e3b0c06c80011f8a3f0c1e8847900123d147e089a30022002c7e584fb1f92003c7e385790a7a29bc4328857109e29641f586590bca3f3421b80f8801f00047e2800dacea0304027400b808a4a0c42c885d21a21e7c043952080133f040008fc5001600247e3859b0151002600581a300023f1401a8e8b1f820114004800d001e103421880711f85003e004800b00023f1401a8e8b001e389c05b8ead022e1e82007c00f1f86268c039400f801e00fc0064073801200d47458fc1008a002c0d180011f8a01c605e90f50f36015a01fc00100de357c93283d7003a00bc24384631c6e1d1c0c388ff26520212007c0011f8a3f041e5800b006a3a2c7888545121a1f5c4358866801301c404482cd006a3a2c7e0804500023f14005847b007e002420680570f2e029c7e18ef309ee003c7e48ec3086e01cc0488fcd1f6a007c06b8616814f103401a8e8b00de10c424384331f923f34491801f1d86024405840099f8200046af80fd084e))) (q (ReplayFast.packedGroup 6 0x1cd466b8bff075e33da037d02104b23faa01ad6192bee3e52011ce9b0e563aba005c159287900162c18771006a0f6c0118013006a2c6436585830ee2228c49e8d4b000a27340dd8104800b060c011800b006a2c642c18771114624f43898d4b0dd200140378eab210e53cc8e7962b10aa06ec2af845f1a2101be01a8b190d96160c3b888a3127a352c03791d1020b0f7c082406f8dd201bc01185830ee200d44518b19127a1c4c6a5836f239e58ac42a89f326a10016374806f265e002c0c1803516321b2c2c18771114633cc38980231a9604d429a905b1d420f7c8e881bb0abe117c4f9836f01fa0014a79406f801600d43898d4b127a01bc8958ec90046160c0a7845f03f9053e01a85831a96157c0058713127a01bc895802318f205b2005c583006a2c643658771114633cc6a581312c56002c0a7855e801700d467981312c5614ac6a580230b061dc41ed925703062c64365893d08be05f437484ad07be47444f9845d0016385c087836f00360c346ee417d806a2c6436585830ee2228c6a589cd029f06ec1ef4105a39e58aa01ac035029e14dc1d940358316053cb15817d0b0600d405586cd14ae05fa01ac14f020a008c0c2814f020a008c2c187710ed200d41ca94df0242534a0c5c5832a0a04140a7802312c606163778787139905f62c18485091616e2082c10502fa2692082c17d029e58ac1d985830ee212940c286ef0dca273462381050ed606ec1a6936a820b053cb158583094a3a541d9817d24ae008c96c817f05e614ac70b8104830b00d4366896282fb053c1d9962b02fa1bbc37289cd030a311a0bec5830ee21da4011817d0376055442a417d8b06157c0a7803508aa4b5a0a7cd4b0b061dc40a7818b03da05f44e6855f0dde00d451c806e8317160c0a7925700461dc40c58e5f19fa1bbc7fc418b829e060c2c192570ee2062c37786ed0ab627344ef818d0b76256c1c8876b1dda3e349b2874d27ba58f4339914c831b04c40a7418b829e04c44b741838b06352c29b8b2283030c1407e4171922603f20a7c14f0046352c2c1877102e252c4774876b0dde156c4e6937b036207cc1a4867f030244cc0c18673287d060e0098bc4830352c419e417183e6053c6a585830ee205c411f82f51bda1d7c24a85bb1f2214dc82d8b7282e3258c37789cd26f6160c2ad89df2a0a053c01181710b6e53220b8c7710b7614d407c86710609053e01185830ee2053c2af855b03621bbc3b48855069a29720a7c0230b0605c4a82896313be1bbc4e6937b0ee2053a0b8c49102e21b340f981e122cd05c601185830ee24b4401a86ef13be27349bd814f867a250c2dd853501fa19dc548402383ea05c40a785830ee2008c3b591972171008e2c191970045031e32d80fc8047031cb158171029e160c6a5877114aa42e473794b107821bbc4e6802301560bcc30084a90cee4bdc53f40238b0605c46a58a55004605fe4d286cc818f58ac0a782e92581008eb1585830ee2008c55b8ee90ed60ba406980c680470dacb1583b302e2053c2c18d4b0ee20e3c85c838d105e034c011417183ea1294b15414f9a9606040bf877106d2160c2178d4b0a0a3d640a78171071a060c4178e87004704cc0114183998e179a0c0c42f13e216720bfc3690ee2421c4e641718ee22adc8a38e8682cb13b427986f7098e31b4777415b869226c2089c1131601055e2498b5282971dcc7f341498cd64a220a3c6690c8905064f39145058504f63868a6682772e14abe8b2e82571754308412784fe0dba091c1451c5d047e1c48fae82333a945a881cd21bd045e1c3957e822708945de4105867a292a077c56f1d6503a61388e1281cf07dc0f190a5127a02c2070d61f1cd20412063c6ef0b0902ee38483f72cc1021e8528086816f38441c140a98bd203f2053c7810d6214ac08590f1180a0216a5c8085298a2e72048c705170e2c9c85b8499088643ea045c3171572056a044c2430001021e2e886ab22d24eb43084071808e17a45d74041896e135201fc3a9136d00de01f803700822d6c11196871775010601f8037044e0104b438afe808300dca9b803f806e08cc9ec833d00ea0c1c8989352806f0c1c892823315760cf47c3400b801600dc008853d08d600fc2c6855703220c1c0099125067a4a04020403f88da00440058307006e588c29e803f0aba065437787470ed21d9491e8013067a4494020d0011c663d54769878d1e4900fe63c846b08a211b400580372c4600440b38155029e156405882cd007e00d442a8c150e86550441f8013060e449419e8f87157629244978a4a807f0c1c389840b00260cf40909125200238cc7698f55200e400c02d80b70082067c23f9170801700dcb11801106da07940419379164a37a4529845102aa053c2ab942b0162496411b820b0412286c17482e70eda1c4c20586732266004c19e8fcd001633d201bd6230022071c01b86e90dde1314037804300e2022401f836d26f253e42a98559107208e40434089ac461ba43b783e11bbe11ac2a992d080e3294c1f0817f20b901be01a81dc807f0044576803e806f071c0088e0100e200dc38787130f76004c67a806f011250ec0c581811fd2273401f40898e1e071c3b88753007e15746fe84f080df1c3c19e87130dca0794493937929f219cc899875113be3c4cab7403780e2588c70080b1038e) (q (ReplayFast.packedGroup 6 0x63a10bc91f29fa24ec10e84b511a617142f7857d128d06ee53b81bb2ad20e8a0ddc21700ba016c00281bb1915085e10b81770fb245f47e942178a7a29dc0c3838100ba016c1bc892b0ada3f4c41887df255a05e4ab489d2837727e47e9418f92aa061e53b8381076627ac1de805900ba017c387876f030e56c40dd818f2962541410b8f23209e08fc77b8a2300ba017c22f8f210b36294210bc6930475063e0dd81872b620ef43b7870f0df6017402f8217031e3fb478e821900be017478e8a230d161a3c1f0890704aa3bda10cc05d00be288c02c82190b1a11841f080791dee02c417482559e320e644f24219ac1e5a8c85f418f83760ef40c38217144608643b18be506e21dbc37d84610e9e063c278804312e629c49d98345138d08660c383bd0376085c3b18be5038656c44e8858e842f56c43b7870f0df608ec3498fed038637d46fc41bb830e18b4a5892d103760e520c3c76f077a1bec10b818706f60ef43b7870f00ba018402f8f1f04760bb410c88cb11dd0866030805d00be3c7c1de837b21fa082c78582191fba3c543b7870f0476085c848890704a90dee1de82170ede1c3c02e806100be3fb41bd8f1f1fba08ec58890911fe23c5410589071e16095612a8f2686f70ef410b876f0df6061e0c3837a842f1dbc38786fb00c2016c02f8e311c0a08ec10b94b11fda15548488ff12d8d085e3b7870f00b6018402f8e310476381437d90fd1bf2085c3c48e5726b60f647628e4f060e37cc2808fd51c710ef61b686fb0ede0dea1dbd34904f20c741ae839302b50ece37d8775124e542c29b83b31196528a1d9c77500b6017c1b38691077a0ecc4d989af137214341db8711028e1cb44df865307c6204a1dec05d00c225944af8fd31062226c97e800512d50ede1b389af1372017402d8a69104e0fcc72981871e650ece02e805f044650521c0c38114ee0ec629b8fb8875b4bf444a92ac87474d2c7e9438380ba018497e907714010e0653b8381119653ea1c0c381138e3f4c18a882d220e20dcaca897287030e0402e805f14a225544e38a710ada46e43528a4f12e50e063bb86fb06d60dee465874e86f3276400289dc82eb05d444a854a86eb020c60a8eb486a333841218bb2869b2bd4a10835c8683475c165433f80663694a744237aa7a08da195cc3919d251c457543298e8e20e2182c5c70cb2177217ed03b03ca567a17dc1db03fd0bd668c874e823b06dc08e42f19fb2096480942e1961603f2169c2d324e10b6e86380fc85b3279c79e82c285ab1bec38783d885a7124c93d866d11ed0b3e04d91dc859b088c1138b5a81ef1cdc07b42c79cb653fa15ec9c504a64e3a15cc6090ce9047e8f7811e8517089c14541f383e6022214dd0651cf641b2149c50d01f90a461d18f5683ef0da41de82a92afd07ce8c48f3d0779075e07d8a9e835331a477e403f8a1207dc01f80130352145414881f30d6a075a148d45f288506a60fb8509007e004c0d48363000a33441b493070522517c6588ac9193e2f845a0822326c10a4600981a906d200fc0fb850903e707cc11941a9807e07dc009832d189e142487892970e2a49c48448679035107ce60286910109029e0f984ad144d00fe149850f192e0a440fb82930a1e0a6c05386a3007d0a460fb82930a1e0a6c14880a7191e0ae401f429385220a4c6688cb08527004c14882bd05260a4405383a919a2373c5cc42bd8d4601c215cc6a328010aae1d489fa852707dc39b8735000a0a4a14dc0052ba10a460fb80550a121dc400284a9244e3cdc35893310b7611b424791f71d3d07de83f8cd103ee144c14d8cdb0e6a1c1414880a726550a6e284945f043a07dc289915d1765021687887810d62042c9b2808483ef0a4405383a903ee2e5c2618caa83ef0a44053850907521474627829b2cb2330c0fb429b8522334405383a91732130c658429199a2142414d851319720a44659429b99a214241d48bb3133e5a1c07a821d28be566434342918d4a30145a2428b84462d020fbc1f728bd029e148828b0d22029a148c29100a90a4e650850f18fd029e19a829305160a6c15582b9014e2b2215cc2ab0ad2029c64f42ab958e2afa14dc2930516143c14d8569190215a40538cca85372b0c0538ae085271424148936500a90a4614585e900250a2e145944b0a124d94021428b8a1255ac02142898c6649c4a82428785d23bea141d19117dd09fe57d84c1160109be0a885df1ba2216c3568af50eb21a62125c2bd031e55b211cc313219e387a11ac7110bc508961b683b0842b171ca9c82270cb239c2108c56f041b03ec0fec227064e1f4429f881c83f314ccaff41f7843a27ea0f6ce93006d078e444888b112e22a48c141e1a80a387a046c08d215507763748ee4822f24c408b41ad815a06b20ebc6ff1fe5069e3bc81a683ab159c95a41a5834a41aa0e9ce6909b9072e73485d6811b1b0404640538086014a0dccf7d288d06d602484d68367588c8d441b18ef250320d7c56f25fd06b605785e6835314247b641a781323dea0cec0fb096e05148e683d30c6106360f4925a831715b414c829b2aed0616183900683073cc40af417f995e2ed2020c87d112e01020bec6bf2bd6080c13988c882db079461e41598692169a043c6bf0e26003c043414f8d5a43dc0668a52820b28d495281052af630e2082c7370e72) (ReplayFast.packedGroup 6 0x333c5c387030e3223ac40b82a106ce335491f827b0ba6092431481ed0616087417b832101620c4488242a19492333c3818b870e3223ac56982a12b423f94b4188cf198a23743b88b7e854329246678703170e1c6447588170492087419382a101ea566464043818e3223ac40b9191154a0a845e9437b8ee21bf4124937d0dea1bb42ea8f372c1e4b0a1bcd3590da90d3629a850480bf0e2c02f8958868b0f24310434386ca4fba153ce8901110a9629c8fb8854303ec27a832684b74a9c1834255882203f2126c15f0c0206ea11fc7130e1e33d438086ed0dca1bc43778bc5197a090c189823f067a02248c489e71e7a3c4c01e89c5049e5adc7129313015602bc3b5802d00625a145ff8cf71456048420583331e523fbc2e58edb2046208c27f8342847f0da4387871319ea2f1465e81bb19ae1cdc25e8a17011e33c211dc0fb0aee41245b893a711090866400843901f9085e2c596930ed506ee372859d000a1dcc37281bb098248ec0e2cbbb19ba32cc5ad8513174d06ee0dd87130e1e33d43b986e5178a2d94abe881b116e3d1c3468cf083771c4c387870119ea2d945e28cbd19ee090cabe824d0e6a172c40d88151182545c25a84ff19361894b2c865f1da1063e9d98320830f33641218bac82f333d45d5817f0aea05e20c1c4fd064d05e60448ba082ef1dcc8528c5f016105cead58f8b06c64ce20b0c0ab071205344b440b987161dac06b814a80c305840af80190699017e1c5836b0ee631c413c8f8d1e8601dc1ae81bd0691017632c88bc80b70d243af81c480b3063c0c3817300b223aca138a6900b6080c4b981791341016e4e3805f030e26840b9879500b223ac38387191046096cae0405980b2087402d805d0102063a02ec059043a017441581731fa625e43838719249a085a02cc0b900c2016c40b818f02e6016461e8335043102e6030818f00b6205c61d80b880c320ac40b8fd302ed016e030805b12e608ac530405b80c2202c02d805f03060a943538a6080c3202c0c785d326fa08740304183902e06ea0bbd4fd12f102e60b98075043101860c3805b00be522c4b9405d90563f4c4e38177102e061c0c1821d064e03d419086e10172202c02d805f1fd208ec02e948b12d5017644b880b00ba018402d805f0a9e1cfc2b482a5123508ee27884c90de613ccaad818f0d5a1bfc02c8367282e08cc070823b15ee1d6432a423b8dfe012cac58abd01a2388421b8c1483db1ab42278a330d2d060e0c18313031e09240b980751329060e05c818702e605dc40b83970e2a0c8c07a81ec8173061c0bb88f5108e205c0c7805904f2177c05c818f06ca0ebc0c3823b04f20874193832101ea0c449a4930d18ae0dc41ce81c72336060a11dc249043a0c9c07a81d282ef20ac0c78059047605dc7e989b3047e05b4508423f80ea05ca0bbc23b112e05cc02e806125fa05dc11f8075147508fe0c783af105605cc10bc075042d05de11d818f0ba601640b681768477095411d821d054208fc10e880b030e016c02f948a8543202c0c3805b00be522c4b242559016061c02d8a6104aa0a9c4b2425594c2202c02d805f1ec608fe030805d112e4bf44b5882b0fb6063c02d8fd3255a257c39e891a847709240c741bba9fa25720c7c173030e0e5c009418782e627940c78173030e4c7c5c38718830f27940c381ba843353f44ca42179fa626fa0ddc173031f1304530418791d6205c3ed89a1030e55f44b9418780ba016ca7e8e1f043a03d40f28e9312aa4ab450c417790563f4c40b89790a8653f20b9c38113ca05dc0b9897282ef088c17f818f00ba016c02f82a1101a204488387df02ee4ab40bc8327132208644c041798626016c02f82ff044615fa0b9ca77030e01840dd876f02e605e410b893f128a24ec83b88cb113a20cc7e990a91249085e53b817902e606ec1c08217146e27640bb81cd0fba1f7c88388451316387c1ce80f506e214c4a5895f32c6a42d49254217870227940b98a7714a215a402e806102ee07343ec87df222621144c4854c82f305e40b981bb0702085c5038c8b13a60e0c44a8176842f017402d92ad042e1f744c591070b29085e02e806100b60eb20bcc173008606ec0c3805d00c224fc49a873725fa226444d9107042e23820b9c1bb030e05e40b9823b127e159c49a423b8ad215bc503417380b229dc38781790a523cbc2b9876f03761bec0c381731d5624942b489bc82e729dc0c3838100ba01847e983a3106203d444d90510966154449f89d902e620a44c5417994ee1dbc38781bb0df6016402e8061119608ec29493291e5e15cc0bc889d0a9a26f410c83a282f3232c11d8a770ede1bec99481870fc220cc7e9805d00b6249410c817884770174030823b0fba1f648839113047e06ec0c3893f140e03ec70f898a8477061c11d8954847f4bf42a784bd140108ee50c805d00b64ab210cc0f52a2506ee0dd8a770702017402d821904761dbc11f89ab06ca4d644e992ad01f64d3a11fc219047e232c53b876f047606ec37d8177039a1f743f087df220e22bc4228e1f0b2a0e7407a8371296215ccb13850926aa4ca44d9423f94ee1dbc002823b043206ec02e805b17de0d9411f881d0fbe4ab49ac8c8a847f001470f85952ad2322a11dca770ede06ec37d88cb265225e210cc18714ee1dbc0dd89250df6232c99441bb8376))))) (q (q (q (ReplayFast.packedGroup 6 0x843b386bf1992071c1b483a91bde1c54707818726ba29ac4cf8ac5211614ec7b78ae102d23cd20f8c77301f21c4c260801100421d9c35f8cc9038e228c3b9801121b60da438a908b24e21ad4981841c838f0ea4ab88187a342147457c415d837e385c09b411d927a429438984ad07be040e2c48e6e80334e6c22d401182060014260811d00224f1c0ae83690b1a162c3b986b526b24feca1d8baf1d0e1c6c4758817003208748db82cb00f63a0487c415d8206001426081c480334644a668b6c802b3a043b340118ee6004408e80150ed20e3c1dc4015935a004608e80110ee6167450a86e90dca2cdc2ae8769292a3a04181937f0e3e4b6a008c011023a13040818bf307520014ab880190aba050c2ad844302ba1adc00a90a5173600fc38b930f11d6518432e84a71056231418c8aef0d0505762608103000a04745f983a90ee61dac86193c7007e0dc456c871728c2438c2534015800a040c26083a9023a2fccab880190ee600540c34019898a010ca034015823a0e3c2ae936b02ba00b400c81032ae21304002811d00da2fcc1d480150881061e45187690d9a1bbc10b411d8206001426081c502060d8c1c58ef509824f1c0dd95ab0b1a162c2b987730ece0aac0028e87278a3ebc9f781c703e204d4097811d075200fc0bb935505e60e640218feb21e6061a155c1bb1241040e08180050e2a0aac29d86fd0ee616741a786b1149243545c380b7012d0aae00281030dfa1dcc358909907b6194c21582ab0cd611240478097807e025c22095d313861112224c77321a90aae21583db0ee61bf4358909921aa0aaa222c03f17361c5c4758817088a2aa43528a7c888b0c54aca803f08922a0c540949f150d0aae0818653000a1bf42ce87150d120aaa220c03f00864682155c03f0556025e39c873517b24d7c04b442b88560922217c61b0cee1c4c7bb442b800a040c3b986fd0d6242641ed821d20fe194c215871d11d6205ca7e8a9e88570f6c32980050206087483f871d11d6205c077942e87b7001408187152bfa2e1c358929d07b510a697583c087b71bf42ce86b1000a040c3098dc3043a0aae155831fa99a4942155c0430555040ea0584c50dfa59641bb95bb152e3fa49b281330262040c76c83db071e37f47718761063d0f6e7f4808f098a00143b982170776546caab83da88471c2499b441f949a43b220ec53b27cd1056b5e876488230ddc29d440f81f60782205d57d26ea46f21fcc73725310fde1b3865487db08ac18243e9a2361b84894424584861c2418994fd10362054460882104890f9e20c80fc809b0134ac243e1898e48e21d7c3af10010f6e358846c87b3174c37c8c65099d0f560af952900c10f4e37e920c80b3016453243d180b21dea1e7c05918cd0f3602c85cc87970164b7d43c780b245521dec05913a9024e02c80928767161c11743af8266244a1d6c56922fa444c0a28c6b26150b6678982d88747088ca9243998ce60a9433a4389887e1d144f643058d4e1b7a153c70f203216242de872b27f10a862ca80fb28f508b66f3901a840b08146658ba9045a307c19d8a85054e333a116c22d19022ea41898205199600d41508537198a328c9d480fb15a60c145a6838927d2333c1b9860f04f62faa1c4c65f043d0c166408ba9198a328c9d480fb06090a865d4820519961dbc37d900b028e194c667870b048617c45a686b323d64ca45698beb01f60dcc11c422d975208146658a450ede1c3c37d8035081a255c2988c1f2c16051c3298ccf1d121c2c12185f1169a1acc6518a8f07e63f7c2888cc526522fac1b982391fa203d480490512ab63adc264822c840b1dbc38786fb006a0a8464083e3040a1cfc46e8043164a17cc5a68beb0456180c32993f8840b0e241cc8cc5006a0a8464083e3072e17943b7870f0df610345d48f0f0ca619d4106955915a6334c35685f30d7e08142f64399806a19941508c81006a0f8c1cc8b49169a2c941068ad287330f8c36b873b09c50e261c482a1006a32045a683e30cca28b445d881f2c510e2615080351902307c1f18fb917521424189822709d20c165928ad2854314c452285e5006a10347dc900b0ca62ea433a955919a6488c35686bf234a0a0436188c8806b0a8466b80fd006a467c29981f9199e332c2e3822700e60c146408ba90712285a182c03503f2332c8cf8ccf0b8e14cc113807317522d2c50b4035806a5804665411fa116047a01ac76f006a334c7f283050a5a44ec8058ccf0746194c5f58d9113d6512a182c03519a61a8c7f280430a72402c3298cfa806b0e64667830517d614e42e3900b0ca6243c40d88151182208401a8ba887470c542e3890f19462054384878b071312cc7a843058732333c2e3876f0df60e24296822700e624cc6e8836528960c145a640738e7601ca1ccc76f0cda3d821c4cca31752320466293a901f627ac56942a1854203f41c483630982332c3b9834f21122a545698cc5235a32021c4c4c11752332c1a78b8715a60e64662838906f50e668d69687133e5474640438999462fac10e9191103e23d498f871b0a1e3204254922e85430a84185438381f64f2a150c2a117d603f418a8a49199e2e1c3818ea90e3203d44758817232208741248e9319a632045a5947285430a841858a4502da004a150c2a1061701d466542a18dfa1ac407e8a451492) (q (ReplayFast.packedGroup 6 0x196411385c70dda047c25a9559048a326435b87f2823f1c3c65e4117942e1cec10a40e38e1e2f1206dc70f2bf9025e13e8b0e811f2ffca1c8aea80b7181c1e9401f9e0a4ee2008c01f011e007c02d937d003e1744008834f01b6016c1bb80e307521ac438a809706f650c2081d1ad16cd016e06d801f069e016c37e81030f02013427580848207450406d801f0d62016c37e80111d7208c402594b881c7036c00f834f00b61bf4008877306c60e2cad591e103721d9a06dc0db003e5a5c33e838b00b600443b9811f1f15036e00f8249003e174c04380ef043a2e6c8bc818e80df321c685406da5ee3ae44f4829e80b7016c00f86b10e261bb438a860b0bd219da030c71711d6205c0c7405b803e018412492f700b6048403686ef00de036c2768dd90271036e00f871300c2092410e80e30022410c2d3875f0dda450407787010a121c5c4758817050623c4460889710fa01bc97b805b22ce1b1c35b86ab09a6110cb4b86ef0dfa179438a810304b604cc08b80d5009600cc94484f103f610bc206803520ee32dc09d94bd1d464bf406d8045079a0d141e841179b6a420c0e5853a82070eec078c0d301cf032c236406f803e0184124801101c6410c97585a680b7007c03080110492038c82185a725d6018400f801101c6092482185a723de039c04c86ed01de1d743af806d25ee058cb4b83bb00b604b4092806e81df194cb0f406f8dde13bc35586ed0e260924269844325ee058c10e8f130e021c54037840d006a2d64643907f0e2e23644758817112e0a0c83b8aca80df47bc3558c3f085e01ba073c75f003e1dcc21440e380da007c03086f10ee60d8c1c5904504924bdc5c1824c80db0d3c00f4061807e1c04030806d01c64c12030c03f07521bb400f806126fa03d4b2b40e3807e1bb400f86a128f20c7a036c0111fc9018637784f10085007e0088773003e0dac260806100da02ac056838f03b605845f680e30dca1c4ca1d91f50d420ea401f86cd01de1dac07a81bd0325038e260801f00da076c3b98161071e02e40088bed06d602b404c809f00c239bc0de819301ea038c8fa83a9007e55c407740e3803e01b40ed836b0132027c0568e6f037a064c07a84c10ee605849e380610dfe2ebc073871a817338b449381bd0dca1da2036c01f03ce007c008836b00c201b405c827b27c2038c0c9913f01e255542608cc900860ea4ab8940681c7007c07a81090022018403680b90982010c66483a92ae222cc07140efa3424ebcaa740e3808655c49d040b980c2007c1b580110ee647d435690ff0dca59ac03881eb220201e40cc80e31f16266a038c77306921e3c739406d803e079c036801f0ee601c40ff8e8700f61b94493407b8ed2125c3b3406d803e079c00f808300d901c61b5806525e501b600f838b00222cc2030c01f06d600443b98e1b03de018403680711eb2161c743814b145e0f02038c01f1c36018428285ab00da00443b981ef0172020c9f1406d83de386c3b98099015a0e3c17d9261069a040c37296f280c3007c70d801100e201841c6838b07be31cc7ac80792525018638a801f00e201b41b580110ee61d9c3b58ab721661bc4a1d85870ce617a407c840900c2026c171811714e631ca030cab71c360f7c030830880e31dcc1c791ef05f501b63b981ef06d601ec70d83df1eb2161c3b180b100c301e40d8401f89821dcc008801f00c201b40af869f176e1c5403891332b321c6407a80e7a99623aa038c0e702be130403880ef242a3102073c06d0e2a1dcc008801f00c2057c34f913309820da49ac807101cd057e2f4801e80db0ea400f84c100da00fc0e2406d807e01b4ab880ef8022007c20680350e6e13049e38021260901b63b9803f07520da403640e78982039a030c0ef07160d8c00f8011034e47840e3806102be00b414285e923f1071e07781a723c20e2c1b187731705071619680e6834f03bc260838b2d5219f40e240ef8ee60d8c1c593ef075200fc036c4c126b2039a00fc4c100da0da43b99359008e01b43b9836926b2130400f871501e6039e57080ef192101ee174939e80db130407c8715180e2d6c1898edf1965007e00f807b214a004407386bf00da0d8c1c588e5221616241ea406d8022130407386bf19920ea400f95710d6e01ec03681a703e2071c6e78b6c83e30ea46e78bc0838f0ea4134931b0da200fc98741a78e2a373c13f406d80da004426086d5023a48ba073c4c1003e1c4c6f780110ee6430c3b38371071648849e38c63047a0ea401f80e724561c5c62588e881cf00fc1d48bed278e55c4987401f80f624f485280110ee60da40c384c101ce0de486185730b12007c05886b5023a37aa00fc4c117da007c399892d139228f44a4803f0da5039e1b480110ee613041bc80e6830f24f4852838b11ca5aa40d3927681cf130400886bf19920ea407389970e66373a073c36900f624f4389877301ce040c1e08763232e3a02081ce870606040a03dd0a51bde03e400884c1004207c41b8838b071e2fb40e3836905560ea410b81870d921a8439980b11d0e4dfc03d915685571abc2b842178ee6430c260836900222fb438980f90e2a0ea40c3935d14d61c1c1898ac50e3623a44108333047a48820e3c011098207c41c58bed004237bc07c8c63038d07c60f88713002237bc42f81730ee603e438984c10022) (ReplayFast.packedGroup 6 0x1abc61d8279040601548e482c927aa19cc89a806f867a3fd4722800105ae08048e2405586ce018c03b807d076e05440a6815a808301040b1801f0d5a11540a98055029e01bc34b869b0de61bd43738067182225fa037c58b0b1a1b1c0588f7900ca302202aca150b9e295c0a78348808301540f2804080db2f545c6871911d6205c141851923222f6a020c075002230b403a806d008223ac83e8bba8083036c02a804700ea01b4021801100de210c476907d00824d1a037c0750086031c03740db80aa011c03a806d0022010c38e88eb11ea211c0378c2d018f031c020c0411749031e40b907a80df205c03a8c0f20f62e2a036c04700ea2eba02ac715002200dc0b18249003e1bf42e9806c808f004402a804700de1dc40b182251ee247ac38a818d0ce24272037c77102c600447b891eb0e2a0634079404780aa011c037800517522d34111968680df001401a840d02c6004432980c70cc2332c667806f201d011e39b8163000a007c02380db0ace038c37e85d300da0922071c0e3263e004403a8bf516b62eeca008c2d2346069cb4340e381b600440b18653201e038c6188075235652245ad9401185a06c498e40e382c6001400f86fd0ba601b492640db8022303c5ed8b91143a2ce2023c73702c6015403780db0ace01d402a816300de036c3b8801f0f220d9c9e380470d42588c0938cb30dd61b9c99f910503d203d4331819900f20d22023c055263a4c145148509008e07a44c140db80ea3242037c6fd0d56049a02ac335000a015403740618e2a4c9202ac1630ee22974008806106de036c00f87910ba61ab44ed8005263e038c3b485730b1201541ef871b11d603bc0c78ba881df015438d88eb112e2374356918103aa558463b40e382c61dc452e801100c20dbc00f8791194a276c1c9834b01620f7c2d3876325dd036e00880610ee229741b78005003e0924606948322bd01860308335000a01be36a91e680c301845c3816304920874b4340618022058c7b88249043a018440f88f5284e2efa030d69723220c9c0b693b8803f04f408f80db0ee21c0437686e501c6321409d801f1ba201bc7218b8700c101be284948714124df48fb8c0c803f007c09d813d0d5a036c071811f0e261bb40778509290e4df40378c0c81df036c002811f01c604ec09e80ef1c865332077ca9303ae51f200fc0db027604f44ed80e3023e1dc400287010dda47ac0b6824901de087431c83812d0e521c2b3801f28f904ee37280db027a038c008867b023e1dc4002870102be0a34493813b066a45cc5f6814b0a1e06e460e8b75081e2ac20dcc50f066a40f48bd930511d22a6c55386a9104239943ff826d2b81052e19a8b99182e052c564415f8dca036c09e80e30022047c3b880050e261c0403a815f193e2d045cc9235182e1cdc0dc8ac901f646ac4cf41b99ba207a45f09227008e4c140d8d4cd034f0a54732415f8dca036c0028771023e04f407180750a1e270c0af873717da3744568415f81c601d45dd80e3023e143c37280db027a1c0438980050ee201d40af903d11ea211c474882111d620aca6681b11ba2069c08a837322322d5a0d8c11f01c6143c06d870f000a01d48b99324834f2fa42b38c6f2639057e28780110ee2001458b8c1d16ea0c4c0f080fb156207a49138edf01f1052e5f080fb224d038e071813d01b61bb4998814b2c3e4df460691f723aa38543ae938e8297038c09e87130e1e516209ec70f02c61c4c67a814b02be036c00295bf26e2047c3b887010dca069c49386b52652290491f94f301f604f4a408bc116e21a8ca47413d977a32d409e8ccc834f1c3c38980db000a058c9b8814b19ea057cadf8cf1178a32f44d38b6482c70044009414b81b60014387871319ea56fc67b85cb0e1e036c002871319ea4dc45e29517102a052cabe8b6482971dc48f5823e823f1c3c08f8c9a824f0d9c91f411f8022047c00986ed01de390cb438b90823f036c002870f0e26047c67a93711726045c649411f8022004c06d87710dda1b944ed8075190a047c28480471282489c257878f03d20d24058938f04e6049a08fc01100ea004c5c58c0f0e021c6ca6693af11d623d44158847023e2f5c09d90ca823f381c1b981151582090459a40db823e052c03a8c91023e004400980db02961c0438d88eb102e2e4472194fc82c312d4659414b823e01d4008801301b61c04356814b096e058438d88eb11e6225c4558cdd274a32ca0b0c04301b6047c03a814b096e004400986ad0e021bb438d88eb11e6205c43e88971156139407d8161031e4e945cf414b8022004c356814b0dda058c5d4898d031f205ca3c94fc82c70044009814b19950586387811f0022004c35687130dda1b9437896972512184433b861b043a0cf4000828313fa37448828cd50ea229d209dc6ed0de204ea0afc5c70b9633ba0a5c6ed0dde1fcc3ae934482774c343af9316823f1c3c64d80e30e1e1c4c67a80db00861c046748bc5197a0c4c25a811f027633dc39a85cb10f21b8c441881f09ca55f49b981e516c904ee3878cbd178a29e43898cf50de21834044833d208a0d8c02f81bb0286335c5b291c328ae55f208fc70f178a1c4c67a8cbd19d21c045ff823b15d6047c3068089069e0cf208fc739096a0c4c67b82fd1485038e071870f19e1038e071870f0e2633d408b93710db2))) (q (ReplayFast.packedGroup 6 0xdfa001c0030013005c033802900c644dc9ed40038012000c11e80b30ca61b9c3a489e7209a1a640a8815f05f21bf437d86ff197a301c64d8cf7044e1c3418984b50e6a172413287fb0fd9000e00180b300121bf41cc40038e9202e407380b900e2016406b874b01661d0c1df80090c2a000c954846f080234f46c48d8d1b16031477940038e961d0c1df86e70dca04fc21a86490ec634f46c68d8b1a46000c6c940b980e21d2c059874300b20efc00486fd0dce1b9437d80d3086e4a1c91e813e80b302cc2f480b3074a002403886fb0dfe01642198633086a57f46d58dbb1b420304b3a879b01710166004812723de0a340cd80b3074a1854038840d023e016421b8dab1a8a36c48e380bd1de6343423c845f1b6d0166206874b0e8610e4973812d00b2350c6b38d9f1a3a04ec693405980b234fc6a0813d8182029202cc0591a3634946b28d9d02770cbc1234059818a11cc09d80591de6358a09dcef31b35016623980c505ba01641e3879710ba4582093c6ff008e04ec37e86fb024e33c209dc0b3074a002437287430c661d9a093c0b30dfa1b9c37286fb0ca2049c55d830322d5049e05983a50012194c37286ff00861bf43a186fb2d9201ec81d813d19f21b7a08fc6fb0dfe57f206bc6e50e86047a059c0b305ca1bec37e874b0e9200dc91683c2817335146dd8dc503420f2a059c40d01721b947c8800900e202cc37d833d0f2502ce37f8043008e4ac437d86530dfa1bac3a587430e92087415a82331e62049c1468673061a4694059903b01ae437409d835921020cf40ae413b8dfa1bec73c87410dbe207c8c88bf681af1bf479886fb0276035c19e8d9282771bec19e8d8c81af035c2cd813a81af11d437f8c8b01ae04ee8e38cfe81af068c06b83cf11f2340416b8d0281af1bfc0b380fb1c2e344c68a8aad12ea1e5a05cc2e90dca1b9c8e0807100121bf437d86730c920cf4a1640718dca1d0c03891b3015e06a2038c1e707560ed420686fd0dd61d2c3a186ff0e9201c46a882b504663cc40fb8e171a0e0a344a782f511f205bc699407183ea0ed400480151b1e10d421b8d891b16363423980c104ae3bcc31f8000802b1bf437d86ff2676089c5d78cb4801302e400480d3087500260048015029e054405c86e70dca04ec056814b01ae05242fa8070827704ec37387492a5e3a1c0cd83970dca1d0c74094db0ed2368c12881bd0382054a00ac14f02a202e420686e70dca1d2c3a18009027636cc14681571d0e00540ef86150c9a2c244f3803103f635cc74087690b1a368c0de845b1a6e36e4135880714b1055e0a8813b060202e40ab82510d92547a0abc15102760c0405c8db30dce1b943a186fb0c9a35ac67a861f219201ec7c88de31b921d8c0bf81ad24d9002605c86fd0df644cca8f86c901721bec37e91330dca1b9c326814f02a2002437f8c9b081a1bac3a587431d0e46644f38e811e121da42c6803517fe06744ff815a81971b943a1811f061902e63738749017254bc0ab91c11ebe02c406587490365055e2f4874901721bf437d81570ae244ca0afc1510df61bf46784157817205440ab8397081a1bf437586fb0dfe04ec0af8cb5192636546d683a5076a00ec6d1930d1a8e068411d81d082bf054405c86e70e9254bc37e874b0df61bfc65e95fd1936301c1138d951b820c4c6ac8325076a04cc8d3966e82af1bec67441518dfe011a078c1691a6d02e637f804701e202e43728156817303c40a880090602103437286eb0e961d0c37d86ff0162077c00a8c9b1d0239bc784858d17fe00d40ce80b902b71bec57541539a5a34dc6b587af05ba597a00ac6e50e86266400a40098dfa1b9c37286fb23de480c184813b001244ca0a8c0d301961d2423640f18e9203c40a7cf5f23821b943a180b1023f0b9c5bd40d7815a027405786e70e92035c08f414b8dce1d24b4441498dd2115c2ad413d8dfa4fd4743823282771bf437d8bce824f1bf4834411f9d7e1a5a081c61503e503e6b43951d133d038633b80e0816f1abc0be406d992e179403680f9008619941f1820d15cd01b6023806d19ce325c0238ae91976089c0c1406d854a325c036804719ed01b6573806d0ca6402c28485e5016e03e41f193f7178102de705806d80da1794023903b00da1cec2f2928f267a33942fc81cd1082229c1ce8371197252c4285943280db010c036881b103e22dc3a086d70bf901b603680fb153901b61138326808f011c0b1406186ca22d44b8404780c2011c08f8041016e092410e806d024e2fbca6681031519049e023811f016e01b4124821d299a0c549df947480db092410e806c816f174c355860b0ca65a5c2e9804126fa30f410e811f17361c6447588170dfa007c97b8321016e0c441ec411f803e01840b186bf22d240c4077c14913dd0186023804100860cd45d7806081c7019c034929e81b70c6cb01407f80fe1ab40a6815102aa01941b3958b24b211ac714895b069225841c88a750dea1a52063c6ad02a201941b3826f05020d5c50f80328083011c020807706ce058c0088715006e0c1c37e96972512186c17b873d22ea031c0a8814d01b609bc8e98b2a81b71aac16f8b3f00fe569c92c844f036651da063c1630e7a004438a803706ce031c1948b3e818f004438a803702c601f62e990eb26f901de1b381630cf6059c0088715051a) (q (ReplayFast.packedGroup 6 0x58c29786ad09da1bbc37b87910092261c0d983930ece1da43498ffb06c1012627684c90de613cc356962300920bac57b86bf1a1502f600185272d660cb46428771181a0d940da4089817a596401a873715ba030c35696230a5e56640b2922301ea0d8c1b2804f0d7e02240608bbc811333d4306833d0111030eb2c8add017a00d439b852f2b3213b4878808501ea1bdc5de80dd01832f1caee40bdacb21794297959909da43c437786f30dee037405c8173006d02e619680e3007502260448bc481675a5c512401382c6004c3588715014b10bc0e54085980a0212049c8b9090e56a203bc0fd21f643041d74039962a2ca2009c075002230b45dd8011002619ec07e80170e0e059c052803900ee0dcc343871b1cca27dca5988eb11d223d40cf882b1042211c1a395c10736037c168820104da030c40188051bb645943e481a50236024c1f8888c80ef00e4008801717ea01dc5ad4039802200e2052c011002e1a440234057802e2eea020c25d207100d610280a519ae2ea402b80350082199c07c40a58616335a02cc3e301f9015e1028ba900ae2b4c66b8059002d025e0018eaa80e3007c6e6405780ae01c466b8335199501c602b8cd717522b4c02ccb87062603e41c18c8080af3ee429b805700b2328c5d4893915a501666e98c8080af374c02182a501fa2b3c5d18c8b05423272028c5e1005a0a0418d80db07fe5352027c5e1005a006caf48af706dd00ee29592230bc200b400d86ad0ee22504053878f0692025c05840178076185438a8673066a32cc023803b002e267c07a9599008e1c5401d8017133e03d4aad861501fa101c1f9833d207100ee00986ad0076194c0098571226900ee19a8ceb00261ab44cf80f50e2a011c38995990cf2282a01cc7150171005e30a9134802b125492f4009992203ec57040038072005400480030dfa1bec13182591ace35ac33c840d1ad618546b196750f2e1e7c4298877070a35943198edd1add000e027874900061d2c37e8015002e08cc90c81fb0072002437d8d7d1ae235746ba968f04ba361433c8d790c2a000c01d8051014a35ea028c40d05ae1bf4119828d1e62185400186fb0c66361c23b80570f2e1ffc3f78975237e3bac0cd837d024235dc19e8d21074e067c69c404f8012000c37e804f0466475414680591afa34140288d7880b3013c37e8233051a475400a800904b2359c6808d6300a310848e3404f802a005a01cc01500061bf437d8673226601c46c2401580061bf437d80150ce644cc1298d85017a000c37e874b0e92082406040158dfa02cc02882330072005430a800900b218d4065804f1b5d032e00180092d1e1854065825f1ab5032e23b825f1aaa3bcc6a940b38072005431d825f01ae3562028c03900a2097c06b8d5480a3005400480510c6a01666de86b880a3185400486fd0dce1b9437d86470cf210e4027847300060024b47861500a23bcc6c4405180061d2c3a186fb0e920cf40a093f2809f000cb478dbf2a7e36a201cc0030012185400a8d850c7635ec6be813d1af1005600186fd0e961d24065800304c6013a004c0150012000c01c804f84c2353201cc2630029005e00180170006272a00bc25f04ae357200ac0150006005c01c8437009d00e600b96810006013a00bc01500121bf437d94f11ab1005600b86150012000c00a8051081a00e46a68d591aaa01646a983c901661e5c42983fb0902356c31a82591a9102ce00191bb1a9900e600a80030072097c6bd4039802e005402880b3000610f401c825f1af100e601c840d0c2a000c1e4825f04ae35d46ae86351b0e12041fd885d0f3e0ff469c812f1a2e4d9c8e585b109ee360a059c00304be35fa028c0150dfa1bec02886791b81014607e84250832369a00ac009002a1bf437d84330cf100566ac8dc100a212a400a4051816603f200bc0090006005c02840bd84be356205cc28d006d005e37e86fb0ce5002600186fd0e961d24065800904ba000c1318d5c8013005c00186fd0e961d0c3a480b908663614004883b262201c612c8d6a80131bf41198017017210cc21880090dfa01c44f18f8480e31d2c0018749160e10cc2188dc1239659dc07a8d85017e01c43408167017a34b409c84f901a2371c82381b702ee15e205ec12926f603c46a3407181b201c469640b9817202f206bc0030dfa1d2c3a480cb8412279c060d219046502f605e80c11e2635aa060c00304b2361205ec6e70dca547c914864c8173005c37e86fb086e19cc05c86fd04664fd400480030e961d2405e80c10412279c90c40c1822204e406886e70dca1bec328833d03be45aa05ec6fd1e6208cc00186ff017902e637e82331e62000c37f80b9017b4bb470b820b143502e637d86fd001208cc001874b0e861d2405c8d0f1a2e0cf409483c104b2050468940b98df6002400b84370dfe01c46948d250272472c69585b12bf901c637e8f310252000c3a587430df60cf40df83c0802f03f4b4080170dfa121c4f184028013362400186fd0df635d40048d950cf219cc21986151b1601c412c800080e3000c6ba80bf18b654fc6cc40098006098c6ba40038172000c05e96810df61bfc07e80b300e214ec73d80d30012047406540bd800602e4860874908c902e600180fd2d02005a059c42d084a36b2038cdab084e370202cc03b0072354a00bc3390836) (ReplayFast.packedGroup 6 0x27c069837481d305340748a1a823b0dac08e40a98a1a02a208ac11527a655da08ac73f053a51c43ee87df220e2114193818b073d0396467874118ba21044198114812344ac01a404b80aa1e12015c07f0259007635a8090803340bc81485451e55005629b80192016012c2198a0f002a42c43878775046a46c4018802b003a4e54153802f0242043c09c89df2a46119a02bc0fb1671012e0c480198032402c7dc801501fa012c02b8fed2516275c820813e80af015c025877501ca04ec3b185be8277121c387950524ca049c2c4802b07220f7a072c04b21624af407e801901ca279c09f40e581fa012c80590b1257a0064072813b25ba194c7dc80150eea04fc74491a5028e44c45b0955915fd04ee96e80190e1e04ec0668b23029605040a2828f1f4610647d241459fee10647ce4141884a104c7ce828f1f5504ee96e813b084a104c9318faa82772d3c20c8fa30532392a072c02922b604fa02bc04b01fa006480590b1002a1c3c80c80d1276e16c4774950513ae3b0409f404ba01642c438782a718c2283c10c858702a2049c820802b005e3fb4072812107224d5a00cc015046600640a782188033402c00a8233228200643048eb1164616242c38005095a52e40a281588033005411981f90eea051c002870f009604ec5478219019a4cc412584f313d100563ba814100ae00540a08537201605247f69505228a00644f1815102a65b24254867482a70524a8281410032278c00290bf25a500660a495050b0e0504002870f0eea1acc69880a1055e169c00c4149802a00143ba81490ec6054c35980a102ae5a5c2568ffc82af122c3878019803211aa0a9c149002a162429b900b02824fd40a98675095a45aa0a9c4a90029052629b81490eea16fa0a4c537002a122c0a08775203216c406892d116464fd40a38228802b052429b81412016053c4f18151002a54120a8c77505a5053e3ba814703f22a3a0a4c5370431050629b81410292034c0678a048293050414385371f720c320a0c70f133a05041608149029614dc797414b800a16241d94149828212b4b084145816234bc58941418a6e2674002870f164616242c38145013608bc4ff899d000a1c3c59185890b0e051404d822f0eea05240a080fd236e1d343ba82350952342a0a4c36524b9051662c80b1019a28120a0c99d0e1e10345918587024e402c7dc88e3027f2a6457e40e5aa0a161c54782890c76077407240e18022038209ec0050069000e0018a1e8033000c00c404d8006013209dc0032b09031e00180c6825b000c13741298006089201ec0030079049e0018f9e823f000c609411d800647d2012c0030049046e001934c8227000c6544111800617ca085c0030b3903fe001883e81f3000c6e840f1800645d2073c00321dd038e00188fc81bf000c46840dd800618aa06cc003247d035e00190708197000ca1240c38006249a05ec00321cd02e600194168143000c994409f80063882048c0031fe5023e00190d48113000ca0c407580064f4202bc003057d012600190d6807f000c107402180061d3a00bc0030df1004600180110a5a3d4426386f70de61bbc25996a501ea417c01a8b9501121dbc89d82d52b3612ac74484390042128c01f851b00921ab48fa80172652517410e8e6b088603042b994b106e2015c5f788db028a2b6a02bc0350e6e15d465b8327102a208402b8bb91f2a2e6202bc5c72a2e2e7a024c76f1d2a4b9462288c2807f027c05080e31441008601a873701fe15940108a170a81005e008852d1f723d4437996a5172a08cc1b7956d290a0af46eb40118112566c0249659006a14bcacc84ed01ea12cc00886a10d621ad4356801715ba1cdc47d8741113e45f440f803f00ae0c9c089822b0bd6234c5a3405798ea2e0402b81130e1a2d1a02bc8fb18ea2e040898b630626253201fccef15c62fdc99a8b5c802f00d439b803e8023566407a80892b36012402b80171c9a4f3c0088b871d51005e04480572b36566402480f500ea0046008801680eb015cb2c8035170e03e40488b9e80af023c02b96592b36022456e9599021601d45ce84430a5e13b437784b301ea00d455d80b9017a0306a2d8548817b14bc27686ef0ae61dcc98182910ed102e6001803507420c9c40a91130a9215cc9fe408fab3656640858075173a110c024852f09da1bcc25980f50112596401a808526fa32f410e8aeb064e205488983ad20ee2fba02bc00300ea14bc27686f32b32042c044959b009259641b7874f011e2924042937d0c1a0cf48e980010b4e05e43ab8056811f00dc03ac0032c46146cacc80f50112566c0249659006a0c5c86b801715ba01d405c808f16e21c345f340b995421c34566408f828a023c5d08bb516f215d40e68174811f1c3488e8c1a80eb000cb2c80350092566c044959901ea588c28d831721ae005c03a8add0a5e13b42598737011e2dc4488948117fa171c13b95eb19e9023eb2c80350092566c044959901ea146c18b801700ea2b7429784ed09660c5439b911b06462054b2a85ef2d0a023a03acae3185e3b545fb401780ea005c9e38b6d175a2e642898f3881133aec37980b88093566c024403f80ea00fc1d480212341015e19e91250309012605e8089002201d40b186ad2c4601240b68056809302f404481630d5a588c024874700a2146a024c0bd0112)))) (q (q (ReplayFast.packedGroup 6 0xceafe815b02ae059425a85d30cf6179439f86a10aea00cc524937d03161c2401c80bb0a060fd402290ed224621ec24c91130a92110c34e91d508cd01162ba84b5011e229c43e8897209215240228447284607e2047c5a30b42031424e887110de213c43181f92dda011471140398aea12d40f1403382b605942ba95fd0ba61cfc350853b2c3e00e433b8205114a168424c821880570794b4b86a102ae05b40af81590ba63b3cb248123102a07548be869d04ce09dc98581430056076c0748032803b1dc4047811b0d620072063c0f902a502e69ef814a814701ec95f40198a42006204fd21904124c4a03fd0c10126119203ec1f503fd01be29081f7204d01a60c98e9680cf57740a7406383aa119202fd2f71dfd014e81580fd2065012639b813c806b01240b1828d00be05645f8814e80071d1400186ad02a500868a0812a801f000c1b380d904f6003c0aa80db004200ac01a81d100a601a40318ddf1079014e1b389611e7500d60aa836703ba076c3ad81c8805706d40e381da801f00d400f800306ce036413d805302d2061405c802b0eb21d6c2d3903105020c3c007402b86ce036413d85d3005644141ad835912c207b430880b100fe01e4063402b86ce036413d85d30c22019c1ab802a80cf0d9c06c827b0ba6184441c807c80a7019c0378737006a0d9c06c804300a61d0440f86f506225382033c7730171014e001836701b209ec0298443006a010c04f835b00ce1d6405c40678e6e019a04fc36701b2056c1b3803501b2010c39b88e11136050c8e1816480df000c01b4067a0620196009814f044e53d2029c36701b200d402187370451003e01a801f001e000c1b380d904f625840338eed0eda0e4c22780b100f2377c0ca400f80060d9c06c827b001e014c01b406387ee00cc3ad814880a7000c1b380d904f657ac35f8e19006a007caed8a49218100d6001836701b209ec02995eb0e26386435f80ef00060614009827b006a017c0ad822b07f2441ca7e814e80bf000c0a540538006052c1b380d900a6038400940538316000c13d80350d4e014c2b2815a80a7171c39b88fb029e03dc0b2403586ce570c0aa804703b6036c99981c71ba9000e025867b006a0e2c1c886b50106030c3aa805302aa0d541a98a1b00063d7c958806280a70d9c71686b5006a0e4c1c8805f00a6570c71480b080a7017c1b38083032e03d4716803503360e440f2801300961a8c39a80531bbd018e05a846880bf0d9c041819701460404083833f08964b4a02ac063294900d601a877301cd00d602a826704e200d415682a906ce0364b5381e50026012c04f801f0086017c35e876c80bf017c7168b2d1d69017e06782b2806b0154291803506ce066c13896a700ca017c15981b7013a4afa02fc05f1d690196291836701061ad413a96a71c5a49641ab8df70576000caae801e80bf0d9c0cd86b504e25a9c068805f00ca0dd202fc36706b61bc43b681d91cfd00d635a82712d4e0d9c0aa8e2d107238a4159803480ab286c35a836701b20d6437886f706ba05540a6818f03ca015419e922d1f5246cc06b9541044204da02ac0af05d24afc3b6404b83ca0a341b3816702ba1abc101804b04f2015489982d90ce64fd402f806e806b052401a81b5067d07760aa81dc840b444c781820484534254102422598ba056210bc3e90db24c820e0c01b005a043a00ec01d2266062c0098113030a171c59d814a832703f474c4113842e044c1d88188822703d4089877903de575c11285c0822703d4aeb807901ea07bc1b58193042e08bc114814302261fc43508e1b03821de408e41c18ae608c40e082b702ad08c60ae838702960e8c0ac4229845216ac507422f842e1fc40f7877906d60f041848113003e398a114d5d7221e08962318112842f03d451f420f83ea380a105d48f02b108160ad907702c9080602384ee83e707cc5df41ff83ee40fa0fdc489257d06ee36281d103765b8a0fcc40d07d503f620980fc83ef105c07e41f5883603f20f9c65f01f907c633280fc83d70fcc07e41e98a2203f20efc53d227d00d62ae803483bb157c01a41db8ac200d20ebc5630069075622a803483a3115c01a41c788b200d20e2c451006907062c080348377162c01a41b98aae00d20aac155006906d6265803481d3133401a406580ca03a204fc011013d06ce3368288830f1c2c88c411b830e046a0d2c4d1034906c600a89ea831f0d9c0c741a98e6e0a5a0d3cb8f01f9002e334800a8237003c08d416dad2e05b20d2c0050226010a007c6bf0e26003a002c1a5000a00d42b4815e825b004409641a582be15b40ad41a39eba1cac7b441a1807e08da0cfcf8505b5066e35a80d8831f0c7435d4115839a0452009c01319e10636009832a820b004c082418b802633d20c4c01326e5014e0098052830b004c5e3417f802644920bec013254905e600994f282ef004cacf4175802640ea0b9c013217505a60098a7882cb004c65e4163802630e20afc01315d505760098cf682b7004c674415980262ffa0abc0131935054e00983dd2b1233c20a8c01305f9053e0098bc48297004c5b2412b8d6204aa0a4cc790069011e26280348027004c023414596be0bfc619414185fe2dda09fc679011904ee6448ac280270044009412d8cee072a086cfe90069027e29186b506ca27fc13a810d1d6a) (q (ReplayFast.packedGroup 6 0x340018c0f08162ce43598313073a2064421821d104a27b40c38c94801b000c19d800c808301640fe40239c1239b200fc0030e1e06b4af9400d8006012c085804100e2278400a870f00a23ee400f8a85046600349ee8131036605c45c483bb1a6a292c0d680cb0c6a3f74ade8be529290036001810b003e2a14119804b00ca019c4f08fb90a120034011807d1f350036001804b021600545c480030216007c54282330096019c4f0800d149601f431d80579f3203f47cb401f8006012c032810b00ce01040388051151e01a407a80fb00ae49bc11190331f324bdc643801f1c8205bc79640698006012c547810b002a01440208fb900d204c46ec8083171205c2041c3bb2312292a034c00300962a3c034407d8082088c02b4065800612640328a8f02e101960018041093201940388bdb0e72042c59c89e10ca600540218a8507da3242032c04100e24ecc001806701f6042c0328fb90a124e4c1918059103a220c8248cb3150a0084358807bac3a05c2033c00300ca2784329804100e201447dc850900ce2aac5618315096a012c03d8ae1150a2a3c572870903d601f454582232b2a3e6440a82b90c0e221c21185030b9615d457381d509a501f600189e100a2194c033804b00f62b845428ae50eee0da40818a9e80f7000c0208ac3096a00540218fb90a12016449b90ed00da220445b8a2d023e2a2a033c05115950196001805100ca005456d406580060054020807117de322c0218fb90a1203ecb24881d1106139425a8cac80c706ecade405183ce014202fc40302e1014600182a500061ddc1b58051078a480c1d88b8901e21c3c093817080a3000c3bb80c280970a94001404993c2000a020cdd3000500ee6f280028073279c0248088806f032429081f720ad00d600189bb087d00ce128824f0156487a012c50b196d007e96a894f026d0076000804112fa599c03e4013800608cc7dc83071d6e2bf42708fd505163e3c1588e1c801f215405182c5257d00160018cdd16aa2ecc0a394130be1000e002816902b6004c007808b00050016001801303ca003c00885910026000c0078e69062e074c55c84ed0a1210440598eef00ee12640198443038a4d0c0b24003801e000c023955d0006001400986b1001e00e40bb815d0e6a011c27880f509da14ac007801100262834208400380061a840bb8013001e004405240038296007c0018025101e00d400780130d62004400e8eff02fe0084183821d034e0a8c643826708d61214af580b4806b003c0968012804b1cdc00180051199007e00f856502b6003c3488004803f056439b83150026003c88d951d18b9004e0078011004a062c01a804b004a003c008867101e6007c35a8e3b2072004c041836d0f961e0a009c165006e004c00f8025001e004433880f30d6a38ec81c805100764e240ae4051803a056c0be81e91ed604d4833403b82d200ec007403780960562012c1650e26003c0088037003e009409f815c804b030c3b8836d0096003c00880130cf61a8c012815b03d215940d480f504150096007804b008e06840124037803a00dc00e800f00221ad402f805102ea056c0be8e1903d2110c32b81d480bf1ad400780110ee2029c29590f12c4624f429589410e2645ac2ed80b114f642ca028c01300960014113822480970594001804b02ba05d400980050e6a227c88385c900a2234c0a74051a956003a025c01f001e0d94001808104f2014411b80498dee315c831835e808b131c023874d0e8e2e7405a84910829007e01b801d801e007c389877302160114025801300920f74884801d07164784472807b037a3fec95f84ed02660432025c10b0e260d3c02f8eff0f02008473480ff09d60212024c04502ba003c0098011203e4e240ac4045801e042c008801f011a021c33c4033801e004435a8c510f0201fc1f08eee803f003c00886770066007a01ac1eb02c900ce0e5800e803f062c009810b030a08540a7400f82ae003c0ad801f000606240a793a902c9007e0ac81570066057c39c801f155d00ce007803300260564021801f044e3172019c01f02b2003c02181e50e721d0440f80b8801f00cc00781570d62037c0ac81a502ca044c8ca881d110612d405484e48067003c0ab80130066057c01a815901be1ab4113815d29ce17a402c4035806600140b28013096a044c8ca881d110617a402c84e68067004c3bc81130fe20dac06381ef023a052c113815902ba09a460184db0d9d003e019828d001e001400f8189291e559c0ac8173033604140c682f900d647240ae873500cd00ce00f800f02ae057c019815d0e6a052c1119052806700dc007818902be055c002801f1c86414c10b80492bf9003e01980038006003a019c1590e72007c0ab802b00ca053c0b181e502961ce4072402b8086159c09e401f8056004c35386a3003e055c0c2803302b6059401a81590096011201ac6a10056004c353801f02ae0614019815b02ca15dc01a81888067066c3b8813d02f206740b9402b806600ac0b2815102ae056c022c14f03124ea2019c02b02ba1a940a5815102be00cc0ac813d02ae007c3b8819c80671dc404b402b8ba61a84308802b003e1dc406c8033271e38d43b34033803e174cb0f802b2d2e1afc3638f910ced00ae01586a1006600e60ea90310ba61a74177861100c611ac9d6800f190d) (ReplayFast.packedGroup 6 0x2ac605402980660022010c407081200bc0568120803f046c079814f027a00fa00ec0e90d5a07540314009823603dc004401b8e8e1d144f3809f05ca46640a240098012007400d8035023601a464580430a122ecc66e804119590026014801f003a002400d802113ce00b409e82cf143600d43ea9143006249941668056805b008408d80690086142401c802d1d6a02c41668f8705fe2bfc7538b390082052a01cc16503ca569c8c54021806a008401c404180b2259ca9c4039805a3ad40588a4a805b3ad41194021823604f4525823312fa022c061401f8166046c00f806901ad007e00e80290626012408d80530ad6142405c80c900b2089c20f401d823603dc004801b009200e40a68141004201ec0ac80e901b6571c00f811d096256f404d8151118607ec0ea4009823601a40048035005a006c0048029003a04dc0ae812b007f0004204806e803b046c9ee8407003a038402080bd02e2181409e803e8083385c525813d02e100b612781c1005900fe08d897d1496038402d40098052002401cc675009100b600d8251024604da014c0f70235002607480df0036010c08d8509014e194c05a80090052017c0168cb327522eea016cbad2a22329a014c043008201c2004c0df014e02d4004811b0036010c284807100b203ec09d8a9f18f6221200dc0f30235004e14981e91915001e02786ad0072013c00d8029005a216c022803f0106194c0188da5013a004c202816f0132026c06d80e9002a046c00b80a1008e4afc0908675000e09442f28077093200f402a814b05e201cc0f5816b053501560a58575000a023a01ec07502d600f2027c083002619d402280390026027404c80db002a052473a95a4808b020c009867501d200b400d8039008a12b4078810f02de026482c4045807e05bc04c802d01aa0114b3e9058807f02740188013080a034c10c40398072020a01ec0fd02c500e604c809b018e004c0b7802d0052006c01c8e8d01b603a400a8103118615cc90f813901ea00f40218a5d009e087401f8a630966110c06081d4809f1aac308404583ca01e405880d4807b0c5c54a810901f100e633a8013802600f40b680390206005402786f7013a026495f81db08ba0862009c03d010605b401c8103009e011435a8213017202640168b2103be06e403c81210025013e01e86b50136011402a8082808b00f401c874d005200b400d8b4301be00c46d28d6d002e011425683311ff6040a022c09d0806086201cc0df007a1d34041809b02a205b40ac804500721ad405c82330226013a022c03d0106037c3a280a502de02640ab403d813a00c4201803d0106037c0b78099005a006c10c80d3019a01141a0874706da0d940529403000e043c0238015001d013e75b83e715f9011610c80cd007a1bdc04180df02de027404c809b0052006c0748015023601540788157260611aca3280450d26013a0abc02d0036043c090800680ab02e41198029005a006c5a1815702a63f6c10d403d82da00b404d803d0132037c01f812100aa02c40b984e1029505ce03a816b15f901d680683e72021015608d816f010600b404c8121000e037c00d803f00ea0154276810e80ab027404c809b00aa4ada0b7c0d1043205b604e96c281c7086427684930dee038a0b4c4ed2936131c0af41418d6219d2006c00d02810076006801c801f00340074145801a3ea208cc00d023101ce0068144809f0034027400380e6000a0b2c3890005058e116800282bf06cc0014147828e000a005c00b000505760068c20816f000c00680b682b7582c0014007801a001a0acc1b10005055e001800d11c50556006913082a70034464800282a30034827414f801a3d7a0a6cb250005052e0068fd482933a5400141439d12000a09fc00d2a0504f600696668263003463e412d951e000a095c00d248d048e0069096823f5b14001411d801a215208dd0b10005044e006894a821b57cc001410bac02000a083d58100050416a828002820752c40014101801a4d8a07fcfed000503e6006836e81ef14e400140f38a6e000a077c727000503a63b7800281cf1dd400140e58e46000a070c7210005037e388800281b71c3c00140d9801a30aa06bc00d181d033e0068ab28193003461640c7801a0e52062c00d186902ee0068c32817319a400140b58cda000a059c00d16ed02c6006830681531cac00140a78e5e000a052c7310005028e0068b1c811f0034613408b8e4a000a043c729000502160068bca8107402c001407d936a000a038c04b1585017e0258ac080a7003460c40018006164c001800100a640cc24984952a09014e1f780528003000401a840900a5000600089e300bd0006a278001000601c41c4807d1e7a401203ec25f1f3501c67cd8261289e40fc00086750c76014a034c5310005019e0018a8f03d6068c7b5404b80962e42032c00306260734a7e8819103a0dc445594332961012e0068003062600540258c0f191607344da86530cde32442059225044e01b440c837106e652c45ed8e7d1671012e006800318ee005464581e90ede1c3c60781cd1722102c59c80651922012c1b8837329621d9caf98bdb0ae639f41b2962700a2229c10e8e5480cb00340018c0f08162ce4189822703e22064aac837106e601b4a588e7d17b5005600a800280a3000c35989ed1332454413882c28097))) (q (ReplayFast.packedGroup 6 0x2b9a006c0c9001a002c00280e9044e035c32980b500b208440678111010a4e2430180c5025204c2006c0bb0003007400680c90002079401080270016194c085800d002e033a013c01d001a0322010c0b3001b00340138a9f002a001430a800d0042009c0a18243001600cc085807115b6145c30a812d005a2b2a013c00103ca0086006801d15c20534000401f800a3242006c001001a001400586530216005c00a8167009603ec2b7861500420dc4013801f0645009e0028167009615bc3708bb3039a0e7428b93ea80430014074810b001600e40b3804b01f600841919195062201845b74021800a00540b3804b01f615bc00fc01f096a2e7a00fc81d1106139428b8bb2802f00140b3804b01f615bc38582430b2a08e440d881d06e2230444180ff0d6e188c31386dd035e0954272400d800a03a4005865302ce012c07d8001003a2eec38582430b2a08e440d837106e6230407f86b7283633b41a18bf48003003400080cf003e002c329821f0002003454f4001800a003400f8223009603ec193881b0ff6002c329801705fe41cc0004017801a005400b808e803f028c0068a8b15fe0014006802f002a007ca318b54803f03ec57f8b552752052a006c005003a18540058653006600540a1801f00021c2c121957d0be2206c40a808f01ae032446088210216061c28b837101fe1adc7eb80fd0c4d000600280e90446005400580390066194c058801d0c2a00345c88bbb1766042c28b811f228246c4000401f95fe00140748615028600540058033016200741218b5b01462ce45aa810b0a2e3eec0109589003d008677c8823102e53f410e8afc803b001401080d70bca001c0a6823301622e443fe801c8043001401380fb0cb200842e3802b001600cc1138003153e0fb40a68afe804f089c01080151766060c5cf40218b8e1964113803d022e12d425c84bb0486089c32c870b0626171c1f284d9294e193c40a87f9104622fc132818713520cdc1de8e51210a02fc8b281ab040e1204612401d800a01c42918b38803719d40054019801600ec0884011816a002a007c5171b01002e03e8009800a002c0048737002a010c041800f17762e4402c81f1044e08341828a9f00822bfa007c0050012003c25e800b002a010c0088c9103e2364408b8c97011a3252008c00b0032005407480590022032407880c317ea05541668c4880330024041850900163a8c442881f2a7255f4008804116b5003e002800b0012020c2848c7719662e7c02c8af12a71002e0028009010614240058071001e2b2c2078b9e801f003c00580170d62009c041803f0a12006454f81f3177e07340334019800a003c00586b1004e050c0968071002a4ea407d8029027a008200bc00500e2014c0598939019d003e00280090106142400a8c8b1766078407d8adb00170024074801501b61ac4ac48027001e04b4ae380288013001400d8071002a002c00480590036004600a8ae11966337449c8bba8013006c0418509002e002401882cd03e223545704009800a005c00d8083007e00d40748509002a010c06d86b5012e01fc00c8029006e12c4ade95c7003a03340e2811d0ae64634008800915b64a3c85e40318466020c01f80151eca04647d34017802a002e94486b1286e002c03f8029027a005c85680cd0036020c01f80350d6250dc00588b90286073c010cacb15ca07ac7db401b81b6020c01f8035012203a400c8127002a00a4ae384b1023a033401081990c5a38aa008c005002a1cd403680d915be16a466d400780e200160088007012e001200cc0af015a031c08640118022005406d800700d2056c2768169008e0064ae3800e800f0044003803b00620b82003c745000a00ec073803101264da48788007003612c4245864b033d00f62ff94fc800300f400040418f96000201fc135000100ee077800080730394000403582660002019c0a9000100c60438000805f012c540402988760062013d4370015008e36b8002804303440668190800f00440348095000e488a002c107004201a4074801502b6194c011808f176600142f88313244a08f41a88ce52d9202d40b440238002008c092812f01ea056c01080690162088c193881b0ff6009c01480b3062600c401780528063088c193881b116e194c00a80db019204c4912805d018a040405d810501fe02d4071801d038607ea017c0b301d201a4085814703d2526c05d8143048600b60f58fde805315b417f89530229009e11186530162033c54f82ff0be23f84839832f15ca3af405c8232804701a4279402180d202c40518aff168a2a2c00a8b55289207340108e0d0aea1cdc0e683130646446c40a881d0d42444c3ef88ab20ee05ec2d2844300d6126423440218002056c06d80690402011c097804d0f6a032c4eb80fe803f0bfc5864019800208640548180802f041424581488013083c01140018012046c07b8001004200b408d80f70002012433a801f01c2002401480f32b8e500c09080eb002e181c52540018092046c00480f301ee4dec01388d7024202b4ae38001005a430420183d70032075a013c027001203ac07680dd01fd009e06f8009262a06fc07680170052046c07b802f004e03cc024815f21d200b401d8a4a805b046c07b81708053046c07980f7001200a406f80490c5e18ec01694032b8e05c2016c089002e) (q (ReplayFast.packedGroup 4 0x2600a8ce1004a0072003c10b000b0054003800b017200040028007001602e40008ce1001e00241898007001602e400080bb27d22d7c009881710820e740e6814d15c9004e0038001001602e40048313001e02ec9f48b5f003a53f470f8595043a03d409f8ae4801f0024003800b017200e40008371004e15cc05d837317f2003c40e88ab2c4e0564572400f801602e408680ff007253f4abe821d16be02041b2802c8013001c00580b900022efa002c005196d001e00d800b0ca60024003802b001e004c00c801719f50066005865319f61afc07f86a12c6e006417681528027003c004802b002a006c0058033000e0034009801f016e1afc7538233016203fc7c983710a2e3f845d6401f977653d400bc14d2ae1004e003814d0599003e00a801b001600cc004800d0006004c78680b71d4e02c40078b508027002c01980030e6a004c05b8cec8027003475382330162353a001c6d7044e000a004c01b003e00243298033044e008c00a80291b22089c1828021016e005a002c005002500ae002802a805b03a40284029800a010a013c0e90ed100860028c96803b001464a4017800a2ce2003c005000e017c5dd8017052632ca00bc00515c2017c2ca881d110603ec2b7816109c9001e00586530036001c02c8211153e0b1caac8a8b016e) (ReplayFast.packedGroup 1 0x280110002001c0068009001e0054014800b0066089c0018ce1177e0194a7a8ae5029a37c2007c00719d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41220 : (runProg 6 (evenMask 217) (s41220,get4 s41220 0) p41220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h110 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R (R Z7689 u28 28) u98 98),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4555 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5588,Z1797,Z1797⟩,⟨(R Z2585 u58 58),(R Z6924 u98 98),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u102 Z292 102),Z3712,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1067,Z4927,Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2738,Z7084,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z467 76),Z3876,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1210,(R Z5220 u91 91),Z1210,Z1210⟩,⟨Z2207,Z6050,Z2207,Z2207⟩,⟨Z3018,Z7303,Z3018,Z3018⟩⟩,⟨⟨Z681,(R Z4331 u91 91),Z681,Z681⟩,⟨(R Z1577 u63 63),(R Z5450 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2429,Z6519,Z2429,Z2429⟩,⟨Z3321,Z7501,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,Z7728,(R u65 Z25 65)⟩,⟨(R u26 Z873 26),(R Z4592 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u4 Z1831 4),Z5632,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z6952,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z325 71),Z3754,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1097 u30 30),(R Z4964 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5792 u107 107),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2772,(R Z7147 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4064 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5248,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u12 12),Z6190,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3105,Z7338,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1633,(R (R Z5479 u91 91) u107 107),Z1633,Z1633⟩,⟨(R Z2475 u64 64),Z6586,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3372,Z7537,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7764 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z922 20),Z4634,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5666,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2656,(R Z6994 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3789,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1123,Z5015,Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z5818,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2863,Z7216,Z2863,Z2863⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4092,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1461,(R Z5279 u107 107),Z1461,Z1461⟩,⟨Z2302,Z6322,Z2302,Z2302⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7411,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4402,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1656,Z1656⟩,⟨(R Z2504 u110 110),Z6694,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3420,(R (R Z7589 u28 28) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3661,Z7824,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z4683 u56 56) u120 120),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R u102 Z1960 102),(R (R Z5695 u56 56) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2680,Z7056,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),Z3839,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,(R (R Z5844 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u57 Z2947 57),(R Z7255 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z649,Z4206,Z649,Z649⟩,⟨(R Z1499 u125 125),(R (R Z5307 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6411 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u127 Z3256 127),Z7454,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z791 76),Z4450,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1714,(R Z5553 u107 107),Z1714,Z1714⟩,⟨(R u121 Z2551 121),Z6894,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3458,Z7615,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3525,(R Z7695 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4560,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z5608 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2599,Z6930,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z305 7),Z3718,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1074,Z4933,Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z5770,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2744,Z7096,Z2744,Z2744⟩⟩,⟨⟨(R u76 Z479 76),Z3881,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5229,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z7313,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z689,(R Z4338 u91 91),Z689,Z689⟩,⟨Z1582,(R Z5466 u91 91),Z1582,Z1582⟩,⟨(R u127 Z2437 127),(R (R Z6538 u28 28) u98 98),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3326,Z7513,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7742 u28 28) u98 98),(R u65 Z29 65)⟩,⟨(R u26 Z881 26),(R Z4600 u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u4 Z1836 4),Z5636,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z6963 u98 98),Z2639,Z2639⟩⟩,⟨⟨(R u71 Z329 71),Z3760,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z4975,Z1103,Z1103⟩,⟨(R u102 Z2067 102),(R Z5797 u107 107),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7154,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u76 Z578 76),Z4070,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1352,Z5254,Z1352,Z1352⟩,⟨Z2280,Z6218,Z2280,Z2280⟩,⟨Z3116,(R Z7353 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z720 7),Z4370,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1639,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1639,Z1639⟩,⟨(R Z2480 u64 64),(R Z6610 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3378,Z7547,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7777,(R u65 Z66 65)⟩,⟨(R Z943 u3 3),Z4652,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1897,(R Z5672 u107 107),Z1897,Z1897⟩,⟨Z2661,Z7002,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z362 71),Z3806,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1127,(R Z5023 u107 107),Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z5824,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z2868 127),Z7223,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨(R Z1472 u30 30),Z5285,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,Z6350,Z2316,Z2316⟩,⟨(R u126 Z3204 126),Z7416,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z768,(R (R Z4412 u56 56) u120 120),Z768,Z768⟩,⟨(R u1 Z1663 1),Z5517,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6710,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3427,(R Z7593 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3668,Z7830,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R (R Z4699 u56 56) u120 120),Z1032,Z1032⟩,⟨(R (R u102 Z1974 102) u110 110),Z5703,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2694,Z7061,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z5052,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u58 58),(R (R Z5850 u56 56) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z2952 121),Z7273,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z653,Z4222,Z653,Z653⟩,⟨(R u126 Z1541 126),(R Z5423 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),Z6434,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7470,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z797 76),Z4474,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1734 u38 38),Z5560,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2563,Z6898,Z2563,Z2563⟩,⟨Z3472,Z7627,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3533,(R Z7708 u98 98),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4567,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5615,Z1820,Z1820⟩,⟨(R Z2611 u98 98),Z6937,(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨(R u7 Z316 7),Z3729,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z4954 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,(R Z7118 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z493,(R Z3939 u107 107),Z493,Z493⟩,⟨Z1235,(R Z5238 u107 107),Z1235,Z1235⟩,⟨Z2247,Z6106,Z2247,Z2247⟩,⟨(R u121 Z3046 121),(R Z7322 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4343 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1594 127),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2454,(R Z6555 u28 28),Z2454,Z2454⟩,⟨Z3337,Z7517,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R Z7748 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4612 u56 56) u107 107) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1849,Z5643,Z1849,Z1849⟩,⟨Z2644,Z6976,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z333 71),Z3775,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,Z4985,Z1108,Z1108⟩,⟨(R Z2081 u120 120),(R Z5803 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7173,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4076,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1359,Z5269,Z1359,Z1359⟩,⟨(R u76 Z2284 76),Z6234,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3120,Z7378,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z733 71),Z4382,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1644,(R Z5490 u91 91),Z1644,Z1644⟩,⟨Z2489,Z6638,Z2489,Z2489⟩,⟨Z3385,Z7562,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R Z7798 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4663 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u102 Z1902 102),(R Z5678 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2665,Z7017,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),Z3822,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5030,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z7231,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,Z4108,Z631,Z631⟩,⟨Z1484,Z5292,Z1484,Z1484⟩,⟨Z2321,(R Z6362 u28 28),Z2321,Z2321⟩,⟨(R u127 Z3242 127),(R Z7424 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z779 u12 12),Z4430,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5542 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3443,Z7598,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3691,Z7852,(R Z269 u38 38)⟩,⟨Z1051,(R (R Z4711 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R Z5755 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2713 u120 120),Z7070,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5210 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z5860 u56 56) u120 120),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u121 Z2957 121),Z7283,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,(R (R Z4242 u56 56) u120 120),Z663,Z663⟩,⟨Z1553,(R Z5429 u91 91),Z1553,Z1553⟩,⟨(R Z2370 u38 38),Z6450,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7489,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z801 76),Z4490,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1770,Z5570,Z1770,Z1770⟩,⟨Z2570,Z6910,Z2570,Z2570⟩,⟨Z3500,(R Z7645 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7715,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z4579 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2620,Z6944,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),Z3737,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z4959 u91 91),Z1088,Z1088⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨(R Z2767 u125 125),(R Z7130 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4054,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R Z6130 u28 28),Z2254,Z2254⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7332,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4350 u91 91),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1614,(R (R Z5475 u91 91) u107 107),Z1614,Z1614⟩,⟨Z2461,(R Z6566 u28 28),Z2461,Z2461⟩,⟨Z3352,(R Z7524 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3610,(R Z7752 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z915 u90 90),Z4626,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z5650 u56 56) u120 120),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2648,Z6986,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z337 7),Z3782,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1116,Z4998,Z1116,Z1116⟩,⟨(R u57 Z2091 57),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7202,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4086 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1367,(R (R Z5274 u56 56) u120 120),Z1367,Z1367⟩,⟨(R u76 Z2288 76),Z6306,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7399,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4387 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,(R Z5495 u91 91),Z1652,Z1652⟩,⟨Z2500,Z6666,Z2500,Z2500⟩,⟨Z3412,Z7583,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3647,(R Z7808 u98 98),Z194⟩,⟨(R u20 (R u4 Z976 4) 20),Z4674,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1914,Z5689,Z1914,Z1914⟩,⟨(R u20 Z2670 20),Z7032,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5037,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z5838,Z2145,Z2145⟩,⟨(R u57 Z2943 57),Z7245,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z641,Z4114,Z641,Z641⟩,⟨(R Z1495 u125 125),Z5299,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z6394,Z2339,Z2339⟩,⟨(R u127 Z3246 127),Z7437,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z785 76),Z4439,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),Z5547,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6890,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3451,(R Z7609 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3703,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1058,(R (R Z4724 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u7 Z1990 7),(R Z5759 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7075,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u26 Z450 26),Z3868,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1182,(R Z5215 u91 91),Z1182,Z1182⟩,⟨Z2196,Z5899,Z2196,Z2196⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7297 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4315 u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1558,(R Z5441 u91 91),Z1558,Z1558⟩,⟨Z2412,(R Z6502 u98 98),Z2412,Z2412⟩,⟨(R u126 Z3306 126),Z7494,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z808,(R (R Z4503 u56 56) u120 120),Z808,Z808⟩,⟨(R Z1787 u3 3),(R (R Z5578 u56 56) u120 120),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2579,Z6920,Z2579,Z2579⟩,⟨Z3509,(R Z7663 u98 98),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R Z7690 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4556 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),(R Z5589 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2586 u58 58),Z6925,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u102 Z293 102),Z3713,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1070,(R Z4928 u107 107),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z5766,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2740,(R Z7085 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u76 Z470 76),Z3877,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,Z5222,Z1222,Z1222⟩,⟨Z2210,Z6054,Z2210,Z2210⟩,⟨(R u57 Z3020 57),Z7305,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,(R Z4332 u91 91),Z683,Z683⟩,⟨(R Z1578 u63 63),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2430 127),Z6522,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3323,(R Z7502 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7734 u28 28),(R u65 Z26 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4594 u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1832,Z5633,Z1832,Z1832⟩,⟨Z2635,Z6959,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z326 71),Z3756,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1098 u30 30),Z4969,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z2057 102),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u62 Z2777 62),(R Z7148 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4066,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5249 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2267 u12 12),(R Z6194 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3106,Z7340,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1635,(R Z5481 u91 91),Z1635,Z1635⟩,⟨(R Z2477 u64 64),Z6594,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3373,(R Z7539 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R Z7768 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z926 20),Z4636,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,Z5668,Z1871,Z1871⟩,⟨Z2658,(R Z6997 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z3801,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1124,(R (R Z5018 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2105,Z5819,Z2105,Z2105⟩,⟨Z2864,(R Z7217 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z599,Z4094,Z599,Z599⟩,⟨Z1464,(R Z5281 u107 107),Z1464,Z1464⟩,⟨Z2304,Z6330,Z2304,Z2304⟩,⟨(R u126 Z3200 126),Z7412,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4406,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,(R Z5504 u91 91),Z1657,Z1657⟩,⟨(R Z2506 u110 110),Z6695,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3663,Z7825,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z4684 u56 56) u120 120),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R u102 Z1966 102),Z5696,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u20 Z2681 20),(R Z7058 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u65 Z418 65),Z3840,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u58 58),Z5845,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7265 u98 98),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z650,Z4214,Z650,Z650⟩,⟨(R u126 Z1530 126),Z5308,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2347 u125 125),(R Z6418 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u127 Z3257 127),(R Z7461 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z794,(R (R Z4458 u56 56) u120 120),Z794,Z794⟩,⟨Z1726,(R Z5555 u107 107),Z1726,Z1726⟩,⟨Z2556,Z6895,Z2556,Z2556⟩,⟨Z3469,Z7616,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,Z7698,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4562,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z5610,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2607 u98 98),Z6933,(R Z2607 u98 98),(R Z2607 u98 98)⟩⟩,⟨⟨(R u7 Z306 7),Z3719,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1075,(R (R Z4934 u56 56) u120 120),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2748,(R Z7097 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u76 Z481 76),Z3899,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1232 u120 120),Z5231,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2243,Z6075,Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z7314,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z690,(R Z4339 u91 91),Z690,Z690⟩,⟨(R u127 Z1583 127),(R Z5467 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2441 127),(R Z6542 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3327,(R Z7514 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R (R Z7743 u28 28) u98 98),(R u65 Z30 65)⟩,⟨(R u26 Z882 26),(R Z4602 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1837 4),Z5639,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2640,Z6964,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3762,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R (R Z4976 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u102 Z2069 102),(R Z5798 u107 107),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z2803 126),Z7155,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4071,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1353,(R (R Z5255 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u76 Z2281 76),Z6222,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3117,(R (R Z7354 u28 28) u98 98),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z722 7),Z4371,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,(R Z5486 u91 91),Z1640,Z1640⟩,⟨Z2485,(R Z6614 u98 98),Z2485,Z2485⟩,⟨Z3380,Z7548,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z7780,(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4654,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u102 Z1898 102),(R Z5674 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2662,(R Z7009 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z363 71),Z3809,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1128,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z2869 127),Z7224,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z625,Z4102,Z625,Z625⟩,⟨Z1475,Z5288,Z1475,Z1475⟩,⟨Z2318,Z6354,Z2318,Z2318⟩,⟨(R u126 Z3206 126),Z7418,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z773,Z4414,Z773,Z773⟩,⟨(R u1 Z1666 1),(R (R Z5518 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6711,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3428,(R Z7594 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z247,Z3670,Z7831,Z247⟩,⟨Z1044,(R (R Z4700 u56 56) u120 120),Z1044,Z1044⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R Z5705 u56 56) u120 120),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨Z2695,Z7064,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),Z3859,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,(R (R Z5854 u56 56) u120 120),Z2166,Z2166⟩,⟨(R u121 Z2953 121),Z7274,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z654,Z4223,Z654,Z654⟩,⟨(R u126 Z1542 126),(R Z5424 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2360 62),Z6442,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7472,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z798,(R Z4478 u107 107),Z798,Z798⟩,⟨(R Z1735 u38 38),(R (R Z5563 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2564,Z6899,Z2564,Z2564⟩,⟨Z3475,Z7628,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3534,(R Z7709 u98 98),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z851 65),Z4570,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z5617 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2612 u98 98),(R Z6938 u98 98),(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3732,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1082,(R Z4956 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z5777,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,Z7121,Z2761,Z2761⟩⟩,⟨⟨Z506,Z3947,Z506,Z506⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5239,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7325,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4344 u91 91),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1595 127),(R Z5471 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2456,(R Z6558 u28 28),Z2456,Z2456⟩,⟨Z3339,Z7518,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7749 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4614 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1850,(R (R Z5644 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2645,(R Z6982 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z334,Z3776,Z334,Z334⟩,⟨Z1113,(R (R Z4988 u56 56) u120 120),Z1113,Z1113⟩,⟨Z2083,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨(R u126 Z2816 126),(R Z7178 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4082,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,(R Z6254 u28 28),Z2285,Z2285⟩,⟨Z3123,Z7379,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z736 71),Z4383,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1646,Z1646⟩,⟨Z2490,Z6646,Z2490,Z2490⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R Z7799 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u91 91),(R (R Z4664 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z1903 102),(R (R Z5684 u56 56) u120 120),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2666,Z7018,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),Z3823,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,(R (R Z5832 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u57 Z2940 57),(R Z7238 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,(R (R Z4110 u56 56) u120 120),Z632,Z632⟩,⟨Z1485,Z5294,Z1485,Z1485⟩,⟨Z2332,(R Z6370 u98 98),Z2332,Z2332⟩,⟨(R u127 Z3243 127),Z7427,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R Z780 u12 12),Z4431,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1675 1),Z5543,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),Z6887,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3445,(R Z7605 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3692,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1053,(R (R Z4712 u56 56) u120 120),Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R Z5756 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7072 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z436,Z3863,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5212 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z5863 u56 56) u120 120),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u121 Z2961 121),Z7284,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z665,(R (R Z4243 u56 56) u120 120),Z665,Z665⟩,⟨Z1554,(R Z5436 u91 91),Z1554,Z1554⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7490,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z802 76),Z4498,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1773,Z5573,Z1773,Z1773⟩,⟨Z2572,Z6911,Z2572,Z2572⟩,⟨Z3501,(R Z7646 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7716,(R u65 Z22 65)⟩,⟨Z859,(R (R Z4580 u56 56) u120 120),Z859,Z859⟩,⟨(R u4 Z1828 4),(R Z5623 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z6947,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),Z3739,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1089,(R Z4960 u91 91),Z1089,Z1089⟩,⟨(R Z2052 u38 38),(R (R Z5786 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2769 u125 125),(R Z7132 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4055,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u121 Z1279 121),Z5243,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6142,Z2256,Z2256⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7333 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z705,(R Z4354 u91 91),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5476 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z6570 u98 98),Z2463,Z2463⟩,⟨Z3353,(R Z7526 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3611,(R Z7753 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z916 u84 84) u90 90),Z4627,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5663 u107 107),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2649,Z6990,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z338 7),Z3783,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R (R Z4999 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u57 Z2093 57),(R Z5812 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7203,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4087 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1439 76),Z5275,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2289 u107 107),Z6307,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u62 Z3181 62),Z7400,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4390,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1653,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1653,Z1653⟩,⟨(R Z2501 u110 110),Z6674,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3413,Z7584,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R Z7810 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z977 20),Z4678,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1923,(R (R Z5690 u56 56) u120 120),Z1923,Z1923⟩,⟨Z2674,Z7037,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z392 1),Z3833,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2147,Z5839,Z2147,Z2147⟩,⟨(R u57 Z2944 57),(R Z7248 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z644,(R Z4194 u91 91),Z644,Z644⟩,⟨(R Z1496 u125 125),(R (R Z5300 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6398,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u127 Z3247 127),Z7442,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z787,Z4440,Z787,Z787⟩,⟨(R u65 Z1703 65),(R (R Z5548 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6891 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3452,(R Z7610 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3707,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1060,(R Z4922 u91 91),Z1060,Z1060⟩,⟨(R u7 Z1992 7),Z5761,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z7078,Z2719,Z2719⟩⟩,⟨⟨(R u26 Z459 26),Z3873,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u20 Z1183 20),(R Z5216 u91 91),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7298,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4318 u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1564,(R Z5444 u91 91),Z1564,Z1564⟩,⟨Z2423,Z6506,Z2423,Z2423⟩,⟨Z3317,Z7496,Z3317,Z3317⟩⟩,⟨⟨Z811,(R (R Z4504 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1788 u3 3),(R (R Z5581 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2581 u58 58),Z6921,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3512,Z7668,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3522,(R Z7692 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z4558,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,Z5591,Z1814,Z1814⟩,⟨Z2587,Z6926,Z2587,Z2587⟩⟩,⟨⟨Z294,Z3715,Z294,Z294⟩,⟨Z1072,Z4931,Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z5768,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2741,Z7093,Z2741,Z2741⟩⟩,⟨⟨Z473,Z3878,Z473,Z473⟩,⟨(R Z1229 u84 84),Z5225,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨(R u57 Z3021 57),Z7308,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z684,(R (R Z4334 u91 91) u107 107),Z684,Z684⟩,⟨(R Z1579 u63 63),(R (R Z5464 u91 91) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2431,Z6526,Z2431,Z2431⟩,⟨Z3324,Z7503,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7739 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z877 20),(R Z4596 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u4 Z1833 4),Z5634,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2637,Z6960,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z327 71),Z3758,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1101 u30 30),Z4971,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z2058 102),(R Z5794 u107 107),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u62 Z2781 62),(R Z7149 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4067,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5250,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2268 u12 12),Z6206,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3114,(R Z7343 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z716 7),(R Z4362 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z5482 u91 91),Z1637,Z1637⟩,⟨(R Z2478 u64 64),Z6595,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3375,(R Z7542 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7769 u98 98),(R u1 Z44 1)⟩,⟨Z932,(R (R Z4640 u56 56) u120 120),Z932,Z932⟩,⟨(R Z1893 u38 38),(R (R Z5669 u56 56) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2659,(R Z6999 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z3803,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1125,Z5019,Z1125,Z1125⟩,⟨(R u121 Z2115 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z2865 127),(R Z7219 u98 98),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z609,Z4095,Z609,Z609⟩,⟨(R Z1469 u30 30),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z6334,Z2310,Z2310⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z754,(R (R Z4410 u56 56) u120 120),Z754,Z754⟩,⟨Z1658,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1658,Z1658⟩,⟨Z2507,Z6698,Z2507,Z2507⟩,⟨Z3424,(R Z7591 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3665,Z7827,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),Z4686,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R Z5699 u56 56) u120 120),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u20 Z2682 20),Z7059,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u65 Z421 65),Z3841,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u58 58),(R (R Z5847 u56 56) u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2949 121),(R Z7268 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z651,Z4215,Z651,Z651⟩,⟨(R u126 Z1535 126),(R (R Z5310 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2351 62),Z6422,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7466 u98 98),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4459 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1732,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1732,Z1732⟩,⟨Z2560,Z6896,Z2560,Z2560⟩,⟨Z3470,Z7623,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R Z7705 u98 98),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4564,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5611,Z1818,Z1818⟩,⟨Z2608,Z6934,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z309 7),Z3722,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R Z4952 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z5772,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2749,Z7100,Z2749,Z2749⟩⟩,⟨⟨Z484,Z3919,Z484,Z484⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5232 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2244,Z6086,Z2244,Z2244⟩,⟨(R u57 Z3034 57),Z7315,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z692,(R Z4340 u91 91),Z692,Z692⟩,⟨(R u127 Z1588 127),(R Z5468 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2443 127),(R Z6550 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3328,Z7515,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R Z7744 u28 28) u98 98),(R u65 Z31 65)⟩,⟨Z897,(R Z4608 u107 107),Z897,Z897⟩,⟨(R u4 Z1838 4),(R (R Z5640 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2642,Z6969,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z331 71),Z3763,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1106,Z4981,Z1106,Z1106⟩,⟨(R u102 Z2071 102),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7156,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4072,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1355,Z5256,Z1355,Z1355⟩,⟨Z2282,Z6226,Z2282,Z2282⟩,⟨Z3118,(R Z7355 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z723 7),Z4374,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,(R Z5488 u91 91),Z1642,Z1642⟩,⟨Z2486,(R Z6622 u98 98),Z2486,Z2486⟩,⟨Z3382,Z7557,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7787,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4660,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),(R Z5676 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2663,(R Z7012 u98 98),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z364 71),Z3810,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5027 u107 107),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2874 u120 120),Z7225,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,⟨Z1476,(R (R Z5289 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2319,Z6358,Z2319,Z2319⟩,⟨(R u126 Z3208 126),Z7419,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z774,Z4422,Z774,Z774⟩,⟨(R u1 Z1668 1),Z5519,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),Z6884,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3430,(R Z7595 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z261,Z3689,Z7843,Z261⟩,⟨Z1046,Z4702,Z1046,Z1046⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z5753 u107 107),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨Z2700,Z7066,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z428 65),Z3860,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5208 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z5857 u56 56) u120 120),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u121 Z2955 121),Z7275,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z656,Z4226,Z656,Z656⟩,⟨(R u126 Z1546 126),(R Z5425 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),Z6443,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7479,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z799,Z4482,Z799,Z799⟩,⟨(R Z1738 u38 38),Z5566,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2566,Z6900,Z2566,Z2566⟩,⟨Z3477,Z7636,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,Z7713,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4576,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R Z5618 u107 107),Z1823,Z1823⟩,⟨Z2613,Z6939,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3733,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1083,(R (R Z4957 u91 91) u107 107),Z1083,Z1083⟩,⟨(R u71 Z2022 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2764,Z7126,Z2764,Z2764⟩⟩,⟨⟨Z509,(R (R Z3963 u56 56) u120 120),Z509,Z509⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5240,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2250,Z6122,Z2250,Z2250⟩,⟨Z3071,Z7326,Z3071,Z3071⟩⟩,⟨⟨(R Z702 u110 110),(R Z4347 u91 91),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1600 u91 91),(R (R Z5473 u91 91) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2458,(R Z6562 u28 28),Z2458,Z2458⟩,⟨Z3341,Z7520,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3606,(R Z7750 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z913 u84 84),(R Z4616 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1852,(R (R Z5647 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2646,(R Z6984 u98 98),Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3778,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1114,Z4994,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5805 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7189,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4083,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1364 u28 28),Z5271,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2286 76),Z6266,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7393,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4384,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R Z5492 u91 91),Z1649,Z1649⟩,⟨Z2497,Z6647,Z2497,Z2497⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R Z7800 u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z971 20),Z4666,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1905 102),Z5685,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2668,Z7020,Z2668,Z2668⟩⟩,⟨⟨(R Z386 u68 68),Z3824,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u7 Z1139 7),Z5034,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,Z5833,Z2141,Z2141⟩,⟨(R u57 Z2941 57),(R Z7240 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z635,(R (R Z4111 u56 56) u120 120),Z635,Z635⟩,⟨Z1487,(R (R Z5295 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨(R u127 Z3244 127),(R Z7434 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z782,(R Z4434 u107 107),Z782,Z782⟩,⟨(R u65 Z1698 65),Z5544,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3446,(R Z7607 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3694,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1054,(R (R Z4722 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R Z5757 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7073,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z440,Z3864,Z440,Z440⟩,⟨(R u71 Z1175 71),(R (R Z5213 u91 91) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2191,(R (R Z5866 u56 56) u120 120),Z2191,Z2191⟩,⟨(R u121 Z2962 121),Z7294,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4244 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1555,(R Z5437 u91 91),Z1555,Z1555⟩,⟨Z2402,(R Z6494 u28 28),Z2402,Z2402⟩,⟨(R u126 Z3302 126),(R Z7491 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z803 76),Z4500,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1779,(R (R Z5574 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2573,Z6918,Z2573,Z2573⟩,⟨Z3503,(R Z7650 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7723,(R u65 Z23 65)⟩,⟨Z864,Z4582,Z864,Z864⟩,⟨Z1829,Z5626,Z1829,Z1829⟩,⟨Z2629,Z6948,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z322 71),Z3741,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1092,(R Z4962 u91 91),Z1092,Z1092⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5789 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z2770 u125 125),(R Z7135 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4062 u91 91),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5244 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,Z6150,Z2259,Z2259⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7334,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4356 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5477 u91 91) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2469,Z6574,Z2469,Z2469⟩,⟨Z3355,(R Z7529 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R Z7759 u28 28),(R u1 Z40 1)⟩,⟨Z917,Z4628,Z917,Z917⟩,⟨(R (R Z1868 u68 68) u98 98),Z5664,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2651,(R Z6992 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3784,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1119,Z5000,Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2851 u63 63),Z7204,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4090,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5277 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,(R Z6310 u28 28),Z2295,Z2295⟩,⟨(R u62 Z3182 62),Z7404,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4391,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5497 u91 91),Z1654,Z1654⟩,⟨(R Z2502 u110 110),Z6682,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3415,Z7586,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R Z7813 u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 (R u4 Z980 4) 20),Z4680,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u102 Z1953 102),Z5691,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u20 Z2675 20),(R Z7045 u98 98),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z396 1),Z3835,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),Z5040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2149,(R (R Z5840 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u57 Z2945 57),(R (R Z7249 u28 28) u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z646,(R Z4195 u91 91),Z646,Z646⟩,⟨(R Z1497 u125 125),Z5301,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6406,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u127 Z3254 127),(R Z7446 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z788,Z4443,Z788,Z788⟩,⟨(R u65 Z1704 65),Z5549,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6892,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,Z7613,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z290,Z3708,Z290,Z290⟩,⟨Z1062,Z4923,Z1062,Z1062⟩,⟨(R u7 Z1993 7),Z5762,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2726,Z7080,Z2726,Z2726⟩⟩,⟨⟨(R u26 Z460 26),Z3874,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u20 Z1187 20),(R Z5218 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2202,Z6038,Z2202,Z2202⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7299 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z679,(R Z4322 u91 91),Z679,Z679⟩,⟨Z1565,(R (R Z5445 u91 91) u107 107),Z1565,Z1565⟩,⟨(R Z2425 u63 63),Z6514,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3318,Z7497,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u3 3),Z5582,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2582 u58 58),(R Z6922 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3515,Z7669,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z7694 u28 28),(R u1 Z12 1)⟩,⟨Z833,Z4559,Z833,Z833⟩,⟨(R Z1815 u107 107),(R (R Z5595 u56 56) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2590,Z6928,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z304 7),Z3716,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1073,Z4932,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z5769,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2743,Z7095,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z477 76),Z3879,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5228,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2213,(R Z6062 u28 28),Z2213,Z2213⟩,⟨(R u57 Z3022 57),Z7309,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z686,(R (R Z4336 u91 91) u107 107),Z686,Z686⟩,⟨Z1581,(R Z5465 u91 91),Z1581,Z1581⟩,⟨(R u127 Z2435 127),Z6530,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3325,(R Z7512 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7741 u28 28) u98 98),(R u65 Z28 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4598 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u4 Z1834 4),(R (R Z5635 u56 56) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2638,(R Z6961 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z328 71),Z3759,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1102 u30 30),Z4973,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2061,(R Z5796 u107 107),Z2061,Z2061⟩,⟨(R u62 Z2790 62),Z7153,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4068,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5251,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2279,Z6214,Z2279,Z2279⟩,⟨Z3115,Z7347,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z719 7),(R Z4364 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z5484 u91 91),Z1638,Z1638⟩,⟨(R Z2479 u64 64),(R Z6602 u98 98),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3376,(R Z7544 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7773 u98 98),(R u1 Z45 1)⟩,⟨Z935,Z4642,Z935,Z935⟩,⟨(R Z1894 u38 38),Z5670,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2660,(R Z7000 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z3805,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1126,(R Z5021 u107 107),Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z5821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z2866 127),Z7220,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z620,Z4099,Z620,Z620⟩,⟨(R Z1470 u30 30),(R Z5283 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2313,Z6342,Z2313,Z2313⟩,⟨(R u126 Z3203 126),(R Z7415 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z758,(R (R Z4411 u56 56) u120 120),Z758,Z758⟩,⟨Z1659,Z5514,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6702,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3666,Z7828,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z4698 u56 56) u120 120),Z1023,Z1023⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R Z5702 u56 56) u120 120),(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u20 Z2686 20),(R Z7060 u98 98),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5051 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u58 58),Z5848,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2951 121),(R Z7270 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z652,(R Z4218 u107 107),Z652,Z652⟩,⟨(R u126 Z1536 126),(R Z5421 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2354 62),Z6430,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7469,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z796 76),Z4462,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1733 u38 38),(R Z5557 u107 107),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2561,Z6897,Z2561,Z2561⟩,⟨Z3471,Z7625,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R Z7707 u98 98),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4566,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R Z5614 u56 56) u120 120),Z1819,Z1819⟩,⟨(R Z2610 u98 98),(R Z6936 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨(R u7 Z315 7),Z3725,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z4953 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2757,Z7105,Z2757,Z2757⟩⟩,⟨⟨(R Z491 u90 90),Z3927,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5237,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2245,Z6102,Z2245,Z2245⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7320,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z695,(R Z4342 u91 91),Z695,Z695⟩,⟨(R u127 Z1589 127),(R Z5469 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2449 u107 107),(R Z6554 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3333,Z7516,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7745 u28 28) u98 98),(R u65 Z32 65)⟩,⟨Z909,(R (R (R Z4610 u56 56) u107 107) u120 120),Z909,Z909⟩,⟨Z1839,Z5641,Z1839,Z1839⟩,⟨Z2643,(R Z6972 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z332 71),Z3764,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1107,Z4984,Z1107,Z1107⟩,⟨Z2074,(R Z5800 u107 107),Z2074,Z2074⟩,⟨(R u126 Z2807 126),Z7163,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4074,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,(R Z5268 u107 107),Z1358,Z1358⟩,⟨(R u76 Z2283 76),Z6227,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3119,(R Z7370 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z725 7),Z4375,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R Z5489 u91 91),Z1643,Z1643⟩,⟨Z2487,Z6634,Z2487,Z2487⟩,⟨Z3384,Z7559,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3635,Z7792,(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4662 u56 56) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u102 Z1900 102),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2664,Z7016,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z368 71),Z3818,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5029,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),(R (R Z5829 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2938 57),(R Z7228 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z629,Z4106,Z629,Z629⟩,⟨Z1481,Z5290,Z1481,Z1481⟩,⟨Z2320,Z6359,Z2320,Z2320⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7421,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z778,Z4423,Z778,Z778⟩,⟨(R u1 Z1669 1),(R (R Z5529 u56 56) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2522 57),Z6885,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z268,Z3690,Z7844,Z268⟩,⟨Z1049,(R (R Z4710 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1977,(R Z5754 u107 107),Z1977,Z1977⟩,⟨Z2706,Z7069,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5209 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u98 98),Z5858,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2956 121),Z7276,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,Z4230,Z657,Z657⟩,⟨(R Z1547 u90 90),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2367 62),Z6446,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7484,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z800,Z4486,Z800,Z800⟩,⟨Z1765,(R (R Z5569 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2567,Z6901,Z2567,Z2567⟩,⟨Z3498,(R Z7643 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z7714,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z4578 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R Z5619 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2619,Z6942,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z319 71),Z3735,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1086,(R Z4958 u91 91),Z1086,Z1086⟩,⟨(R u71 Z2023 71),(R (R Z5783 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2766 u125 125),(R (R Z7129 u28 28) u98 98),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z512,Z3967,Z512,Z512⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5241,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2253,Z6126,Z2253,Z2253⟩,⟨(R (R Z3092 u58 58) u64 64),Z7329,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4348 u91 91),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,(R (R Z5474 u91 91) u107 107),Z1606,Z1606⟩,⟨Z2459,(R Z6563 u28 28),Z2459,Z2459⟩,⟨Z3351,(R (R Z7523 u28 28) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3609,(R Z7751 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z914 u84 84) u90 90),Z4623,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1861,Z5648,Z1861,Z1861⟩,⟨Z2647,Z6985,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z336 7),Z3780,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,Z4995,Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,Z7195,Z2825,Z2825⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4084,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1365 u28 28),Z5273,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2287 76),Z6286,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7398,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4386 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1650,(R Z5494 u91 91),Z1650,Z1650⟩,⟨Z2498,Z6658,Z2498,Z2498⟩,⟨Z3390,Z7581,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3645,(R Z7801 u98 98),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u20 (R u4 Z973 4) 20),Z4668,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1911,Z5687,Z1911,Z1911⟩,⟨Z2669,Z7024,Z2669,Z2669⟩⟩,⟨⟨Z387,Z3825,Z387,Z387⟩,⟨(R u7 Z1141 7),Z5036,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2143,(R (R Z5835 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u57 Z2942 57),Z7244,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z637,(R (R Z4112 u56 56) u120 120),Z637,Z637⟩,⟨Z1490,Z5298,Z1490,Z1490⟩,⟨Z2336,Z6386,Z2336,Z2336⟩,⟨(R u127 Z3245 127),(R Z7436 u98 98),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z783 u12 12),Z4438,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z5545,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3449,(R Z7608 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z287,Z3696,Z287,Z287⟩,⟨Z1056,(R (R Z4723 u56 56) u120 120),Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7074 u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u26 Z446 26),Z3866,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1177,(R Z5214 u91 91),Z1177,Z1177⟩,⟨Z2194,(R (R Z5869 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u121 Z2963 121),Z7295,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4314 u91 91),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1556,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1556,Z1556⟩,⟨Z2406,Z6498,Z2406,Z2406⟩,⟨(R u126 Z3303 126),Z7492,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z804,(R (R Z4502 u56 56) u120 120),Z804,Z804⟩,⟨Z1782,Z5575,Z1782,Z1782⟩,⟨Z2576,Z6919,Z2576,Z2576⟩,⟨Z3505,(R Z7660 u98 98),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7727,(R u65 Z24 65)⟩,⟨(R u26 (R u20 Z866 20) 26),Z4584,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1830,(R (R Z5629 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2632,Z6950,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),Z3742,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1095,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1095,Z1095⟩,⟨(R Z2055 u56 56),(R Z5790 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2771 u125 125),(R Z7145 u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4063 u91 91),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5245,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2264 u12 12),Z6162,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3102,Z7337,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6582,Z2472,Z2472⟩,⟨Z3359,Z7535,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z7761 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z919 20),Z4630,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1869 u68 68),Z5665,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2655,(R (R Z6993 u28 28) u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3786,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1121,(R Z5012 u107 107),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z5817,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z2862 127),(R Z7207 u98 98),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4091,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1447,(R Z5278 u107 107),Z1447,Z1447⟩,⟨Z2300,(R Z6318 u98 98),Z2300,Z2300⟩,⟨(R u62 Z3191 62),Z7409,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4399,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1655,Z1655⟩,⟨(R Z2503 u110 110),Z6686,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3417,(R Z7588 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3656,Z7823,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z4682 u56 56) u120 120),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u102 Z1954 102),Z5693,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u20 Z2676 20),Z7055,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u1 Z398 1),Z3837,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5043,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R Z7250 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z647,Z4199,Z647,Z647⟩,⟨(R Z1498 u125 125),(R (R Z5304 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6410 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u127 Z3255 127),(R Z7451 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z790 76),Z4446,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1706 u98 98),(R Z5552 u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2550 121),(R Z6893 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3456,Z7614,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),Z3710,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1064,Z4925,Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z5764,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z7082,Z2735,Z2735⟩⟩,⟨⟨(R Z462 u12 12),Z3875,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u20 Z1193 20),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2204,Z6042,Z2204,Z2204⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7300,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z680,(R Z4330 u91 91),Z680,Z680⟩,⟨Z1574,(R Z5447 u91 91),Z1574,Z1574⟩,⟨(R Z2427 u63 63),Z6518,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3319,Z7499,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R Z4554 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R (R Z5584 u56 56) u120 120),Z1792,Z1792⟩,⟨(R Z2584 u58 58),Z6923,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3517,(R Z7688 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41220 ok41220)
