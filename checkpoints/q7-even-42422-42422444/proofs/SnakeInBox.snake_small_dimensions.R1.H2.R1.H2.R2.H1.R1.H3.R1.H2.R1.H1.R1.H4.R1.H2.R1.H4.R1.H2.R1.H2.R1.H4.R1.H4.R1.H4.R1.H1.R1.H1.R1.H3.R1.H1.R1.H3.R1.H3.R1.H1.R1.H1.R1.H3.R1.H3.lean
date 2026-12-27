import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s15595 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131956428636256) (lf 155653) (lf 155653)) (node (lf 1153027620231119024) (lf 7674737351848366751806) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2056403) (lf 136354072559706)) (node (node (lf 10256632915856606773254) (lf 1130500274633703462) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1495239061920055308) (lf 3260685) (lf 8855301941074556616748)) (node (node (lf 12416491657) (lf 7674701293364533772296) (lf 12416491657) (lf 12416491657)) (lf 12691792317210304249880) (lf 3162443) (lf 102266795671606)) (node (node (lf 1098977826827436180) (lf 104457765732378) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16712081609) (lf 136349643374616) (lf 9150503904843137646664))) (node (node (node (lf 73735) (lf 137999850315814) (lf 73735) (lf 73735)) (lf 125908377247941) (lf 7986798647) (lf 7379472332187444281368)) (node (node (lf 10404224882845128286226) (lf 138002668585002) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 62128917192781) (lf 3293463) (lf 9150593961442522431532)) (node (node (lf 26941055082509) (lf 90162369609740) (lf 26941055082509) (lf 26941055082509)) (lf 1843297) (lf 3318163) (lf 119858981978166)) (node (node (lf 106115288719541) (lf 792724797103882278) (lf 106115288719541) (lf 106115288719541)) (lf 15906726117) (lf 100067638165556) (lf 136352864600136))) (node (node (node (lf 9887797121270329483268) (lf 1130534357481406472) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 40136939708425) (lf 2105595) (lf 9150485864056349065240)) (node (node (lf 12886179992) (lf 138004682702958) (lf 12886179992) (lf 12886179992)) (lf 1794259) (lf 3309867) (lf 8633895980591412068404)) (node (node (lf 1450033) (lf 882809985133166604) (lf 1450033) (lf 1450033)) (lf 1603345245797105732) (lf 3482023) (lf 8633995063081749282874)) (node (node (lf 16711622809) (lf 855780690384781354) (lf 16711622809) (lf 16711622809)) (lf 16108085482) (lf 125356540198966) (lf 131955086458956))) (node (node (node (lf 46732801155093) (lf 1130500273559961622) (lf 46732801155093) (lf 46732801155093)) (lf 13490495625) (lf 3318163) (lf 136349643374616)) (node (node (lf 125356406571173) (lf 1130534362313244752) (lf 125356406571173) (lf 125356406571173)) (lf 14966907031) (lf 3350935) (lf 9150539922645040398388)) (node (node (lf 3959873587) (lf 101165002588180) (lf 3959873587) (lf 3959873587)) (lf 16040911047) (lf 3441021) (lf 7822320312737077985344)) (node (node (lf 105565935583414) (lf 891817192172601406) (lf 105565935583414) (lf 105565935583414)) (lf 16174948529) (lf 1638472) (lf 131955623329876)))) (node (node (node (node (lf 286739) (lf 126459138850916) (lf 286739) (lf 286739)) (node (lf 5570617411) (lf 1071961172301512766) (lf 5570617411) (lf 5570617411)) (lf 1728691) (lf 131956697071716)) (node (node (lf 48929945346069) (lf 1130512369261789222) (lf 48929945346069) (lf 48929945346069)) (lf 15839371460) (lf 3211535) (lf 9150485875051465343020)) (node (node (lf 1515697) (lf 7674728314962298044424) (lf 1515697) (lf 1515697)) (lf 50033349713947) (lf 3178833) (lf 8633977046484216512566)) (node (node (lf 34638307581975) (lf 107764488110106) (lf 34638307581975) (lf 34638307581975)) (lf 1117024664420122824) (lf 102265050841116) (lf 8855392028460266979400))) (node (node (node (lf 9739988966106397196292) (lf 137997836189704) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125358554284229) (lf 16577781943) (lf 94568200896536)) (node (node (lf 15944730714125) (lf 138001058758704) (lf 15944730714125) (lf 15944730714125)) (lf 101553901350691461298454544) (lf 3522845) (lf 8634112148975479734316)) (node (node (lf 15839109284) (lf 12348243980) (lf 15839109284) (lf 15839109284)) (lf 193520556769360) (lf 3514795) (lf 8486529194683838267446)) (node (node (lf 136902151184567) (lf 855785095410728998) (lf 136902151184567) (lf 136902151184567)) (lf 16175177933) (lf 116560312827956) (lf 116561923440716))) (node (node (node (lf 1140957193) (lf 137999849668620) (lf 1140957193) (lf 1140957193)) (lf 48933703852101) (lf 17249018097) (lf 8855392002071987912728)) (node (node (lf 2617548835) (lf 138001460691006) (lf 2617548835) (lf 2617548835)) (lf 12544308436063486623812) (lf 3391797) (lf 7822320306140008218676)) (node (node (lf 11215908654132681342992) (lf 675621310784782356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15369789637) (lf 3375481) (lf 116560715481146)) (node (node (lf 1414164371814629418) (lf 104458571202602) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 62129856716849) (lf 116560715481146) (lf 9150593983432754987092))) (node (node (node (lf 99516339658901) (lf 1130517865746268182) (lf 99516339658901) (lf 99516339658901)) (lf 58829979639883) (lf 3514795) (lf 102265050841116)) (node (node (lf 15503646887) (lf 7305658325498614562824) (lf 15503646887) (lf 15503646887)) (lf 135254024700054) (lf 3522881) (lf 119858847760436)) (node (node (lf 12550840499) (lf 828753600967917590) (lf 12550840499) (lf 12550840499)) (lf 9076870067985174806694) (lf 3383707) (lf 9150539929242110165056)) (node (node (lf 1581121) (lf 936856486981271620) (lf 1581121) (lf 1581121)) (lf 974947) (lf 136353133035596) (lf 125358956118106)))) (node (node (node (node (lf 872488965) (lf 136354743648356) (lf 872488965) (lf 872488965)) (node (lf 55530505183301) (lf 1071964470836396100) (lf 55530505183301) (lf 55530505183301)) (lf 958549) (lf 1884262)) (node (node (lf 84122774184073) (lf 1130525563401519142) (lf 84122774184073) (lf 84122774184073)) (lf 5302214727) (lf 3326223) (lf 8412670155297269645356)) (node (node (lf 58827831877675) (lf 8781541966586139164680) (lf 58827831877675) (lf 58827831877675)) (lf 137453853434066) (lf 3424597) (lf 9150503894947532996662)) (node (node (lf 105015777091735) (lf 855774093314965540) (lf 105015777091735) (lf 105015777091735)) (lf 1630363545429098538) (lf 1277980) (lf 9150593976835685220424))) (node (node (node (lf 9740205143287027277830) (lf 137997836435464) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 98531217785703672605851654) (lf 206716307161204) (lf 100065759117336)) (node (node (lf 4228112411) (lf 1130517867491098672) (lf 4228112411) (lf 4228112411)) (lf 123159329734856) (lf 3309861) (lf 131952938975276)) (node (node (lf 4228259887) (lf 91262283989004) (lf 4228259887) (lf 4228259887)) (lf 1859683) (lf 3506533) (lf 8634112154473037873206)) (node (node (lf 12953526453) (lf 936849888703545382) (lf 12953526453) (lf 12953526453)) (lf 15906480301) (lf 128654940913716) (lf 123158993305676))) (node (node (node (lf 5435957257) (lf 138001997414412) (lf 5435957257) (lf 5435957257)) (lf 114912455614661) (lf 17248952513) (lf 8486511163792654336024)) (node (node (lf 55528894275619) (lf 138001997447238) (lf 55528894275619) (lf 55528894275619)) (lf 12544308436063486509076) (lf 3522869) (lf 109963242962996)) (node (node (lf 16174686381) (lf 101165002080276) (lf 16174686381) (lf 16174686381)) (lf 130307497435301) (lf 3473785) (lf 125356808634426)) (node (node (lf 16778772667) (lf 101166881636400) (lf 16778772667) (lf 16778772667)) (lf 16175194349) (lf 1523770) (lf 9150611997831264501844))) (node (node (node (lf 98966516727957) (lf 16844668954) (lf 98966516727957) (lf 98966516727957)) (lf 12175328519692063703115) (lf 3211529) (lf 125354795368476)) (node (node (lf 11879637129) (lf 792708307113869320) (lf 11879637129) (lf 11879637129)) (lf 53332287332377) (lf 3293509) (lf 123157382692916)) (node (node (lf 1387172460461703188) (lf 855785094336987158) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 16175128777) (lf 98966247473176) (lf 123158187999296)) (node (node (lf 21475369008) (lf 114361558040656) (lf 21475369008) (lf 21475369008)) (lf 811059) (lf 125358553464916) (lf 128657491050586)))) (node (node (node (node (lf 1409392645) (lf 136354877866086) (lf 1409392645) (lf 1409392645)) (lf 97926681115943859833552900) (lf 2007253) (lf 1917034)) (node (node (lf 12416393353) (lf 104461456883754) (lf 12416393353) (lf 12416393353)) (lf 7449862223) (lf 3162391) (lf 8412697176895033917484)) (node (node (lf 1417261) (lf 81366679191564) (lf 1417261) (lf 1417261)) (lf 12913153249393756454942) (lf 3178841) (lf 8486457137089800208438)) (node (node (lf 9076653869361651925142) (lf 7231979450987862016036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 137454927315179) (lf 116559775957036) (lf 126457259802696))) (node (node (node (lf 24740957888517) (lf 1130512367248523272) (lf 24740957888517) (lf 24740957888517)) (lf 15436677319) (lf 2056427) (lf 105563317338136)) (node (node (lf 12953297049) (lf 138001998348358) (lf 12953297049) (lf 12953297049)) (lf 1728595) (lf 3260711) (lf 7822239241346715402292)) (node (node (lf 7449468971) (lf 104457765732364) (lf 7449468971) (lf 7449468971)) (lf 15504023779) (lf 3244399) (lf 136351656640566)) (node (node (lf 136901614280857) (lf 7231979452087373643814) (lf 136901614280857) (lf 136901614280857)) (lf 62129856929839) (lf 112162400469046) (lf 9150621000632472748108))) (node (node (node (lf 1220629) (lf 138003608223756) (lf 1220629) (lf 1220629)) (lf 114912455614601) (lf 3195139) (lf 125354526933016)) (node (node (lf 12148121765) (lf 16845045834) (lf 12148121765) (lf 12148121765)) (lf 1098995421161226388) (lf 3391803) (lf 8265096207105371308084)) (node (node (lf 1466419) (lf 792714901499232276) (lf 1466419) (lf 1466419)) (lf 65428391780423) (lf 3219847) (lf 8855491099955487916090)) (node (node (lf 34638576148527) (lf 7674728336952530599984) (lf 34638576148527) (lf 34638576148527)) (lf 16175177937) (lf 123158724870216) (lf 126458065109076))) (node (node (node (lf 954862087519273109) (lf 138004682096666) (lf 954862087519273109) (lf 954862087519273109)) (lf 42336231399437) (lf 3326217) (lf 7527109346167288709164)) (node (node (lf 1368201) (lf 936849886690279432) (lf 1368201) (lf 1368201)) (lf 66526963769417) (lf 3227975) (lf 128654940913716)) (node (node (lf 99517816152213) (lf 91262283989018) (lf 99517816152213) (lf 99517816152213)) (lf 16175112393) (lf 116558433779736) (lf 136352327729216)) (node (node (lf 17248559295) (lf 882809985535868990) (lf 17248559295) (lf 17248559295)) (lf 2023651) (lf 123159932829786) (lf 125359358771296))))) (node (node (node (node (node (lf 286725) (lf 136354475212896) (lf 286725) (lf 286725)) (node (lf 4765294659) (lf 891817185730150462) (lf 4765294659) (lf 4765294659)) (lf 2056371) (lf 1785946)) (node (node (lf 12282175639) (lf 134702523793446) (lf 12282175639) (lf 12282175639)) (lf 130306155323589) (lf 3293453) (lf 105564659515436)) (node (node (lf 1515685) (lf 855758701897170952) (lf 1515685) (lf 1515685)) (lf 12691900407449987383320) (lf 3195211) (lf 7379562420672666271798)) (node (node (lf 1098979476296204436) (lf 5905924122) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 2040049) (lf 1245208) (lf 112163608428616))) (node (node (node (lf 188423) (lf 138001997799494) (lf 188423) (lf 188423)) (lf 1026937276964864197) (lf 2040055) (lf 7822194189957278826520)) (node (node (lf 10404368998033204142098) (lf 16845045802) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 62128917192777) (lf 3195163) (lf 123156845821996)) (node (node (lf 11812577444) (lf 91262015455244) (lf 11812577444) (lf 11812577444)) (lf 53332690018385) (lf 3408225) (lf 8634085132875273601078)) (node (node (lf 12416639157) (lf 101166210170918) (lf 12416639157) (lf 12416639157)) (lf 15906726093) (lf 102266661453876) (lf 8634031101774372962380))) (node (node (node (lf 139271) (lf 137998775795724) (lf 139271) (lf 139271)) (lf 48933703852103) (lf 2056429) (lf 109961363914776)) (node (node (lf 15033663640) (lf 1130512370872401982) (lf 15033663640) (lf 15033663640)) (lf 1744981) (lf 3178801) (lf 100067638165556)) (node (node (lf 62126769446957) (lf 936853181466918924) (lf 62126769446957) (lf 62126769446957)) (lf 1603345245797105700) (lf 3539313) (lf 112162668904506)) (node (node (lf 9150449853405433594008) (lf 12348637226) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16108085478) (lf 128655075131446) (lf 136353133035596))) (node (node (node (lf 46732801187861) (lf 138001058545686) (lf 46732801187861) (lf 46732801187861)) (lf 14027399305) (lf 3416479) (lf 7527082315773431414812)) (node (node (lf 10846928735012479320070) (lf 138004682096728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 135254830104774) (lf 3375425) (lf 116560312827956)) (node (node (lf 3959840803) (lf 7231979442191768993812) (lf 3959840803) (lf 3959840803)) (lf 16040911015) (lf 3473789) (lf 109964048269376)) (node (node (lf 12886466746) (lf 104465953390654) (lf 12886466746) (lf 12886466746)) (lf 141303419117745) (lf 123158993305676) (lf 136353669906516)))) (node (node (node (node (lf 548883) (lf 9150639028225121796196) (lf 548883) (lf 548883)) (node (lf 1613893) (lf 7674737355146901635140) (lf 1613893) (lf 1613893)) (lf 9224480056518695862450) (lf 136354743648356)) (node (node (lf 48929945346057) (lf 137999849963558) (lf 48929945346057) (lf 48929945346057)) (lf 5436465227) (lf 3244303) (lf 109962706092076)) (node (node (lf 1450121) (lf 882780299661443080) (lf 1450121) (lf 1450121)) (lf 1558297154224275530) (lf 3244369) (lf 9150485880549023481910)) (node (node (lf 65425170161703) (lf 12348751898) (lf 65425170161703) (lf 65425170161703)) (lf 1925227) (lf 116558702215196) (lf 9150539933640156676168))) (node (node (node (lf 79791760533807327459983364) (lf 1130485978969063432) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125358554316997) (lf 2023607) (lf 98966247473176)) (node (node (lf 156132597514252) (lf 1130507971886301232) (lf 156132597514252) (lf 156132597514252)) (lf 123709085556937) (lf 3178789) (lf 126455380754476)) (node (node (lf 129754184655012) (lf 104457765601292) (lf 129754184655012) (lf 129754184655012)) (lf 15101321425) (lf 3391845) (lf 8634103147273783115830)) (node (node (lf 12416639129) (lf 882806693175001126) (lf 12416639129) (lf 12416639129)) (lf 16175177901) (lf 119858847760436) (lf 119860458373196))) (node (node (node (lf 3288473613) (lf 16844668940) (lf 3288473613) (lf 3288473613)) (lf 44535120437257) (lf 17249018081) (lf 9150539907251877609496)) (node (node (lf 2885984291) (lf 1130525565012131902) (lf 2885984291) (lf 2885984291)) (lf 12544308436063486623764) (lf 3424565) (lf 8265042163909842763828)) (node (node (lf 11216124826914795126800) (lf 7010438369321756573716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 130307497681093) (lf 3408249) (lf 8634058113476532584506)) (node (node (lf 1414164371814629402) (lf 1071961172301299754) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 202317723713616) (lf 119859250413626) (lf 123159530176596))) (node (node (node (lf 117108525703317) (lf 1130534358420930582) (lf 117108525703317) (lf 117108525703317)) (lf 58829979607107) (lf 3547567) (lf 105563585773596)) (node (node (lf 12416508069) (lf 7674593206973476683784) (lf 12416508069) (lf 12416508069)) (lf 135254830006422) (lf 3547567) (lf 8486511179185817124916)) (node (node (lf 12550856883) (lf 792716001010860054) (lf 12550856883) (lf 12550856883)) (lf 16175128805) (lf 12214255623) (lf 116561118134336)) (node (node (lf 175926223028272) (lf 936857586492899398) (lf 175926223028272) (lf 175926223028272)) (lf 974931) (lf 1671244) (lf 8634112174264247173210)))) (node (node (node (node (lf 1409359877) (lf 8855491124144743727206) (lf 1409359877) (lf 1409359877)) (node (lf 55531042054213) (lf 936857580050448454) (lf 55531042054213) (lf 55531042054213)) (lf 958517) (lf 1080992560946429959)) (node (node (lf 10268893321) (lf 1130534359494672422) (lf 10268893321) (lf 10268893321)) (lf 6375989323) (lf 3178773) (lf 8634031084182186917932)) (node (node (lf 10994520702001000833058) (lf 936823495189987336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 16779034843) (lf 3473749) (lf 112162400469046)) (node (node (lf 100617327796375) (lf 7010555471708161441828) (lf 100617327796375) (lf 100617327796375)) (lf 1630361895557480490) (lf 98967589650476) (lf 123158724870216))) (node (node (node (lf 13490135177) (lf 1130500272620437512) (lf 13490135177) (lf 13490135177)) (lf 12027736546106405347334) (lf 1693419988264583256) (lf 102264782405656)) (node (node (lf 6375596059) (lf 138000521166896) (lf 6375596059) (lf 6375596059)) (lf 131955422757064) (lf 3162407) (lf 136350985551916)) (node (node (lf 7449485359) (lf 101166210138124) (lf 7449485359) (lf 7449485359)) (lf 6913040483) (lf 3539301) (lf 126456051843126)) (node (node (lf 106115288703129) (lf 101166210547750) (lf 106115288703129) (lf 106115288703129)) (lf 8855504637150434525356) (lf 131953475846196) (lf 8855464088253328293964))) (node (node (node (lf 5436219409) (lf 16844931084) (lf 5436219409) (lf 5436219409)) (lf 13490512069) (lf 17248821441) (lf 9150593950447406153752)) (node (node (lf 55528894341157) (lf 1130517868967493702) (lf 55528894341157) (lf 55528894341157)) (lf 117112149942421) (lf 3359031) (lf 8265060178308352278580)) (node (node (lf 132504104607917) (lf 738671705568083988) (lf 132504104607917) (lf 132504104607917)) (lf 1892455) (lf 3506553) (lf 8634112156672061128762)) (node (node (lf 16778748082) (lf 7231979457584931782704) (lf 16778748082) (lf 16778748082)) (lf 17248952559) (lf 1572928) (lf 125358553464916))) (node (node (node (lf 116558702772373) (lf 138000520839194) (lf 116558702772373) (lf 116558702772373)) (lf 1679437) (lf 3227913) (lf 126454307012636)) (node (node (lf 1450151) (lf 855785093397463048) (lf 1450151) (lf 1450151)) (lf 66526426865737) (lf 3342661) (lf 125356405981236)) (node (node (lf 11363716796102272647188) (lf 891813891356016662) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1974503) (lf 100065759117336) (lf 125357211287616)) (node (node (lf 106115691389105) (lf 1071971072872398928) (lf 106115691389105) (lf 106115691389105)) (lf 679987) (lf 128657088397396) (lf 131956025983066)))) (node (node (node (node (lf 2483134469) (lf 131957099724906) (lf 2483134469) (lf 2483134469)) (lf 117111747322053) (lf 2007221) (lf 2031736)) (node (node (lf 828746454143238280) (lf 138001460477994) (lf 828746454143238280) (lf 828746454143238280)) (lf 1712209) (lf 3211543) (lf 8634058105779951190060)) (node (node (lf 26941055131685) (lf 855765297221763084) (lf 26941055131685) (lf 26941055131685)) (lf 12913153249393756454942) (lf 3277145) (lf 8634031089679745056822)) (node (node (lf 9076626847213796245654) (lf 7674701308757696561188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 137454793089250) (lf 123156845821996) (lf 128656283091016))) (node (node (node (lf 42334217805837) (lf 137997836697608) (lf 42334217805837) (lf 42334217805837)) (lf 1646665) (lf 2056411) (lf 7822320290746845429784)) (node (node (lf 15100780697) (lf 114361558278224) (lf 15100780697) (lf 15100780697)) (lf 6107603027) (lf 3309863) (lf 8043600170231632674868)) (node (node (lf 4228243495) (lf 855780690384781324) (lf 4228243495) (lf 4228243495)) (lf 15772459235) (lf 3285391) (lf 7379562422871689527354)) (node (node (lf 12953526425) (lf 855775194571587622) (lf 12953526425) (lf 12953526425)) (lf 110620845065368920025317422) (lf 116560447045686) (lf 126457528238156))) (node (node (node (lf 29139004465171) (lf 134700106858516) (lf 29139004465171) (lf 29139004465171)) (lf 13490512009) (lf 3219847) (lf 126454038577176)) (node (node (lf 15369347237) (lf 138003608223818) (lf 15369347237) (lf 15369347237)) (lf 134154714382484) (lf 3473723) (lf 8412670159695316156468)) (node (node (lf 3691421747) (lf 855765297221943316) (lf 3691421747) (lf 3691421747)) (lf 65428391780391) (lf 3375485) (lf 128655343566906)) (node (node (lf 34638576148511) (lf 882802289893998640) (lf 34638576148511) (lf 34638576148511)) (lf 16175177905) (lf 125357748158536) (lf 9150639019429028773972))) (node (node (node (lf 1237015) (lf 137999715483684) (lf 1237015) (lf 1237015)) (lf 44535388872717) (lf 3178765) (lf 8043618180232095678508)) (node (node (lf 12416589989) (lf 101164197281800) (lf 12416589989) (lf 12416589989)) (lf 53332287234073) (lf 3260743) (lf 131953475846196)) (node (node (lf 101716973625493) (lf 101166210138138) (lf 101716973625493) (lf 101716973625493)) (lf 1974501) (lf 119856968712216) (lf 7822338331533634011208)) (node (node (lf 12953526449) (lf 7674728344649111994430) (lf 12953526449) (lf 12953526449)) (lf 2023635) (lf 125358956118106) (lf 126458870415456))))) (node (node (node (node (node (lf 548869) (lf 8634112179761805312100) (lf 548869) (lf 548869)) (node (lf 5033730115) (lf 936853182003937342) (lf 5033730115) (lf 5033730115)) (lf 1859795) (lf 128657893703776)) (node (node (lf 12215058583) (lf 138001058676774) (lf 12215058583) (lf 12215058583)) (lf 13960323268) (lf 3326221) (lf 7822320301741961707564)) (node (node (lf 1351817) (lf 8781505937789120135176) (lf 1351817) (lf 1351817)) (lf 52232909905947) (lf 3457357) (lf 7822320307239519846454)) (node (node (lf 1499191) (lf 101166881308698) (lf 1499191) (lf 1499191)) (lf 1974473) (lf 98966515908636) (lf 8265096218100487585864))) (node (node (node (lf 319495) (lf 16845283402) (lf 319495) (lf 319495)) (lf 116561924391109) (lf 16712130743) (lf 8264916047727113371672)) (node (node (lf 10404369013426501148690) (lf 138003608223786) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101553310987325458780586000) (lf 3277083) (lf 9150611975841031946284)) (node (node (lf 129754184655012) (lf 2818785292) (lf 129754184655012) (lf 129754184655012)) (lf 193520556818520) (lf 3440993) (lf 9150593966940080570422)) (node (node (lf 101717107974297) (lf 91264431505446) (lf 101717107974297) (lf 101717107974297)) (lf 15906726061) (lf 109963242962996) (lf 8855392030659290234956))) (node (node (node (lf 647185) (lf 16844537868) (lf 647185) (lf 647185)) (lf 44535120453641) (lf 2105581) (lf 112160387203096)) (node (node (lf 15033958556) (lf 138001460576318) (lf 15033958556) (lf 15033958556)) (lf 48933972369477) (lf 3211569) (lf 105565196386356)) (node (node (lf 62125695672337) (lf 104459510726668) (lf 62125695672337) (lf 62125695672337)) (lf 13134604253569890156580) (lf 3359091) (lf 8412670162993851039802)) (node (node (lf 34638576050203) (lf 12348751914) (lf 34638576050203) (lf 34638576050203)) (lf 16040935654) (lf 131953610063926) (lf 8412697198885266473044))) (node (node (node (lf 83418980732527781374738436) (lf 1130507970141470742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 50033081294923) (lf 3449251) (lf 98966515908636)) (node (node (lf 10847144907794593103878) (lf 1130534363252768862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 122059885166742) (lf 3408193) (lf 8265123228703135580212)) (node (node (lf 3959840787) (lf 82466190868502) (lf 3959840787) (lf 3959840787)) (lf 16577781959) (lf 3506557) (lf 112163071557696)) (node (node (lf 12886466742) (lf 1071961177267748926) (lf 12886466742) (lf 12886466742)) (lf 9445818464107209818288) (lf 125358016593996) (lf 123159932829786)))) (node (node (node (node (lf 548899) (lf 128658162139236) (lf 548899) (lf 548899)) (node (lf 55530505150531) (lf 891820484265033796) (lf 55530505150531) (lf 55530505150531)) (lf 991349) (lf 1867876)) (node (node (lf 48929945329673) (lf 1130517866820010022) (lf 48929945329673) (lf 48929945329673)) (lf 5436465223) (lf 3260687) (lf 112161729380396)) (node (node (lf 1515657) (lf 7674737322161552801800) (lf 1515657) (lf 1515657)) (lf 1558297154224275482) (lf 3342673) (lf 109963377180726)) (node (node (lf 11437512784544503578646) (lf 747687700915863588) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 61030076801067) (lf 123155772080156) (lf 116561655005256))) (node (node (node (lf 9740205138888510980100) (lf 137997836304392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1630279) (lf 2039929) (lf 8412535036313332006936)) (node (node (lf 1286292) (lf 1130512369932877872) (lf 1286292) (lf 1286292)) (lf 132506252353741) (lf 3195173) (lf 9150638997438796218412)) (node (node (lf 3288719403) (lf 5905793036) (lf 3288719403) (lf 3288719403)) (lf 17248821457) (lf 3424613) (lf 9150611981338590085174)) (node (node (lf 16711622839) (lf 891813892429758502) (lf 16711622839) (lf 16711622839)) (lf 15906676941) (lf 123157382692916) (lf 8412724216084984234060))) (node (node (node (lf 5435957261) (lf 138000520839180) (lf 5435957261) (lf 5435957261)) (lf 48933166948361) (lf 17249018049) (lf 116558433779736)) (node (node (lf 2886000675) (lf 1071961172771455038) (lf 2886000675) (lf 2886000675)) (lf 102762974708232082422267924) (lf 3473717) (lf 8633977045384704884788)) (node (node (lf 11216124835161333678096) (lf 738671705165348884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 125909316706469) (lf 3424633) (lf 119859250413626)) (node (node (lf 1414162721943142426) (lf 891813893100847152) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 202317723713584) (lf 123157785346106) (lf 8634103163766457532500))) (node (node (node (lf 117110136316053) (lf 137999849668634) (lf 117110136316053) (lf 117110136316053)) (lf 12175256455500821782594) (lf 3383707) (lf 7822338307344378200092)) (node (node (lf 1368229) (lf 7231916385199915925512) (lf 1368229) (lf 1368229)) (lf 53332287332425) (lf 3178821) (lf 8634085131775761973300)) (node (node (lf 1482805) (lf 101165136429078) (lf 1482805) (lf 1482805)) (lf 15504023753) (lf 85772107743256) (lf 119859653066816)) (node (node (lf 21475369022) (lf 108863999901766) (lf 21475369022) (lf 21475369022)) (lf 974899) (lf 119860995244116) (lf 8855473103149164445786)))) (node (node (node (node (lf 2483101701) (lf 128658296356966) (lf 2483101701) (lf 2483101701)) (node (lf 55531042086981) (lf 8781587036667273412678) (lf 55531042086981) (lf 55531042086981)) (lf 2040053) (lf 131957099724906)) (node (node (lf 12416393367) (lf 138000520839210) (lf 12416393367) (lf 12416393367)) (lf 7449731147) (lf 3227925) (lf 9150539918246993887276)) (node (node (lf 10994736874783114616866) (lf 8781587002582412951560) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 16779010258) (lf 3490133) (lf 8265096208204882935862)) (node (node (lf 7010591510958326464662) (lf 936849888569327652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407546245347) (lf 100067101294636) (lf 9150611991234194735176))) (node (node (node (lf 13423018121) (lf 138001058430984) (lf 13423018121) (lf 13423018121)) (lf 12027736546106338197510) (lf 206716307144792) (lf 7379562404179991855128)) (node (node (lf 4228112407) (lf 1130525564072607792) (lf 4228112407) (lf 4228112407)) (lf 131956429430988) (lf 3211559) (lf 7379517383576880857140)) (node (node (lf 3154468903) (lf 96760244813836) (lf 3154468903) (lf 3154468903)) (lf 7181475939) (lf 3359083) (lf 128655075131446)) (node (node (lf 12416622745) (lf 999900283486847014) (lf 12416622745) (lf 12416622745)) (lf 1957999) (lf 102266795671606) (lf 9150611993433217990732))) (node (node (node (lf 1543675923) (lf 138002668584972) (lf 1543675923) (lf 1543675923)) (lf 110514274869385) (lf 1157561459784024256) (lf 123155503644696)) (node (node (lf 10773132750418740527108) (lf 1130534361642156102) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 134154714497220) (lf 3522871) (lf 9150503893848021368884)) (node (node (lf 16174817457) (lf 747678904822841364) (lf 16174817457) (lf 16174817457)) (lf 61029808365639) (lf 3539321) (lf 8855473085556978401338)) (node (node (lf 1564735) (lf 855780692129726512) (lf 1564735) (lf 1564735)) (lf 16175194321) (lf 112163608428616) (lf 8634112170965712289876))) (node (node (node (lf 116560313385109) (lf 16845832218) (lf 116560313385109) (lf 116560313385109)) (lf 44535388921925) (lf 3260681) (lf 98967589650476)) (node (node (lf 12416508041) (lf 882806691161735176) (lf 12416508041) (lf 12416508041)) (lf 48933972287513) (lf 3162439) (lf 126455917625396)) (node (node (lf 1387172460461588500) (lf 90162772344858) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 2040039) (lf 102264782405656) (lf 126456722931776)) (node (node (lf 12953575609) (lf 130854232637528) (lf 12953575609) (lf 12953575609)) (lf 13651122103079349665842) (lf 136353669906516) (lf 136354072559706)))) (node (node (node (node (lf 4630618117) (lf 136355146301546) (lf 4630618117) (lf 4630618117)) (lf 125907840344261) (lf 8121147495) (lf 7822122132363240767512)) (node (node (lf 50031738724379) (lf 138001997414442) (lf 50031738724379) (lf 50031738724379)) (lf 53331750395977) (lf 3227927) (lf 119858310889516)) (node (node (lf 26941055131661) (lf 82465117093900) (lf 26941055131661) (lf 26941055131661)) (lf 15101321435) (lf 3359067) (lf 9150539923744552026166)) (node (node (lf 9076653869361651826838) (lf 855774095059959844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 137454927306978) (lf 136350985551916) (lf 9150666034429723279432))) (node (node (node (lf 9887652997286160605188) (lf 1130517864806744072) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 44535120453701) (lf 2056379) (lf 8265042148516679974936)) (node (node (lf 15101075613) (lf 12348989528) (lf 15101075613) (lf 15101075613)) (lf 1745107) (lf 3162411) (lf 8264961099116549947444)) (node (node (lf 7449468967) (lf 114361557975052) (lf 7449468967) (lf 7449468967)) (lf 15772475619) (lf 3408241) (lf 109963645616186)) (node (node (lf 16711688377) (lf 8781505954281794551846) (lf 16711688377) (lf 16711688377)) (lf 132507192090855) (lf 119858981978166) (lf 128656551526476))) (node (node (node (lf 29139004497941) (lf 1130494776001740822) (lf 29139004497941) (lf 29139004497941)) (lf 14027399365) (lf 3252619) (lf 128653061865496)) (node (node (lf 15369412773) (lf 138004682096714) (lf 15369412773) (lf 15369412773)) (lf 14967005383) (lf 3522875) (lf 8486457135990288580660)) (node (node (lf 3959857203) (lf 7010555462912068419604) (lf 3959857203) (lf 3959857203)) (lf 61029808136231) (lf 3391869) (lf 131953878499386)) (node (node (lf 11732412989545260630046) (lf 936845485422542896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 132507057660081) (lf 128656283091016) (lf 128657088397396))) (node (node (node (lf 84022336846697872777953286) (lf 1130500274499485732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1495239061920104516) (lf 3195149) (lf 8633913990591875072044)) (node (node (lf 11879620745) (lf 7231979435594699227144) (lf 11879620745) (lf 11879620745)) (lf 66526963769369) (lf 3293511) (lf 136351522422836)) (node (node (lf 1098979476296319140) (lf 96760244813850) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2040037) (lf 123155503644696) (lf 8633995070778330677320)) (node (node (lf 17248559289) (lf 882809986475393086) (lf 17248559289) (lf 17248559289)) (lf 2023603) (lf 1053962166686400519) (lf 128657893703776))))) (node (node (node (node (node (lf 548871) (lf 8855473108646722584676) (lf 548871) (lf 548871)) (node (lf 5033746499) (lf 8781587032269226901566) (lf 5033746499) (lf 5033746499)) (lf 1859763) (lf 1835104)) (node (node (lf 1253401) (lf 1130507971215212582) (lf 1253401) (lf 1253401)) (lf 15839396045) (lf 3162383) (lf 8265042159511796252716)) (node (node (lf 12416589961) (lf 7305793433487435923464) (lf 12416589961) (lf 12416589961)) (lf 52232909840411) (lf 3490125) (lf 8265042165009354391606)) (node (node (lf 34638307680295) (lf 96762929217562) (lf 34638307680295) (lf 34638307680295)) (lf 2040009) (lf 100066027552796) (lf 8634031099575349706824))) (node (node (node (lf 581639) (lf 138003608412254) (lf 581639) (lf 581639)) (lf 125358017413317) (lf 2023655) (lf 9150359763266782461976)) (node (node (lf 1286173) (lf 138004682096682) (lf 1286173) (lf 1286173)) (lf 101553901350691461298487312) (lf 3293467) (lf 125355869110316)) (node (node (lf 15839133869) (lf 96760244682764) (lf 15839133869) (lf 15839133869)) (lf 193520556818512) (lf 3490145) (lf 123157516910646)) (node (node (lf 12953526455) (lf 828759099599880230) (lf 12953526455) (lf 12953526455)) (lf 16175177957) (lf 112162266251316) (lf 9150539935839179931724))) (node (node (node (lf 9961593105864873607174) (lf 137999715434508) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 48933166964745) (lf 140754267570412) (lf 8265096191712208519192)) (node (node (lf 15033958552) (lf 1130517868430622782) (lf 15033958552) (lf 15033958552)) (lf 48933972254741) (lf 3309873) (lf 7527172400960118521908)) (node (node (lf 62126769446929) (lf 675621309711040532) (lf 62126769446929) (lf 62126769446929)) (lf 1603345245796859940) (lf 3252619) (lf 9150539925943575281722)) (node (node (lf 32439015923739) (lf 882809985133166634) (lf 32439015923739) (lf 32439015923739)) (lf 1974385) (lf 1490998) (lf 8412724220483030745172))) (node (node (node (lf 83418980840614172431630340) (lf 137998776221718) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 58829979623499) (lf 3482023) (lf 100066027552796)) (node (node (lf 10847144912193109417990) (lf 828753600028393480) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 135254830104726) (lf 3440961) (lf 9150566944242804670516)) (node (node (lf 12282405043) (lf 738672805079711766) (lf 12282405043) (lf 12282405043)) (lf 131407143297191) (lf 3539325) (lf 8412670166292385923136)) (node (node (lf 12819316918) (lf 891820490707484740) (lf 12819316918) (lf 12819316918)) (lf 974965) (lf 128656551526476) (lf 8855464095949909688410)))) (node (node (node (node (lf 9518817198302440767492) (lf 131956697071716) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 46734412161093) (lf 936856480538820676) (lf 46734412161093) (lf 46734412161093)) (lf 958565) (lf 1053968763756265479)) (node (node (lf 10268893333) (lf 137999850078246) (lf 10268893333) (lf 10268893333)) (lf 7449747535) (lf 3293455) (lf 8265096202707324796972)) (node (node (lf 828759099600830600) (lf 891787498916200456) (lf 828759099600830600) (lf 828759099600830600)) (lf 1558295504352788506) (lf 3391829) (lf 8486421108292781178934)) (node (node (lf 101717107957911) (lf 828753601907441700) (lf 101717107957911) (lf 101717107957911)) (lf 61030076604459) (lf 128653330300956) (lf 8412724213885960978504))) (node (node (node (lf 9740205143286557491204) (lf 1130494775062216712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12027628456416746422278) (lf 1693419988264583256) (lf 8633895965198249279512)) (node (node (lf 2080595991) (lf 138000521052208) (lf 2080595991) (lf 2080595991)) (lf 1080987069898653896) (lf 3227941) (lf 128654404042796)) (node (node (lf 3288719399) (lf 855774093314916364) (lf 3288719399) (lf 3288719399)) (lf 140752589668560) (lf 3457381) (lf 125356540198966)) (node (node (lf 136901614297241) (lf 101166210433062) (lf 136901614297241) (lf 136901614297241)) (lf 15906676909) (lf 125356405981236) (lf 9150593979034708475980))) (node (node (node (lf 3288473609) (lf 16845832204) (lf 3288473609) (lf 3288473609)) (lf 48933703852041) (lf 17248952545) (lf 8412724187497681911832)) (node (node (lf 1351717) (lf 1130534361105285182) (lf 1351717) (lf 1351717)) (lf 12544308434414017740820) (lf 3506485) (lf 9150485879449511854132)) (node (node (lf 12953460909) (lf 792714901499101204) (lf 12953460909) (lf 12953460909)) (lf 15369543845) (lf 3449251) (lf 9150611983537613340730)) (node (node (lf 137451705688242) (lf 936849889374634032) (lf 137451705688242) (lf 137451705688242)) (lf 202317723467824) (lf 136351925076026) (lf 8855464092651374805076))) (node (node (node (lf 117110136348821) (lf 7852081178) (lf 117110136348821) (lf 117110136348821)) (lf 12175328513094859710530) (lf 3178761) (lf 116558702215196)) (node (node (lf 12416589991) (lf 7674638242969750470664) (lf 12416589991) (lf 12416589991)) (lf 66526963769429) (lf 3195205) (lf 9150593965840568942644)) (node (node (lf 1387172460461703204) (lf 82468338483222) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1892581) (lf 94568200896536) (lf 8412724209487914467392)) (node (node (lf 175926223028272) (lf 1071965575314260038) (lf 175926223028272) (lf 175926223028272)) (lf 811091) (lf 123159530176596) (lf 8855491117547673960538)))) (node (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (node (lf 97926090784102505085681668) (lf 114355115524170) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2007269) (lf 136355146301546)) (node (node (lf 10268876937) (lf 16845832234) (lf 10268876937) (lf 10268876937)) (lf 7449731143) (lf 3293461) (lf 116559775957036)) (node (node (lf 10994736881380318601250) (lf 81365605449740) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1826911) (lf 3539285) (lf 8412670160794827784246)) (node (node (lf 9076653869361651925158) (lf 101166076330020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1126030764565946594) (lf 837764092583575559) (lf 125357748158536))) (node (node (node (lf 24740957921293) (lf 1130507969201946632) (lf 24740957921293) (lf 24740957921293)) (lf 15503794375) (lf 1153058410315284664) (lf 7822284261949826400280)) (node (node (lf 6375596055) (lf 138001461477438) (lf 6375596055) (lf 6375596055)) (lf 131956429430984) (lf 3227943) (lf 7527091336166825705524)) (node (node (lf 4228243499) (lf 12348375052) (lf 4228243499) (lf 4228243499)) (lf 6778806339) (lf 3457387) (lf 131953610063926)) (node (node (lf 16711622837) (lf 1071957877524906022) (lf 16711622837) (lf 16711622837)) (lf 62129856929895) (lf 109963377180726) (lf 125358016593996))) (node (node (node (lf 1812127763) (lf 16845045772) (lf 1812127763) (lf 1812127763)) (lf 14027399367) (lf 3187075) (lf 9150611964845915668504)) (node (node (lf 10773348923200854310916) (lf 138002668585034) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 134154714497172) (lf 3359035) (lf 112162266251316)) (node (node (lf 131954281685164) (lf 828753600833699860) (lf 131954281685164) (lf 131954281685164)) (lf 61029808365607) (lf 3187075) (lf 126456320278586)) (node (node (lf 35738356244535) (lf 8781505959779352690736) (lf 35738356244535) (lf 35738356244535)) (lf 16175194289) (lf 116561655005256) (lf 9150621005030519259220))) (node (node (node (lf 116560313417877) (lf 16844931098) (lf 116560313417877) (lf 116560313417877)) (lf 44535388921869) (lf 3293449) (lf 100067101294636)) (node (node (lf 1515687) (lf 891813890416492552) (lf 1515687) (lf 1515687)) (lf 66526426865689) (lf 3211591) (lf 9150639001836842729524)) (node (node (lf 101716973740181) (lf 792723697592205338) (lf 101716973740181) (lf 101716973740181)) (lf 1892553) (lf 109961363914776) (lf 128655746220096)) (node (node (lf 12953575601) (lf 7305793463174249873470) (lf 12953575601) (lf 12953575601)) (lf 2056439) (lf 1736788) (lf 9150612004428334268512)))) (node (node (node (node (lf 4630683653) (lf 136355548954736) (lf 4630683653) (lf 4630683653)) (lf 125908377215173) (lf 8121147447) (lf 85772107743256)) (node (node (lf 50031738740763) (lf 16844931114) (lf 50031738740763) (lf 50031738740763)) (lf 62127843418185) (lf 3277079) (lf 8634085127377715462188)) (node (node (lf 24741897609229) (lf 82466190835724) (lf 24741897609229) (lf 24741897609229)) (lf 15034212570) (lf 3277151) (lf 116560447045686)) (node (node (lf 9076653868811560468630) (lf 8781505953182282924068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175177963) (lf 1409068) (lf 131954818023496))) (node (node (node (lf 9887797112474236461060) (lf 1130525561388253192) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 48933166964805) (lf 3113076) (lf 8412616101106624823320)) (node (node (lf 15101075609) (lf 138003608961118) (lf 15101075609) (lf 15101075609)) (lf 14698586323) (lf 3195179) (lf 8412535051706494795828)) (node (node (lf 7449600047) (lf 12348751884) (lf 7449600047) (lf 7449600047)) (lf 128658297356515) (lf 3457393) (lf 8043699252721969889338)) (node (node (lf 136902151184537) (lf 7674737338654227218470) (lf 136902151184537) (lf 136902151184537)) (lf 131957436268774) (lf 123157516910646) (lf 9150666036628746534988))) (node (node (node (lf 46731190542357) (lf 137998775959574) (lf 46731190542357) (lf 46731190542357)) (lf 114912455598217) (lf 3293443) (lf 131951596797976)) (node (node (lf 125906229502117) (lf 1130525566220091472) (lf 125906229502117) (lf 125906229502117)) (lf 14161600663) (lf 3277119) (lf 8634031088580233429044)) (node (node (lf 3557187603) (lf 891813891221798932) (lf 3557187603) (lf 3557187603)) (lf 15504007367) (lf 3416479) (lf 136351925076026)) (node (node (lf 106115691405495) (lf 882809992917844030) (lf 106115691405495) (lf 106115691405495)) (lf 17248952529) (lf 136352864600136) (lf 9150666041026793046100))) (node (node (node (lf 10256524826167014998022) (lf 137999849701414) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1495237412451287052) (lf 3244301) (lf 102266124582956)) (node (node (lf 1450149) (lf 7305766411889671651336) (lf 1450149) (lf 1450149)) (lf 66526426767385) (lf 3342663) (lf 8633913996089433210934)) (node (node (lf 1098979476296319124) (lf 12348375066) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1876169) (lf 128653061865496) (lf 8855355999663247949896)) (node (node (lf 17248559281) (lf 8781532989073698357310) (lf 17248559281) (lf 17248559281)) (lf 2056419) (lf 128657491050586) (lf 9150666047623862812768))))))
set_option maxRecDepth 524288 in
private def p15595 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12da22dc121023a21ea1ddc54708e50c26011830886b715a426b4359811623621abc24711b10c26023848b08ba1274040414b897e13140a54043909e010c18443558236211a184c43d08060fdc538819b03cd071e184888a8087213c0e38043111508c62ac847c808723044278043038e0eec22d8355008a08c21aac8c106130d7446841c78776116c460838f038e0c2408e8844861310e453c86ae838f23041dd8043109e0d5c1c784b311220b84444835906aa20841c7869b0612071a1abc8c107760e3c021835b06ae0d7429c869b06121fb40e3c755038e28ca3f6c82305c2209a3aac3f5087e28942a2469b887610e43f8461391a60b8446f45fd90a20b8442c453991820eec1c784b3887610e4439440194760d0a1ddc0431182213c43f887106ba2274170889f114a0c1c0a2c43b0c05010e460845b0266213c02182e1028a21fc452887105320b8445280b3004a0eec023804b10950eee012843d0916117425b80e7030a079a0a2c04305c2230422d8133109e0514118838f080221b41dd88908803009406688a9022a12d42ac84be87772304427845b00860514118838f052a04cc221843b087202cc18385fd0d36049408181050776011c245845d110a12dc45443bb809e20d2118c2e110ee222c46d80b3019a0a64532804b10a505161708133023a0eec0a2823110ee222c46d80b3004a22a414c8a68846310ec21c838f10b2100401282310bf9100614a84b287770b840998045052a0e3c1dd853908ba12dc20088910c1f00944544401887610e430983730c1e10043f54613887610e430987ef080322a4118c30710d9011608e88528087116c021843b08020fdc029804b0eaa2152021ca790462010c42783f707fe0da422d88c10fda0114355811d10a22154122819110511fb621d840107ee1d5651682e289672124422885914fe22a2118c84f1026230422d8133096621fc44e8831052e013c425823109fb091c45144b380860642230c04b0242052a22bc43d0ead064604980348087213c40983f707fe0da4460845b0266110c220843d087608ec021884b10fe22740258297046220c413183e511420f243f681910ea908c60088461005a0394237800d08ae13d4118404394f208ec42783f707fe0da4460845b0266010c45984b3023a1aaa259c8131092214441488a9052e118625984bb08ae118423784fd117129fe25b80b308ba122c02348b9950600b2261c54709f1064621e81e303ce07a40c2814d0986115c24384b3008e039c0c848b38476098c022c81307ee0ffc1b4844308820f940224813804a009c4444045826610f421d8439008a0a3c1e488130fda1d54088814b0986115c24384b3008e22a40c8c09f10d9011644688d311520a5c25d846109fa08ca021c043026601144548191110922a606680e4808b011402184bb08c213f44548191117122a611d823290fb098c01a4873860e1fc222dc45b087a07840fa88a888b7213c4408895019a21344608a7f027a00940c280e3096a12dc22d845d097e122c45988b110e6011c0248833115e04141c7887d023e045253fc295115d21ce21d8873016628b445a48b391022254066813d004a061407184b708ba122c426804d051e011c5408873016622d425d846109fa0a3c01282e1116622b4121835d0465213e53f8a7914e222a4427811d0b3d01f6014800100f9052601e814908fa13162ac84c4950b011c246836500f9131e23084c6950700141184a8190e602bc43044998aae1262537c02314dd298e0238a6308dd29fe07b8896894b14ec2524a7d84a2089a532c12f004a10f40238a65091607a422e81e1096e06140714a7b8aae12ca53cc443024d29de2ab84f494eb13e41174a73887a07dc0f148c1918229c621e81f503c529be02b8a6d808e122c22e849d00fd29ae03e80290932155c23748e1945a2382534c4bb008e11842474191887a06440fa81e094cf03340714a658292011c2618a638aae121a530c29311b914fe1e6846788ce14fa26ac41904360b52235c46b09a9297e20c843688d311a42a94a5d8106066a513c41d085d118e2a584630aba289a2a4c54909ad296e2a584c98abe132252bc41b02ce05fa2adc43f064e295c2ae45238ab610fa0d4c425082a11340d4843689c72944291446d88da138a52cc415057a29620dcc0690371296603782d68a2311b427181ec89a707b40c684e30ad2134a0dcc41502d206e40bf44658a2211942b0c561087d295e2af852294ab106415e806b05ad28e60b884cb887e28e42654a5383da13962728a5188c6157421f4a4f881a10c2526c54f0a2114762b4851c8a9315a42a44a4b8a9e132a292c54d0a9e1492524c41b036205f2523c08f00e1291625985570985074e21e81d29487025c01a4a4189f60d9629d849e86bf08e41af8365081528fe0b4817c947b103c1a38a3b887e14b451cc54f0ac128de1fc840505cd0a9e14582a6946b0cac15b4a33887210f43ad42eb89ea155c28442e585d60fec1724a31865a111a41fc83b060e20fa517c251047128b6195831e9457096415b4a29887e07ac2ae855f09c910ce20f82fd0865289e206843e86170c2c21f851d144b15a42ad4a23881a10c41a18a218a9614ae2af852a943f0ec42234a1d881a107c2194a1b82860f3a50cc16103ae0722217c40d085d1ebe14f82a30f5d) (q (ReplayFast.packedGroup 6 0x221a0e3c1c7113507be0858836806311cc01884b2838f04ec43f418b94ee11ba0c3c1ef09d213ac2a18a1a828b221c14c843b07fe0fdc21c836911860d743f5413f823a19ea079c8211045011621d843d0089039e05880b3119501f62ac8502806300c40a24045838a1d32018c187008a00c40278051038e29cc09f403180fa00c442780f280fb01f40738827006300c40c38045052d039e03e83b5008a13140c5407d806201f40c380450532053407981f3111a22c409780e683e710ec51640f3830e01140e38031808a00c41858299051e07cc42788ab026603ca0f9ca73008a01f4018830b05320a3c25080f2806301140188299051e062c53980428317062c079c07d030e011401088c305c221944648057015e022c536403180fa10e40a68031078a0d84422812f111100c6022814d00fa039c018828b1189039e0108439087a078c0f383c1078a07a40c283c706a60d8442280e7111100c603e8187008a008446182e110ca2324057808b049e00c203ec07d01e601140c384730086071e21d8a2d118d01f6079843b030e0c7c190804500420a34122807d04660a64427889b115604e41e482a90a1a13842488047013e0e3203ec245051a03cc21d8187063e0c84022802103e60a6403e822d013e011c18481c6845b0fdc11683ff06d209920f9c245004208ca079c0f303e508ce146843907820f141e38353046507ce022818703e60a5e21d8a2d14e6231a0f9c045029a0a6414b835d03e50a5e0108045045a053414c824506b2071c14b83f707fe0da41ab8456846708cc17582a8838f0a5c116848b0a8e13e40e3823286b30914022814d05320a5c21d8187063e0c840108207045e13d427c85570a8e142424582a504ce28cc1abc09f008e04f40f943098916151c27c82450042081c117426588ae0d741c6888080fb04cc09e8880808b061c022804900a201f2104c189071e1bfa09fc43b145a22c203ec43b145a2152022c13f0162061c21d80450412099446882e110ce2364045807d06ce237414784fc80fb219c09b807d111509960c3813f008a082421d831f038a10e421e829505160994134874111c210e41e083c5055a0d84469420988760a4414684fc808b04fc09b80b1030e0084023848b0a8e12740228209097a2344170886700ae0d6403f4209808a04fc09b80b10042011c2458547093a061c104830b10a20c2405288d105c2219a185c43906c50826010820900ae01fc04588e2861310ec0c3831f064204fc09b80b10042011c2458547093a12242ac84bf090e155c28481c5062e10e421e8851019a045c13380a504120c241df83c7054e0c2c15687428617184c4344309804220fa104c8d505c221aa052c0b10611011609f813701620084023848b0a8e13e40c38317008a12f44128357045e0824185404588720114052836311b901161eb813f026e02c401080470912156425f81c5014a222c45780cd008a044a1ebc439014a0f5c46e40a5827e04dc0588021008e122c2a384f90912156425f84a3014a008421c822f046a091c1a983c511c504fe0c3843b096e04fc147829509fb28b446b413f896e04fc05881870042011c245854709f2127444f84fd113a0b8442f805700fe022c45144fd840e008427e822e90a3008444482e110ba015c03f808b111d12de0c388a708720d8c058814d0eba12dc42882e110fe228c42f808b00fb062403e4851913a0a4444f475d826204ec44044b781620084023848b0a8e13e425b889d09bf02c4170887f0612217a25bc0210872227c103823506a60f12184c05703120c221c6c441088610f414d83c907ca1d72182c35d0ea5061e0c388db060a232c2398187008610f443681e2860b11cc0c388e5097a22920f9c43d110e078c0f988848533230446741dd802201020c3c473060e237418282990166008444f813903ba231442880470912122c24685590a8e14ec25f84b709be0e340c34851809e21420eec1dd113d0e36539884e83bb10f40e285d0830f04e421e888b030e23140f3818510e1061e44580cd0272209405981c5022e07741c6818690e30084533486d83e622fa428ca73115d20fe1a9883e897b071421c843d071e1d6a250c4a1026e04e44618367119d128644d889d06ce1282259c4bd096621e2250c13709410d9e21c8366814b04dc0e2800b001a02941358116908f121c023484586c222b20c5c18b027a04fc443418b912604ec46741878316061c3aa483f94d203920a6c43907ad039e0738a450299209e1da8042904310ec21e882103ae1d32411c43b0ed912ee01084ba8063298c01844bb802a00a21b3c3670789128609f88a686c70d8c1e2407d804201f429084bb01c600240018a6a80fb008423b84a100f90a6614c8a60904310ec390448f891e044c260c521098113fe27084fe87af0f5c1e048138912011a3f7c021009200f401583bb877611fa2afc1c5022513662af84d889071304290848289cf153427344318862157621f854b0abe1572292c53b091911a623485148a23149419244d78a22135a2a6c54f0a99143e2af850e8fdb05740b84759821a20da34dc3c90eb111b60f5846d09ad14e60ae816f882605ba262c8c5052a233a25ec4390c3112ce438838f10ed11f641f882c82830504021847388720f141b983c088b7155c25e435588b60d54425445d8a8e) (ReplayFast.packedGroup 6 0x726088852306b6072228dc0c901a914561098a3c8a1b288452744a1857a1282241c335045d116e20683998aba287214ac143145109c6233855083db07b450e426d84720ba208ac38f022904e60088277007d045e183826c8227047401e84830225027e1c383750471001e14a838f0272013413b803f08f6116c1cb826f04e2001c0068399013e045a284c3bb00790b7e00f82de8a0f077c0b581068a0b0ccc1a14503836e05fa280c06902fd13f606c814c89f30e7c22344f58892111a279c423028913be23282d089d70aa423383ce89d30d8c0b744e782d2074a270c50f0a560d041f782c8830305a40c041998856066226fc21f03dd137606e817c89a3113c22344cb85520c641c944c5857a08ca25fc40d086112f610581d0897310ac04182e6896f0d542a9842e8967293416544b18a9610ba257c3e9068107b627381ec895b106422344a98aba10ba251c54d085d12860378232861f0aec1874399852a0e6224fc23109ed07ce160831d03e50cee1d0833a822b046c0658114893b07dc0634495867e102a0ffc1ff088d124615e81d0891f059c0a6448d8022092c13d848b805612261dd803e87c70e8c11643dd87c60f74223448780920044014447d83c60794239c16b03a5117e1e183c108b30cf41164457857a135221fc203004d0cee19d822c886f0e7c116443584f600fa1efc22504520eb414343d987be0f64223435f86b6148a16fc2c700c9052e265816e815f0b7c1af4057815e015c03f4115825a052c08a43ff84a608a21fbc3a3088d0526025801b024205221a2c31b05a906762158196832b06541fe819c805b00840164029804200a2017c021005d00ae010802a845f103c1a240e3804a038a013c027045d08d6013823480ff008c03f43f5854209f20b9c41302e505c6209817082eb104c0ba42cd88220b32168c41105a10b3e20882ce8597104416543e5881a10d2164c41105910d1e20783468683103c1a04343881e0d0a1ebc54f0a590e762a384ae8737151c24a43998aae211a1cbc5570a010e3627584e886cf13ac26e436389d613421acc4eb09510d5e294852686ab14a428a431b8a52141a18cc5410a6d0c562a085048627150429742998ad20a62188c5690a690c2e270850c8613138427943058a4212c2175c53b0a350a5e2ac829685b7156427742d98ab212b216bc567087d0b562b2843e8553158c21f42998a8a0fd2007c45f001d0a5e22c800e84d3104c3f642658846297a0c0c41b030108ce20c82d6845b10e41cd420988760c4a0fec43b062907ce21d831083df106416d41d188320b520e7c41905b1071e21c8398833f10e41ce418388720e5a0bfc41b02fd05f620d8182829b106c0be4145882a10da09fc43d03a1041e21e81ce8203106c51f4031806220ca07ec031105903d604a808481e7023c04240ef83fa111c1d681b101c1039618f82c1062903361d281268147012c090801b007902060188834808b00c40408045105a03d443a4045810200c4066808101f20394040830b006220cc41d843b0882110c4208045145a0f9405140e5810203c401880ef1069033641b80f5116d02060408875006204344164081810222dc052c0310eb1028e0188439087a20c441e81c5071e1a6a022c031106211f40224099804a0392023c31b008e149428f40818102026444f81c5113e22bc221843d024e214c08e867e8133020421d80a5145a026405181c501021d74058843b088610e421e812701e6053408e804b0cf6165c33e830704d2224402380cd091d03ce018843b087a11f409f88288147071421d8a2d087a22d418385ca813310ec516875d0162225443f88a5004a0a4c18380f3006220c404c843b145a2294425804b008e121c244848d0aae156429d847b0946147c05180c306420c62051c04b014e028c080800106aa00f2052c081014a21fc0e2888110fe2234221843d024e0a1c4248277023a19e2052c08101fa041c21d831f06420c5c012875d088610e421e8127050e067c0e280a51162215408e867d0cf6099c33c40a5804a02c414581c7109a215c0298047014a122c4218547028a17f20e3c28b038a0094058843d009a09dc02380a50cf2121c08e855710c2142404982a5047600d20cfc75d0162225442588a11146012c145804709be122c44e8547028b081c1218a74820f10ec221843d024e0a1c08381c5029a051445888df023a0c1c33d414d8886049c21d843d109a2164183867b06aa0404079c40307ee11040cb820101e5051621d843d04ee19e439f811d060e22d2083c43b10962294450830704ee1eaa07ec75d016200c4417883d106220cc01280530516071406680470912156425f8113023a20a2073c093010902061ff83f7087210f4040814d096602c405780e7118a221c44d829910ca0b841c78369118605141ae809f0ea5020601881f3029a12cc04081ef08060fdc0cf843d038a03f4445886703121c0207ec40307ee067c0e280fd038e041c25e8892820f06240838862838f071421e85b481fb00c421c843d105e20ac10488408103053425981f3038e00c4418889b10fe217c01280570312020424f853b097203f443d80c901c507ce0f9814d0966042c018843b07fe0fdc21c843d105e20dc41d8841038a0e3c3a5847d05c20da4182883883e700c44188107112d071e0e38137026a))) (q (q (ReplayFast.packedGroup 6 0xaf4188c42b08150c3e21281ad02890c3610982bf866a0d0214cc1a514ad0a061088340807700ec1548315050109ae21582e284d30d141fa41ff8762049a0e6c9a3135e0e3c4db416589d214ca0b1c05902e503f607e803681bf0ebc06f812881fb053c06c812280bb03640be4037806e01742e7818d0b6900de01b805d0c3503be199840f0ea902ae271832480bb113402e84f2806f01742c2807b0b3e03bc07e818d0b0e16fc0ff8037007307cc2de40378b76103404e82bb05ae148c1ac851d06220c3c18680ab052602742b582ad0b8a076c2e1811104d624944b281cd006e00e405b83f102ca058c1c882970772204a0ffc453083202542de809d12fe24a4088803b0b860fdc2dc41db86760e8c26640fd817a16fc07e80b903b507ee1aa82c883b702f42f7857d05ee116c2df41d9874e111a07ec41f017a02b402c806f0b5a148413440ef81fa03bc0ec81db017203f423541db881a076c2b3856c83b71034056805900de0b5c52883630a9610cc134857083b303bc0ec8321017214a42b441d981de14a42c540ef864210342c380ef0a6a16ec16a835506ae076405c857283b30c9418b80ad041201642b185bc81df02b403780ee81fb167c206858503f603f42dd82d7012a0d642de809d057a07640ed89830222170a0edc419125a260c01d811d0b7207fc4c341d985f216dc26a80ab8b7200ec05540fd83f617dc03d805d0b3e07ec07e8095064201ec15e831f05ce28dc21381cb845a067c1cf83c281fb10340ec82d706ce058420f80a70642076c04a829901fa072c29782f9057d0a660b081110a8e07320edc5230be6044419a81cd0532027415c81fd0bd9076620f8321081a0b5452883570a9610cc21782f903b20afc19d85f10bb6025415e85fb09aa02742f2803b125107660b08111039225fc4b689371386076c0ec803714de0a2c1498326857f029c29d85dd012a0af407e84d50ba624a20fdc2ef037710340d9ca5101f7152c1f240eb885e0d6c2a5405d837a186c075805d03f616540d88593037615bc0b0841f01f6166417b8061057d03ee0b080fb017a02b42cd8059036503ee07d84c4855b0ea415644cd85120a1c1558228857f05c41b18555085d06ce2068a510ac2152c525843302e215bc0d9859283f7053c0938123074a0ebc06781b103f6293c2a5852b099214e42d880f50b5d07ee1f4841f0b42170429c81f58686057618984cc80bb06f402e861a81f706ec0d8807081d706f430d80eb00bb16d420681bb036215d42d1815b01f601c42c4805d02e2133c1b183550aaa10cc2e6852705ee0b2c15d81f30b9503ee2d1815b0aea103405e85cd0866152c264855702e103ae0de861b0b0a01ec0d880fb01d603be20685a10aae0572075c1bb036207ec0fa80bd057e03ac07780f70a2e048448f81891261145e4b58189134103be4e08121127103ae0dd81b103f607d405e82bf01d603dc2b240eb881a03ac07783630a72159c2b840ef881a0b5a075c11901c20cec20b80eb017a07d407780ad0bc601d404a8516857f04642068111057e07142cb852d0b190afe0888119081a163c15f852d81c20cec2e185b10afe181429c8a5b086503ee0d881bb0232161403d807103f607d42c8852d022216a42e880fb0b1e153c15f841901d6038407785c90676174e01d85e68ba301c404e81c50ba6246c08e895c8b53044408c85a10ae6170c02e833b01f603842e081c501a61632296c1f503f601c408c852d0b4215cc02e885b1232256401d81210b7203bc4a9452d80e2174404e85a90ba62464090852c8ba7153c04a857b00ba16aa296c52d12b6254c0c480eb12a91746492896512fa26040c4812112f203ac4ba40fb922e047408f894f01f625322e4c91d1246062449545a9926a02a44ac4597823e046c49d458f823e046c493458d925e04744c942ad855a0a1a2c2c1e7008903f607e858e8a2f16fc2fc85170c0915a620685790b7617bc2b3c55d086515964c88967031226322b1c2f10ab30aec165455780b202b2296c52d03ea252a2a7c54f0aae15c403185788aaf017c02e85a88a9f15b42c280610b1514b64a481c5128d145e0888267139225bc0c489a487270cd4088826707250d7e0b883630a2d0afe4908975023a25da04ac2bf03f901ee1af807b0a5a021404a861b09e6112c0624547813a180a28fc1c109e50d7e03d835f089a186a1afc08500f6147c30d41cd839a21bc1af453f8756049a28fc1bf09e5137615483130681134e29f82a888d7161c0c6c41f097d03f604e85fe81eb0cd41a140e781b204a203dc07b0a82180a03dc5d101ce171c03d84d30ba5039e04280bf01e614b42e880e700f6131407a818d013a03f42a385ef08d6147c4a882c7131225fc494817d0836137406c822b0b36047408889850c0a07fe1d181fe8a8f03d4262851f05de17da0c6c5870b1a162c177818d0a5f0754297418d883e05840c6452186c61482235c58d0bde16b404e806312a106360c6842f08d615522a2c5531439150e15b828682bb057451c4541858207f229dc5f305de181229bc41b088d14d62dd82ef0b7d14be4c589c5038a278a269c41f02c2075c269452d81e602b2294c41105de0e62259c4b30ac1119623282c8895310342544527898a1722292c423089a0512290c555149d147e4b0898b015224fa1adc41314a1) (ReplayFast.packedGroup 6 0x9f40f2852704120c5c05586e284e31bc40f2c32704fa0dec104831703ca200c209855a83cb09f41048317064e0dec0f28413012a09c4055c2ef015509c620987a908d61f820f2c2710a0e07943934271882609c41d3832704fa0dec10483170ab7207c3e1846b8542156a1d3c80304e309f404a8209062e09c41bc846b027e07541d384130d2e1dac14a87e088d70de420987710d4620040f8c14303e109c613e8209062e0c9c2c28271074f0bbc23542718b0a0dec3d883a70f261dc43518801053e09c22c2c413012a16141bd82a908ce1ea43c686970ed61f8414e8a1a8b0b02543e5454d8542286a2a2c0610ac512de0ad859684fb0dfc193854d012a04c423984b70a8a1b5436786e10dce1bdc15d826704f915162a68327012a11cc25b81310a4e16142a283990d75151629385a50a8a0e6435a45458576083c13e81c304ce0d542a286c08b530aec2d4827c8b4b0e6435b45858a9a025423981310a4e157450e86b8896f04c436986cb0d7a1bbc36c84b70dc9153623983270a990c5615d826705930bb413ec20f053a0b2413e83150a2512de107841f096d09c60a182708a9b02542a685a50b561fd43e185850f4116ae17780eb0e420bbc07585750e26083c38645a5812a16942a644b7896e070a2d2c5a5100515363e587e30a9a03ac38f45a984ce1be22d2c7930fca169417985748b4b1ec410787928b43168411745a385de0bcc17b863c894b107c20e8718864f0dfc19383ad082e12942a145a185e20bd43c8458d8f96153617c878c88d31c94176870a88670bbc1d3c2f30f250b3623482cc8697107437a413182621b3c37782ed0dc104c61a5813105f21b221a5c6cb05e61b6219cc71505e61c1a193c32706f61152117c6530c820bb43254221883e1074399409589421244110821f087a08bc2d082af012a0ce452a85ad0b6616c42d385710b4a16ac2a682fb04ce285a117c4a106721bf452a822f0a0e10ca117c33909220e9c37e8a55082e10f422a8447069608bc219454d85420a8c36343a7882e0e9c2528a55018d10ce378840d0aba10ca19cc0950671151e02c859686730ce42a684910c06104c10f8221041610f415483150c32151c2d085a3044217aa2a3c7c30f42099c2a3454d8922104c2b0854d043e16341f245a384ce09a413e829d0f3d163617e82f914aa190a0a4c2fb02910ce6209843d0ffa1f94248820b0442087c3d887930552158413383150a9a09f414f88010b42200c52a865505fe163450e83390e4d16861d3841486730ce41174327882e0eb419343cd82360f32075c41f01d513ae15084ea89cb104c0f8c4e503e1167e20f87348b331074254416587da05922b7c0d30ade1c8a117c43d045d05ce06981728b2f104c51c4595881e157a2c9c0d30add164620683990e5d163e1108490897b15841eb8335057a12f2117c16b064905ce2b08a4b07ae05cc218822e857f074410582be8b1b03ac20e87fa8b1710743dd450d884e102a25ec4bd068110c61058059039d079620f8430820f07940834431882610c215fc50d057d14c6109830d03f707ec2984589842a084c3be416f86c605ba2c3c21508c9161610782ed0aeb0aec2324573842a1382274c0e909d105be1f6816e8adf056c209814a86bf0d7c16845578aae14c22b6c2ef0dd513262a584c902de0fc451145658dc615943ee456b87ae0c32232c41108c90fd61fa8a1c8ad3018c208817088b7109c11b82e283eb07d422d4567881e10c22b2c4130d2e1f4c265c0d30a75116e0ad816e8637034c2b2845b058e120a13fc21508220b542b084cb06360f5c13f811f09a9159606981748abf0cd426e44e9885213a20aec15d02e5155e1aa82d08a8f0a7413e453b866a10021fac15b07e909ae13582e4886718ac21986c28a730be417e863e8a6708840e8452f884e0da2296c3550a6105c652885610a96292c0b88a4e89eb0ccc26e4415882a13d2294c3b70fb1149e20684110dc1148e17682ef0f291486109848289970cd4265451d883e1b0a28dca510a96145e50e86c282630bb417786ce800304c4000411380a2044a020c01b00810c9620c83248a23005428d4435809a10d2246c04d0919142600887ee83bb01240ee4433881a10ca27bc44b09e50a660348298837f06fc29244e982d6065a135c26b01e509c61e7827107c9138e204819a89ab085424144cf8f320edc3cd44c18fae08543dc4029802200a222ec361047100a6024850900510e7622784c085b70b6425a40a1849209ec00e804d051a080c05084f709860b6c285821705e20a921a2c261006907a620e8333068a293a004c35d0011070e15d82c8830b0164262414989c60ca203fc05500fd038e09080c9025e052426781e908fe0e7422e851b01c605b40c281c2899f048401e404182420102266c111143111a623483e4826b04d430744c18756111a0b8c3ed02e1129e1b982b6894b1144193449f848227a2235c51107c9116e20881b287eb152c264816e877323dc1c8c2450496279a1c7c46f14ee009a1adc49f007d07161d78446833f0af4174413d85b6085a089c47509f60914013800500550286101823f004d002609e809880070cf40cf4001838a047400180a1000200240894003894e129426084810abe000c01e4113825a044a1acc3b1050d0d162a5852b06810c9e21e8446864b)) (q (ReplayFast.packedGroup 6 0x62e017818b004d120e53b84ec86b70134013827706b5005e0288016866f1f4429187f682cb06ac24140d781a60592025c04b05e6035a174c4e10961013e02784ba841b092c4ed40d783a2191a025c2f3057a191a020c2bd0856020c174400d867a012a002c121001a001425a823105b2010406b8337041a1372277c1a3091d13ae024802c88db28640eb846c8057004401544e586121212264c06d02f9059626483e902c913262648a4e8297103c0a544d580de295a265c4cb0c4a0bbc31144d38d2a1a84178862689970bf417b868e8917037405b41a18342295a05bc1a1091d01fe05b807e804f0a441038026888f093413c848a83f307e4223403d823200f2225c0630b2d109620e84be877b101c1fc819a82270a34089404b873e0ef2020c04b00810c7e212844b063d038e02480e2897b008c54240178496005c01544b9882213ba241c0330106026a0ccc083097210240cc4001809600021a5c34b05f20bf42bb434b8afa0bfc2ec433986720d2a0b5c4bd0ef105060b583808063050401843bd877a060a104c0e5041110d600e843486730ce417c848288d711ac35944bd8ebe075c39c44a382ce0672188c1670621120e382870705de1c2a23dc1d70eb5046e4e8899702362712235c81d08d304443af44338d0e0bbc34243f58d121a84176869484fb09f431d82fd0f0909f617b82ef0c7908be2d0822f04fa1f221d3c06f02f90cd619a8399886616321c0c42b14b90d8e0418194869711a438e43358f421f8c17688028637075c319429d853a0c6a193c34b149d0c6e10782ed141d036e06d8128862f0e94116431581fe053215fca550c550aae15582f305ee1882155c68505fe188a14ac29505e60bdc32142958f1a09fe17f864c83e3021417441b9883e1cda0bac21b05560a120b9c0f305d1052e0dc8560812b085404a40eb80ea02b2055c0ed03350256109878080d701ac04a87f904fe01ac04a81d3081205a40b5814b14aa1bcc07580ab05fa18b20a5c6f301d60bbc3e940eb81d61cba055c15b064d01ae03581d302d202ac376869f02d615ba055c06b03a60564204814b0466074402c820b015605742cd414b81560c5c03581d302d6052c03586a2829705d418d40ab80d6074c0b486f080d7074c20480ab029607c40b9823300d6185c17e857e83e3052c0e9816b02d209fc0b982ef0dbe1c6c2c9869282e7074c0a5827f02e605ac35780d307ea1cd20b9c1d302d2052c13f816b062a1b020a5c1d302d60564204827f03e205cc0a5415d81a60574241417382e619dc20f82be83e309fc0e98169052a29540f882fd0ae107c613f81d302d605a40f843278a8e08ca0f8c40f0a35052e13f814b03e21a5a0a5c29503a605640a5429583a605a413f816b052a0bbc3714295852a1b8a0a5c40f029505ce19a840f02e505960b2834282eb103c069856114960f5c0ba431b8b261c5218bc1e504fd0c56207839885ab033c5244295881a0aa418982d706c629442a5851701d60c6c33b427f8156025440880ab0d6602ac40e80ab09ce103c26586fc84cf08542ab84d483e30bbc0f2c40f036506f61cb847a83730f5c25183e9068505d624182c702e9040610a82130efd02ae08080ab012a1fe2080c10101561ff2080c40f015604040dc84bd0d1d06e620782a906260c340dc4101820202ac17380d30de106e61c386868203103c080853a82c7103c14a40ab815605260de8524815702542a0814902c61dcc3f481b90f6e2034379841303ca203c1c08797062a02ac3e98a550cb10796379841314a214f42a686a683731fa40b481b914b20b543e9416383e20e9c0a481f109ce0c5c20782a9062611ac0b186b107020c9c34583150d2d058e18b814903e2139c2a0840f05520c4c235826704fe058c1c0832703ca1e340698211090511ae36b87bd0f821a34069838109060c9c3c1841584261ea21d3c38310350c9e20784bc84d3082c2af41f18292150427381f1062e103c193868d0d5e099c134820b042a124434b4327881e050c19384eb0f790c9e20784cb081e1b5c133826904fe082c24886e2862f150427383a70d3907c620787650d061db43bb826704d209fc10584910ed5052604a843d064e052440781f1029202543b986a70de6050c27241f1829202542a08a590ee607c43e981b902d20b5620884150cb107c634c87c5082207c20a4c43d064e15040a48163881e1fcc358881b05aa0d540b184cb0df5058e0b481b914b2197c18b87e08293103c04a814914aa058c357869705520c4c18683870d15058e52a81b9081e0b5c15483630626159423580d303a602b40ac816288d71be418683870da10e9e1d386e8829311ac207854109a6139c28186290cea158452681490d16115c2a286968a0711ac20781f089a7103c0f8869c88d7103c341877708d606e4269446b8a821db43bb8683081e11ac269c4cb0d8911ae31c816914b21dac20784158ac2293418bc3170ac504060678100874f103c26587f0868f103c52843278752105218fc1af0289061e0a1818682930a8c0a4431780b2140a0a5c0d302950bee2b5856085cf103c29d41c3842a070c2968346820306dc08042c9863e0b9a04ac4e7012909f617d878a84e3050c26941e58dc609c40f286cc84e30bb42d441e584ce0aec16486d081570a740a4409586fa079437e8271012a) (ReplayFast.packedGroup 6 0x13e615784f8847b23fc11e89008a7f14fc473454d89ce00da045c9b3011625a214ec7af0f7e1f7c14e87fe860b0c14288453f935a09144d84531948605f2106c20d13b913864c78933023e268a26cc4d911d6090c47444d9848e093c4df44cf885a00e41c4449f8a56143c07a82cb0be10ee6267879e806300c4100439187720e4424f88f882231d1408886908977084c2ab830c88f7044434a4391872208f447a446580e605fa22dc213065f104419744478ac212fc1eb84ae87df116c1f7844386de10ce11084be87df0fbc25f803904410fbe0c683ef086606ec361871f058e05c21f7c44308ca06343618185830a05c21a0c34107de0b3a221c1bb0886063431782ff05ee1c2438d8491046e087c105873103d21caa221c18d0c6206ec17b818d0e3e06ec0c682ff0886087c3864443831a124410584338b2a1cba140c7d50f460a043c3442988361342025c2ff00950d0e024834283f70bbc0fd43f5887216921f5c40d0af90f9e221812881c70044071438d87ce156a1a1c01d088d0b6e1fa84330a7e0be4347426984d20bdc179863484d318dc17f8760807300e413481b501b213241bb854d0aca1034528854b05b60bcc2fb42db885e107c2e34269807215341bb8565037612fc17f841f0c6106e650789db0792284204cc2db013100e61b783730071050e0c68338807300e40da84e1037100e601c81b90346050c1348527017a0d0a134c40d092218541348608868702dc067840d05520c4c1c684a907d20d0c407438d86ee0d2a0a1c143037300e40dc84be83bf0bcc17f8648807300e40b380e903460e0401c837702ce10a40d180e9032e07540a180b703be033c2f0838d081a12a40a583ed0d4e1d440e4880c871b0bfc32c82e70cb9050e27381670852068c07481e3032d00e61bb856508f60e3426c80bf08ca139c25d83eb0286084c2ba803889b30bcc1f5c46509ce1d243ee86970e3e044423680bf0ed50e361bb85650a620faa0a1c41f085e152c2aa84d9071a1abc0a1877689b31364295830d06390fae1f5827f85e609fa298c4a101fa030223dc3770aca11ec232839907d712a41f5841f0b3e1c7c298872e88f70ddc2b281bb03d70be417f86548287050c23d81ea85ab0cc420382d50685116e2cf84be863b1f743a4876b099a1a5a160c2c1063a116a2dec971011623ca252c4a50951161e2de8744894b0fac20f841d094a161c38745bd8e2e1f3434884cd0ecd161e2c387288b771f6417b865a8b731fec17e865a8b6f1f6417787fa8adb15b436e44bb89761cba11bc427046e16d615e81f089771dcc40686a70ea2044425d45b3841e1eca274c0dd09dd09ae15e8491098a28bc13541df83be069c27445498a9227c2058c33d016116c63d08565831a1c320ebc1d70e06075c2b2873a83af1cf40eb870c89bb103c26e4431857a10c22d4c7950a721e3a27cc79d0f0216a42d8879085d3106c27c41fb842a0ba41f483eb03f60d022d8c2a1141d16ae17b85aa8b5f106c50f45ad858e165a2d5c57301f516a63c580950f29080e10182168b4b0e8c1fe45a388a216861d484ac8a8f0ea42a3459b889e07622c9c40f09e91636204823286d303b41b4458580a604522bfc4e703c515f620784110fa115264fa83c913a1138e27186688a7f0bcc177868685e31f8c17888028a6f290402b43fb93ea265c4f889ed07f626ca140c3330501010611c804082e310340b8450384a612420ccc1e3033113ae33380630e3d0a4e1a783fe808f0c1c149804689c719ac0eb8666826f04ec09b89a28163106428140018162000221fc28d087d00ae024802a896b004427540898126031a03fc08900fd0c4620d831087f724fc064800914f611bc45e801b0a7e23ec002810b13a109f61fd84e28147028c13e8247048608fc48440a3814612d41268249121912d6505824f120d028e0518a0c87730ee44f54431881a0aa452883130a96293c1f483ed068210c42cb42e9842a0bbc174446580da131220bc40d0ac212a41eb83e905010cbe154846506260fbc1a041d9882e0762171c3b10959071611b8427057a0b8a0afc4170389028e2a48a1280b70acc19740259032207c1db881c800b03240128121003612d4002823105b20a5c05180d502be016c2cb419d833a02121fec4530a6d05160a683fd028912ce20884b28ae30af42b7c22703a1139600e821709ca00fa25cc21309710576105805902b915ae0d784f2820304043c482110f4915960eb8762822f0a4c08b4563889e13e22afc3a909a113e621c84f88ab70fac25941a582ce06941c0454d81b213ba095c3b10255152613e824b121d151e22885368a8b0e8c1d8806a8a7f09142964305860a11da29dc4c3004d10fe11e843e8a5b0144016445d84a6117213ec27d12160914507427d847a0904489422f845e09f42d182ff05f2191a025c2f90095149e0398a568a470eac0a883ba8a371dd43ab81d70e65145e397877303ae1d4218dc631063618e2269c1e90ca1132e26584d2897b015425e450d8e3e1d240eb876a8a070af428644e1885203a40b38a5c80d301a4056443b81c210ec29f446d828611b225dca1d0a92286221dc15101c1087e10f8490841310ec10444b1888a04a222cc3a508b103f627380fc875b117c0e3421d875a150c10e82888777036409241dd877607721b4c3690711)))) (q (q (ReplayFast.packedGroup 6 0x3be0f380ab00620784077814b07de04441be80dd06de00940b5814d077e23340ac86170b9e07242ce411183ce02ac077814b00da044427b803107de0fac01286b3103e09c43bc414b80da076a088c3750062079c077811107de01b41f5816b06ee050c03683eb0ac229341eb83ef02d616c40a580cf05ce20720a5c3eb02fa053402c815902c20742088c33d07c503be01881e101de0df406e814d080e08b41f7816b05b503be05584f701de20440c6872e8203033c207856105ce28f41eb8589050103be08081e700da04441c381b1019e103c2b083d7147a05d428283e907e2130425480ef029506c6088838703ce0404207806d02fa053402c815903ae15841eb8a4d03fa06c41a080ef858a085413280ef0982063438742658b161304210871083630e1c0d841fd894a1f8c2ac87f4822302ac27b838902030ddc0f3806d06ea16c4080811083af10240fe4101819e04040d882f3012a28f2088c03106ea16c40f3806d081e05f40a68059081207f42b08a4d022206c41798095059e0aec3fa41b18e3e06343f1415582d60bcc0a5c18d0e3d044611185b103c20a640b5830d13f90406132830d147902ae055838301560e1c1be814b0f2e06c4055837d0202052c40780310a2e0dd41df81e102221fe416b83670b0e0bb450482011019052e08080ab00620e1c1ba83bf03c2103c154846702aa075c1dc82a1019e052a150c68b133e1e7c1e689ca82ab06c401880ab0202103c2b083d706ea055406785050a2a1f620aac40f05ae0d9c2b08a4d07ae05f402c815502c3084c1a041118822226408887cc82ab0c7438f414b85ce1e6a080c0ab03ce0dd41c1851f088a099a07ac407039502ae0d880310202033c06e83eb01560fbc0b581430ac20f5c07a881c815702ac1f1840507f207f403d82c882871d3c396880b02c20a82055c101036202ac06e80cf02860ddc1f588110ac20f5c51e85050981050e05580af86ee10ca055c10101ba033c0d885b1015e02ac1f5881d0ac220441eb85210fc502ae05780ab020203740678143086d02be055837303620b2a055c10101ba033c05580af006202ac0b5810101ba16c40d881e105aa088c157829d140a27ec186833682870cc40ba860a815700c408080dd0b62033c0d881e107de052c16a82af0446050c4fe8a0504ca055415180aa85ab0e8c2a1414b8a2e0cd40a5410182020e14080803103c20c44178816b06ee0b52178c2f102010c4608083ef05e305342038377039504060a6840702b205f402c8031036204041bd83eb0b620bc40b5843703a2207415083350971083e10782130f690c3610882130f4d0bc61b982cb8442050c2544101829a101c0ac817d00b206c401881e1059605ac080822d05b70dbc16ac81d004a0efc4e584690b390406018816b07d616c408081d10ac20f5c40e830d1021040601885b107d605ac0f083e304460abc408829d14a2266c502894313f614f416d8121079e0402165c3ef07c608b42d8814305310a863a781c90d4907460e88694845b0e841164299881a29442a58265085e0e343e94265882e116c3d441b183ce01b603681b08483166428d42098b7a278a0f3c031018107463ed81c90e8d070e21c83f6837f05ac01289e4836316340bf41a5940a240c1228a0282f3155c4814175881e100207ec56509f102de32b85390c9d028e4818241140500c601880fd09de03b40d2403180620e1405b80bd01fa06c429380b7014605e406e80d90062079c0df83fd02ea0eca0dfc043008905e607e81b10a4e028c06e81e7039610140e8820b019e28f430640b7816e028c06c81a10a9902de132803101460ddc06e80b7067e028c0bc803101fa030c0378387037e00c41bb804300de0e1c02c80dd019e070a05bc0a30062030c1bb806f070e037406781cb016e06fe30381bf05fa0bbc2bc41c386220ae40e581c3096617d20e1c2090386152a104ca270c21070e287849f059617ca05bc20904ce0e8c30380b70bea17a430081c30c1502de05b841d0c2102de217854b0aa614ac1ab82d5016e0ca415085e4808710e41df80ff008505e607e842b014605e40d880ed032d099e1e181c684cb0e140184201876e20220f3c377006106fe178866083371f3c2ac87e6816f205c282880e815f20741738810814702dc07e40398442293a018c1b1006204142988031807202f407e81b1016e00c4057837b036200e407e81a1015e114402c80b7019e135414c822907060dcc11782390a8e0ba415880a30baa176c2eb82670bb902be07e848b01fa00e40d884d50532059c05b841b0a4a08a415b80cf045e06fc051842b01da02bc0cd41bf8bbe052c2ed4031888203fc01841558b661f3a055c7c7041e1eb201cc1b10072114c0558031015606c42018314815700e422981b101fa02fc05581d90836157c0b3857108c902ae07e81b1007202fc05b80cf02ce13dc2328491064a082c1a6822707ea133c51e860a807306c407e8167007211340df826508c900e607e80ab036213a41c4816701d2069423280b10072186a055c1550362030c0f380b702ce020c05541e788a206c410084e703cd02ae21580aa841b08342ad824d049e27622adc8ef049223b2106c20d11e1155e502824b13f908f62ab823d0482092c500455793f623f412289f6816310e405842ab8556155634a82f50c4d) (q (ReplayFast.packedGroup 6 0x1ba04cc003097e107433986f50ad21f6204ac44b0fb101ce1bf8073037602e405e834a80e701cc001806f00e6110c1b7804080e706ec2168335037602fc14a406f80e21312036c2ef0f61017e27581708097147425f403383ba121a018c66f05ee187a012c4f7018d00561a483248007000c00a802502ce00c42158032804b03b401240338afe065a016c4250b750096277800280370fa40ba40158346000e001837b0062006c2738015036e05ac28b800306e600ca00ac0150062139c0f08003003600941d5802c804b00940018015089e00c427381e1003606dc3af88110d6600b417483a9012a20743e184db06320e4c0f987f4805b02942144025800600540a583ee802b00c400d81b709ce00541f7816b000600b4012852308d500b6018801b036e00541f78778804b1d7c39c84d71431005600183850062139c0f0801b036a06dc012816b00060e7c00a82390b6210e420d8819005a08bc25683d301ee04341ec806d09b20d74500824f11fd00b601884e7003606dc2d88025002a05ac11c8439005900ce1108566804b00c4273801b036e16c400a81b5004a00cc02582f905fe082c269403389ce005411c803108720904016c03109ce0784001801b083604341ec81a4804b009428b872f03da1dca012c5a905fe02da00ac373000700c400d81b7002a01cc001806f075e04241dd40158676000e00d81b701320fbc40f8031003606dc04c83ef00e605ac0f08033004a0efc001823b02da017c08c80d9133e1de408480f7021a275c4de8905028e0054182802c80bf0fbc02f40998062006c0db84e70132039c02fc81f02d6204402f86b2813300cc219407b8c8a19340fd865480e705a4018810680df0fbc359875f103e1de439c846b08d9017e0b1877880670ddc001c01b036e000c1c4402f898a088a001c01b021a000c01980ad00de08a2001c0330062006c001845907de036408c84a106a606dc0b6810901ee04ac27381e10b6205ac05588fd133226e44e98511019204bc04c4003806602b4019801b02ee00c400183ef036e12840da810901ee00bc14d87a10cc2074c0f0816b00be05ec05380dc805f05dc1f781d303c216c40b5823d06c20a140174003800602b4019402f83c200bc0b580ab02f227ec12788fc805f08340f0802f02aa035407d402f82f200bc0ef826905560f240c34003814600cc00d8177006206dc25085b1036a106c07b84e703c2016419e8439084e150420582b9000614bc1da807302d601ea039c29b04fe0f942a884670a96143c1e587e100e6066a051c033003605dc02c84a1006206dc20d84e70b62078419e8439084e102c15c8003047a05ac28b850d02aa01ce10982cc80070d84001405f8aaa0bd43ef81870ed100ce00d8103006600c40db81b500e613140c085b103c2017c051822300f60d8400183ef0156258c4fe88fd011a1982051c1db023d01ce00d81b5036e05dc03980b1023d00ce00d81b70062028c01940dd937627544ce890301c62512051c4550836070c08f4033803606dc0da82af0ae208bc11180330376028a06ac1e102f2143428b8573042606e43e040a3853a02ac507409587de1acc1f7881d0ebe1de4266873880f7025403d80a2812b27dc47e824713f901ee126823f11fd017e271850d00be03ba034c0d5038d017e02f831a8037139c03d838500d201ec156803100d213dc04a80dd0b62006c20d807b0ac60fbc0b584a103c2088c05589de812b006c034807b089e053420181d9074e0e0c1f580310836158c1f7816b0abe13441ce815903c204440e88385029a106c2018383074e0fbc1e382230b6202544cc89c713f20f641e883db13f603c42c289d280f7139c03484f701fa01ec1df803107de07840df407b80d213dc018801b01ea05fc0378059029a037428081e101fa01a403d854103b6072c20283f902e608e406f858304b6082206fc16b044205ac286831b05ee037a07ac0fd01e9037e21780df0a9503f600d80fd02fe05341b7842700d2128427b8377045204041b08003023f0fbc30d410189ee16c40828173080a0da422f83c107460acc1c840fd80d2006c05d80fd00d213dc1b783770b62006c25080ad000601641f786170bea160430582f5097503f6034801b06c202ec204842703e101a600d803100d103c64ff89cb04261f6c23d874681bf143c28b850d0ae615643d5406980d2031a06ac3bf072a099a00dc4e70035032e3f085290fb901b60368243049e2442036c915048e285202ec18d0a6900ce11180fc803701b406f806d01b2006c2588144805f24144ff824b140d006e03684fd0806036400d84b10b5d006e036852300da036408c803103c2079c043816d003608ec019810107de05ac1bb802e803701b402e805903ce0364264803103c2088c2d880ef02020fbc055838901b2021c0b683530246266408c8941138e006c06580d509560b6453d8471026a121c4dc80f111f9040603680e7874a039a077c51702d614340aa821305a2144c1aa83130aa612bc217402f804a0efc4cf8905002a00bc23882d901aa032c4e540ab861a083c3e8406d81de0e0c1bd80ef01560ab401881e700da03bc0a183850b62088c1f581e102c20fbc088816b061a2504080830d029a26640ac81d1138e047c17d86ac82c302ac077814b8836158a0a1c37301dd04461f7816b0285) (ReplayFast.packedGroup 6 0x91c4d9401d86de08a2008c01d11ce00440538007000225ec0f980571362017401e806f84ee26ba02ec0df1361015e05d8001065626d44d783070af5007600e89ab000e02ec1a2401d800e007402680491362239c05d887c803b26cc10580a7003a25a402e805711cd01760008343135d015e2488090803b00740538057090200fc13c89ae80af000403a403d805601242444017878e0f841ea89a7136e04cc2304007935e005c02e823b0002095c13189ad11ce001c4994017807a005c04780e0802f25a44d880171356017402b89ad04c2022c4734057802e26ac129805c802f25ec4d8806f12d201740008057011a0d944d68475002e096c473406f807a023c04880c300de239a048c09101c1023629b843e80df0004053848d1265017602c803d00ba26cc0018131045e165c25b815907020ce202ec06f00ba26ac00084f308920adc4d88a4311ce005c2378a77093210fc4d682e100e225a2037c42d09e61114224808d136a26cc02e80a1064601bc4d840a1800226cc02e89ab049a18f4181808f0a3203744b4405d80ba26b400089b31486239c12380a109fe11e407440a180ba26b4013c027135d017601e8225045208741b58238807b00f44d880d511ce26cc02e80a112d2031c000897b00ae0d9423a80e9805624ca06ec49900e1035602e8a42818f093c04640a180ba26cc01e89b10142093c4738091006902864d9803d136202844d6805d00020b844da8323011e18f2050c05d136600f44d88001048602840478576814300f44d8805d12d2022c046ca4311cd022e000811300eb0d94038405d807a140c4d6823b136626c41618001126601744d5826111ce00844d7405d887e007413d805c80b7005c13a8205027a11c201ec49104ba016c44188850079016e02d89ad0922086c2538a2e80e7263c00088e707c2269c090803280e3015c4bd405b93660004248821b126626bc521804791ce00861238007840e0a441c7802a800322140438007136201c447389b3011602344ab80f30002008406381a9045e0ac42d182b68043000c4428007136201c447389b3011a255c0008087110628c403a832d0656124415e828300b6166c2b740018142269c03888e7000e26c400089a3025a0cac4da83211266012401080468003021c49980a1134e030c053897b00e626a400089a280e701c447389b3011a255c043808b018625ec05380c701e624cc0088049000e26c4441888503f215044d78a2d136a01cc06a89ab050601d41158351091d028600389b1110622141ee80071362021c050832b00e603740fb80c1000603aa06ec00713620cac4da832100e2239c4998049004226a409b804792f6011c4d740a180e2239c04589b3011a255c07980071362021c24e84a3056a115c03a4071800e26c4043887c807b0f641574007800e02844d5808701160d144734007810e021405089ab000e255c043834501ba239a003c03d014226ac4998087068a25ec4d189af000e029c060807103ee059c0ce400791ce0044026829b0272001c23f89b7098611744d6853f004d00f605089ab010e0d1405089ab01d2000c499804d11ce043c008852d069e11c411889b3011602344ab8a47014e00f404c40e9810e0d1406fc8e7049e26ca050c087014208ec125803511cd0286499827b003a082c14d80a1135e0a14102821700060b0c04385a700ea01844ab40a18142239c499830901bd039e08e89a2814324cc043803504b626cc05089ac81cb09ec27240e3800601e2070c00300e9037e23c84b481bb02344d94077800601da06cc4c502ba124206ac20504f2045c0de803e8163103c05840b9881a02de16b816f097d02ce248829480db103c03640b18822104c36d407b863e15ac22080e508e60662037c289055d00b6016841480db165451e84f50df2034c354405d8906080a020c4570081012e07483630282078a01bc03707de0e8c21c804b00ba00dc0ed83ee80bf00dc05d805e8097000c025405d883228c41ac403780ba00dc063405d80be295402e81ba806f000c02f806d00de00dc05880bd00f502c6228815314f2168203dc06d00de00dc1d8807b0436150a056c3a9051100de02f80bd00de10640368037087a15140fc813e80f71244037c06d00de053c0ff406f80be02e4056842d03ca01bc265406d815a0794058807b00d902c602f80b1017208dc248820b03d216e2058c56514aa07aa03dc05f017201ec17e85ab0f9502b605e805e814b082c055404b8096063406b867680c7000c0528185002a018c37940a5802a018c33887d30ad21bca031c003014a018c21886d680c7000c05280ab015a1b5c0b880630f5102b6331866d02e20b1c0dd40a58006029402f80ab02e2082c02c81ef00b202ac01681650a9d02962068a510156152c108832706ee1b4202fc0ab0416124402f80a481571034223405f897e107c02f40a5800614742b3406d80da1ea2051c3770ad900ee01d86648133000c07040478166011a039c1c504d501be1a3854b149e035c28e402d842a08443c6401586de0dfc0168015069606ea016c02d14aa01ba016c015073206ea00ac37f002a0ebc0944015888601bc1bd802d14aa01cc2158491047211f401a8157033e011400a818f0326043a016c1bb005a02ec037c0990886000c206806f09be01640b88a510a960c9a037c0030082))) (q (q (ReplayFast.packedGroup 6 0x27c2da402b86ea0af41c38423011e09b2005c00b000d00a612185e0804f09142f04025848e1782011c2f50bc1008612785e0803b0bb42f04007800e186a00ac0070e71004e00386fc801b00540094007801a02bc00e840d06de1574003401f805a178200ec01f003a008401b8223081a02cc0d9402180be007200fc01d014a124200ec18d003a000c0c286be803b17842c882f30fa5006e10985e0803309242f04015901a0edc4074013900a0804403400f80c2003a003c0070071003e2cb83f3096500362318007800e003c248820b098a016452783ed07d2000c2cb84dd0de5001e007858f043e005400180cf000e02e43684007801e001c00680b90ce900361f282ff001e1244105800d081a02e437d86d7057e0a7c01d400f949e10741f683e907ca003c3ec801905e61e64009837f1011003e00783e506ee0a540d5804a8033000c19340138b5a1372007c00f07ca293c20e842d066a0ddc2db400f834e293c20e83e5017e16ec14a82c10c06141c05e80190062027400180790a9e2542006c37b149e1074007800d10120e1400e400f803e0dc400f800f003602ec1bd8a4f083a0fb44048003064e19cc00980410129006e1bd83e5149e10741f683711012205400183270b76036400d401f803e0dcc00e401f801e0dec1f2879705e61f4c24882ad044d0076527841d07ca000c3cc832705e6035c3ec801b800e1aaa007c3e5081a003c00a80cf00360be400180b70de1006e0078a4f083a006c0078015019e10341b68003016e1b4200dc3790f31003e00d800707ca293c20e801d05f2007c1b886ab001e202200fc797001e1a2a00ec7f9001e1a8a00dc3e5149e1074216833506e216da00cc74905ee18ca00bc0d303e9004e03180cf0035003e06b80ab04161244001842d097e06ec20e80a30261001e00980170032001c0228377000610ec02140078832001c0078013003210ac15e83770929006600c801d05c60ec420c8287024e0f741968542803b004c2b84019802e04140818080802f004c007800708560af420c8017067e0f9c205401786ee004c09483b10ae1004e1d780da8017052400581ad00230524012400f8806003c17184910416057c11383770c1a164c308400f888a04a407f8126800f001c2038316800f10e419280cd074a0544003400b835e01ea003c33d00d1000600580210002094c4d54001800e255c4d982c70002003c47389af0042002c009823b00b6095c4d8400b801e239c00589ab0116002c4d589af0052001c0058957135626cc163800f135e00444da820511ce004c10b84ed072e045c4bd4011801626ac00788e70042001c4ab800105c20b7404d89b3039e0b1c126863a8017004400389571266005c0054011801e00641588011056500664428883004224cc003827305061314149801900e6003e010801d135e003c4d8845d020a042c4db898f134e014c1e4811513450076010825b000e255c4d589af001e26c413a89b3058e092400e82850ef5007600381ee801f008412c8007001e0074517400f9366001c4ab800113560b1c013800f12d2024c0f789330c3a005e054897a801f26cc4d5802104b204144c78933000e255c02a8023135e081400f802b001e0a5c263849b002d00ae4d7820504f2001c4ab82c7003e00bc10c80550002034403384930056125a017c00712ae13c4276802b898e126400bc07f136a005c51a40278042096401380bb056202b451540278042096401a4021804e00840158263032100ae4d688e700ae001c4ab8013135e26b4000818a80430084053800b1265008601389ad135e00044d9802b010a024c01088e6805700ac06080070342255c262854e8057020c0134021804224ca013c9ad135e081c1488969004e00ac11a802f093601f4137838b06a60f144d689af040e0a44013802f093601f40e6826e805f25a400080708057000403a84fa804f26bc01389ab005309e44994027804e26c413989ad126600a4473825f05ca0cac1584029935e000401089b2804f26bc13b8932803328c415b401191ce00444c78001078e0f841ea89a7136e04cc0278477098e11844994011869e001c12e802f110622141418a30801700444d3800b11ce000402e80e70a11004607f80270017001c4ab801900aa25a4008800a804f1384473800100510076262801c803326cc00589b1009a001c4ab8019000226bc13b803f08fe12141cd830b00ca009c473802b04860bb44d682a7021611744d383c9136d00ae0058001000e255c00c89b1136626bc13b802711ce0b0c1ad89ad04aa0f7a013c24f0079002e4d889ab001609244d9400b936226ac000800712ae26cc21a847f0736013416382df00160392008c0930689001e0038011092201da003c9b3000200cc4d68933135e011c00389b104be290a003c033135a001c2858049135d001e01989ad004e26cc121828d0022001c190800100de239c02882a5126609cc015822b08ea0bac1a78063060501be01980270022025c07140499366090c29d4027858626b44d98243000e0c8400083010a3229dc0134033806602344734033926600440008049136201dc169806f04e614cc019811901321382037c251145e29f41b582b2809324cc03780011366093c0158479061601240038321054a0a2c4d7408d84aa290a045c24d13650046008893280af) (ReplayFast.packedGroup 4 0x4600986970256007c2c9400d802600bc00380310c561bcc37180230036004c19786e280030424000400982060002003c0090001001600d8592800300bc00a8001006a0ada000c02f00560014010810501f2000411c802b002a0f0c1fd4001800a00d40008445007500060158015078600bc014802b004203e400081050216004404b8093000e021c0068239008204ec020897313de257c4e68189016a0a3c021400d806e00b409281c700d5001e008802f006200ac00a8003007a001c22282b7000a008401f80970216041407c819504fa0ef40ea83c30466060c09280b114a600e40068019003a01b4012400d8a92046c0064021804223ec013823913d900860108029047223da021c053097901064f0802913c500b601680c4807f00b40444007863e001a01ec30f000d00ee2798006807300b43b54037805a0782012c02d0edd00360168680801307040034005800e0e1c0038375000e001400984f3070611141be83ff078627a44f983ad001a006c065400593d6001c4f8802511f20e0c085893d139e22ec082899501f20004064800500120f0c4f940118022001a01ac4f7000d00ce00d835e80630df4003402f870e001a016c149000d00ae1ba8006802b0e0c0034013898a00ac00580590006004c25b80148057131400584230056)) (q (ReplayFast.packedGroup 2 0x160058007001a00044048733000a196a004c0130fb10016030802302b600ca000c01500120004017800d000a004c00680310fa6003c00c4005801600140098333002e004200ac02f001a00540118005003300c40038658802b004c018800b0fa60ccc00a8017802e1c7a00ac01300621f4c0048001005e) (ReplayFast.packedGroup 0 0x178003006200ac00280010011)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15595 : (runProg 6 (evenMask 217) (s15595,get4 s15595 0) p15595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h79 h80 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s15595 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5851 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1654 u94 94),Z7777,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2959 121),(R u69 Z4644 69)⟩,⟨⟨(R Z519 u43 43),Z6408,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1950 u46 46) u54 54),Z3376,Z5244⟩,⟨⟨(R u84 Z1010 84),Z6851,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2264 u43 43),Z3661,(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R Z1339 u94 94),(R (R Z7334 u77 77) u85 85),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u116 Z2709 116),(R u69 Z4044 69),Z5661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5902,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1755,(R u57 Z3033 57),Z4772⟩,⟨⟨(R Z620 u5 5),(R Z6476 u85 85),(R Z620 u5 5),(R Z620 u5 5)⟩,Z2044,Z3428,Z5296⟩,⟨⟨Z1088,(R (R Z6918 u70 70) u77 77),Z1088,Z1088⟩,Z2454,Z3756,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨Z1421,(R Z7567 u85 85),Z1421,Z1421⟩,(R u126 Z2803 126),(R u69 Z4256 69),(R (R Z5707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6028,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1822,(R u126 Z3195 126),Z4847⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),(R Z6568 u28 28),(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,(R u121 (R u107 Z2121 107) 121),Z3524,Z5323⟩,⟨⟨Z1182,(R Z7001 u70 70),Z1182,Z1182⟩,(R (R Z2581 u52 52) u54 54),Z3830,Z5538⟩,⟨⟨(R u84 Z1440 84),(R Z7634 u85 85),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R u69 Z4348 69),(R (R Z5751 u63 63) u127 127)⟩⟩,⟨⟨⟨Z456,Z6192,Z456,Z456⟩,(R u116 Z1860 116),Z3326,(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z6688,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R u107 Z2233 107),Z3613,Z5380⟩,⟨⟨(R u57 Z1248 57),(R (R Z7133 u28 28) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 Z2645 116),Z3876,Z5588⟩,⟨⟨(R (R Z1602 u79 79) u127 127),(R Z7734 u28 28),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u116 Z2923 116),(R (R u69 (R Z4512 u63 63) 69) u127 127),(R (R Z5787 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5856 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z1674 1),(R Z7793 u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2963 121),(R u69 Z4684 69)⟩,⟨⟨Z550,Z6424,Z550,Z550⟩,(R (R (R Z1975 u70 70) u101 101) u110 110),Z3384,Z5256⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6858,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2313,Z3689,Z5450⟩,⟨⟨Z1358,(R (R Z7354 u28 28) u77 77),Z1358,Z1358⟩,(R u116 Z2713 116),(R u69 Z4068 69),Z5669⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5956 u70 70),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1762 u66 66) u97 97),(R u121 Z3059 121),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z657,(R Z6496 u28 28),Z657,Z657⟩,Z2055,Z3458,Z5303⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z6922 u28 28) u70 70) u77 77),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3763,Z5494⟩,⟨⟨Z1427,(R Z7588 u28 28),Z1427,Z1427⟩,(R u126 Z2812 126),(R u69 Z4276 69),(R (R Z5716 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6052 u70 70),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1829,(R u126 Z3301 126),Z4865⟩,⟨⟨(R u1 Z814 1),(R Z6588 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2157 u46 46),Z3564,Z5353⟩,⟨⟨(R Z1203 u20 20),(R Z7041 u85 85),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u116 Z2589 116),Z3858,(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R (R Z7654 u85 85) u101 101),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2888,(R u69 Z4384 69),Z5772⟩⟩,⟨⟨⟨Z478,Z6216,Z478,Z478⟩,Z1885,Z3337,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),Z6811,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R u107 Z2239 107) u108 108),Z3619,(R (R Z5396 u63 63) u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z7217 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2665,Z3881,Z5615⟩,⟨⟨Z1606,(R Z7743 u28 28),Z1606,Z1606⟩,(R u57 Z2939 57),(R u69 Z4548 69),(R (R Z5827 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5862 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1724,(R Z7814 u108 108),Z1724,Z1724⟩,(R u62 (R u57 Z2971 57) 62),(R (R u69 (R Z4708 u63 63) 69) u127 127)⟩,⟨⟨Z574,Z6440,Z574,Z574⟩,(R u7 Z1990 7),Z3390,Z5271⟩,⟨⟨Z1032,Z6868,Z1032,Z1032⟩,(R (R Z2342 u101 101) u110 110),Z3710,Z5462⟩,⟨⟨Z1373,(R Z7503 u85 85),Z1373,Z1373⟩,(R (R Z2741 u54 54) u61 61),(R (R u69 (R Z4120 u63 63) 69) u127 127),Z5691⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5984 u85 85),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1788,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6516,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2078 u72 72) u103 103),Z3495,(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6959 u70 70) u85 85),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2507,Z3782,Z5499⟩,⟨⟨(R u84 Z1431 84),(R Z7592 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u126 Z2818 126),(R u69 Z4300 69),(R (R Z5737 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6076 u70 70),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1845,(R u126 Z3305 126),Z4884⟩,⟨⟨Z873,(R Z6632 u101 101),Z873,Z873⟩,(R Z2162 u46 46),Z3570,(R (R Z5362 u63 63) u127 127)⟩,⟨⟨(R u84 Z1221 84),(R (R Z7058 u28 28) u77 77),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2605,Z3862,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R Z7693 u28 28) u108 108),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,(R u116 Z2905 116),(R (R u69 (R Z4420 u63 63) 69) u127 127),Z5777⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z6248 u77 77) u85 85),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R Z1895 u5 5),Z3352,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z6835 u108 108),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2255,Z3639,(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z7248 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u116 Z2698 116),(R u69 Z3988 69),(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z7759 u28 28) u108 108),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z2946 57),(R u69 Z4568 69),(R (R Z5834 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5868 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1737,(R u126 (R u121 Z2997 121) 126),(R (R u69 (R Z4720 u63 63) 69) u127 127)⟩,⟨⟨(R u80 Z589 80),(R Z6457 u85 85),(R u80 Z589 80),(R u80 Z589 80)⟩,(R u7 Z1997 7),Z3422,Z5286⟩,⟨⟨Z1076,(R (R Z6889 u70 70) u85 85),Z1076,Z1076⟩,(R Z2423 u43 43),Z3725,Z5468⟩,⟨⟨Z1390,Z7531,Z1390,Z1390⟩,(R (R Z2769 u85 85) u101 101),(R u69 Z4216 69),(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨Z264,Z6004,Z264,Z264⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u126 (R u121 Z3155 121) 126),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u80 Z796 80),(R Z6544 u28 28),(R u80 Z796 80),(R u80 Z796 80)⟩,Z2083,Z3503,Z5317⟩,⟨⟨(R u7 Z1145 7),(R (R Z6973 u70 70) u85 85),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2535 121),Z3821,(R (R Z5508 u63 63) u127 127)⟩,⟨⟨Z1436,Z7597,Z1436,Z1436⟩,Z2829,(R u69 Z4328 69),Z5745⟩⟩,⟨⟨⟨Z440,(R Z6092 u70 70),Z440,Z440⟩,Z1851,Z3319,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R Z6660 u101 101) u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2187 u110 110),Z3591,Z5375⟩,⟨⟨Z1235,(R Z7107 u85 85),Z1235,Z1235⟩,Z2630,Z3868,Z5581⟩,⟨⟨Z1564,Z7707,Z1564,Z1564⟩,(R u116 Z2916 116),(R u69 Z4488 69),(R (R Z5782 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z492 u66 66),(R Z6292 u77 77),(R Z492 u66 66),(R Z492 u66 66)⟩,Z1931,Z3359,Z5224⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z6843 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2259,Z3645,(R (R Z5414 u63 63) u127 127)⟩,⟨⟨Z1322,(R (R Z7320 u77 77) u85 85),Z1322,Z1322⟩,(R u116 Z2704 116),(R u69 Z4012 69),(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R u80 Z1642 80),(R Z7770 u101 101),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u121 Z2955 121),(R u69 Z4624 69),(R (R Z5842 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5852 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z1663 1),(R Z7778 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2960 121),(R (R u69 (R Z4648 u63 63) 69) u127 127)⟩,⟨⟨(R u107 Z529 107),(R Z6410 u28 28),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1962,Z3378,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z6852 u108 108),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R Z2267 u43 43),Z3663,Z5431⟩,⟨⟨(R Z1340 u94 94),(R (R (R Z7339 u77 77) u85 85) u108 108),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u116 (R u84 Z2710 84) 116),(R (R u69 (R Z4048 u63 63) 69) u127 127),(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1759 u97 97),(R u121 (R u107 Z3047 107) 121),Z4774⟩,⟨⟨(R Z621 u5 5),(R (R Z6480 u85 85) u108 108),(R Z621 u5 5),(R Z621 u5 5)⟩,Z2047,Z3443,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R Z6919 u70 70) u77 77),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,Z2459,Z3759,Z5490⟩,⟨⟨(R u84 Z1422 84),(R (R Z7568 u28 28) u85 85),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 Z2806 126),(R u69 Z4260 69),Z5713⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z6036 u70 70),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1823,(R u126 Z3197 126),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),Z6576,(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,Z2136,Z3545,(R (R Z5326 u63 63) u127 127)⟩,⟨⟨Z1197,(R Z7004 u70 70),Z1197,Z1197⟩,(R (R Z2582 u52 52) u54 54),Z3832,(R (R Z5541 u63 63) u127 127)⟩,⟨⟨Z1443,(R (R (R Z7646 u28 28) u85 85) u101 101),Z1443,Z1443⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R u69 Z4356 69),(R (R Z5752 u63 63) u127 127)⟩⟩,⟨⟨⟨Z459,(R Z6196 u28 28),Z459,Z459⟩,(R u116 Z1863 116),Z3331,Z4941⟩,⟨⟨(R Z938 u20 20),(R Z6700 u108 108),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u107 Z2236 107) u108 108),Z3614,(R (R Z5381 u63 63) u127 127)⟩,⟨⟨(R u57 Z1253 57),Z7137,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u116 Z2646 116),Z3877,(R (R Z5597 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z7737 u28 28) u108 108),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,Z2924,(R u69 Z4528 69),(R (R Z5788 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1712,Z7798,Z1712,Z1712⟩,(R u121 Z2964 121),(R u69 Z4688 69)⟩,⟨⟨Z555,(R Z6428 u101 101),Z555,Z555⟩,(R u7 Z1981 7),Z3385,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z6859 u108 108),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R (R Z2316 u46 46) u61 61),Z3691,Z5452⟩,⟨⟨Z1359,(R (R (R Z7358 u28 28) u77 77) u108 108),Z1359,Z1359⟩,Z2719,(R u69 Z4084 69),Z5670⟩⟩,⟨⟨⟨Z163,Z5964,Z163,Z163⟩,(R (R Z1763 u66 66) u97 97),(R u121 (R u107 Z3060 107) 121),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z6500,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,Z2067,Z3488,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R Z6923 u70 70) u77 77),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,(R u80 Z2489 80),Z3776,Z5495⟩,⟨⟨(R u84 Z1428 84),(R Z7589 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u126 Z2813 126),(R u69 Z4284 69),(R (R Z5731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6056 u70 70) u85 85),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1831,(R u126 Z3302 126),Z4866⟩,⟨⟨(R u1 Z817 1),Z6592,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2159 u46 46),Z3566,Z5356⟩,⟨⟨(R Z1205 u20 20),Z7044,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2592,Z3859,Z5562⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z7659 u85 85),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R u69 Z4392 69),(R (R Z5773 u63 63) u127 127)⟩⟩,⟨⟨⟨Z479,Z6232,Z479,Z479⟩,Z1888,Z3339,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u84 Z998 84),Z6813,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R u107 Z2240 107) u108 108),Z3620,Z5398⟩,⟨⟨(R u121 Z1274 121),(R Z7227 u85 85),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u116 Z2693 116),(R u69 Z3914 69),(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7749 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2940 57),(R (R u69 (R Z4552 u63 63) 69) u127 127),Z5828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1726,(R Z7823 u108 108),Z1726,Z1726⟩,(R u62 (R u57 Z2972 57) 62),Z4709⟩,⟨⟨(R u80 Z577 80),Z6448,(R u80 Z577 80),(R u80 Z577 80)⟩,(R u7 Z1992 7),Z3412,Z5273⟩,⟨⟨(R Z1044 u5 5),(R Z6874 u108 108),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R (R Z2345 u77 77) u101 101) u110 110),Z3712,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨Z1381,Z7513,Z1381,Z1381⟩,(R (R Z2744 u54 54) u61 61),(R u69 Z4192 69),(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5988,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1790 u43 43),(R (R Z3094 u28 28) u64 64),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6520 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2079 u72 72) u103 103),Z3498,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6961 u28 28) u70 70),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2509 57),Z3783,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨Z1432,(R (R Z7593 u28 28) u108 108),Z1432,Z1432⟩,Z2821,(R u69 Z4304 69),Z5740⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z6080 u70 70) u101 101),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u116 Z1847 116),(R u126 Z3306 126),Z4887⟩,⟨⟨Z882,Z6636,Z882,Z882⟩,Z2171,Z3572,Z5366⟩,⟨⟨Z1223,(R Z7083 u85 85),Z1223,Z1223⟩,Z2613,Z3863,Z5577⟩,⟨⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z7697,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,(R u116 Z2909 116),(R (R u69 (R Z4468 u63 63) 69) u127 127),(R (R Z5778 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R Z6252 u77 77),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1924,Z3353,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z6839 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2256,Z3641,(R (R Z5407 u63 63) u127 127)⟩,⟨⟨(R Z1312 u28 28),(R Z7250 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u116 (R u84 Z2699 84) 116),(R u69 Z3992 69),(R (R Z5642 u63 63) u127 127)⟩,⟨⟨Z1637,(R Z7762 u28 28),Z1637,Z1637⟩,(R u57 Z2947 57),(R u69 Z4576 69),(R (R Z5836 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5870 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1749,(R u126 (R u121 Z2998 121) 126),(R (R u69 (R Z4732 u63 63) 69) u127 127)⟩,⟨⟨(R Z596 u108 108),(R Z6460 u85 85),(R Z596 u108 108),(R Z596 u108 108)⟩,Z2030,Z3424,Z5288⟩,⟨⟨Z1077,(R Z6892 u70 70),Z1077,Z1077⟩,(R Z2425 u63 63),Z3729,Z5469⟩,⟨⟨Z1391,Z7534,Z1391,Z1391⟩,(R (R Z2770 u85 85) u101 101),(R u69 Z4228 69),(R (R Z5704 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z6008 u101 101),Z267,Z267⟩,Z1818,(R u126 (R u121 Z3156 121) 126),Z4839⟩,⟨⟨(R u80 Z797 80),(R Z6549 u28 28),(R u80 Z797 80),(R u80 Z797 80)⟩,(R u57 Z2089 57),Z3505,Z5319⟩,⟨⟨(R u7 Z1146 7),(R Z6983 u70 70),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2538 121),Z3823,Z5509⟩,⟨⟨(R u84 Z1437 84),(R Z7601 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2848,(R u69 Z4332 69),(R (R Z5746 u63 63) u127 127)⟩⟩,⟨⟨⟨Z446,(R Z6122 u85 85),Z446,Z446⟩,(R u116 Z1854 116),Z3320,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z6664 u101 101),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z2188 u108 108) u110 110),Z3594,Z5376⟩,⟨⟨(R u57 Z1239 57),(R Z7109 u85 85),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2631,Z3873,(R (R Z5583 u63 63) u127 127)⟩,⟨⟨Z1565,(R Z7708 u108 108),Z1565,Z1565⟩,(R u116 Z2917 116),(R u69 Z4492 69),Z5784⟩⟩,⟨⟨⟨Z493,(R Z6356 u85 85),Z493,Z493⟩,Z1937,Z3372,Z5227⟩,⟨⟨(R u84 Z1007 84),(R (R Z6844 u28 28) u108 108),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2260,Z3647,(R (R Z5416 u63 63) u127 127)⟩,⟨⟨Z1328,(R (R Z7322 u28 28) u77 77),Z1328,Z1328⟩,(R u116 (R u84 Z2705 84) 116),(R u69 Z4020 69),Z5653⟩,⟨⟨(R u80 Z1649 80),Z7771,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2956 121),(R u69 Z4628 69),(R (R Z5846 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5853,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z1666 1),(R Z7787 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2961 121),(R u69 Z4660 69)⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z6412 u28 28),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,(R (R (R Z1972 u70 70) u101 101) u110 110),Z3380,Z5248⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6855,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2308,Z3675,Z5444⟩,⟨⟨Z1341,(R (R Z7343 u28 28) u77 77),Z1341,Z1341⟩,(R u116 (R u84 Z2711 84) 116),(R u69 Z4060 69),Z5665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5930 u101 101),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1760 u66 66) u97 97),(R u121 Z3048 121),Z4777⟩,⟨⟨(R Z625 u5 5),(R Z6484 u85 85),(R Z625 u5 5),(R Z625 u5 5)⟩,Z2052,Z3446,Z5301⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3760,Z5492⟩,⟨⟨Z1423,(R (R Z7572 u85 85) u101 101),Z1423,Z1423⟩,(R u126 Z2807 126),(R u69 Z4268 69),Z5714⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z6040 u70 70) u77 77),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1825,(R u126 Z3201 126),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R Z6580 u101 101),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,Z2138,Z3546,(R (R Z5351 u63 63) u127 127)⟩,⟨⟨Z1198,(R (R Z7005 u70 70) u108 108),Z1198,Z1198⟩,(R Z2585 u54 54),Z3833,Z5545⟩,⟨⟨Z1461,(R (R (R Z7648 u28 28) u85 85) u108 108),Z1461,Z1461⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R u69 Z4360 69),Z5762⟩⟩,⟨⟨⟨Z462,Z6200,Z462,Z462⟩,Z1873,Z3333,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),Z6708,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R u107 Z2237 107) u108 108),Z3615,Z5390⟩,⟨⟨(R u57 Z1254 57),(R (R Z7176 u77 77) u85 85),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u116 Z2647 116),Z3878,(R (R Z5607 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z7740 u28 28),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,Z2928,(R u69 Z4532 69),(R (R Z5822 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5859 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1718,(R Z7799 u108 108),Z1718,Z1718⟩,(R u62 (R u57 Z2966 57) 62),(R (R u69 (R Z4692 u63 63) 69) u127 127)⟩,⟨⟨Z561,Z6432,Z561,Z561⟩,(R u7 Z1984 7),Z3386,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6864,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R Z2318 u46 46) u61 61),Z3696,(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R Z1364 u28 28),(R Z7489 u85 85),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2732,(R u69 Z4096 69),(R (R Z5671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5968 u77 77),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1765,Z3071,Z4807⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z6508,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,Z2070,Z3489,Z5308⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z6928 u70 70) u77 77) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u80 Z2500 80),Z3778,Z5497⟩,⟨⟨(R u84 Z1429 84),(R Z7590 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 Z2815 126),(R u69 Z4288 69),Z5732⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6060 u70 70),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1833,(R u126 Z3303 126),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6597,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2160,Z3568,Z5359⟩,⟨⟨(R Z1207 u20 20),(R Z7054 u77 77),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2596,Z3860,(R (R Z5565 u63 63) u127 127)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R Z7690 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R u69 Z4396 69),Z5775⟩⟩,⟨⟨⟨Z482,(R Z6244 u77 77),Z482,Z482⟩,(R Z1893 u5 5),Z3341,Z5002⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6831,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2253,Z3632,Z5399⟩,⟨⟨Z1288,(R (R Z7228 u28 28) u85 85),Z1288,Z1288⟩,(R u116 Z2695 116),(R u69 Z3976 69),(R (R Z5631 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z7750 u28 28) u108 108),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z2941 57),(R u69 Z4560 69),Z5829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5865 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1729,Z7826,Z1729,Z1729⟩,(R u126 (R u121 Z2992 121) 126),(R u69 Z4712 69)⟩,⟨⟨(R u80 Z578 80),(R Z6452 u85 85),(R u80 Z578 80),(R u80 Z578 80)⟩,(R u7 Z1993 7),Z3415,Z5275⟩,⟨⟨(R Z1046 u5 5),Z6877,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R (R Z2346 u77 77) u101 101) u110 110),Z3713,Z5466⟩,⟨⟨Z1388,(R Z7526 u28 28),Z1388,Z1388⟩,Z2746,(R u69 Z4196 69),Z5696⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z5992 u28 28),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1791 u43 43),(R (R (R Z3097 u28 28) u52 52) u64 64),Z4826⟩,⟨⟨(R u7 Z722 7),Z6524,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z2080 u72 72) u103 103),Z3500,Z5315⟩,⟨⟨(R u7 Z1141 7),(R (R Z6971 u70 70) u85 85),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2512 57),Z3801,(R (R Z5505 u63 63) u127 127)⟩,⟨⟨(R u84 Z1434 84),(R Z7594 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2825,(R u69 Z4316 69),Z5741⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6084 u70 70),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1848,(R Z3315 u127 127),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R Z885 u20 20),Z6652,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z2183 u108 108) u110 110),Z3579,Z5371⟩,⟨⟨(R u84 Z1226 84),(R Z7095 u85 85),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2625,Z3864,Z5578⟩,⟨⟨Z1553,(R Z7701 u108 108),Z1553,Z1553⟩,(R u116 Z2910 116),(R u69 Z4472 69),Z5779⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z6256 u28 28) u77 77),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1925,Z3355,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u84 Z1004 84),(R Z6840 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2257,Z3642,(R (R Z5411 u63 63) u127 127)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R Z7308 u77 77) u85 85),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u116 (R u84 Z2701 84) 116),(R u69 Z3996 69),(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R u80 Z1638 80),(R (R Z7765 u28 28) u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R (R u57 Z2948 57) u61 61),(R u69 Z4584 69),(R (R Z5837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5871 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1750,(R u57 Z3020 57),Z4741⟩,⟨⟨Z609,(R Z6468 u85 85),Z609,Z609⟩,Z2041,Z3425,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨Z1079,(R (R Z6901 u70 70) u77 77),Z1079,Z1079⟩,(R u107 Z2428 107),Z3733,Z5471⟩,⟨⟨Z1392,(R Z7535 u108 108),Z1392,Z1392⟩,(R (R Z2771 u85 85) u101 101),(R u69 Z4248 69),Z5705⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6012,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1819,(R u126 (R u121 Z3157 121) 126),Z4842⟩,⟨⟨(R u80 Z800 80),(R (R Z6553 u28 28) u108 108),(R u80 Z800 80),(R u80 Z800 80)⟩,(R u121 (R u107 Z2112 107) 121),Z3517,Z5320⟩,⟨⟨(R u7 Z1148 7),(R (R Z6996 u28 28) u70 70),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2544 121),Z3827,(R (R Z5531 u63 63) u127 127)⟩,⟨⟨(R u84 Z1438 84),Z7604,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2852,(R u69 Z4340 69),(R (R Z5749 u63 63) u127 127)⟩⟩,⟨⟨⟨Z452,Z6184,Z452,Z452⟩,(R u116 Z1856 116),Z3322,(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z6672 u101 101),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u107 Z2226 107),Z3596,Z5377⟩,⟨⟨(R u57 Z1242 57),Z7119,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2632,Z3874,(R (R Z5585 u63 63) u127 127)⟩,⟨⟨(R Z1579 u63 63),(R Z7723 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2920,(R u69 Z4500 69),(R (R Z5785 u63 63) u127 127)⟩⟩,⟨⟨⟨Z514,Z6360,Z514,Z514⟩,(R (R Z1945 u46 46) u54 54),Z3373,Z5231⟩,⟨⟨(R u84 Z1008 84),Z6848,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2261,Z3649,(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R Z1336 u94 94),(R (R Z7332 u77 77) u85 85),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u116 (R u84 Z2707 84) 116),(R u69 Z4024 69),Z5659⟩,⟨⟨(R u80 Z1651 80),(R Z7772 u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u121 Z2957 121),Z4633,(R (R Z5849 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z1672 1),Z7790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2962 121),(R (R u69 (R Z4672 u63 63) 69) u127 127)⟩,⟨⟨Z546,Z6416,Z546,Z546⟩,(R (R (R Z1974 u70 70) u101 101) u110 110),Z3382,Z5251⟩,⟨⟨(R u84 Z1013 84),Z6856,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2310,Z3677,Z5447⟩,⟨⟨Z1352,(R (R Z7349 u77 77) u108 108),Z1352,Z1352⟩,(R u116 (R u84 Z2712 84) 116),(R u69 Z4064 69),Z5668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1761 u66 66) u97 97),(R u121 (R u107 Z3058 107) 121),Z4782⟩,⟨⟨Z652,(R Z6492 u85 85),Z652,Z652⟩,Z2054,Z3447,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R Z6921 u70 70) u77 77),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3762,(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u84 Z1425 84),(R Z7578 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u126 Z2809 126),(R u69 Z4272 69),Z5715⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z6048 u70 70),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1827,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z4861⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),Z6584,(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,Z2151,Z3550,Z5352⟩,⟨⟨Z1202,(R Z7037 u77 77),Z1202,Z1202⟩,(R (R Z2586 u52 52) u54 54),Z3854,Z5549⟩,⟨⟨Z1464,(R Z7652 u85 85),Z1464,Z1464⟩,Z2878,(R (R u69 (R Z4368 u63 63) 69) u127 127),Z5768⟩⟩,⟨⟨⟨Z464,(R Z6212 u101 101),Z464,Z464⟩,Z1879,Z3335,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z6808 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R u107 Z2238 107) u108 108),Z3616,Z5395⟩,⟨⟨(R u121 Z1265 121),(R Z7203 u85 85),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2658,Z3879,Z5611⟩,⟨⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z7741 u28 28),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u57 Z2933 57),(R u69 Z4540 69),Z5825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z5861 u63 63) u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1723,(R Z7808 u108 108),Z1723,Z1723⟩,(R u62 (R u57 Z2970 57) 62),Z4693⟩,⟨⟨(R u80 Z573 80),(R Z6436 u108 108),(R u80 Z573 80),(R u80 Z573 80)⟩,(R u7 Z1987 7),Z3388,Z5270⟩,⟨⟨(R u84 Z1017 84),(R Z6865 u108 108),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2320 u46 46) u61 61),Z3708,Z5459⟩,⟨⟨Z1370,(R Z7491 u28 28),Z1370,Z1370⟩,Z2735,(R u69 Z4108 69),Z5687⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5980,(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1787 u43 43),(R (R Z3092 u52 52) u64 64),Z4809⟩,⟨⟨(R u7 Z716 7),(R Z6512 u101 101),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2077 u103 103),Z3491,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z6950 u70 70),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2501 u108 108) u110 110),Z3780,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨Z1430,(R (R Z7591 u28 28) u101 101),Z1430,Z1430⟩,(R u126 Z2816 126),(R u69 Z4292 69),Z5736⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6064 u28 28) u70 70),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1836,(R u126 Z3304 126),Z4883⟩,⟨⟨Z864,Z6600,Z864,Z864⟩,(R Z2161 u46 46),Z3569,Z5361⟩,⟨⟨(R u84 Z1219 84),(R Z7057 u77 77),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u116 Z2602 116),Z3861,Z5575⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z7692 u28 28),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R u69 Z4416 69),Z5776⟩⟩,⟨⟨⟨Z485,(R (R Z6245 u77 77) u85 85),Z485,Z485⟩,(R Z1894 u5 5),Z3351,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u84 Z1001 84),Z6834,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2254,Z3633,Z5401⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z7232 u85 85) u101 101),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u116 (R u84 Z2696 84) 116),(R u69 Z3984 69),Z5632⟩,⟨⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z7753 u28 28),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u57 Z2945 57),(R u69 Z4564 69),Z5832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5867 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1734,(R (R Z7833 u101 101) u108 108),Z1734,Z1734⟩,(R u126 (R u121 Z2996 121) 126),(R u69 Z4716 69)⟩,⟨⟨(R u80 Z583 80),(R (R Z6456 u28 28) u85 85),(R u80 Z583 80),(R u80 Z583 80)⟩,(R u7 Z1996 7),Z3418,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R Z1049 u5 5),(R (R Z6885 u70 70) u77 77),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2401,Z3715,Z5467⟩,⟨⟨Z1389,(R (R Z7527 u28 28) u108 108),Z1389,Z1389⟩,(R Z2766 u101 101),Z4197,(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨Z261,Z5996,Z261,Z261⟩,(R u107 Z1799 107),(R Z3120 u108 108),Z4828⟩,⟨⟨(R u7 Z723 7),(R Z6536 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2081 u72 72) u103 103),Z3501,Z5316⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z6972 u28 28) u70 70) u85 85),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2515 57),Z3806,(R (R Z5507 u63 63) u127 127)⟩,⟨⟨(R u84 Z1435 84),(R Z7596 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2826,(R u69 Z4324 69),(R (R Z5742 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z6088 u70 70) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u116 Z1850 116),Z3318,Z4892⟩,⟨⟨(R Z887 u20 20),(R Z6656 u101 101),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2185 u108 108) u110 110),Z3589,(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z7097 u28 28),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,Z2626,Z3866,(R (R Z5580 u63 63) u127 127)⟩,⟨⟨Z1554,Z7704,Z1554,Z1554⟩,(R u116 Z2911 116),(R u69 Z4476 69),Z5781⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z6272 u77 77) u101 101),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1928,Z3357,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6841 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2258,Z3644,Z5413⟩,⟨⟨Z1317,(R Z7309 u77 77),Z1317,Z1317⟩,(R u116 (R u84 Z2702 84) 116),(R u69 Z4004 69),(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R u80 Z1640 80),Z7769,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2954 121),(R (R u69 (R Z4588 u63 63) 69) u127 127),Z5841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5872 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1752,(R u57 Z3022 57),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z615,(R (R Z6472 u85 85) u101 101),Z615,Z615⟩,Z2042,Z3427,Z5294⟩,⟨⟨Z1082,(R (R Z6905 u70 70) u85 85),Z1082,Z1082⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3754,(R (R Z5472 u63 63) u127 127)⟩,⟨⟨Z1393,Z7538,Z1393,Z1393⟩,(R u126 Z2800 126),(R (R u69 (R Z4252 u63 63) 69) u127 127),(R (R Z5706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6020,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1820,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4843⟩,⟨⟨(R u80 Z803 80),(R Z6560 u28 28),(R u80 Z803 80),(R u80 Z803 80)⟩,(R u121 Z2115 121),Z3519,Z5321⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z6997 u28 28) u70 70) u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2556 u81 81) u97 97),Z3829,Z5534⟩,⟨⟨Z1439,Z7613,Z1439,Z1439⟩,(R (R Z2872 u103 103) u127 127),(R u69 Z4344 69),Z5750⟩⟩,⟨⟨⟨Z453,(R Z6188 u85 85),Z453,Z453⟩,Z1857,Z3325,(R (R Z4902 u63 63) u127 127)⟩,⟨⟨Z908,Z6680,Z908,Z908⟩,(R u107 Z2230 107),Z3610,Z5378⟩,⟨⟨(R u57 Z1245 57),(R Z7130 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u116 Z2642 116),Z3875,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨Z1580,(R Z7733 u28 28),Z1580,Z1580⟩,(R u116 Z2921 116),(R u69 Z4508 69),Z5786⟩⟩,⟨⟨⟨(R Z515 u43 43),(R Z6404 u85 85),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1949 u46 46) u54 54),Z3375,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z6849,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2262,Z3651,Z5427⟩,⟨⟨(R Z1337 u94 94),(R (R (R Z7333 u28 28) u77 77) u85 85),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u116 (R u84 Z2708 84) 116),(R u69 Z4036 69),Z5660⟩,⟨⟨(R u80 Z1652 80),Z7775,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u121 Z2958 121),(R u69 Z4636 69),Z5850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15595 ok15595)
