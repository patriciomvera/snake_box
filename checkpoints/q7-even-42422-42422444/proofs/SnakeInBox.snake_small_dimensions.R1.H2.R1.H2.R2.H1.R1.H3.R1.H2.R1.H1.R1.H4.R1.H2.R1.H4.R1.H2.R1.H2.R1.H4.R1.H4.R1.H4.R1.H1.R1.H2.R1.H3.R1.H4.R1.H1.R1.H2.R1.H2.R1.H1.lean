import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s32009 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 94565516918828) (lf 11476983971) (lf 11476983971)) (node (lf 1712325) (lf 1103469879031496716) (lf 1712325) (lf 1712325)) (node (lf 1630361895557480490) (lf 7969903271426765963326) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 1053942377691824182) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1053941275965571124) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1103496268250480666) (lf 14966989007) (lf 14966989007)) (lf 8121147447)) (node (node (lf 10403111059) (lf 6863008534118911098904) (lf 10403111059) (lf 10403111059)) (node (lf 3557187605) (lf 1008908577555562554) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631495) (lf 1103503965905731626) (lf 122609976631495) (lf 122609976631495)) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 837755300114546716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 128650914381914) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 1103512764549021776) (lf 6510338139) (lf 6510338139)) (lf 3424597))) (node (node (node (lf 1597575) (lf 1008889888743620632) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 819754095073476660) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 1103500665357533196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449960551)) (node (node (lf 7527046286980976582794) (lf 1008922873824018516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 7822338321638029361206) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 1130514567882424352) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056413)) (node (node (lf 47832447000599) (lf 8265096191712208519192) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 1008918473160212556) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 1103503966308384816) (lf 66526963769429) (lf 66526963769429)) (lf 3178789)) (node (node (lf 85837127663781805736230924) (lf 85768618590236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 401441) (lf 137998776573974) (lf 401441) (lf 401441)) (node (lf 53332287299617) (lf 8191210127429340741640) (lf 53332287299617) (lf 53332287299617)) (lf 3277151))) (node (node (node (lf 2483200005) (lf 94564040146951) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 918833287546896436) (lf 11879620745) (lf 11879620745)) (node (lf 51132727140421) (lf 138002668584980) (lf 51132727140421) (lf 51132727140421)) (lf 974931)) (node (node (lf 1695883) (lf 8053882887) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 963870381855916086) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1103492970386636836) (lf 5839151171) (lf 5839151171)) (lf 2105568)) (node (node (lf 18143619768341) (lf 83570400739352) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 116556286345300) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638552) (lf 1103512763341062206) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211569)) (node (node (lf 1318945) (lf 810742496966901804) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1103464381204840456) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1071961172301299732) (lf 1859683) (lf 1859683)) (lf 3359083))) (node (node (node (lf 1122313) (lf 1053941275965161479) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 963869284357554228) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132620) (lf 1130522263792844822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056371)) (node (node (lf 9731940489) (lf 774702704831594520) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1008906380142968886) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 1130514568285077542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227913)) (node (node (lf 48930482233353) (lf 810733701544968220) (lf 48930482233353) (lf 48930482233353)) (node (lf 1126002723126591642) (lf 1008923971792142422) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241869901) (lf 1103500669249847366) (lf 6241869901) (lf 6241869901)) (lf 3195205)) (node (node (lf 123156108116120) (lf 8264979109117012951084) (lf 123156108116120) (lf 123156108116120)) (node (lf 1630279) (lf 1103489669972656136) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 7969786163542802956324) (lf 56631493189671) (lf 56631493189671)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 94566053871660) (lf 1351717) (lf 1351717)) (node (lf 1613961) (lf 1130496974353940492) (lf 1613961) (lf 1613961)) (node (lf 9224444023324234301610) (lf 8781587032269226901566) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80999653353768227677749252) (lf 102263641817146) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672508964) (lf 1053941276905127988) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040714443) (lf 1130525562596212762) (lf 16040714443) (lf 16040714443)) (lf 7986798679)) (node (node (lf 14161240211) (lf 8264961083723387158552) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 102262635266106) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 1103486374122078256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227927)) (node (node (lf 102814874558611) (lf 918820092602056732) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819316918) (lf 1053965465624068192) (lf 12819316918) (lf 12819316918)) (node (lf 105784551419033653416149022) (lf 1130534362850115672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408215))) (node (node (node (lf 1335443) (lf 83570936971271) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 7822257255745224917044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509478091) (lf 1130534357749841932) (lf 129206509478091) (lf 129206509478091)) (lf 16040935630)) (node (node (lf 253969) (lf 116557561659476) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 918834386253217846) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1130522264463933472) (lf 123709085573325) (lf 123709085573325)) (lf 2007277)) (node (node (lf 84023517546408279848181766) (lf 954846691940007960) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107986125593821334) (lf 112158239932492) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691792317210438565912) (lf 1103489673596534846) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 1008892086491807772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 137999850315814) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 7010456379322219577356) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 819754097288069172) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 8265096207105371308084) (lf 96768164659336) (lf 96768164659336)) (node (lf 12249052440094493409292) (lf 1103469879702585366) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 679987)) (node (node (lf 927837190414745734) (lf 9060679782) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040583343) (lf 963870383332311094) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1103503965503078436) (lf 14295916739) (lf 14295916739)) (lf 3219847)) (node (node (lf 18143619768329) (lf 6641602571436743295004) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115755) (lf 1008922872817385556) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278219) (lf 1103492972534120516) (lf 51133398278219) (lf 51133398278219)) (lf 3424565)) (node (node (lf 53328528777233) (lf 810742498443296812) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042021443) (lf 1103469878763061256) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806307) (lf 7969741119849947774998) (lf 6778806307) (lf 6778806307)) (lf 3539307))) (node (node (node (lf 1188963496369373188) (lf 98965107179572) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 1053941275965472820) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 1130491477735243802) (lf 5436465227) (lf 5436465227)) (lf 9224480056518695862450)) (node (node (lf 10805715081) (lf 6715425574329711493144) (lf 10805715081) (lf 10805715081)) (node (lf 92484965266054652776169490) (lf 100063612010550) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1098997070630109380) (lf 1103503965637296166) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178765)) (node (node (lf 119307280507017) (lf 810733702887145500) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 1053959968065929302) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 1103512763877933126) (lf 6510321693) (lf 6510321693)) (lf 3293511)) (node (node (lf 2617548835) (lf 837764096744439852) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 1130514566271811592) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13208400242012121219142) (lf 8191327237512327004198) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 810731504870522904) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 1053936878858616876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777801) (lf 1103486371706159116) (lf 1777801) (lf 1777801)) (lf 15906726061)) (node (node (lf 112710479126669) (lf 1053944576446644282) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 7896044233139708969014) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 1130496975696117792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147481)) (node (node (lf 46731190542357) (lf 819738702581776408) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1053944575440011322) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1103490772168654896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195163)) (node (node (lf 102264984453258) (lf 954848889621086236) (lf 102264984453258) (lf 102264984453258)) (node (lf 516157) (lf 128650914381924) (lf 516157) (lf 516157)) (node (lf 15034212558) (lf 720650709317615624) (lf 15034212558) (lf 15034212558)) (lf 3211609))) (node (node (node (lf 1089541) (lf 819740903148535836) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 837768494790950964) (lf 12282355879) (lf 12282355879)) (node (lf 927853687049044106) (lf 137999849668628) (lf 927853687049044106) (lf 927853687049044106)) (lf 16040706222)) (node (node (lf 385055) (lf 117656804851798) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7896161326730020814902) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1130494776941264932) (lf 123709085556881) (lf 123709085556881)) (lf 7986864223)) (node (node (lf 118209782161559) (lf 963853891194765336) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120623157) (lf 963886875335639124) (lf 8120623157) (lf 8120623157)) (node (lf 119311441764505) (lf 1103492972131467326) (lf 119311441764505) (lf 119311441764505)) (lf 3195179)) (node (node (lf 2214846487) (lf 85769423994908) (lf 2214846487) (lf 2214846487)) (node (lf 5570650179) (lf 138001997799494) (lf 5570650179) (lf 5570650179)) (node (lf 123709890961569) (lf 7969759128750899150860) (lf 123709890961569) (lf 123709890961569)) (lf 3424613))) (node (node (node (lf 73735) (lf 954862086377865268) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 954862084565925940) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1130494776001740822) (lf 112713566560397) (lf 112713566560397)) (lf 2007267)) (node (node (lf 3288473613) (lf 128652189565034) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 100062403969078) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369477) (lf 1130496976098770982) (lf 48933972369477) (lf 48933972369477)) (lf 3285391)) (node (node (lf 48929945346057) (lf 8633850931400998748188) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834534455804051498) (lf 116556286525524) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 50033349713947) (lf 1130522266879852612) (lf 50033349713947) (lf 50033349713947)) (lf 3506491)) (node (node (lf 6509830161) (lf 7896026213243641315372) (lf 6509830161) (lf 6509830161)) (node (lf 13758931139) (lf 1103473177297993736) (lf 13758931139) (lf 13758931139)) (node (lf 15772442819) (lf 7010510430214329516058) (lf 15772442819) (lf 15772442819)) (lf 3408241))) (node (node (node (lf 1253513) (lf 837769595577647158) (lf 1253513) (lf 1253513)) (node (lf 8633913991695816810634) (lf 1008905279423381556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 1130500273828397082) (lf 5302214727) (lf 5302214727)) (lf 958549)) (node (node (lf 14027202705) (lf 7896017195049270280216) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1053942375879884854) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1103478677137915946) (lf 52232775721031) (lf 52232775721031)) (lf 3326221)) (node (node (lf 118757524684936) (lf 819740900128636956) (lf 118757524684936) (lf 118757524684936)) (node (lf 4094074925) (lf 123152148201562) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130522267282505802) (lf 15101305045) (lf 15101305045)) (lf 3391821)) (node (node (lf 3422871587) (lf 8265096202707324796972) (lf 3422871587) (lf 3422871587)) (node (lf 963883583311200390) (lf 1130522262853320712) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 7969849220534656024624) (lf 1925227) (lf 1925227)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 837753102903230488) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 7896026217641687826484) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 1130512367516958732) (lf 50032947060803) (lf 50032947060803)) (lf 7584211051)) (node (node (lf 112711552966797) (lf 112159514902604) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 837769593094619190) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 1103489671583268896) (lf 62128917192781) (lf 62128917192781)) (lf 761917)) (node (node (lf 46732801122309) (lf 918817893578801176) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691307031) (lf 954875277900152908) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603545) (lf 1103496269726875696) (lf 48934106603545) (lf 48934106603545)) (lf 3440925)) (node (node (lf 15944730714125) (lf 963856089010061340) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228259873) (lf 8053981286) (lf 4228259873) (lf 4228259873)) (node (lf 53332690051161) (lf 7010456377123196321800) (lf 53332690051161) (lf 53332690051161)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 85770967646236) (lf 4630585349) (lf 4630585349)) (node (lf 1368229) (lf 8265060178308352278580) (lf 1368229) (lf 1368229)) (node (lf 1679437) (lf 104461456883732) (lf 1679437) (lf 1679437)) (lf 202317723713584)) (node (node (lf 1187975) (lf 9329049690) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 954863183406465078) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1130507971080994852) (lf 5839167571) (lf 5839167571)) (lf 210014640652382)) (node (node (lf 7896026202252887867526) (lf 1008889886260592664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 434201) (lf 1008922871206723668) (lf 434201) (lf 434201)) (node (lf 15101272277) (lf 1130522266477199422) (lf 15101272277) (lf 15101272277)) (lf 3440941)) (node (node (lf 6375596059) (lf 6862999537914772619308) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1103458883646619656) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191840) (lf 720658405899026452) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359079))) (node (node (node (lf 1122439) (lf 1008905281637974068) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 963869283015376948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 1130507970141470742) (lf 121509793800333) (lf 121509793800333)) (lf 2023651)) (node (node (lf 5435957257) (lf 702645112806801432) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1008906378800791606) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076821) (lf 1130511269750145062) (lf 51133264076821) (lf 51133264076821)) (lf 3482023)) (node (node (lf 1677893641) (lf 7527082315773431414812) (lf 1677893641) (lf 1677893641)) (node (lf 105015911211163) (lf 117655797973078) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 1103492972668338246) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3440961)) (node (node (lf 123705863938193) (lf 7527109346167288709164) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931077) (lf 1103478674856214536) (lf 13758931077) (lf 13758931077)) (node (lf 1603345245797105700) (lf 8191102054232423186464) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3359091))) (node (node (node (lf 614411) (lf 963870384875814966) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 98962892423220) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1103490770692259866) (lf 7449731143) (lf 7449731143)) (lf 2023543)) (node (node (lf 1812127763) (lf 810731502655930392) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 918836585410691130) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1130512369530224682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687)) (node (node (lf 50029725442067) (lf 819740902141902876) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341815) (lf 128649974825050) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 1130534361910591562) (lf 14832803997) (lf 14832803997)) (lf 3244369)) (node (node (lf 11208532131) (lf 963864884968865836) (lf 11208532131) (lf 11208532131)) (node (lf 1712327) (lf 1130534357481406472) (lf 1712327) (lf 1712327)) (node (lf 58830516477995) (lf 8781532989073698357310) (lf 58830516477995) (lf 58830516477995)) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 94566053789740) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 1130491476795719692) (lf 14027366537) (lf 14027366537)) (node (lf 131407411765419) (lf 8781560010671462629438) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 100064618807350) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 98963563528244) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040730831) (lf 1130517866014703642) (lf 16040730831) (lf 16040730831)) (lf 974951)) (node (node (lf 12013723795) (lf 7822239225953552613400) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 102261427224634) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 1130525563669954602) (lf 118211661586583) (lf 118211661586583)) (lf 3227925)) (node (node (lf 85232590957989897477251082) (lf 837755300651417628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 8053981274) (lf 4228341791) (lf 4228341791)) (node (lf 6510338135) (lf 1130534362313244752) (lf 6510338135) (lf 6510338135)) (lf 3473749))) (node (node (node (lf 1204363) (lf 83571944226840) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8633895980591412068404) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1103503963892465676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449960527)) (node (node (lf 7527046286980775231620) (lf 116556286296071) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 7896125297933001785398) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 1103496268653133856) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2105589)) (node (node (lf 84022336846697872777953286) (lf 954846690597830680) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855784546461073558) (lf 112158239834188) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332377) (lf 1130525564072607792) (lf 53332287332377) (lf 53332287332377)) (lf 3195173)) (node (node (lf 88521223397517) (lf 85769960767516) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441185969645944864) (lf 137999045009434) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12986944728738600517712) (lf 8781505937789120135176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1053936880133685292) (lf 4630814725) (lf 4630814725)) (node (lf 1450149) (lf 918833288083767348) (lf 1450149) (lf 1450149)) (node (lf 44535388872717) (lf 138003608223764) (lf 44535388872717) (lf 44535388872717)) (lf 974899)) (node (node (lf 1433735) (lf 9060679780) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 963870382527004726) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1130514568150859812) (lf 5839151123) (lf 5839151123)) (lf 3162371)) (node (node (lf 13745439023113) (lf 83570937610264) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 1008922871609426004) (lf 34638710399019) (lf 34638710399019)) (node (lf 52233044189267) (lf 1130534361105285182) (lf 52233044189267) (lf 52233044189267)) (lf 3309873)) (node (node (lf 6509830175) (lf 8264952087519248678956) (lf 6509830175) (lf 6509830175)) (node (lf 15235375299) (lf 1130485978969063432) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 999917870841004052) (lf 6913040483) (lf 6913040483)) (lf 3391851))) (node (node (node (lf 9739988966106397196292) (lf 1053941277911760948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 1008905279020679220) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 1103503964563554326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859795)) (node (node (lf 10805715085) (lf 8264916047727113371672) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 100062404050998) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400518164) (lf 1130517866820010022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260681)) (node (node (lf 5972893705) (lf 810733701679185948) (lf 5972893705) (lf 5972893705)) (node (lf 499771) (lf 1008923972329013334) (lf 499771) (lf 499771)) (node (lf 6241869853) (lf 1130522267014070342) (lf 6241869853) (lf 6241869853)) (lf 3162439)) (node (node (lf 123156108116112) (lf 837764095402262572) (lf 123156108116112) (lf 123156108116112)) (node (lf 56630687883331) (lf 1103490769484300296) (lf 56630687883331) (lf 56630687883331)) (node (lf 65428391780423) (lf 7969849213937586257956) (lf 65428391780423) (lf 65428391780423)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 1053936877919060012) (lf 55528894275619) (lf 55528894275619)) (node (lf 1777873) (lf 1103478675124649996) (lf 1777873) (lf 1777873)) (node (lf 9224435015574619766954) (lf 8781623061066245931070) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81000833945388945089052676) (lf 102263910252602) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316684945203691532) (lf 98964100481076) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966972615) (lf 1130534358689366042) (lf 14966972615) (lf 14966972615)) (lf 7986798647)) (node (node (lf 945853788618670227) (lf 819738701776470040) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134152566751396) (lf 1053944574500454458) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571222) (lf 1130507971886301232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277079)) (node (node (lf 85772310036618) (lf 918820092736274460) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819316910) (lf 1053965466160939104) (lf 12819316910) (lf 12819316910)) (node (lf 123710025162959) (lf 1103512765488545886) (lf 123710025162959) (lf 123710025162959)) (lf 3424599))) (node (node (node (lf 1597587) (lf 83571944390680) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 837768493448773684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 137998775795732) (lf 129206375243971) (lf 129206375243971)) (lf 16040935598)) (node (node (lf 647185) (lf 1008923973335646294) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 918834386387435574) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 1130525562998865952) (lf 15101206735) (lf 15101206735)) (lf 2007261)) (node (node (lf 84023517546408279781031942) (lf 963853889181499416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220062870) (lf 1053954471044661324) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691900407449987498008) (lf 1130511271360757822) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260711)) (node (node (lf 120956816408716) (lf 85768752889884) (lf 120956816408716) (lf 120956816408716)) (node (lf 5570601027) (lf 138000118751274) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179345) (lf 7010483400919983849484) (lf 123710025179345) (lf 123710025179345)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 819754091852234763) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 954862083760619572) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1130491477466808342) (lf 114912724082885) (lf 114912724082885)) (lf 13651122103079349665842)) (node (node (lf 1187857) (lf 9329115238) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 963870383869182006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1130525563267301412) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 2214797335) (lf 6715389547731715719196) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115739) (lf 116556286427220) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398212635) (lf 1130514570298343492) (lf 51133398212635) (lf 51133398212635)) (lf 3522869)) (node (node (lf 6509830173) (lf 810742498980167724) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 1130491476527284232) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 7969849206241004863510) (lf 7181492323) (lf 7181492323)) (lf 3244399))) (node (node (node (lf 1188963496839159814) (lf 98964099989515) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 129205167022243) (lf 98963563429940) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 1130493676758532122) (lf 5436465223) (lf 5436465223)) (lf 2007157)) (node (node (lf 11879456905) (lf 6862999526919656341528) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 1053942375477198902) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1130525563401519142) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195149)) (node (node (lf 87971199107208) (lf 6863008536317934354460) (lf 87971199107208) (lf 87971199107208)) (node (lf 499765) (lf 1053959968602800214) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 1130534361642156102) (lf 6241820749) (lf 6241820749)) (lf 3342663)) (node (node (lf 2885984291) (lf 918828890037256236) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1103496267042521096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 7969786166841337839658) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731505138958360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 94566053969964) (lf 11611185315) (lf 11611185315)) (node (lf 972891882010476680) (lf 1130507969470382092) (lf 972891882010476680) (lf 972891882010476680)) (lf 15906480301)) (node (node (lf 95118293049477) (lf 1053944576715079738) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 837769592289312822) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1103478676466827296) (lf 1712209) (lf 1712209)) (lf 1693419988264583256)) (node (node (lf 46732801155093) (lf 819738703118647320) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405351) (lf 102262635364410) (lf 3691405351) (lf 3691405351)) (node (lf 1777753) (lf 1130512369932877872) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 1286173) (lf 954848889755303964) (lf 1286173) (lf 1286173)) (node (lf 4228358193) (lf 8053981284) (lf 4228358193) (lf 4228358193)) (node (lf 123160269340878) (lf 5903633718300100444168) (lf 123160269340878) (lf 123160269340878)) (lf 3277145))) (node (node (node (lf 872488965) (lf 819740903416971292) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 7822338320538517733428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576194228362) (lf 138000118136852) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 131407344681134)) (node (node (lf 647199) (lf 117655797940235) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 954863182601158710) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 1103475378200330276) (lf 15101206673) (lf 15101206673)) (lf 7986864191)) (node (node (lf 118209782145171) (lf 1008889885857890328) (lf 118209782145171) (lf 118209782145171)) (node (lf 450585) (lf 8634040113371674230868) (lf 450585) (lf 450585)) (node (lf 15101272279) (lf 1130514569895690302) (lf 15101272279) (lf 15101272279)) (lf 3244331)) (node (node (lf 4228128799) (lf 1053928082765594652) (lf 4228128799) (lf 4228128799)) (node (lf 6644392003) (lf 138002266234954) (lf 6644392003) (lf 6644392003)) (node (lf 123709622460577) (lf 7969786150348663422988) (lf 123709622460577) (lf 123709622460577)) (lf 3457381))) (node (node (node (lf 188423) (lf 963869285364187188) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 954862085102796852) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 1130496975025029142) (lf 130305886871693) (lf 130305886871693)) (lf 2007251)) (node (node (lf 5435957261) (lf 9060679792) (lf 5435957261) (lf 5435957261)) (node (lf 7583703057) (lf 1053942375477100598) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369429) (lf 1103478676869480486) (lf 48933972369429) (lf 48933972369429)) (lf 3318163)) (node (node (lf 5972893719) (lf 774704905868115996) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455804051482) (lf 117654455795798) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287955625001034) (lf 1103503967650562116) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522875)) (node (node (lf 87046200935750735069642768) (lf 819749696892747820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295802051) (lf 1130494775062216712) (lf 14295802051) (lf 14295802051)) (node (lf 15772442787) (lf 7010528444612839030810) (lf 15772442787) (lf 15772442787)) (lf 3441009))) (node (node (node (lf 106507) (lf 918834388870463542) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 8634085131775761973300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 855768599447978010) (lf 6375989323) (lf 6375989323)) (lf 958517)) (node (node (lf 1204243) (lf 810731501850624024) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1053942376416755766) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1130500274902138922) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 972865490711134344) (lf 8264961085922410414108) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 123152819290202) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1103503968053215306) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 6644097059) (lf 954857685714108460) (lf 6644097059) (lf 6644097059)) (node (lf 14027382981) (lf 1103503963624030216) (lf 14027382981) (lf 14027382981)) (node (lf 61030076801099) (lf 8191210149419573297200) (lf 61030076801099) (lf 61030076801099)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 954846692946640920) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 819754094268170292) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 1130514566540247052) (lf 58829979623499) (lf 58829979623499)) (lf 7584211047)) (node (node (lf 6346382602072256233604) (lf 112159515148364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 8633913996089433210934) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418129) (lf 1103490771094913056) (lf 62127843418129) (lf 62127843418129)) (lf 208914994659388)) (node (node (lf 83417800140907063963435012) (lf 918817894384107544) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 954875279242330188) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 1130517867491098672) (lf 66526963769431) (lf 66526963769431)) (lf 3490077)) (node (node (lf 18143888187405) (lf 8634040082585348653084) (lf 18143888187405) (lf 18143888187405)) (node (lf 499761) (lf 128650914431082) (lf 499761) (lf 499761)) (node (lf 53332690018385) (lf 7010483398720960593928) (lf 53332690018385) (lf 53332690018385)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 85771236081692) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 918833286741590068) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 138001460477972) (lf 44535388921925) (lf 44535388921925)) (lf 1657386792661942320)) (node (node (lf 1433745) (lf 9329115226) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8634031089679745056822) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103489671851704356) (lf 6107603027) (lf 6107603027)) (lf 210014640652350)) (node (node (lf 963870386017198214) (lf 1008889886931681304) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 991285) (lf 116554944168020) (lf 991285) (lf 991285)) (node (lf 123709622493337) (lf 999903578733396030) (lf 123709622493337) (lf 123709622493337)) (lf 3457325)) (node (node (lf 4228112407) (lf 7527082324569524437036) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1130480481410842632) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 855768595756695572) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408231))) (node (node (node (lf 1237127) (lf 1008905281906409524) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 963869283149594676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132676) (lf 1130512368188047382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023635)) (node (node (lf 3288604689) (lf 6641602569237720039448) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 1008906378935009334) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 1103490771497566246) (lf 48933972254741) (lf 48933972254741)) (lf 3383707)) (node (node (lf 48929945329673) (lf 7822230220953321111580) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998078634) (lf 1008923970986836054) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 1130514570432561222) (lf 1810525) (lf 1810525)) (lf 3522881)) (node (node (lf 123705863905425) (lf 7822257251347178405932) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295801989) (lf 1130500272620437512) (lf 14295801989) (lf 14295801989)) (node (lf 13134604253569890156580) (lf 8191147090228696973344) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391859))) (node (node (node (lf 1155211) (lf 100064886997046) (lf 1155211) (lf 1155211)) (node (lf 33538393350187) (lf 1053941275965554740) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 1130512368456482842) (lf 7449862223) (lf 7449862223)) (lf 991351)) (node (node (lf 5570224147) (lf 8633886957998994522136) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 8633995063081749282874) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1130514568553513002) (lf 122610110881991) (lf 122610110881991)) (lf 3293455)) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 516155) (lf 7517028442) (lf 516155) (lf 516155)) (node (lf 14832738461) (lf 1103500669920936016) (lf 14832738461) (lf 14832738461)) (lf 3342673)) (node (node (lf 11476967587) (lf 8634040091381441675308) (lf 11476967587) (lf 11476967587)) (node (lf 14027382921) (lf 137998104690700) (lf 14027382921) (lf 14027382921)) (node (lf 1630363545429098570) (lf 7969885257028256448574) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1008900882584829996) (lf 15235113123) (lf 15235113123)) (node (lf 1777861) (lf 1130493675819008012) (lf 1777861) (lf 1777861)) (node (lf 9224444023324234498250) (lf 7969930293024530235454) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 24740152582149) (lf 100063611633675) (lf 24740152582149) (lf 24740152582149)) (node (lf 33538393350181) (lf 98964100399156) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198023) (lf 1130522264061280282) (lf 13893198023) (lf 13893198023)) (lf 974935)) (node (node (lf 14161207443) (lf 7896026202248525037592) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 1053944574500356154) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 1103512761998884906) (lf 122609976533143) (lf 122609976533143)) (lf 3162391)) (node (node (lf 85232590957988797898440714) (lf 7822338307344378200092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015911309487) (lf 123153356193888) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087639) (lf 1130525566756962392) (lf 6376087639) (lf 6376087639)) (lf 3490133))) (node (node (node (lf 1335435) (lf 83571944243224) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 819754095744565300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 1130525561656688652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7449927759)) (node (node (lf 139275) (lf 116557293224020) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 918834385582129206) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078771728) (lf 1130517866417356832) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105581)) (node (node (lf 84023517438318590189256710) (lf 954846690732048408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220161190) (lf 1008918474770874444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 1103512762401538096) (lf 66526426865689) (lf 66526426865689)) (lf 3162407)) (node (node (lf 87971467575436) (lf 1008892085149630492) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 137999447662624) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 855760899175251980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 94567060668460) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 7896161325630509187124) (lf 1351817) (lf 1351817)) (node (lf 12249052440094493458500) (lf 138004682096660) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 811091)) (node (node (lf 1695879) (lf 8053882891) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 963870382661222454) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1103496268921569316) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 1677910037) (lf 1053925883742339096) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 8634085149367948017748) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189259) (lf 1103490773510832196) (lf 52233044189259) (lf 52233044189259)) (lf 3277107)) (node (node (lf 2214830105) (lf 810742497637990444) (lf 2214830105) (lf 2214830105)) (node (lf 8338874188302428700867) (lf 1103466580228128776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 7010483406417541988374) (lf 7181475939) (lf 7181475939)) (lf 3441003))) (node (node (node (lf 9739988966106397196292) (lf 1053941275965161483) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 98962758123572) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898083468) (lf 1130525562327777302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859763)) (node (node (lf 11879456909) (lf 774702705502683160) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1053942375477182518) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1103500667102363686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 88520954929289) (lf 8633886960198017777692) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124085) (lf 117655798054998) (lf 4094124085) (lf 4094124085)) (node (lf 6510321749) (lf 1103503967784779846) (lf 6510321749) (lf 6510321749)) (lf 3211591)) (node (node (lf 123156108083344) (lf 8633913990591875072044) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027664488512300269574) (lf 1130512367248523272) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 65428391780391) (lf 7969849215037097885734) (lf 65428391780391) (lf 65428391780391)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 9060679691) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 94565517017132) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335753) (lf 1130500272888872972) (lf 14564335753) (lf 14564335753)) (node (lf 9224444022773874507946) (lf 8781650082664010203198) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 81000834017446539126980612) (lf 1008908580441292858) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316686594672459788) (lf 7527109351664846848054) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040714439) (lf 1103472079396962336) (lf 16040714439) (lf 16040714439)) (lf 7986667575)) (node (node (lf 46732801122323) (lf 819738701910687768) (lf 46732801122323) (lf 46732801122323)) (node (lf 16376045746) (lf 102262098411578) (lf 16376045746) (lf 16376045746)) (node (lf 9076770979996205891734) (lf 1103489672657010736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293463)) (node (node (lf 102265051635850) (lf 918820093944234012) (lf 102265051635850) (lf 102265051635850)) (node (lf 12819284142) (lf 123153356292192) (lf 12819284142) (lf 12819284142)) (node (lf 123160269340878) (lf 1130534363252768862) (lf 123160269340878) (lf 123160269340878)) (lf 3490135))) (node (node (node (lf 1597603) (lf 83570936971275) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 837768493582991412) (lf 11745419427) (lf 11745419427)) (node (lf 129206509461699) (lf 137999044263956) (lf 129206509461699) (lf 129206509461699)) (lf 131407344681134)) (node (node (lf 253963) (lf 1008923970718318603) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 8633995060882726027318) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 1130534359092019232) (lf 15101206733) (lf 15101206733)) (lf 1941725)) (node (node (lf 100615582834835) (lf 8265105198911463276568) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 112158240014412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 1103490773108179006) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)) (node (node (lf 120957017759884) (lf 85769960849436) (lf 120957017759884) (lf 120957017759884)) (node (lf 5033746499) (lf 138000521404464) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 7969732107153134878732) (lf 123710025179297) (lf 123710025179297)) (lf 3375461))) (node (node (node (lf 882795696314450053) (lf 819754097556504628) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 32438747504683) (lf 954862083894837300) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323595) (lf 1103472078725873686) (lf 130306155323595) (lf 130306155323595)) (lf 2023669)) (node (node (lf 1140957193) (lf 128650377510919) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1008906378532306998) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1103512761596231716) (lf 14430134467) (lf 14430134467)) (lf 3252619)) (node (node (lf 48930482233367) (lf 6862963500321660567580) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 116556286443604) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1130517868833275972) (lf 52232909905995) (lf 52232909905995)) (lf 3359035)) (node (node (lf 53328528744465) (lf 6863008545114027376684) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953868503918561476612) (lf 1103472077786349576) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024067) (lf 8781505945485701529622) (lf 6913024067) (lf 6913024067)) (lf 3285391))) (node (node (node (lf 1122437) (lf 98965375615028) (lf 1122437) (lf 1122437)) (node (lf 6862972516324592599178) (lf 98964100300852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (lf 991349)) (node (node (lf 11879587985) (lf 7527082313574408159256) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 100063075156022) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854716100) (lf 1103512761730449446) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3244301)) (node (node (lf 972865490711134344) (lf 7527091322972686172188) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 499757) (lf 117655798153302) (lf 499757) (lf 499757)) (node (lf 6241820701) (lf 1103496271471706186) (lf 6241820701) (lf 6241820701)) (lf 3195211)) (node (node (lf 3422855203) (lf 7896161321232462676012) (lf 3422855203) (lf 3422855203)) (node (lf 14430036163) (lf 1130517864806744072) (lf 14430036163) (lf 14430036163)) (node (lf 13208400238163494748198) (lf 8781505956480817807402) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 819738704125280280) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 7527091336166825705524) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 1103489670241091596) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 112710479093893) (lf 102263642062906) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 8264979114614571089974) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 1130500274231050272) (lf 62127843434573) (lf 62127843434573)) (lf 2056427)) (node (node (lf 46731190509573) (lf 837753099614896152) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309031) (lf 954875277229064268) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348821) (lf 1103492971191943216) (lf 53332287348821) (lf 53332287348821)) (lf 3277083)) (node (node (lf 18143888236565) (lf 954848890963263516) (lf 18143888236565) (lf 18143888236565)) (node (lf 516145) (lf 128650377511014) (lf 516145) (lf 516145)) (node (lf 14967029966) (lf 7010438362724686807048) (lf 14967029966) (lf 14967029966)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 963856091224653852) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 7896125296833490157620) (lf 11879637157) (lf 11879637157)) (node (lf 1053954476615417994) (lf 134701985955860) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856716849)) (node (node (lf 81605370723245044590002182) (lf 117657073287254) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 1103478676735262756) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986733119)) (node (node (lf 819738705199775878) (lf 83569595334680) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 991287) (lf 963886876006727764) (lf 991287) (lf 991287)) (node (lf 123709622509721) (lf 1130517868430622782) (lf 123709622509721) (lf 123709622509721)) (lf 3260715)) (node (node (lf 2080595991) (lf 85769960947740) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 138003608412254) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191888) (lf 8191210129628363997196) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3506533))) (node (node (node (lf 319495) (lf 963869285632622644) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 963869282344288308) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 1103478675795738646) (lf 114912724033677) (lf 114912724033677)) (lf 2007219)) (node (node (lf 2214731785) (lf 6641530511643681980440) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 100063075057718) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 1130500274633703462) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 18143619751945) (lf 6715425576528734748700) (lf 18143619751945) (lf 18143619751945)) (node (lf 11584834534455803985946) (lf 117654590013526) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955625000986) (lf 1103512763743715396) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3350935)) (node (node (lf 88521223381137) (lf 8633895976193365557292) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 1103475376321282056) (lf 117111747289283) (lf 117111747289283)) (node (lf 128658095751330) (lf 8191210137324945391642) (lf 128658095751330) (lf 128658095751330)) (lf 3457393))) (node (node (node (lf 221195) (lf 954863185621057590) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 1008905280094470196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 1130507970409906202) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 1543675923) (lf 8264952076524132401176) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 100063612108854) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1130507971483648042) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 118757994471560) (lf 819740900799725596) (lf 118757994471560) (lf 118757994471560)) (node (lf 4094009373) (lf 123153356161114) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130525565817438282) (lf 15101304989) (lf 15101304989)) (lf 3178833)) (node (node (lf 3422904355) (lf 954857687056285740) (lf 3422904355) (lf 3422904355)) (node (lf 1630405) (lf 1130525561388253192) (lf 1630405) (lf 1630405)) (node (lf 61030076801067) (lf 7674728344649111994430) (lf 61030076801067) (lf 61030076801067)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 963853892201398296) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 8264961099116549947444) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 1103496267310956556) (lf 58829979639883) (lf 58829979639883)) (lf 62129856897103)) (node (node (lf 7526974222789667537028) (lf 963886877550231636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 837769593765707830) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 1130512368859136032) (lf 62128917192721) (lf 62128917192721)) (lf 2105595)) (node (node (lf 83418980732527781374738436) (lf 918817894920978456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 963882476483821644) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 1103500667773452336) (lf 53332287348761) (lf 53332287348761)) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 963856089681149980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499745) (lf 137997837049864) (lf 499745) (lf 499745)) (node (lf 53332689952801) (lf 8191075019440519381000) (lf 53332689952801) (lf 53332689952801)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 2483134469) (lf 2483134469)) (node (lf 1450151) (lf 918833286875807796) (lf 1450151) (lf 1450151)) (node (lf 51132727140427) (lf 138001997414420) (lf 51132727140427) (lf 51132727140427)) (lf 202317723467824)) (node (node (lf 1695889) (lf 123154362990688) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 954863184077553718) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1103490771363348516) (lf 5704933443) (lf 5704933443)) (lf 210014640521278)) (node (node (lf 963870385950048390) (lf 1008889887468552216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120606745) (lf 116555078385748) (lf 8120606745) (lf 8120606745)) (node (lf 14564368537) (lf 1103503967247908926) (lf 14564368537) (lf 14564368537)) (lf 3522861)) (node (node (lf 6375596055) (lf 7822230229749414133804) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 134699301371912) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397715736690848) (lf 855771894291628052) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3424615))) (node (node (node (lf 1368199) (lf 98965375451188) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8634040095779488186420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8117504253868195217548) (lf 1130514567211335702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023603)) (node (node (lf 5436088337) (lf 6715389545532692463640) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 8634085132875273601078) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1130512369261789222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761)) (node (node (lf 5972893717) (lf 810733700873879580) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078618) (lf 1008923971121053782) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321755) (lf 1103496271203270726) (lf 6510321755) (lf 6510321755)) (lf 3547567)) (node (node (lf 88521156264080) (lf 7896044227642150830124) (lf 88521156264080) (lf 88521156264080)) (node (lf 117111747289221) (lf 1103486371437723656) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603345245796859940) (lf 8191210140623480274976) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3424627))) (node (node (node (lf 1269899) (lf 1008906381149601846) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 98963563511860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1103492969715548186) (lf 14027448523) (lf 14027448523)) (lf 8121147495)) (node (node (lf 3422773267) (lf 810731503327019032) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 954865383637680186) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1130517867088445482) (lf 122610110881943) (lf 122610110881943)) (lf 3326223)) (node (node (lf 50031738740763) (lf 837755298638151708) (lf 50031738740763) (lf 50031738740763)) (node (lf 516151) (lf 8053899354) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1130522267685158992) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 12013838499) (lf 963864886311043116) (lf 12013838499) (lf 12013838499)) (node (lf 1777863) (lf 1130485979237498892) (lf 1777863) (lf 1777863)) (node (lf 1630363545429098538) (lf 8191246185913173721150) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539325))))) (node (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 94564845912108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564237449) (lf 1130494775330652172) (lf 14564237449) (lf 14564237449)) (node (lf 9224444023324234498218) (lf 8191291221909447508030) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 42334217805837) (lf 100064887242806) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1053941276368257076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1103503964831989786) (lf 14966972619) (lf 14966972619)) (lf 974903)) (node (node (lf 12013756563) (lf 819738701105381400) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 102262098313274) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1130534359763107882) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211543)) (node (node (lf 85232590957989897410068490) (lf 8265060165114212745244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 123153356210272) (lf 105015844192430) (lf 105015844192430)) (node (lf 6376054815) (lf 1103512765085892696) (lf 6376054815) (lf 6376054815)) (lf 3359063))) (node (node (node (lf 1597579) (lf 83571944325144) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 819754096281436212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1103512759985618956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110620845065368920025317422)) (node (node (lf 139271) (lf 116556286296075) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 8265060179407863906358) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 1103500666699710496) (lf 14027448525) (lf 14027448525)) (lf 2105565)) (node (node (lf 84023517546404981246148614) (lf 954846691403137048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161174) (lf 112158239916108) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769369) (lf 1130534360165761072) (lf 66526963769369) (lf 66526963769369)) (lf 3211559)) (node (node (lf 120957017759898) (lf 1008892085283848220) (lf 120957017759898) (lf 120957017759898)) (node (lf 4765294659) (lf 137999716098084) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 6272586616372495335436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 94567329103916) (lf 11074117765) (lf 11074117765)) (node (lf 1450121) (lf 954862083089530932) (lf 1450121) (lf 1450121)) (node (lf 12249052438445024641036) (lf 1130488178931875862) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 811059)) (node (node (lf 1695919) (lf 9329115236) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8634040096878999814198) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1103500666968145956) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 48929945346069) (lf 83570937692184) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064422427) (lf 1008922872280514644) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 1130512371275055172) (lf 52233044189211) (lf 52233044189211)) (lf 3309875)) (node (node (lf 53328528777241) (lf 8633886968994110799916) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1130488177992351752) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 8191075027137100775446) (lf 6778806339) (lf 6778806339)) (lf 3457387))) (node (node (node (lf 1188959098322862084) (lf 1053941278180196404) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167038635) (lf 98962892341300) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 1130534358420930582) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 14026940557) (lf 774702706844860440) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 100063075139638) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269854716114) (lf 1130522264866586662) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3326217)) (node (node (lf 119307817394327) (lf 810733702350274588) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094124077) (lf 117655798071382) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 1130525565549002822) (lf 6510321741) (lf 6510321741)) (lf 3227975)) (node (node (lf 1335331) (lf 837764096207568940) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 1103492968507588616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 8191210143922015158310) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 702645114081869848) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 94566053888044) (lf 55528894275589) (lf 55528894275589)) (node (lf 1712265) (lf 855760902866583564) (lf 1712265) (lf 1712265)) (node (lf 15906726093) (lf 8191327255104513048646) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017453136398098442) (lf 102263641915450) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 7822257256844736544822) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1130494776672829472) (lf 16040845519) (lf 16040845519)) (lf 16577650871)) (node (node (lf 29139004497941) (lf 8633895965198249279512) (lf 29139004497941) (lf 29139004497941)) (node (lf 16376045732) (lf 1053944574903140410) (lf 16376045732) (lf 16376045732)) (node (lf 9076798002144061472918) (lf 1130511270421233712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162395)) (node (node (lf 837755303000948874) (lf 8265096193911231774748) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015844192430) (lf 8053899364) (lf 105015844192430) (lf 105015844192430)) (node (lf 15034212566) (lf 675614712372822024) (lf 15034212566) (lf 15034212566)) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 83572212826136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8633913994989921583156) (lf 12282290339) (lf 12282290339)) (node (lf 1053955576194228418) (lf 137999446966292) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407344681134)) (node (node (lf 253959) (lf 117654589980683) (lf 253959) (lf 253959)) (node (lf 7449468971) (lf 918834387595395126) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 1103473179177041956) (lf 14027432081) (lf 14027432081)) (lf 1153058959936815324)) (node (node (lf 118207768879251) (lf 963853889986805784) (lf 118207768879251) (lf 118207768879251)) (node (lf 450613) (lf 8265105231896812109908) (lf 450613) (lf 450613)) (node (lf 14564384981) (lf 1130512370872401982) (lf 14564384981) (lf 14564384981)) (lf 3162411)) (node (node (lf 2214846491) (lf 1053928081826037788) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 138001460928574) (lf 5570617411) (lf 5570617411)) (node (lf 123710025113761) (lf 7453250294686092181516) (lf 123710025113761) (lf 123710025113761)) (lf 3391845))) (node (node (node (lf 1105927) (lf 918833289358835764) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 8634031088580233429044) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082829) (lf 1130493676490096662) (lf 114912724082829) (lf 114912724082829)) (lf 2056437)) (node (node (lf 2214731789) (lf 128651921129578) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 100062269751350) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1130534359360454692) (lf 14430134419) (lf 14430134419)) (lf 3260675)) (node (node (lf 1677910025) (lf 774704904660156444) (lf 1677910025) (lf 1677910025)) (node (lf 32439015923739) (lf 1053958869091172436) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1103500669115629636) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 6509830169) (lf 7822239236948668891180) (lf 6509830169) (lf 6509830169)) (node (lf 11953940561512599404548) (lf 1130493675550572552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913024035) (lf 7010483408616565243930) (lf 6913024035) (lf 6913024035)) (lf 3375473))) (node (node (node (lf 10268844169) (lf 837769590141796359) (lf 10268844169) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 1008905279289163828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (lf 958565)) (node (node (lf 14027071633) (lf 7822230218754297856024) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 100063612026934) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1130534359494672422) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 118757994471574) (lf 7822239228152575868956) (lf 118757994471574) (lf 118757994471574)) (node (lf 499741) (lf 123152013983834) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 1130517869235929162) (lf 6241755165) (lf 6241755165)) (lf 3260747)) (node (node (lf 2886000675) (lf 954857685043019820) (lf 2886000675) (lf 2886000675)) (node (lf 14430101703) (lf 1103500665089097736) (lf 14430101703) (lf 14430101703)) (node (lf 13208400242012120989734) (lf 7969903260431649685546) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 819738704393715736) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 7822239241346715402292) (lf 99517413499043) (lf 99517413499043)) (node (lf 50033081294923) (lf 1103490769752735756) (lf 50033081294923) (lf 50033081294923)) (lf 62129856929895)) (node (node (lf 112711552835717) (lf 102263910498362) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 837769592960401462) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 1130507970812559392) (lf 62128917192783) (lf 62128917192783)) (lf 2056379)) (node (node (lf 46732801187861) (lf 837753101628162072) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309015) (lf 8265096220299510841420) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882133) (lf 1130514568956166192) (lf 66526426882133) (lf 66526426882133)) (lf 3293467)) (node (node (lf 18143888236557) (lf 963856088875843612) (lf 18143888236557) (lf 18143888236557)) (node (lf 516129) (lf 128650914381926) (lf 516129) (lf 516129)) (node (lf 1843297) (lf 8191029983444245594120) (lf 1843297) (lf 1843297)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 963856091493089308) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 918833286070501428) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576127045770) (lf 138000520839188) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 202317723713616)) (node (node (lf 1187979) (lf 128652189450330) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 954863183272247350) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1103486373316771876) (lf 1728595) (lf 1728595)) (lf 7449862207)) (node (node (lf 963853893275631750) (lf 83570937511960) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120623129) (lf 963886876543598676) (lf 8120623129) (lf 8120623129)) (node (lf 14564384921) (lf 1103500668712976446) (lf 14564384921) (lf 14564384921)) (lf 3391789)) (node (node (lf 4228112411) (lf 6715425585324827770924) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 138004682154094) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 8781505939988143390732) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3539301))) (node (node (node (lf 581639) (lf 1008905279020367879) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8265105214304626065460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 1130500273559961622) (lf 130306155323533) (lf 130306155323533)) (lf 2056439)) (node (node (lf 3288473609) (lf 6715317487938654404632) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 100063611928630) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076869) (lf 1130507971215212582) (lf 51133264076869) (lf 51133264076869)) (lf 3449251)) (node (node (lf 2214797333) (lf 6862999529118679597084) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276715) (lf 117655261102166) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287955624935450) (lf 1130534361507938372) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3408193)) (node (node (lf 123705863938201) (lf 819749698234925100) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295867589) (lf 1130496974085505032) (lf 14295867589) (lf 14295867589)) (node (lf 1603345245797105732) (lf 7969903251635556663322) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3482023))) (node (node (node (lf 352267) (lf 954863185889493046) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1008905280631341108) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130511268944838682) (lf 6375989319) (lf 6375989319)) (lf 2007221)) (node (node (lf 1812111379) (lf 810731502521712664) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 918836584605384762) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1103490771766001706) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244303)) (node (node (lf 1269787) (lf 8633895967397272535068) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8053882970) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1103512764146368586) (lf 14832804045) (lf 14832804045)) (lf 3211601)) (node (node (lf 6644129827) (lf 963864884297777196) (lf 6644129827) (lf 6644129827)) (node (lf 13356277897) (lf 1103512759717183496) (lf 13356277897) (lf 13356277897)) (node (lf 61030076604459) (lf 7969876249829001691198) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 83572212580376) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 819754094939258932) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979607107) (lf 1130517865075179532) (lf 58829979607107) (lf 58829979607107)) (lf 7584210991)) (node (node (lf 7527046280383705464964) (lf 963886877818667092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 837769594302578742) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396644407632502292496) (lf 1103492970118201376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056429)) (node (node (lf 1237015) (lf 7896161310237346398232) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 963882478497087564) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882073) (lf 1130522265537675312) (lf 66526426882073) (lf 66526426882073)) (lf 3178785)) (node (node (lf 85837127663781805736280076) (lf 963856090218020892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094042145) (lf 137998105485324) (lf 4094042145) (lf 4094042145)) (node (lf 53332555800657) (lf 7969849198544423469064) (lf 53332555800657) (lf 53332555800657)) (lf 3211615))) (node (node (node (lf 4630618117) (lf 819749699241558060) (lf 4630618117) (lf 4630618117)) (node (lf 1368201) (lf 8633995059783214399540) (lf 1368201) (lf 1368201)) (node (lf 44535388921869) (lf 138002265882644) (lf 44535388921869) (lf 44535388921869)) (lf 974947)) (node (node (lf 1433739) (lf 123154631426144) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 954863184614424630) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1130512369127571492) (lf 6107619411) (lf 6107619411)) (lf 210014103650366)) (node (node (lf 1253401) (lf 83570937593880) (lf 1253401) (lf 1253401)) (node (lf 991257) (lf 116555749474388) (lf 991257) (lf 991257)) (node (lf 15101272217) (lf 1130525565012131902) (lf 15101272217) (lf 15101272217)) (lf 3178801)) (node (node (lf 6375858207) (lf 7896017206044386557996) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 137997836255240) (lf 15235342531) (lf 15235342531)) (node (lf 9445746396616225063072) (lf 999903577189629972) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3457383))) (node (node (node (lf 1630343) (lf 98965375467572) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 963869283820683316) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707800064226900869260) (lf 1130517865746268182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056403)) (node (node (lf 5436219409) (lf 7822194189957278826520) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1008906379606097974) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1103492970520854566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211529)) (node (node (lf 2214797321) (lf 8264952078723155656732) (lf 2214797321) (lf 2214797321)) (node (lf 1126004372998013082) (lf 8634085150467459645526) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869909) (lf 1130517868967493702) (lf 6241869909) (lf 6241869909)) (lf 3178821)) (node (node (lf 1008894837687255184) (lf 837764094731173932) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 954875284410613892) (lf 1130507969201946632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365607) (lf 7969759141945038684196) (lf 61029808365607) (lf 61029808365607)) (lf 3252619))) (node (node (node (lf 1400971) (lf 1008906381418037302) (lf 1400971) (lf 1400971)) (node (lf 33538124898341) (lf 98964100382772) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448519) (lf 1130514567479771162) (lf 14027448519) (lf 14027448519)) (lf 8121147479)) (node (node (lf 5570256915) (lf 810731503863889944) (lf 5570256915) (lf 5570256915)) (node (lf 3557187621) (lf 963872580879171642) (lf 3557187621) (lf 3557187621)) (node (lf 119311441649815) (lf 1130522265135022122) (lf 119311441649815) (lf 119311441649815)) (lf 3178773)) (node (node (lf 85231410240267290920763402) (lf 8633913981795782049820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516143) (lf 128650377511002) (lf 516143) (lf 516143)) (node (lf 53332690034775) (lf 1130525566220091472) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 15235063971) (lf 1053936877918961708) (lf 15235063971) (lf 15235063971)) (node (lf 1630345) (lf 1130488178260787212) (lf 1630345) (lf 1630345)) (node (lf 1630363545428901930) (lf 8781541996272953114686) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p32009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a403d8279199e011c622809f054601dc07b8eb3000e319c02981b51d62048c38387090d921b3438886f7030202d43b78e9d1af2363423489fa800f3acc330864f015a051c6838e991d6a349c13e8c2900f609e4667804701360c3404f82a300ee1a8434f80070ede35e42a78d8d1c6a360c22d8e3f09de39742828d6a9cbb11a41d6805707ca1d8c36286dd00d610245fc4e3f8d2e3abc2ca476f88721a5472f8451089e35ac6ab8d8300ae11ac1d381851b1a121c2c885950b2e13bc71f47158fda1d8a0c2c46b00ae06e405a86f30dee1b1436687750ece127c2bf83e4800f349c13e8c29188a03dc151807b04f2333c02380770d2a001c6bc8e5f089e35ac6c1805708d606146c681b9030202d438886d18fde1bd20c2c695090e10dc0168220800f349c13e8c29188a03dc21c82a300f601dc34a8ead1b0611a40038ea51b1a39743b786d10e2a061412882d116fd397603b8697084a108412883ad122a35ac0eb8e5c800f060438887150d921b4437a876f016a001c2104ead887238d422a8d8d1aae3a740dc8eac9d673acc75ac69705760e2a759cd2701be035c6c1840f17f13ac634b831106320e3c1628cee9d5b0ea40c084210e2a1f343b74e99995a0e8450082bb1a4d280634b838a93ff0b141c549f78d2e238603e818c9083198432b805b00ba0ca474c45478246018c169c70504ab1fb436e42538fde1c02056c0ad028e341c03b86970d2a151c42089ff13be0954129838907160c4406382c5057633bc69382250e521b3437b8ea705a623844fb42d3908213bc2ca8d8d1d3a02d41698a009d4f1a5c1c582c51d2727e41c449dd90021f620a3c6970d2a01fc0a345ef889e10ca2a3c547015a17bc34b869506ee0e241c58311064202fc06382a105760b046778ea31a4e341c02a81ef044a322c03b87270e521b2436687310dee09642e289dd1b1a3a742a780b51af2037c06884331b06113c61449dd99de01541d08ead195a02d471a80df1b05151e056869718ce151c6c6838b018e0b042ca8d0709de277407980f91d2527ee71a8d828a8f319c05686970b0a151c2a78c8b00fa064475380f31a0e2776029869707120e2c18882a1058a04ac677870d03de08943f8c6d30e59151e2c2857d0bde2edc34b86950cbe195c6bc80811cbe3a9c2888d0713ba27ec2e285fb0f821b6c3f885471916064401584371d5f031c1c545478a8e0d1c34d4ead9d3a107435f85fb1d57200c3e1c7f50f853aa639680b50da61bea751c6971d453a9e34b8695028f0b0413840ad8d2e02b41c540b180fa3a8a057c1ef044902b605880af015a1a5c05f80c7058a0b047528cef1a0e36340f785950b2213bc1c48311044a1c9c39586c90da21cc438582571d4e322c0c880f30202319c62281b1024e32b40a385ad1b113a9e0da817d18ce238609888e1067e280a752c697037a06e46338c8b1d4704040c84ea1816a1cfc74fc7ed0de53a7634a847708e63a6e6b58e5f1af13a6634b80c3071d3a5e40387d58c721b6636c87d49d2b19ec35d8e1f9c3e1a4a749cc8b140f1a5c36bc07d032117be74886d70bde27e236bca0906ee19ec35d87ff0db61f847498d890d42197c32786d711ca14940b189f317f2102427249f98cc2195c19446d79d2228241bb867b0d761ffc36d87e11d263624350865f0c9e04c44fc851709ce27ca2f7ce9114120ddc33d86bb0ffe1b6c3f08e93100a1b5c3de822306423a541f085ef140d3a566338d890cbe195c2868d6b09e627e2749c67b0a261a4a748c69707113a3e34b8e8d85920e2a745c67507ae15dc2724e8982620ca2743c09108c93a1633d86bc9cf319dc73c47a78f4e1b5c74247878f0e1b6c3f086929d0b1f943494e7985d60c322d3c69b0b4e39e43f94e838ffe1b6c740c7f10d351e063c086d70fef1fdc34d4e7b9cf6169273fc33b138939f634386bc9cf71dfc73cc7f50f4939de33a84c70a6215e42734e758cea0bb418647dd8fba192a38cc7191ce71f9c3c047518f3a1eac3a8477d8efa1e5640087949ce31e5440087e09cdf155432587990fce1f72736c8010f0d1d263f387488bab00a401585d482431a3428e812109f11316160826c87571a6c3f887f70db61b5c3ca87b90f62154c2eb85d90c820eac02185eb03d21312735c2bf04dd131625d84c51cd30f34009875f0fda1b0a733c6b90c6e39963ff88010f9d398e3498e618b461f943f387a683fb07f40fd83608a031414280810a8a1f0eec2874e5f810212141dd843686c31a5c1b04e5d891614142c64e5b8f9a1c2a72cc2ed0615395e06080c5005d395633785dd1ca71a6c3d887e70fed07fe0fe81ff0cd13946074816503b9393e24780c89c9b15cc2304e4b8cb2198c2854e498b02169a723ce351c6d39162b984649c8702e40f14e4181da0b6a71fc3e5093e38f63b18e3b8fda1dd271cc2bd0c61143e040848508611426287865b0a1138de5f4854f17e938d62d784810b2138ce2bd86ae9c63158420d8e2f8aa61a6c3ca8e2d90021fc2715c20104d938a63f187af8fea1eba713c69b0e761f5c3fc4e258ac2106c2ac4e238aba1552710c4ab0966032270fc7e11c3b20043ff41098212062a70dce1b168e145c5b04e1b8a36148459a4e198992132c0174e1785a218f270ac201057e08ca709c55d0afe12fc2a94e1185a20a22349c66d0d25) (ReplayFast.packedGroup 6 0x19c11386dd00221b143b183e6881b3b5c05380ad1cba001c05282a90d2a10343b5874313f209f45058619141927e66be8c0718322eec280847917291dae06d80d701a2300c5dd8e3513f1103620680df01a2307a053ce5d1dae029400380a71dd63af477a876b1d7610323b5c76b0bdf11f42f7476b85521a5477b876b01b6035c5e58bc717d2391c2fb8b789def11d423c8d5a8ed735f434b86950da6337463d8d5b0a0217dc3948b0b16f21b340be8ef08da71dac280872d172a1b4c5f487691db11dae34b869518da33842fb83ad16162de41f3817d0dab1dac05a86d50df92e56392872d0d8a1b4c36e876917293bd672e8eeb00f635f476b8007014a0aa46688cf917ae11e406b8ee701ce3bd406385ef19f60eb41f387630ed21b1436986dd0e5a019c00182269deb3b5c6378ebd00b61a5c1c780c9062212041148d030e5206e4779c6cd1de31bdc05a4eeb80f61a5c34a82c104e20a4c1244ee79d760aa434b8ebd18de33e467e8bd708f218d45bd8b0d02fa3afe05a86f30dee1b1436686dd0ece2e5675f8066814f01ec72e8ed7000e02940708071014e1d0c2078b9512813b4e05a83e70dee3a8e3ef87669a1f0a4c138494180e22504330864f048a0c2c5cc833d15052e566be805b05521a5c34a865f0cae18d46af8cfd08f20b042088d0f04ea141c01481368e87103c20646fb8e5a1e8c3b4440d80ee35f4154840d0df6140439287290d8a1b3439f86f70e8618d46af8c831afe11e40dc80b48e871a5c34a8b95161a094416a46fb80ee0aa434b869519c631b4675846f0c6a06e45ca8b0d016a094437d874305a935f602a805719b9103603b82a90d2e1a54206846f0c6a2e545bd8b0d04a20b5439f86c50de61c9405a850102fa31b2206cce31abe140423c8ea2814f038403d8e5d000e029415480a70156036c06f840d1afa103c6718d5f0a023a8e39686d30ed20f9c1f483ad09de35bc24385949afb016c68784811c6a03241608c909a1f016c34b8cfd19c6357c160838f01920c4424382291ade1cb41d686d30ed20f9a206c0df014e01ec15486970d2a27e4687840d081e33f467182c1044e35460f3827493f3037c4fc8d0f881e35fa4fcc0df014e0aa42068501081e338a280c1ef044d103606f80ab014e1cb43698769081a103c6af440d87ce0fa41d384f10a02100c2068d508a0335342038d7c814b39740038cd500aa0acc76f89f900f63a8c7538eeb19e607bc052840f1a36037464a81650a02348c76982270e5a1b4c3b483ff1a260f9c1f483a709e2343c2038d1e9da7179c1ff8d128a033b5c02d82b300aa198476987690da61cb477082270622179c09a813b0a02344a769cedf00aa3b4c24584871a26345c2f38ed9875a0f9a052ccd51dd633cc0f78ed718e2032c05282b300aa2f6c06a80d9192a346c71a82491a46011c76c86c90e4e089c2f38ee387f2344a76cc07b1dbe1cc43b68ed90bde345c2fb854f04b2109413b8439013d17be03d86950bdd3a4e34b8e929d730eb427a83ea9d4727e403d8e5d19aa001c7738eeb19e628040638ea31d723b8a751c1ef0566015434a8ed718e23a8c11385e71a26397c68b85f71daa348c777c54f1ddb186c5bf4ea39dae31c476f82b300aa1ca439686cd0da61bdc3b480b51d4606e464a8d231c6a3b4c68d4eeb80f63b7c66a82b300aa1a5c34a82c104e20a4c1c782750622079c12482250e5a1b4c20483ff0ed2343c68983a71dd3179c1f34ee78d2e1a5403a807718e233cc50382c11dcb00a413a4ee398ae3b7c1598055016a1bdc366872906323b8602a86970d2a089405781e719e60b0413a4eb980f63a8c75c8edb9d3232524fcc69713f20e22751c1af036231c47518c569dab14142ca49f99cba001c76a8d1b19aa02b40a38cf303de0acc02a8311044a1ca436686f7181a01cc76f86610cae27e405a80cf192a3b6c1944edf8d2a11d423c8edd9a2e397c6894edb981a01cc71a8d2308f602d40668bdb1dae1a840d58e509db311ec23e847f1a2e344c2fb83ad0a9e109a4fcc9f91dae31c40dc81af1a4638d464a4ed599aa02b40a38cf303de0acc02a8311044a1ca436686f7181a01cc069846f016a27e476b8c7103723b546914ed780fa3a8a76ac07308de1cb436987690e4e1b243b68ed3090e122c68b8d130bee10fc1d684229da711bc02a859509de141468985e707d13b4672f8d669d9f03e47614ecd80c600040914ecb8dd61fbc3a04ec39d8602d2764c3a119393b1e3848ec58fbe1bda761c6f91d83396c09147438da61d0a75fc00507cd3af603a807718dd3aee06f80d717d93ae663881b518ad3ade3f687049d67018c74fc0b50e0f3a7c36e40078e0e001c34f86971d6a0a64758c2c107153abe15280550d2e02d437b86cd07121ca418882249d5b02bc752c3110711095612a87249cbb1a5c4ff47079d220c443838007052a349c1228bf900a20a4c68382a30d2e0e2c1628cef015e1c943628e5c9d33068c4fb4e5d81ae014436e8c45006a05640314e3f8fda1c924fdc7ef0e211c1e0038eb5015b1a7c34b869505360a7c03f82c103f609d2003c1471a0e02b474c8eb51a4e09f461480e3028e341c74c8eb51a4e02b413e8c2900f609e46678047013631140d18c8b0e0e064c003470782ba05646c4841117f1001e05681471a0e3a6475a8d2704fa)) (q (ReplayFast.packedGroup 6 0xb5c5008f0d1dae0c9c54d837d18b20c641978cd7145e08d418542378d2e3c1474882371df23c3278ac37d15353c3663a86610cae1a5434b837d1e1a2a6a77cc64f0cc2195c34a86971dae0c9c54d837d18b20cbc18c8a2f19ae08e41854e91846e3be478982770e023b5c33086570d2a1a5c1938a9b06fa342c7488cf49e273be4395c72b18e9202e39987df0e520b9e1be80ae849b1a142c186bc846f3c1c1bd8c75140e0dec11b8c751dae316402982770e0233d41268f1319ae02bc39687a30e1a0b9c3a9875d101603cc61d81450246049c0de86850d793c4e13b870119ea08f46858e9184fa304c1d08e99192d08de1bd8f15046e0c447488ed706323162785cd3308ea350a380c07d0d2a1a5c78942379dae0c447488c5900a6335c78b8cb9046e08d45ef8d0b1e12053c06b80630dbe1fbc61d870101ea0cbc7854f17940e0c44748807d04ee1a5434b802904e633d413c823d1a153c561bd8c7506223a42789c2731e2300a450342e786f60b9a787c03900cd3c3611e83248e570e546384355862a31b2173c36706a60d5417382e505c209347868f0704ee31d45ef8ed718b23c3c60980e11282068c61d8c9702823b5c62c80e11282068c64b81b11876014c09187050e161fb43e686ff0e563c2c057804119ae08dc65c4f0f850209f465c82411a153c367838c751dae31647878c971d32304c61d80cd02863c32787ced718b203540a48f0d9e12014403186df0fde1c04785c07d0d2e30ec08d819303193c2601a8c3a9e0b3c141c54f0794023c1616482bb014930be172838106a52fee0a48143185e3a645fd4f03890618ba3ffc8010ffe3a12780cc6f0bee31fa71bce37178d3bfe15182a519a13bf600180669df7123c2c84ef99d1e0292760cec11df22fec0ca8bfe9df3066c0cb8c2c9d8330bc634819918051b263648c47035e312a312cec100aa1be439580b50c4a08aa77ac69519f6397c67c4eaf83de3aba777c07f05821a5c34a827503ce3aba776c69508661c9c21c803301153b2e02a80af0452179c67c4ebb98a630cc5eb8ead8286048a753c0d701a22eea370c7df0dc1189e02a86269d4b17dc6704ea18d2a11d423c8ce11cbe3372716c053016a3b1c0954b6989de13d42ca8cea93f3037c05a474d90021d322d9c5b303c9233618c8aea8e4f1a540408e5f086630642278d5e8d9306c40da8c68814b02947534627806a018a052c6971d620292053cce10bce356a052c0a71dae001c72e8ebd0c4e1c9c4d586c919c2188405246cd9d960232362c7ef0dd5093e75082d4814b397405286c5000e186c12746c581be034467185ef180d093e0038e5d0d2a397c66e84791afa0294154824f05aa1cfc36289f916fd093e34a8e5f1afa1a5c13c8cb1048a2f4c5bf8b0f049e3bb43628b9b0dba0cfc03546c9800e397476b80a70e4e26ac3138ebd014a233400385e703de015405282a90d2e356c36686c90c42001a366c0070bce0294154827904fa32fc60c82450bde357c75d846f0c6a188402a86970d2a2dfc587817d016a1bdc36687291d5926ae34a8c6d18fe179c72f8c7a8e4f189c76b80a7014a397400386a10d3a1a542fb872718da179c63d89b1191226ac1fc8b7f0b0a16045b48b8909fe16d24d5c63507f2320a393c0070c4e029c0528e5d06ee1c9c2fb89ab19d626c466e85e3175217dc34f86970d2a3a942a58eeb04f60d1c4f2829904320dac51749f98de61cbc12c825b03d605f465880b5048a035c5e94727800e189c2fb8ed71d7a029c05283770bca179c4fc872704f63a942a58eeb176226c45da47d98c961a6c71687d89ddb1bcc39780b502fa0972775ce830d793b163368e831d091b6e36d87ff0d793a9634a8eec9c8f38743d64a0d9abe26c46bf4a0b983226c4612472783de01542fb82a90d2e1b2612c87310d921c9c75649dd8c9627743d649f9814e001c31385f713571a5477746279dae3af40538007014a0aa472e86970d2a334463780550bce33e472f89b1135633ec68184750372153c05a86f50dee1b24366876d0e52189c75282248c4f1a542f38cf91cbe33ec23a80110c42109a056c0470135029e76b8007014a0aa472e8695014e397c4d88627015a33446818c6f19f611ec03c89ab00aa26c46818697037202d437b86cd07121ca418882289357037c06b8cfd07f62f5a056c3ff0159189e05389b11dae001c05282a91cba189c46685f713f231b44d58cea93f301dc02a81ef0a02096439387ef0e6126ae0038e5d014a029c46685f70d2a153c5bc48cd80ee26c434a8e5f1dae31fc6708d75037207bc23d8eaf01be035c6b783fb17d1189e16886268f973b14394462793623b5c15489ab08ea17dc31387cb0d9a1ca44668ceb00aa1402466c695119a2dfc280854f18d926ae13e827904ee01dc4d886951cbe3b5c1548c1b18fe33846618d7500aa1404023847b03721c9c39486c90d9a1c4437b87cb016a189c06f8251135635ba4d8c48b1da926ae03d86951cbe3b5c63f80e708fe026c76a81931aea06e40bf80f7187d253e37987ed0dd102b634b869500fe0b041388eeb0159250603d804501351dae4a78963041a26aa206c6970d2a186458541478d2e2dec586817b1361029e72e8d7d000e029415480a7015a051c2068c0919a233e406884790e862f5c2078cfd0c6a25023a1c033172a) (ReplayFast.packedGroup 6 0x30647e5c5e71d7d1dbe04080750d2a1a5c683827104ea09dc01681fb086a333c21c876f006e02346144f8d8a9e3ff474e81b900ea3f2c8028cfb1f1a34cc16282bb1fde40327c6cffd1f1940167e58ffd0a9e402a18fc0b50dee1f7c3948ea9045207cc18f87d89fdf035c7f74fcb9ffa153c6bc8fcb19f60abc74e81b900ea014480280b501ae345c75a9008a00b3ff42a78d791f9633ec15786970dee1f7c3948f8b1a660e3c18890051cba3382807c3951a2d3f2e7fe854f1af23a740dc80751f96035c0668d171e72306a806cce11d5e345a805cd790582402635b8d32a00f17942ef87d89f97014434a869700fe2fec13a8ce103f60acc7e5500580a202ba801c31519c11cce3708732a00312243724fff89063fc27fec6951ff2031c3144ed988d2014476c4ffb80a20f9a7fcc6950c553d9602886950d2e2fec13a8ceb03f60ac47b28cca9fef014423b8ef31e413fd606b80cd18193c860288f209ecf153c0dc807500a23f0477a80cd006611dc7b34ff383de3aa27f8c6950c513fbe75a8d169fdb0e2c67a4feb89061b927edc6950d2e01fc13a801f1fb53fa61cc8ca09fb71a7c34a869700fe09c413a80c903f63f6a7f3c3e500ca3f96277813f026d3f8e0288efc9fc300840644fdf8d2e3f761c58d329fb7039c14f4fd98d2e01fc34a82c304ea00b424484368c6712343194fcd80a21a5434b8cfb1ade01fc5fd82c301b23f327ebc2a10c5d3f562418fd38d2a3f46161862e9f9f01d406c81849f9b09d467081fb05623f2e6618f65816a00dc7b24fc99e5e3eea7e3cd8d09ea319a7e2cc250bde35fa7e1cc290bde360a7dccfb91af13dde69f8d351826153c7bb4fc19a06302467e854f0bde33ea7dfcd6b193a3bdc23781970e4d3ef662c8c5d1f023e3a7a6c6b71e993eee7d18cf49f731adc6ba4f938ac60d342fb854f0aa2096c12e8bb50d660dd47c94fb798ca153c62e4fb59ad61adc6b34fb398ce11d462e4fb19f620ab415786e51a853ec67978cf50dca3d22365c7df0d953ebe77a84751a0d3e967a48fa49f5b01447b34e9b8d2a3a6a7d5c6951a5e34fc72f854f1a653ea677a854f1a053e9e3108b029f4b33d41578d429e373af47d2818701f23c6a7d2cf3b069a3e1a7d1cf871a0d3e8621c84329f3f32440ca8c329f3b050c0324f9b8872127a7ccc14302490526028814902493e5e01b80669f2b014401880669f2707dc0fa87d89f2308d47808c8a9f1f17dc2134f8d8a9e3e2e35b8d789f130d143ec4f878d6e340a7a4c2ad1e913e167c286b71aad3e1637987ed0dba01447874f8386ea1f627c0c2ad069a003c0088187083e09727bfc39719293df635b8d229d7f014475f4f7b9cbe35d277bcef71ad611c46bc4f798de602d27bbc5ef1a653dd67a782a719e93dce1cc8d169ee30d345804f6f9cbe34ba7b6cf6d05660ad466b4f6d99de0ac46a14ed19da235d27b5c39919213da62a78f469ecf02d47b2c6f30fda1b74033431b86361f627b1c5f716093d861fe850a9d533aa41134f5f8f461cb41134f458d2a11d423c8f448fb717dc67a464b8fea1f6c32546ef81121bbc3964f5d83de0d3413b82569e8f0df47a34f5780a23d5a74fce9f00d53d6e028806a9eb313bc2cb858e9eaf00dc0314f558292035415285469ea7341c1478cce9ea3014403248ad8d42195c34e86950cbe01dc03980791922302467d8ef51cbe17bc27a85110b7633f42ce88ac8e0f01443834f4f855a0a8c6854f4d8bee35d27a5c03518613d2615a8d069d9b167425246e58d2a18ca2a3c0510dca1e8c3968225001a000c2a346e580a21b943868ecc9d3b11ec74e47cb8f9608a27a3c69706f62a4a7a2cca11cbe32727a1c6b71a0d3d0623980b49e7f342c18e8c568da3004c05a86d10d8d3cee79d8c8a851f07ec1474f3d8ece0f9279dc34d1a0d3ce603d86950d2e0a441384f37857a18ba79ac94f01693cce05a849f1c761bca798ccf3069a342a797c07f17f50a3e34a869700fe0a3c1394bf1829a2fc2796c051019a02240328f2b8dc21bb2794c0f902453c9e2ae84bf0afe1552792c15b02a230aa791c69f0d2a1a5c14f829d1e3b0adc13a4bfb8d2a1a5c78e474f8fea1d3a0c6c07d0d2e063435081ad01063b5c5fd8c2b02aa312a790c76707cd3c7e330865706491bbe3d186ee815b01ec072829501593c7610082bf04e93c6e63286b718cd3c6634d87e30fea1fca654c51102ce141a383c70700c905360a68c4b02c22f0a0a6c151029a2f2a5f8cc61195205245f84f178ece3c561d683e49e27200c3cbc7f50f2d1f963f387e49df331d476b8c588eff1e343d588088e831fd43bf423786ca0b841a94235846e08d47838ef91e261d04421cc970742342a3a0c8431e263b5c62c80531a161a5434b8191031a3a64014802b0326304c61d807301a200ec04486eb0fde1bd43a08f1504ea031c15082c3086e0b546a18d330c6a11d469a80b51c6a06f469f4f158c9e198432b869f0d2a0a6c193830d13aa0cbc4e34f139dae198432b83271e1b1a5434b837b1e293c16118832490871a7c34a807f00f60a6c4214ef9846a3c4a748c0550d2a1a5c05782251aa231ba11ac2371e0e08d4748837b18e93a4676b823506f6198432b832718b23a4412186950c9e19841858a2306762bca748c319047a335a11ac64f0cc2195c34a869713ca))) (q (q (ReplayFast.packedGroup 6 0x14434a869707ca019c2778033006e16546148ccf018e343a7d5c6f70fbe1ca437987ed0dba341c03f8bfb19de0ddc7b680510d2a1a5c7a982b703d23d5c13a8225027e007c0148311063a04d46334f378d2a123c79b8f93858e18ba79bc48f0b2a06dc7838f671e6e3e244d884fb1fa6334467f8c5302a23e3618e85469f133ddc6ad8cf908d23f546af4f7788e211ac67d8fd51add3d9e15382b119a93cde24781b700ea014434a80b50dee1f7c3b38f371e723f4467c4f39891e165427781b700ea26c47e98cd10636314a79bc48f0b2a13bc0288f1519f63f547e64f07891e3ba634a8f36863703e40f9c31d1c59051e7fe814703e60c6c44785df1a7d3afe2f38ea8911f3afc03a81b7069a223a75fc0cd01b23f12447cd8d055e1a5472f8d6708f2020402880b50de61fb4374888f1a463afc66c8d7f0bde11f47658c2499b31a5434b86350c422c3a447c6951cbe36346b38479055e014405a86f30fda1b7437b87df0ece1ca411e8d8d055e359c23c80510d2e33ac0f785e70456223c1f383e906220c7400284ef18ca01945dac13f02750c6e7fe81471b1a1a540f98e5f1ace11e404080751a062fec67582b30bce336418d8d3f036e2ed266cc1471a0607cc06b8fc1056e348a5dac6951cbe3afc6b341f39ffa051c6c68d7503e6035c0668d23184a3ad469f85e51a0617dc1a6823d01b235fc1fc8b8999d6363434a86971ace1a362f38b0a8bcb0adc79c41f3828e35d40f98f071a7d177e75a80a486371a5c75841f39ffa051c6c6847500ea01440db82b5016a1bd43f787110e6207cc7978d030bee0d347c9825d001a05fa0f9cffd028e363423a8075036e014415a80b50dea1fbc3988ceb03e6340c2fb834d03de09720f9c14719d63ff46c6847500ea06dc02882b5016a152c2a88bb51712348c18d86351afe07cc1fc8d6683e711d403a81b7056a02d437b87df0e521d9c1d685e71d520fac114840d03e207cc3468f88863701fc15a80b50dee1f7c3948bb50d2a1a5c127839304ee09cc0f38ea9044a17942ef831a971301fc37a87ef0d8e1bcc3f686e9028e01d402886950d2e0adc79c827104ea309413b81e70066106680280890832128e0bc8012828f3ff47c681471712336425180cd01b239747bb44a3828e3ff47c68b8919b2350c15780811d3a06e403a80510d2a02d437986f70fda1f7c37487750ece3d9c72e8d0b1f56128c69a8ee91eed3b2e13e8eca9ecf3ff474e80750372051c7c68b8919b2350c1578051016a1bdc3ef87670de61fb43ba82b90ede3d9c7fbceb51a693c8604080510d2a3e6c30b8f209f37020402886951f353c8625284a10afe10e41f283a5086933660dc807519b20ae47fb4cd99e420ab466c8ff78d6e3e127f7c4af01913e6e7fd83e9074a15fc7cd84349f0b0e546934ee984fa11f4765cfa12009336635b876f1d3a014405a86f70fbe1d9c37987ed0eea1a5472f8d6b0946360a5c4cf8d1ffa2e247658cd901ae033406c8f770576403266ccffd1f1a051c5c48ecb1a86020434a80c7086e0edc1d282a11cbe3a740dc807500a202d437986f70fda1f7c36e87671dd20aec8048ff70bce3c3c66c4ee99ffa350c0288fab1dd2335a765c0810d2a031c21b83a50542397c74e81b900ea014476580b51e43033406c86b71f853b2e35b86f70fbe1d9c74e80511ad616141f24b899f1a3b2c5c480d7019a03647bb8eb520192e260a38ffd1d96350c15786951f1a397c74e81b900ea014405a86f30dee1fb43ef87751fde4024394876701021a542c084a31f0a11f4219843700420e940648f210962188430d8b88a01334bc66e8eaf1a253fbe7fe8e9d00ea06e40a38ecb1a860abc02880b50dee1f7c39487670de61fb43ba86951f1a397c3b78fef1ecf1a5472f869709463d9a7f7cf851abd3f8634b8fcf8716335a7d4c311071d1dbe04086950edd3e1615780510d2e338c69a81ef0bce0e3c188822a9ecf0e2c6974ecb9ffa3e340a381b900ea0d3435b8eca9de70edc07284649d973b2c06680d91f853b2e67781ef055a1a540408e9d00a202d437986f50dee1fb43f787df0dba1dd4398876704ae3b2c693900b04fa0edc614845108693b2e34a8e5f1ad6020474e84a31b061dbe23e80f11fc210da251c05101021a542c2858107ca127c1d284390869051e34b876f028e3cbc4ff8cf4828f3ff43b78d431d3a06e403a8ecb028e0a8416082b71f56335c68585e701ae3afa0a3cecb1ffa1dbc6a18f8d0d2e3f040a3838b1ed9051e34a80810d2e09d40168435087210dc23e827104ee397c74e81b900ea014405a86f30fda1ba43ba90051fde02642c089af028e128c67185e71abd26be34a86190c3610340bd89ae9a87001c6a14ecb8ede1a547c68e5f1ffa3a740dc807500a2341c6688cf505663d9c7e08ef31d953d9e7fe8d0719a20acc7d48f8d01021a540638433086e10e41d28fcf1ecd3b2e39482b30d2e0e3c1888eca8edf3e343b780c70542402415b8f8501ae0364806cff50bde346a7c2cffd0d2a3e340408437076e3a740dc807500a23e1405a500b80a23c3c6ab50099ffa3d0a3b7cf8d1ffa3f043b78f2f1e853f0604086950d2e032c06b80cd01b23f0413a801f019211f468d8f39183d1dbe7fe83771eda3e3474e81b900ea014405a86f30fda1ba435b876ea00b00cc0464fef980e) (ReplayFast.packedGroup 6 0xae475f441798ba0ab47c68ce084b7051c0f881f71a1e119c2c8834d055a06dc03a86950d2e11d42348417083a2bec4488893174e3e547ac8d830e1612c43e68b0f01921cd415c825b05a2349a5d3c6950d2e119c1bb86610cae3e5c7748ef7174e33bc4d8831d065a2a6a7cbc3770cc2195c7e28f739abe344c71a83991939343e1f0847108d63bdc6b78e351fd6328415e8f7283ef07c415681b7028e01d402880b50dea1bdc3f787df0e221cc43b6870903ee343c0fa8d5b1362122c62e859501f213bc27d812502a235c2687c1f703e20ab403a81b700a202d437b87df0e12051c2118f591a1e3e5634a8f929eb3108c2ca84ef00a235ac5d384fb01f204940a88d889eab0ae43724d0f828e108c2ca84ef03e20ab403a81b700a202d437b87df0e121a5418f831b0c522e9a5d4ca0d18bd2e9e6b589b118cd0c6e0db80750635108e245848f1ad507de0f882ad00ea06dc02880b50dee1f7c3b386f50fde1db43988711069a051c2be8d0f03ea2ecc0fb859509de0f94398871100ea003c00883af02fe095c2b183751c5d07de0f882ad00ea06dc02880b50dea1fbc38887310eda343c0fa8bb317521bdc3ef87670de61fb43ba86dd069a051c2be84811ade3f8c12e8257047a345c66c827b0c6a0f9c25083af1c6107d61a682ad036e01d434a86970aa2152c7c085f708460974449825b087200340f581f703ea09dc359817f03260dd404387d9173e2e9c02380a29753343c1f081f1055a01d40db8051016a1bd43f787310e222ea46708d1f814e3fca5d4c34d055a06dc03a86950d2e15442a585f704ba2c2c12d800d03de07dc0fa85e302fe2ea47c14d0f828e1a5468f8d0f1af2123c7c94d1f83e20ab403a81b700a202d437b87df0e52347c1738ce09d43165c2524d0f83e20ab403a81b700a202d437b87df0ece1bd43f787310e221bcc3f687750dba0d340a386950d2e3e0468786cd07ca10e420d843f09de3e54449825b0b2a09dc05e848f013e30a268fc1f1055a01d40db8051016a1bdc3ef87670dea1fbc39887110de61fb43ba834d028e3e0468780510d9a0f9420d84ef04ba16540f7848f19dd343e0288fd10e4312042478d828d9b01441f28f59093d07c60db814700ea1a5434b81f1082a020472f8487086610dc21c802d076e1c845da8fd904ea09cc15b82771a1e3a6c6898d4708de00e439386cd200d343e23c846b1aae3f0c80580391e5602325dac0810d2a121c2c88433082a3bd423584ad19f91c86243859509de020434a8437076e0e94010802d1cbe0ddc02886970e422fec7ec82751eda0adc05a86f30dee1fb43ef86dd0ece402c5d0900919b92e8602883e48e43121c0408695086e0e9420a80511dea0e4c3b387df0dee02d415090011e9107c60db81471e6e3f040f884791dee11bc23a8faf00be26c46b7807f17f63ecc71a8ea1063a32847aa8d17056e3afa0f8cfc1056a06dc0a3807500a202d437986f70fda1f7c3ba87670e1207c47978cfb0e4233e44d8848b18a6165407c84ef09f604940a88cfe8e433cbc02883ad0726120411e8cfd19e618d42528f5907c90e4e0288fd083e33f0415a8075036e014405a86f70fbe1c240a38fcd08322ed418f81f11ab626c42458d0f18b907c60a381b7056a01d402880b50dee1f7c384831f0aa2152c0f8431f80a233744d8848b18a2165407c84ef09f604940a88ce683e301fc15a8051016a1bdc3ef87290e121bcc3f6873f06ee198432b86950d2e1c8406180c70b2a13bc80489b109f60cb40948d1f04e609dc16a83931e1a185c754822903e20c745d0831e9a3f1bdc3ef87290de61fb436e805103ce07ec112831d1f2e313a094c0511e7e347c62b81510251402603f86f70fbe1ca437987ed0e7e1b7415a80510d2a1a5c689900704ee09cc01481e703f6089465f8311063a3d5c62d813f0269401e15a82d5073218d464e8e351abd1c8603f86a10d3a1a7c34a869704e209d413b801f03ce07ec14f8721091616542c880c91fb613ec07185be8e431bdc3ef87290de61fb439082b500a22ec465f80370422089c11282df06d6401a5dac07f056a01d40db8051016a1bdc3ef87290ece1bcc3f686dd0d2a1a5c1f084a319c2029c113822903ce00440018311063a09d41f5806318ba030c2778bb4894701d402880b50dee1f7c3b383ad094632c40638fd18b2a13bc1f24cb180fe1bcc3f686dd00a21a5434b827503f63e5c65844a3875a01fc02880b50dee1f7c3b386950d2e179c1f584ef0b2a031c13a81e71d51106603f807500a202d40a386950d2e0adc14785e504e209d413b801f03ce128c75f84191ab53afe350869d091616542c880c909f603c4602c0ed0b7d106637a87ef0d8e1bcc3f686e900ea014465f8c19006e1062251c07500a202d437a87ef0d8e1bcc3f686e9180a00dc6618ce1180e0eb42514cc380a23afa602c6f50fde1b1c37987ed0dd201d40288cc3180a0eb401984a3894602227e6c2b500ea06dc02880b50dee1f7c3b38cfb19a23f3467c89b10916343c6294fcd80a20eb42f383eb1db213bc67e84810b293f060a38f3706ee198432b8d071af201fc5fd8fc11dee10747e2c9b1065a3c327e0cd0700fe2fec67783771eda06dc03a8051016a1bcc37b87ed0fbe1b743b38ccf1ad626c42458c671a1f165407c831d09de38b2667c3ad00fe)) (q (ReplayFast.packedGroup 6 0x3cbc7ca8d431cba33d468582af0c6a12943bc877b0fbe1d543b386fd07d202d40be8cd8885f11ac20c814704b616442cb859509de02ac03a80511fe2350c500861f02fa02d45d0842e8c3f2bec369441987c2051c12d85910b2a02ac03a80510cae1a5c32f8419082e0ae430f8d0f1eaa350c77b8c05055e1b2405a8d4d1a662c346b746c982ee1a5c0d786c9192e0c841c74d4d875a13bc02886f70fbe3cf2602cf2f0b22165432b86970cbe33f467a8b0d8b560e3c190850c908314cc2df461f8832051c12d8591082e02ac58680ab00a2096c0a3859509de16442cb841905721b946a1846b092601d4350869d0d2a1a5c1d683e50ec61d9c3f687df0eea1bdc252849f0836187c05a817d112626bc2998c048833096c055814700ea01447748d4308f2106442083930ece1f7c37b80b5035e343c75a8c969a1f38d47fb439388f20f842ca84ef00a20e4c1d283ad1762029c1f44bb18d2a2c3e040843690830a8415782b31eda3344671807f01e2178e42080c8872711e41c944198156096c7748d430832179c75a8cd68833014412d81470b2a13bc2c8859701563ba46a18419085e11e403a85e30da711e420683e91c7a1292217c47907c21a5437986f70fda1f7c3ba8767093e0f941f48439074a10bc05344198156096c7748d4308f2051c2c885970b2a13bc03a8051075a0f943b187670fda1f7c3ba86f7094a10642f1c17d016a0a841598fe08833186c57c425b8156051c245848f04b634bc05281470916096c0558eb51a5d096e0558147091e120412d8d35014a096c0a3848101563fda12dc0ab028e123c6a1848708ce15f403a80510d2a1a5c20c82af04b61b4c72e8d33175e342c2a585f70c6a2c3c0be8347016a1bdc3ef87671db2178c7754ba18dee1f7c3b386f30fda1dd402883ad1db20f942f384ef19aa163c31a8ea084b702ac0a3848704b62c3675a8d3284b72c340558147091e350c20c86950d2e17dc12d8b0a961b051c24380c701561a5c7ee846700ea02ac0a3848f1a861064157805102fa02d437b87df0ece1bcc3f68775075a3b641f284ef0b1e165c30d84a48da702ac0a3848f1a86106415784870916119c03a817700a201845868ba1014e1b4a5d0c147091e02ac6a180c70d2a1a5c2fb8b0b0bce3f3a586c0ab028e123c6a18419055e121c23380c700ea014434b817d016a1bdc3ef87670e523f840f785e71db208ac7d48d32883302ac20c8f2f1cba33d220cc147091e120420c80ab1a86121c2458467018e03040bb86950d2e26041388277094605f457c8afb8bce336466a4af98d2e103458644a3940201d402884a31a2e18d41274a0185520acc66a498180a201846798cd10bce3b9a20cc0c701561a5c20c8f2f1fd910660558147091e350c2438481018e10647ef87771302179475a8cf4930302ac75a8c128eef1a8434f8083087e118434a869715f6188457c44198156051c23380c700ea05f40bd877703e210642f28a0119e910660558147091e350c24384671812106460347778156051c2478d43090e119c67d8ce108330acc20c41f180660eb421f808b0dda1bac3ef87ef0ece1ddc36640ab828e198432b86950d2e0ddc0f880cb01aa035c06680d911221cbc1a6898100f602ac0fb89af0e4e2e8471a8ca1193a323c4d88ee9065a312c6568ba7863a17dc54d4ba183ee0ddc2be86610cae1a5434b8d6f141a2ea4671832d063a3ba454d85f71b0507de240848b1abd02ae0a381f101aa033406c898100f6035c448872f069a032c030869507c202ac2c889af03ee17bc2198ca508a216b420949af80ba0ae406440ab828e121c0554981983e38d460141f78d2a1a5c77481f71c6a32846568c8f0bee1a320fbcd6f1b0617dc0fb4891992a38d468d472f875638d464885e518050eae60f85e519f907d668385e5185102ae0f880d9019a035c055814700a21a5434b84810e4235bc68d8c1f075a179467e834d0bee07d43f7876507ce096e30d8b0e83eb1c44398876d03e907de34a86970d1a338a0f8c1470d2a07c4156834d03ee105472f84870b22096c44883ab082e3dcc392c69508de3e4c74d43ab81021a540a38487086e0edc72f8d4717620e942198439082a15f403a8cdd130218547748d1303de00e402880670dba1b7c3f687ef0e4a1cbc3b0822704ba095c1e683cf0b9609ec2af83aa93031a542438e5f082a05dc35086971d3611bc3938d5f010638d47df81a9135e2602448c25b028e07dc24381f10d2a11e423588911f260b9e0408695090e10dc1db8591086612b4156805119c6353401c80670dba1fb439282e69123020434a8147090e164421984ad1b05096e0a381f7090e16442cb859509de020434a8437076e0e9421984391cbe07c415681b700ea014405a86f30dee1fb43ef86e90eea1d9c3848ba11a8e00e412d831f082e344c24f872704fa023220bc0810d2a10dc1db802108661a7c15c876f01920394722425b83ee020434a8147090e10dc1db8e5f0b2210cc21c83a50b2a13bc0f882ad00ea06dc02880b50de61fb43ba86f70fbe1d9c5d08d4700721bd43f786c70dd2165c0f7801302f2127c77641f783e20d340db814700ea01440fb84670b2a13bc687825b1ab6017c4d884fb18ba35c407c8151024a1c243ef871302fe105c7ca8d7908de35bc71a8ca1032e0e6460d8d1700f6) (ReplayFast.packedGroup 6 0x1bd43f7876d0e621bcc3f686dd091e122c24380c50156077c6ad81c7029a10820efc075036e014405a86f70fbe1d9c37a87ef0e221bcc3f686dd01561a5c0ef834d030e2c0c079800f000203e42f383e500ca3f9463341df80ea06dc02880b51f963eaa010c0ab00ea014434a802103be34e42138d3f1a5e06e472f8d331dd23db46a180b50dea1fbc3b686d31a8d34e634a846d08d23b42213c1df00423ba47b68fb500ea06dc02880b50dea1fbc38886f30fda1b740db80ab00ea01442138d39069a38f60c3800100cd34e634a8e5f0dea1fbc3b680ab00ea3eac35b8d38887b014405a86f30fda1b7403380031d51077e01080ab00ea014434a80c1018e119c0ef8d3f175e34bc0dc8e5f091a34cc7b68d43016a1bcc37a87ed0fde1ba4388876d1a8e001400783b10766061c0c083691c7a33d41a785f7084a1ac421e87d89c7b1a5434b85e504e2304c13b843f0119351e7c7842119ea10fc2f28c128da71a5472f8d3307520fd469541df88ce0084055807500a206dc0ef8f6d016a1b4c7da4d399aea340c21085e5087e3092687cceb0dcb1adc67746d38d2a397c37a87ef0eda109c37286b7036e119c06380c1015601d436946e58dea1fbc3b68711036e119c05e80c1015601d474d8fab08420d3421c843b087e060c6ab8c290326012404e46d39eca35d47c78d02884f1bcc3f686dd0299077e0db8467018e030403a86950d2e12242468d5b19ba0ac405a86f30dea1fb43f786e90e221cc43b681c7084200147c08cf90bca09c460c82770119071e15880bd018201d421c843b087e351c60c85e5009233e47ae809e829b01443694021815601d4028869508d6077c7748f6d004234fc66b8d430372179c05a8b790de61bdc30c87ed0fbe1dd43b384a50b06177a010c1df1dd23db423580ab00ea05dc02886610cae1a540db80b50dea1bdc3f787df0e221d9c2ef84ef038e03b42138081086e008401580c9056e053478d44278dee1f7c3b386f50fde1db41f0846b015601d42138ffb0dca029c2f3842117e33e3c21f8afb99a2179460346e588d602ac21386f50fde1db403a8d8d1af213c42108d89087610146ab4427875a3ee20e3c05108d63ba437b87df0ece177c37a87ef0eda1c4437987ed0eea1b740db86950dca071c0408433086e10e41d284a10c363fea0e3c4930d3a1a842dd846b07c202ac03a81c71ff6029c2f3842719d6323c30b8ecc8dcb124c34e86a10b7602ac34b8d8d195a3eac2ce8f70838f02ac03a8051000a003c1d683e300ca060465081c716e1177e1f083e507d20e941d68bb1014e35e20efc46b015601d4028869503be34fc66b81b904b6350c7b685e7016a2de437986f70c321fb43ef87750ece12942c183e8885f304c2f28cf483bf11ac1f0849300ea01440db825b1eda124405a86f30dee1fb43ef86dd0ece077c27785df085e04fc0328005006a3fec62285e71861177e03a81b700a202d437a87ef0e22031c06080ab02ee1a5434b8f1b1f8e3d9413a84f503ce330c62841df8dee1f7c3b386f50fde1c4437987ed0eea1b740db80bd018211ac055807500a21a541f283e9074a0014007843500ca061c0c08439027e0d340c9849f1f56165c0e385e703be323a217c0c50833198432b8417864a04ea12dc0c71ff1051e06286610cae051c0a6c3250279051e0db80c7018201d434a8697005203cc13a818703020d347cf40ab828e02ac0a680d501ae036430f8eb51121053634b814d13fe105c0a68f2f0832096c05586951a5e342c72f8f951eea3c2c2174417829a177c20c814704b616442ca80ab02ee018435086970572343c20b838f06421b942d580f117e205cc4d7807b103206a40bd880e8dcb1a8434e8d5f09f616fa20bc25b029a0ae437281470b22105c0558f0b1c7905362ef8419028e15f40a68afb1a723a7c71a8eaf13623a4a0a4c0f902913abe7648d129d3f01d434a8ce31a36357c5d48e5f036a35bc23a8eaf1dde33f269cceb515f7053430a841901561a546978d391cbe3c2a0a6c0ab1a863a3c0a380ab04b616542c885df1dd210642cb84ef00ea018434a8cd71a5e34d46858afb0c3e397c4d88fd31c6a3bfc0a681af1a66316467a842f083a03e40f781490e0a1c2c3f687cd0e3e1cd40e9817b04b9177e12d80ab0bbe3e546a1846f1d3e397468582a9085d3a7e2ef82b91d6a02ac12d85df1f2a350c2378e3d9f6210ba364c5330a19177e05586c91a8611bc2ef8d389a9b1dd42524d399eda10ba66ccd2f136213ec62c8d3901f206d40a88b0d816a3b1c09246c984b61a547eb80ab08321a547478d2f085e397c2348d32885f10640a3825b0b2a02ac03a80511a5e26c427d8c591a7206d40a88e9e8833051c12d859509de1644055807500a2106421786c91f2a350c72e84791a162bec30f82a9035e058405a86f30dee1fb43ef86dd0ece019400283e48d9310bc20c825b0156051c03a80510d92350c23c839314021d9c3ef86f7016a06bc052861e8d93096c2178b0d0d9211c40a3859101561a5437280bf059234d46998c05895a10ca586c6951fad2bee69a85ab1a711b26217814704b61654277807500a21b2437ec0b50de61bdc3f687df0dba1d9c1f286d3800a019a364c0ab028e06bc37282c90c3f34d471a8c96885f10640a3825b0b22165c2ca84ef015601d4028846b085e)))) (q (q (q (ReplayFast.packedGroup 6 0x397400384a30f9633542f381df8c322de2035c02100ca02ac0358f2f0372077c0db825b8946350a0efc06500d63cbc7d280ab004206e412d807500a21a5405a86f30dea1fb43f787750eda077c6a18cf50c6a0ecc45c84a11f4234ca0efc06500d63cbc7d2807500a202d437a87ef0e221bcc3f687750dba02ac01081b904b6077c1a688b683bf341c31a84a50d6e165c2c88d0280d70084032825b015601d40288f6d00d602d40db8d430946342a035cf6d0de61bdc3f687df0dba1d9c39481df09de16541d784a31f8e016c03544a38c6a1f2a035c4ef00a233bc7e3806700d6000c09f8225062204ea1d7cd0b068f3df4693406584b63fc2000c07500a200847a780b50dee1f7c3b386f50fde1c4437987ed0dba092c05586971e6222240c380f3001e000407c83e500ca3f9462b425b804202ac34a84a31e5e096c72e81b9068e06dc0b08d4319ea121c31a834f9a6617dc5bf4347815600842518f2f04b639740dc8fa500ea014434a80b50de61bd437b87ed0fde1f7c36e87750e221d9c44c88b7069a0d3c1a38d43175e18d45bf84a5094217d431085671ff60fa434283af0fb122de055807500a238f20dcc6950d2e3cc40dc8d2691331a5467a8cf31a0e18d45bf86b70c42340c76c848719f51b9669184f518ad128e01080ab04b6226425181b71a861f2c31a86e51a151f2e34a8b7f0c422dea372c05119aa1f2c2f38b948947008412d80a50042096c44c84a3049601d402880b507c21b9445b8ceb19ae33bc243834d1742029c57c46e58496008444c88b70dca335a45bc07500a202d437a87ef0e221bcc3f686dd015605dc21e80670bce00046a18f3b030d22667b68a01000d128e34f80210d2a031c060869702ee124c12d88b704e209d40fd829f04ee00b41f0807500a202d437986f70fda1f7c36e87750ece22644c084910946333c6bc49818d2a10d421c8451094218d480548b787c22604683489999aa3f2c69347cb818e1a5c1c7831101823b8466a41f783ee1f2c44788990d6e1ac244ccd3508fe34ba447c7cb1b0611fc6b547db99fa11fc67c47cb890612346af471f891e120c6bf46cd8b2a1b242c8415189de014467c850509f6314c67f80f902a20492358c6950d2e359c6818d8d1cbe0d347b18d748bbf02ac03a8d8d1a06223c1d98d748b5710fc44c43b3875a3e3a1d8c6971602160c57f41d3869a06e67d38b04804308f40104161836e06e469f40219d6a00820a4c7cb016902b615580ae804302ac34a80ad0042119c7748f0b03a63dba010c021015a34d4055807500a2058469f861f090206bc77485951eda074c27780b51a5e1bdc4d887df18b21c240a44161804202b469a80f1175e02ac03a80510d2a1a5c0dc81611dd23db46a180b50dea1fbc388876d03a634bc02f8e5f1a66109c06482b719ea17dc7c78b05084a003c1d883b3069e0d1c35881810ade1f62213c69500fe1f6c45b41d39a86335c34a8bf082c300840568d3519ae01d4028847d08fe120c6998d2f1eda350c1d685e71da502b601080ab0cc2195c056846703a63ba42138161063f119c2c886951dee0c7c6af442788ce164434a83e108f23bdc6c1831f810230120e9c69503a63a746c6847908ea3dec7da41d388ce3ba2056c1b7004201d402884270d9a3ba47b680b50dee1f7c3b387090bbe0e4c18f842700421b340db807500a202ac7748f6d016a1bdc3ef87670e12177c1c986f30fda1c7c36e85910b2e1654277857d0cc2195c18d8ba91c6a16ac056816193620cb47a340ad993a358c0b081d31eae064c0cb8cbf015a30622efc59509de01442ef8f588d9b02ac34b84810e4207dc67185e706f62c0a213c6cd1dd2343c0db807500a200843668ee91eda02d405586950d2e2edc1f08e5f19b2109c1a68f4d1609109e02f86b71afe340c078842699b306dc03a8051016a1bd43f7876d0e621c4405586971b063eac74d80f1069a07bc7c084211116060c12b8439010e064c13b80a118512ede05586951f6a2edc5f8c5e716f218645bd4bb78dea1fbc38881b7015601d47d5834d030e03dc62246cd8042096c7b686cd1f6a11fc369cd7f0d6e360a366cd0f036e01d402880b50dee1f7c39480c7018202ac34a86970d9a179c581834d07021adc6818d5104551b360db807500a202d437a87ef0eda1cc438880ab0d2a1a5c6c68bb71b063eac23e8f8b069a105e0f78f81160a060c0c38257038f10842fc86b50ade03fc07e8f82829b059c20b4021838e053466b8021015601d402886cd0b2a164477484ef0b2e3db46a18cd90d2a077c2f3876316f21fb430c8d4c8d9b02ac03a848b091e121c6978d431a66179c1d68ed91a8e1d943f7876c829b05340e3c46708d611bc2348ee91d3505360db8021092602ac03a80510d421a7434a81c70b2a16442778ee91eda02d437a86f70fde1f7c38887310eda1d9c38481df029a3d6418f805f1cbe26c427d831b1f7a16fc7e680ed084f01fc15b80c8829b16542778ee900ea06dc02880b50dee1f7c3b381df0dea1fbc3b686f30fda1dd436e85910b2e1a546b5849f087205346ad8081086505360558075029a10fc7c78c190bca33e20efc0510bbd071e0db8021015601d4028848b091e121c7b680b50de61bd437b87ed0fde1f7c3ba876d0ece071c66e8ce119de0eb45f886cc838f01d40db8051016a) (ReplayFast.packedGroup 6 0x434a869718ea33d403e812885cf0af47fc41d380021a5434b8c7b025233e20a8c0010d2a1a5c63f8cfb02533b940c840ab837606fc6328ed71911028602880790daa3b62000c0010196035c06c80a101563fd468d807b014a0b2424185e281573ad4050c00101b2035c06a80a103a608f40a880ab0002035c06680d9014204a42138c131a8617bc69985f703ee0284055800101ae033406c83f9025107de66b8d430d2a34bc2f38b7882a3000406b81510142036406a81d391220eba0a8c001019a036405080d50e5e10bc7e4842682531a5434b8d1b1a6a360c0e983aa814304a42418ee90002035c0558d0b1e8e04a42418ee90002036406b80a11a160d3434b80ab01963fd403d888901920b1c78f41298002036406680d70156346c69a83ab069a08f400340218a7e16d2003cd350cc2195c34b8ce3064a0c545494001804200040528e8f0003000401080ab0d2a1a5c0a881291d3a06bc0fb8007069a2c143118392800f00040948e9d000e1a547858d431a7e397c23c831e82530b9c09482c71fd5109e05584259e3e3d1a173c1510002119c00380ab0cc2195c34a86971a6a3e541a68ce305ce357c72f8d6f08e62ea4506831d065a2a4a173c00108ce3e54003847108ee35bc1738d7e82a3000400380210d2a054474e81af03ee0ecc23c8475082e38d418f8f451cbe0e6469944178d2a3b421d9cd43072736341a7ce35073232b20fbc0011d3a001c34a8d831afe11e423a831f1cbe35ba0d7cedf1a4d0546000815119ea06bc77a841508e63cdc68141af88ee3ddc5da8d0282a3119c7e940a19a3633cc1618fda8003008400080a51d1e00060008007004202ac03a80510d2a05440d78f2f1eea02d437a87ef0e221cc43b6834f07260ecc0fb8d351a8634bc72f8d33084e17dc7c78425001e004421c818104b2064c13b827d1826039c05041f783ee3dd40a880750d2a1a5c1a68b05030e003407b80f904ae09f43938c451f7a1adc2fb86b11362356a1d9c393069e001c0a8807500a2000401081af1e5e3dd405a86f50fde1db437987ed0dd202ac34a84171a6a350c1d98d33010217bc23e8ecb1825105e1c9834f000e054403a8051000200840d78f2f1eea02d437b87df0ece1bd43f7876d0e2202ac34a8697069a2c140c3800f01ee105c2378c450d6e18842ef83eb09de1652237c4810bbe1adc62244178d2e1a545828fa71b050e4e00081af1e5e0e5467a434f800e054403a8051000200840d78f2f1eea02d437a87ef0e221a54163834f07263c0c69a4393858e001c0558075069a061c07b8feb18810d3e1638f2f0d2a3c0c67e41df9d4a33ba0d7c1df000e054403a805102523db405a86f30fda1b741a781af1a690d3e0ef8007069e33741fc8ce2869f001c0a881291eda01d402880b50de61fb436e889883bf001c0a8807500a204a47b680b50dee1f7c39486f50fde1c440ef834f069a335c6a185e70a010d3e05580750d2a1a5c5828187160603dc3108c4483bf04a47b6800702a20004055807500a21a5434b81df19ae33d46a1807f0bce2de475481e70c32096e1398277049d077e003812902a201d40288f6d016a1bdc3ef876703be33bc668825b072622e212dc0c71961077e003812902a23db4055869504b6179c0ef87ca84b702ac003825b00ea014405a86f30fda1b74200900a84b71a546718bf11b0506be69783f31e1e34aa0a8c1b7035e187c0b041299ffe001c05586610cae34d41928f468003008400080a51d1e000600380211a363b8c0108d0b036e01d402881291a4e0ad405a86f70fbe1d9c00381511e5e00020a8cd271a360ebc2408392825300840038d1b09063e5400380211a36120c68581b7175a02ac03a80510d2a1a5c7b38cd5016a1bd437b87ef0fbe1c44398876d0e120544689806b1fa604a46798f31082e348a0a8c0211a1606dc0038d1b1faa00060008cf2800f054400341b9869a0c74549415188d211ac2378e9b0d2a119c314406b8d2a3b72003c0211ffa02947fe8007015601d40288697037218ac0358f2f1f4a0d3c0db80b50dee1f7c384825b0c6a1adc58386b1069a05442ca425b9ffa01ac7978fa500ea0144055800703720d3c0db80b50dea1fbc38886f30fda1b740bb85f480d718ac0dc8ffd000e02ac252825b036e06d4035816084b73ff40dc80ab04b606e40558697116e18d41bd8b06916f3ff47b6807500a202d437987ed0dba33bc44cc067000622da315c1b91ffa001c05588991e5e3e941a781b70c550d3e34a8d431a5e33d431a8e5f069d18ae03a8051016a1bd43f787110de61fb436e8f2f1ffa001c05581771302122c31549818d2e35ac67c8635069a2c1a44cc1b91ffa001c05584a50916058434a80ab000e3ff40dc84a51cbe3db406380c100ea014434b88991a8634cc31a8b7f049e17dc13b827119e9226605580071ffa129424580c701821a5434b889904ea079c45b8d0e91731adc67548b780ea014405a86f70fbe1ca4055822506223d1a44cc07500a202d437a87ef0e221bcc3f686dd1ffa001c05581770c571ac435b85f59e7622da252c4a31ad506e60108ffd000e02ac03a80511a16344c69381b9036e0ad403f8bfb016a335437b87df0e1212947be81298b2a141427784fb02511296010848b1ef901ae76a8c5880cb031c3154007804202ac34a806500d6)) (q (ReplayFast.packedGroup 6 0x3541f0865f00c21b347fe8f6d01420e0c03e8ed701aa1a5c0c8802901e601841f08ef700a2103405a86f70fbe1c241d78ffd01423db41c18ed7081a1a5c03e819101e603541f08ef7023a151c3808277049d103632f865707c2144403c8d7918ba35d405384f5115d093e028876f049e179c20683790291151e68b8f3f18ae1b9403c8e2c823b0e0c03e8ed701aa1a5c0c8802901e601841f08ef700a204747d1862300ee347a030c6950d2e031c13a806087070f8477b8001191631fc63685e70a8e0e0c57c45478bce01e40008c7101ae014418a814887d7316c1f58c3c8a0315342a287d8894b338462e8c3f07d70c740a185468573000432b865f037606cc0558c4b0b2a16442d6850c81ab035406b8edb1fe904761d6847100f23d9c34b807d032203cc76b8051016a1bcc37a86f70fda1fbc3ef86dd0d8e1c24394811d05720ebe6288c3116d23e6215cc69700fa06440798ed700a207bc009803518560c74057411d9dae30cc629811d19a10abe7a78f7519e5074e25280511866109c629411d8286189a050c001046a014434a869705ce028463a8ef91a8601f40c88f09005630ec0a1811d00ee0abc2fb8d33086e119c23e8487094a34fc0de8eb2823b028409482b719e9028617386a10d3e1a54050811d1e5e0ae41d781d30e42124c0408433086e3bcc4d7411d8142000434a869707d604740408e5f086e31ec0158190823b0fac1738f6d0142000411a80510d2e140403e8ed713ee06441d7819301e60adc358859509de1b243a185f719c2356c62e8c3f09f60c7401a81431ae2049c38287ed0dfe047426d83f51a951d0e76b8cfb18a606ec31546c98b2a319c6228d6b037600d40a184fb02a2362438287ed0dfe047426d83f51aad1ac615b80010156188c31584178d6e105a315c69700fa06440798ed7000208d4028807908ea17dc6688c3318a6050c18e81230e161f3437c80b501aa03346488e991811188e00080ab0d2e01f40c880f31dae01446838d8d02a201dc74e870b0f9a1be43a180b48a03000463d8c8b0e42017c03f82b71d7e188a1f5c2e71eda028400080510d2a1a5c315859509de1ac420a8081086e00b401583a5140e322c63689ab08f20fac3b487a30e5a3c7400080510a0231ba358c0a10c561654277859107c20b9c7b686570cbe1ac476b86c88d630f8477b800100a2322c6368c7f0e42179c1d6828f07d631ac3b481e91ebd18ae17380a100021a543588081086e00ac503862a8d630b9c1f08f6d0142000411a8ef70d620ebc15b8fa300ee3d343b7c69700fa06440798ed7000202ac6338fc719de0c74716874381aa03343e543af8d421a5c1d7472180023e42050c23d0141074e00082351906322c3b78f008143000405085e30156031c06082e7046a1a5434b8f6d03a6223c3908ed7032200a407982750fb617dc3a18e5f0ede357a3a1c061094a11fc6ad4721990611fc63d45e3818e030400082350d2a1a5c2408721090e320c6b781910bee00a413a8cfc83a70b9c05080c703a61dbc36941d3800202ac1738f6d018e030411a86950d2e074c76b8191005203cc13a806101aa03347d187cb0bee328474c8c1a83a7119c06380c1000208d434a8697191631b463f8f0100f2179413a8bff03ce033466140a1818e031406082e700021a5c05081d3015622247978f490bc61d0a444c0010142074c05582e71eda22220e9c0c7018a0304000823508463afc24381d30bee356a444c0d908ce031c06080510d2a1a5c3a18ed7032200a4079827500c2105472f8ef519ba316c61e8077063a050c761406188ce000411a805100c201dc05a86f70fbe1c240a885f719c231740f98c3e82a301446338c4503e633ba030c467018e0304028806102a233446298079063a02d47638eba8e87036423380c70182000411a80510d2a1a5c63d8c8b1cbe3c0463f828f0bca09c403c8c6b17fe09dc05a8037087e253c04646d598ba30fc312c077006a050c75940a185ce1b5411e808f8d2e031c34a80c1032200a413a80f31dae000411a808f090e02842fac1bb18ce31740efc5f718a502867a480d908ce000411a805101421cbc03b80b50dee1f7c38481df00a2179c6338c4503e70c7475640a181b2119c06380c100a202846bc8ce102a231742fa8c3e811f3b5c32b83e10d2e031c34a80c1032200a413a8f4901e600ac4fb819301b2124c2338001046a014432f80ab0922144421a84390c4a07cc7dd8077016a1bcc3f686e90eea128424f85970b3a0ec4128808f0e86185c3e5ccad1d3230a23a1c58316a9189600080ab1e9201446c68d0319d6319462185f580ee07bc18e81430c4907ce7a480d9000208d402885f50e5e01dc05a86f30dee1fb43ef87750ece127c790857f18ce07cc677472f9a0e179c66845f59e9203640288f4300ee17d236ac23d0002322c15a80d908ce08d463685e70daa3c04393c4870c451b5600080510bca1d0c5ff46b1800218ae64586238d6e32222fac0b50de61bdc3f687df0eea1d9c7cd45ab8d421a7c03e807b01022ffc23085ab18fd178e76b81910052178a2f7c4f51f31178e3308657064e08ca2efc2b119a10ebe03e89f7032200741d780c8894b000406a80cd01b2329460f8e99190511be27a8f991881109e01a8f9c875f039407681ac87570f941c9c7150db90c7e2418ee88253) (ReplayFast.packedGroup 6 0x2c140c38183084209dc35a85f901fe03f40c9856f06ea10fc4a08b9f0fb100363b687310e22153c0008bd317be2e740f7834d1f0209740308187038e060a004c31f00c600346418c6901ba0024774400d9dd20c7c03580631d7a119c247848d001202a4052800d1956037438f40a59ade0374650400d869a02946be869d0d4216ec32b86970cbe153c0068b0107621fbc2c185070eca05a448a81cd1e2a3272054cd3501ba325a006c76d0e621c442a78697069a3e040068257160209740c3818308421ad42fc80ff01fa15bc1ba81c9174a1f62052c001179603745f640a19a06023e2a7842480d700041238bd680c7018c15682ab19ad018e2ef8cf4801312346be848f08ce0c7c75e80b50012018c035835518e901ae247800100d6091c5ef406b86223d1c801854f062a33aa031c467091a35f405a86f70fbe1ca406082bd00c63a44636406388ce12346be80b50dee1f7c394848f0cc2195c19280af19ae33847b48cea80c3095c006c00d03de061c670854f19d5002637c87cd0f421bd43f7871108ce33d467d8c6f19fa340c648854f0b3a162427781468003002400080a50d2e3a3400040099d6a000600080510d2a1a5c050800918ea342c77c807d1dae064406a8029005603cc0308d331cbe10dc21a8d2f018e119c244847d090e10e409482751f4a350c69f8077037a054405a40618002002477c8c751876050c05080d51e1208d403c806119ae3cbc67a82af0bee350c031806b037a34fc2478f9480d70144759406388ce3e52030c0790002002477c8c751876050c4fb81930142035478486270dbe1fbc3758061037a06c469f8c970c3e3a64609843f0115018605080091a16000477c8c750d2e01f40c88c3b0286035431386dd0fda1c1437982a500f203cc02880b5024a119c23984ef0b2a34fa004c0a10002014434a80610102397c004805d1e5e0abc031806b015202cc0d980ab090e16542c88bb108660ae427783a508723b5c6388c7b191631a42d783e519061d8c71d814880d71a5472f8081082a000434b806b1d3631ec0c8802b086e121c20b406b8d2a02040288697011e01ac0c880d5005603cc21b843508ce11f42438439068e04740a880b500ee01cc6298d0318123a64456415180a21bcc37b87ed0fbe1dd4384814918be11bc6bf41498c6a128208ec0511a0e319c3128c4480d700040288c71188e3af464580d708f202d437b87df0ece01ac5d883a507ca13bc27a85951911023e00080511dae31c475e8c8b01ae11e405a86f30dee1fb43ef86dd0ece01ac5d8802b074a0edc63b80391fcd01ae00087271915018e2448f9480131a540308e5f0002014400480a9016602ac243859517620ae427783a5076e3b5c63b8c7b00720eac033400981423d9c34a80611cbe1054000800900d631ec66e80d71dae0faa004c0a100c2018c34a80810d2e00240c8802b086e023c23e84870da500267b38063082a00040288c8b18e231b44d5847901ae10f45ca8009044d018e34a84890c51018600082351ffa018479787211dae17d47fe80611e5e1c8405080d51dae000411a824f1e92047402880631d36317461f8cfb006a050c03b8707016a119c3928e9d1ade35d471a83991e89018e7fe80611e5e1c8405080d51dae000411a824f1e92014403c8063016a11cc23a84691b1a0d3c6c14063800208d479781df00a21bcc3f686dd00c617dc2138c3280c71bcc3f686dd00a2109c6224061823a3ff405080010d421a7c7b680631dae27dc03081bb036602ac62b8c6718b63174625848b0b2a164471a8e9909f6075c62f846117fa318431a843f1e4a246a030c0a11ffa04747b6806301aa3b5c2528ffd1eda028408e806300fa3b5c06a8697032200a407980610cc2195c196814902a206bc239847508d20ecc6c141518e0201e434b807d032203cc06a8ed700a202d437986f70fda1f7c36e870902a205540c68f4b18a23e74618418d80f2014405a86f70fbe1ca437987ed0e7e1ba413b8001046a0b5430b8f471d5208a420d800303d20c740468c4f05262ff20aac05118ae30dc0f98cd482931a5c03e819101e627dc0c98ed70c561b2431140638002322c3908c7118fe31ec636807908ea018c0dd80ab1362311a031c0d700fe000411a80510d2a1a5c05a86f30dee1fb43ef86dd0e7e1ca40318c47063a0524112861703ce096a031c0d700fe000434a869700c600a41398275185a09dc05d862705aa04fc0aa815b0c6a31a464285b31905018e02f807f000201440c68f5700c631ac018803903f600bc1da8c76831b017c028813f026a0c4477e8224823b3ff40508001046a047479787211dae035412785f50e423b5c7a483e11dee01441c1818d0daa33ea0c6c69700fa06440798ed71e920f84000823500a2195c32f807903be02d437b87df0e12074c2ca859109de14342d6818d0249074e7a4805100f202d437987ed0dba000411a8ed713ee064c24085e303a607c42fb83990f950e0e390869700fa06440798ed707c23bdc000823500a20e0c03c80b50dee1f7c38481df075e17dc7e38f9918890ebe0288c330bde340a0efc1df18cd0e0e0288cfb18ba30fc6ba8077028613d4586424f9a2e33cc2fb8d26823b0f847fe80a100023db41c18ed7023a02ac15c808f0bc504760508ffd1eda0e0c34b807d032203cc01486571dae))) (q (q (ReplayFast.packedGroup 6 0x10bc69986970d2a01fc15b82750052007c2f286a10cc21a7c030832501e604d42308d3502ca10fc0d58ec1131500c603a80090d2e001c34a807f056e09d400f827104ee179414781b700c601ac1ff800100622fa2035c0f108fe0322018c00117f211d45e980550061018e0db807500123db434b80070d2a01fc15b8275003e179435086610cae1a7c77b8063065a01ac2be80f308c202145d98ce118ba35e40538d6f18360c745688aeb15322aac0698345063612fc71840858d3e1a842f2846100fe0adc34a869704e209dc13a8d7d03ce092c0428129023a0c7462f8bfd07021dda094c5e504961a54054812b15f604a467140a98d2a02a4568412b8d2a179c6af8c19025310fc3108aac81532bac20d8aaa810b01d46338d8303ea3d4c6b580f9010901ae34b80070d2a01fc15b8275003e0a3c2f2827104ee002403a81b700d603ac05480c880d73bdc6be800117d200c4079806a80c7195c0048ef71afa1a5c003869500fe0adc13a8029003e09c413b85e5051e092c35086610d3e02ac079846100c603ac0648325026a04f40b481650b1606ac7608129062a2bec6738ce3191e16844c3843f200504a634b837b12d503ce07880b389020322055c0090d2e001c34a807f056e09d4030806b80022fe435b8bf480131a5c003869500fe0adc13a85e500021a8433086570d3e197c18f846100d6123c2468009191231ec63a8c7f178e31b46418bff00c210fc1968c470a220c7427a8aa28013001c035848d091e1a7c35085e5063e118434b869500fe0adc13a824b0002195c32f800917be34cc69a842f1a7e34bc030843f0a9e316428884f5163901ae34a82b70c5d002603a8009063e1a54003807f056e1a5c138827704ea1794147824b1afa3c1c7c4806300c201ac6708c5d1ab635bc60d8d7505620c7407c84f501a638b2035cf070cae19841968d7d00ea179418f86970d2a01fc15b827503ce09c413b828f00d603e47b48d7f1ace332c6128085875a00f421f80d3011a004c36586ec80d71a7c35084610d2e3edc62f8bfd087e2bdc1c08aa480c700040188be880c300a400f86610cae197c1928135027a05a4283403180022f4c5f68bcf17760ac401e843f01a63cd404640078d2a1a5c00380091f2206dc0da81611a66335c67a8d4318b226c42fb8d2f03ee179c0be8b0a8013002463a8f07015500267838160800f3af400380091f2201ac030803100020ffc5ef40318cc2195c19680630d2a1a5c1a6803119c231746bc805503de03e418e8a9b0d6e18846ba822b0916165439684ef0f461c3409540318cc2195c196806307c20d3405980eb00620c5408e4031869a1a5434b886f10e22a4c54d841d0a9e077c2fb841f01f233bc6c6842303de1654277831b02561c2c38487cd0fbe1b3c39a87130026095c0bf8031010a09dc0c9809b1851018603580090cc2195c003832d0d2a01846998cd71a5e350c62c85e70bee2332030c657001201ac7c88661000e0cb434b834d00c2338462e8d79014e0c7454c406180d600247c886610cae001c19680610252120407941298cae197c36640ff86fa25aa079c34d01661a5c07f80f3152503fe07f811d862e314207fc6950d2e0c7462d8c6703be1a32079c6a10d3e1a5434b8a9b08362a3406ac40908b502ce00086950d2e2f4c5e18ba717f101861a686610cae0cb47a3854f00c23632035c0091f22198432b8007065a018c0008bd719ea33ec6688c531a0e0c7423a806b1f0e122c2ca84ef06360fec0008bd700b21a8434f8cfd01a6302403d8ebf01660fdc22d40b3808a01ec07580b280d7341c5d586950d2e33e43978a9915a22bac1a583450aa2152c35985f30fb100263308657000e0cb400086a10d3e0af418f8009046a31d463f8bc718da31bc6238c8300b203ac18e80d5091a032403d806b0b5503566368c47063a08d42fc8ba30cae1a5c32f8f0718f6144464484f515222b0435a834306921402004c2bd000e1a5400486330cc2195c196865f1e0e144406a80f31a66335c6978d3f18b213d42a78319158103ce32f86571e0e144418f8697069a3d1c7db80f319c2356c6ba831d09ea2a42079c65f0cae1444350869f0d2a1a5c7db854f19d6359c18e8a9b1522106c2798a8d1b0a101c22d40d58cc2195c19680010d2e2f4c5e18bdf1c6e06e2004c31f057a198432b832d00021a8434f869517ae33d467d8cd118a60164075831d00121234064807b110221ec035c461083621ca004cc530cae197c7838cf90a22340c27a854f1581001e03580071f22091c00440b385ae027a054c40f092101862fb8b888013000434a869717a62f7c5f48bf9069a17dc5828e3713621a345f240079dd2002407680010cae197c247848d000e01845e34007891a123c00480ed0002195c32f80a9000e01845fa40a981da000432b865f17d201860308507014b0594006c53303c9001e233800901da01ac0318ebd0a9e001c3f787650f3e00340b2806109de16242cb81e480c3059402d8418801b153c2468d7d091e119c18f805b00021a8433086570d3a1a5c5ef8be5069a0eb40068b010b1216d4277814c801b160c1f240078a9e1234247846701da0c7c350869d0eda00340b280071a6a34bc1d68421087634ac20385b503c9001e233848f001a1db439887110a9e03b418f86950d2e0d347c0800700c2) (ReplayFast.packedGroup 6 0x2b602a80ac832301fc735418f80fe13120c6c0810861028e03d80a2813f01ec04f418b810210d20c3c6950c0d060e02e8232830301fc13a417d80fe09b20b4c07f04dd058603f8e2a82ab01fc13941518d2e0d720a6c67509cd051e34a860a826b016c09a413b80b604ea09ec05b0279027603d809c813701ec04d413980b604e209bc05b026d050e33a84ec825719d427441298cea1392091c67509d5047634a860882131a5430640f38d2a1812078c677061903ae33b830e81b719dc18540d58d2e0d7a067c69706b502d603e8108815f01f40c540ab80fa063a050c6771cb1018e02e8e148077174401740318fae1cea00ec05f07e1001e3f6870e8003018c000900f1a65000600381770cc2195c76b8327046a01f434b81910052007401880011e5e33d42fb8d43058e08ca000c007016a3a640188c1313ee30ec01d81771df2014c0318d0b00022f7c34b807d032200a40c9807919ae0c640508cf50e02091479140a1854a0344057827d0ddd00c60038ed700c602d474c86610cae0c9c06780ab014200c2067c39518ad02d6031884300c60e547bf40a18d421a7c0508460815701e44fb81931d323b5c0008bdb17863a9c5dd8bbf054e014c0dd803b0156022437587ef0dea035405a8bed08e638d45fa40ab800209dc13e870117ad02a607a81410245029601583de80c7001c123806280630c5c018406382ee08d403e80010d2a1a5c5f482e717f217dc5eb82b71e2209d2003c0070002018c11f8bde811f270419d8a0280c7001c11f806300020e545ed4063847a001a030c02d07bd001e03080070e550186003800100ea01845ef8d3319ae342c02a82a5015207040478d431e16029430f80df0c6a02ac06a86f30dee1fb43ef87750e12018c09f816518b20c6479440ab9a86335c0da8c59136234bc25185e702fa2be2052c00117be342c66b86610cae34fc2a78325081e0292047c08f1a16335c33086571a7e153c1928fff0149029e56a83351705029669f816100022f7c07482a500aa01d469a80a70dea1bdc3f787df0e221c240528c5901f20c640c08123032604fc0ee40a581d20164350869d02ca04ec0f280a50b6902a603080071085023e2478ff080c703a475081e480c301840038f85072a198432b869719aa0c9418a806280630dec01840858aa2152c3ec40639e1a0dec30c8a9c80c3001c807869f000e1a54030807f05861a5c138827503f60a7c03180e3003e03242478395011d018e00380a9000e018434f869500fe0b0c34b827104ea07ec14f801f0002021424780c901c2018a042c08500021a8434e869717b6325469180e10a9e032424185bb1a3616741bd8b0081533fa468b4061800e018480740a781be11b405a4061800e018405383951c6a023a053c395000e3dfa050c40308c502160428424811f023c69140858a9e0e646554063810a2f6a030c00700c20e5466a4061800e029c02a806100c602a405080ab019d035623489f8819f011403d80e90d421a7c06a809e815707bc1a680551ece01d413b880b04ad0286247859509de3d9c0db807519e633f406f80a08153123c2ca84ef0b22165c2be80551ece1a8434f86950d2e0a6c23080a9069a02ac68d8c1f04fa27944ef841b13b102ae02a81b700ea11a40558c0d01be02d418d86f717fa1f7c78b8a0a815711a402a81b700ea034c21f8f328153123c2ca84ef1ece06dc03a8cf3181233f406880a188d202d479c86f719f21f7c78b406380aa3d9c0db806301420d340f7808f1afe11a407480751a46037c05a86f50fde1c44398825704ee25040c98c4301ee05fa031c6a10d3e1a5c14d846100c60d3405580a91a3635fc13e854f13bd02ae0478c2481531a5c21f89d915ee09f42a78d2280c7198432b86971812340c67e854f087e2bdc1c083251549018600380a71ece1a8434e806100c6123c2c888410b29018e02a81b700ea02a41a681ef01561bd43f7873104ae09dc03140ab8156346c6528d7f01b63d02055c469016a037c06e8c9480c7038435081a71281018634e80070d42198432b869f08c206a4031848f0b2216542df84fd065a0182031c69f05361a8434e86970b7602a41a680630a9e25f457b8b0113be021c0e58c0281533dac67940a79ece06dc03a800117a62fb45eb8bdb00aa037c234834d03de02d437a87ef0e221cc412b827704fa09e45dd8bcf00f6011c05380e3177e026c07b819302fd029e000808587322f2a035c53f0b7d0186350869f0d2e11840d4806b069a00c4042831d19c6323c0308c06810b1a5c6258c5f00c22ff2035ccfd192233446048c53087e065c18e896c80c71a5c6128cab1afe01860cb843f12f500c634a869715362a4c20d8a8c80130dec54c4007800200c45e383ff000e01fc34b8695056e09d400f800100622f1c07580c90012322c6368c7f18ea179435086610cae1a7c63d85e700c20cb4623831d0152118435b84811911018632b80090062322c6368c7f18ea1a5c003869500fe0adc13a801f0bca1a84330869f015603cc1928461062a04a2018c00100622f7c1ff8007049600c4217828f197200f466b805500123c2c6a18d3300ea3db434b869500fe0adc13a81e71a5e0eb42f3806118b203e40da80130d8e1fbc37a8765016a3ae406980cf0c3e34fa030ccd70012350c69785e70cae00045ef80070496)) (q (ReplayFast.packedGroup 6 0x1c4e2b987128e5b21b408b883a8e57159433882e50702066a394c5c30cde1f621f8c2a30b4902a61f880a88e4f12b42df47259c3a1aea389c08100f6183c3894723849e0c6a390c57b08c11c7e31881088e3b14f40a6471b80e205ca389c4ad08c11b562b886d48e03171417443878836154a1c1c52309760c7a0d2c57d0aa902b61c180ad034a1c0405f8387110e20ec389871b0ac622ea38dc83b06d20b9438d827306a605ec45d471b86d2074a389c07b00fa303c639819918711c460e386d90c6d1c3e3ea81c68e1b071c384c1f7061502b6056838386f61c021bcc5470bf9081674186ba83370d9c102419784320a72056c701015a0cd40d288330e120da42ad866d03a609cc07882dd06a605ec1bc419580f601f40ca8196815b008c09a80ad0a6e04f2056c0ad06f106560ca8dbd033236aa056c023027a16cc0d28701026a04fc05f807b00fe009403e8387066a20cc43b817b06f636ec6e98da9022a066c6e78e511b3203347a886dd1c7e02b40c18dd0832f065c6e74379866a21ea1a6c5810aa906963808023026a04f403d807d034a0de43868383069a1a9c0d5470d80f601f435681aa869b02040008e7700fe1c2433b80f10d5e1c2c332857b028e0cd4040807f00fa21dc43f887310f62204290841b1bde38041a68dd68e1701ec03e857503ae06a2384c335067621321bcc023026a04f473b870100f601f40d586ad0ab6221c454867106f20d8c172808100fe0cbc43680eb01e208643328847028e081446841a580f601f40b381a48e0f0b9c402454f8a9e1fda382c781063513ce33684f2832f36ec0cd8da8832b06540cb8da48e031c0444b47038b02222a380c33510e11bfe024809e8df304c4263812907ea14321a8c6210392200c377420584a23a043a683508407080c10286688def19a41028360868f179c1a3447380f211cc14746f5856206fc778450383d208421dec503077a0072379c0e50522027a377c6830d751bae3ff87e08dcb0fb401746c380b61b0a36ac52d0b651b4e2e282588d9f18e4366c6d90fd11b2e2e185cb15c91b2678985548d8f0424307818c8d87017c28446b588d613741a3417f806610fc04540f9836a03e40bf42a384ba07320f5c07f058203220d9c1b30dbd01de15181eb04f201da359c1010279063e1ac818e8d6317f434fc3770496033a34ec25b10121e6c11586190bf61a6e31f86b88d1b094430c8dec8caf15ec04c81ac8c67123c71c462f9c3a1ae2315c61b1ccd189e18b8dc88c4b170c17446238972145418f461f8b4a183612e88088c170df473e46098ae204a2303c6190d7518161eb81428bff0b041c645f981ce12d22fac30b0be70abc3e245ef838e1b6431e45e58f9209bc18745e38b02177e2ae85a48bbb0bb41b045db8e821ebc18586450635176617680f08baf131c09545bd80e205d22dbc1c7045618022d9c4c7029916b63f1854a8b571f8c34945a18a7204a22cac68f02620c9a2c4c26706c1156630c85fe8aaf14dc28545518b02155a2a7ce73063d152e33d86928a8f07d474045018a420c6c1e381ad08ca070424985a889cf157c27344fb83b2032227ac267030d13ce78c869289db099c06744eb83f605a20cfc1cb033d13a62e2860089cf12ec2ac44e585820d641c7447580f211d414744e380f6038c06444e18092027220fc0ef083d137e362876486970d2c26ec39300cd02ce07780b2898b15d40d644a5808a0272251c61308c5128629f84438b7a1a9c2db403f81a600fc221808c8077174c01d44918af21aba237c3bf077a19a2006c0ed001911a617387990aa510f615d82da84ab07a47ab8255044910de17580da886b03dc1ff443389160072218c03308863d44217cf2b0115109e15e82da884b183c0a3442380b60322210c0cd00663d4220fc5af03c510761a681b702fd10661c5838d082f0bcc1b0440f8a5e131c745440d874e0d22201c04b07bd0ffe020830502350fee1648e4e87e3396c00943eb859218c21f4c1ff04410f9e13a81d287cb183c35741038052040c078822087670b2406443b181ce115404f43af8c220a6a1d5c1591ea10e0e05f838686bf1ccc033432b85920e32191c3230cba0caa1aec6fb06950d6e3708066830b01d40c2435580ae2e52039c0731e5902a60d880a8869f01cc802406780a2019a034c05100d1096633785da82ff01d40bf422580aa0892046c073011901de03b82588697015c1f3408980e602221a4c05707c90d1e02b83e8844f0154113412580a60492093c053024d022e039808a861319cc18443458ce2138a1a1c67109c10c7e33884de863719c426e430f86da3842186c66f0bb90c2e33785d685d319bc2ec42e78fce1f7216ac7e70f790ae63f3878a855f1f9c3d841c98fea0722156c7f50ee10aae3fa873685271f7c381428f8fda3de20d7c7ed035d09d63ae875a84e71d743a942718eba1d2a137c75d0e7909b63ae871c84bb1eac3d4425b8f561e7212bc7ab0f19093e3d58784846b1eac3b942338f561c6a115c7d70f8d08a63eb87be83ef1f5c3d941f590021f020f9c8010f7107c63aa877a83731e8c0dc41bd8f9a06f20f7c7cd0f2506ce3f781b283bf1fbc3b041dd8fde1c8a0e9c7fd0d3507363fd869a83931fcc34d41c78ff21a6a0dec74505d106e63a382e880271b3c00941b38d8e004a0d7c6c30025) (q (ReplayFast.packedGroup 6 0xcfc47c4c3d8cda29944e28a6f143e160433d836d06fa3baa61dc36d138505a61b08151058205a261cca650aba29ba61bc0c7071930ce3368800986330c44af856314c530c62ae856912b930b61bb80d496b716145ad4c2b8cca033a60fc2af183e09620cfc087033d30a6131829c984b0cbc4eb4c1f878e048a60dcc1b131a159c4d44c1b8ade15a45924c19983228e42b7895e9833159c2b48958982728ec2b78960981f0cec5274bad8c422eb475586ee981b2acc2ae8ab4981339842a54c07975a3aac5f647238e461ed2602c1c1074525261b7836d12912ffe2bd8e8697fb282c53b4bfb86e2083472a4bf987961c125fac33b14f52fc634b8e3297db188434186b897d312ec3824be58796176a5efc36d03992f6e2af856514c52c862af856b0aca2c825ebc17701a92f4e2908ad88137038c04d4bcf85ba0d825e5c2af0c4913a612584e8978f160c35c4bc3867625e25dfc3e10bd12eee2908a708697160c1a547058ce21c125dbc68f0262142a5dac62115091fe60c887f8838b072c0e288f4976719cc5d7c371175d028e02380a2909b0f2c33881cd0fee213411a82af088e0a043f64bb1838e08ac5d64baf841a2c724dbc335136d2eb62e586210bf51c362e2870c931f0f2c1854987855e1fb24c2c987175a26142b3898e975b15a42b78b16930f15ac2b2856d130d2eae4ca856f16352ea65608b899712294a560c33b15812dfe19d8b7e974f0cbc5704ba586162e8e714854a8b5b176c2d64877867621da5d0c32f155d1e0625c8780973f160c1f84b9d8c421bba5cac32f06762afa5c4c32f157d2dfe197897896f70cbc56b4b7986fa2aca5b4c37d1d892d7e33d8683171d2d7628b8b5e96a716047754b1d8b8a2c3e72982e88eab17143aa4b0d8d2e1aba585c40b0f3d2c1e2c28552960b1a142c28eea96070ce449f47a78f4e1692444c36b11112c062c18b5295ff1f14157874295f719b43378a7e95f319b4339886895ef0ce44a244d586d63a021a2c34506360c1426a4ad58d0e0df435d4ad194a62b0619a8a1694370cd450d45018af61f8c3f5874104ba140254cc33f11f51f1e1b587c69527093c3da4a9186de258a4fbc36b13ed2a3630d8e94820304040574a8386fa288a50ec32f15e928363f1863f0d25282e19a8a1c940f0cd45124a0185e622b24fcc2f310ed27de1b7896893bf12b42da43c387862c3a2dbc6450b6d26c60bb8150935f170c38647818f020d0a4d5c7c313171f4431b49818d06186c35c497d8c321884541491b89761ccc290891a92f700bc17d84cf0cd1259e20285b48efb12ec273877d0635255e2c28b5c923719ec48d494192822e2a4a7c32f157525062c08b80923f0cbc565491b9ce21a4a301c60302e520ce419833b122b0cbc44148eb86d60f9e1f383a291ab18643eb434b849a18341a548cd849e1fac2a548b98c323a5245bc33b115f0cbc57448ad865e2bca455c36f12cd228619d8b92913319b43388a529123186c377488f86762e2a421c51b108517ce2f982e8911705bc203816a91130dbc4b2487f866a255243dc1cf11a921de19a8a2290e7289419a8a8a90e3146c48f486f91fe0cd4474484d8b8a16da421c61b0b061f5a420c5210a2a2982419c86910170cd44244801839216b23e3c36f06c6255a3d5c5470ab106862b681a086b703641ad46f58d061eaa02ac0550de91ad606c86b4875700d41d5408d8c221f1a01ec03d01190e0e2af83828e77186439d47458cea1d12281c0370a050d1e23c83468aa315742a8443181a610c23ffc55d1c9116862b885a08d871b54361479f8af61e7a311c5650c450d3e066834e8ffb0bb40674161857e05823fdc047044100462f380108ff30bcc19247f58a5e04a23f9c6190c711b1e29b85088c5b1b1c0c3460382ea04ea113c4890586180c31640118022089a3f7c33f067623aa3f6c3cb0da51f9e2b8814c8fbf2d341e58b2880e700cc03947dd8e5e18e23edc1e905620892252c0e109491f5e33d8e1f0d711f362b282018a4213ca0c8c20103211f2e24385908f93183c2e8842b01e518a60fc818280cb019431447c784ce0a623e0c5190a3a147c5a447bf8f7e228428d889c8f7f148428b88aa8edb179c3b647bd8af606b23dcc1a301391ece2af84bb06350a8e15185a88f631a3c196408d850e02323d5c61b0bd11be634786f88f5319dc71947a38b860c2a3d0c67b0d711e7e309809908c90d2e2b285a480230044001834a8f3b07040b5479b83be1b7a3c9c55d1dd51e3636e871506911de626f808a8d871de4361478b89720c6a3c2c37d1bcd1dee341862a8ef303142c847778296363a3bacd93028a36423b9c15f02b2053c6dc474b8d161d2a1aac05d00b60bac194422786aa089a3b8c6630cce081a3b7c2f302a11db6159822686b7127c1ad87788ecf236419d88d48ec711443b0c3b703190f0e26683c30cd11d7629985b50d8638823adc33f12211d560e3822b0bf51d4e115879a8e97158c172817b1cdd0686043837503411d1e33e86928e8b131c34786688e871714185473f8aea16ea39dc5810e761914320873d8bf63aac35c473b8b021a7439944d58c8a135412c47378d1e141a39ac6190beb17142fa85fa8e6715742c085528e33185c2e585fa8537184c04c829a8343068438c8342814b005c0524731859a18e2397c2af0fa5) (ReplayFast.packedGroup 6 0x1cce1b68a028c17085410e802e8bef0ddc3fc434d869a2d2c3388a09170a15942fb82ed14fe0dc40e4880305e62ba4305858116ed17de1a68b85169619c45c88a090aca0db42f9c1c91d02200c0fa8c6f171d0d361a68a050bb229dc1068371171636143378cf916390e0e16f868705cd0d366c285650bb20d344e58a1114060dac2f98621141d0d366c285d907060b7417988ad0aca35c4337836d1d021e541a68177097617146c887d90af61ccc2f986870bee0a2c51343838cde36142b285d906da1fdc7398e810f2a07244018bb515122e041c1832f069a2514579817702a21d7c1bb824d16d52ed63378d850aca17641b68d931b1a36142ec836d0cde15947408795176a05dc1a68baf14d92ed66c285d91769364e2b2866f195a1df41068a6c9b230db46b8884d17412ed62e2866f0aca0db474081f506c2092c2fe857b05162ed26c7c68f1d1136365d78a429b13186468b8eab0bf936165a489f506da2d3c5a08c6d16a1360e2ec8a6f867629ba6bfc3350676287a6bec33b14952e9e5d38a769af30cec4db4a1b8676286a6bacc251395287650e8a8a915b22b45444ba19742290a6b8cb7b14d909fe5eb877c84f719bc13d81c91d022c743e881f50c7209e46ab427b84f61f443d787c30e0209fc6ab4aff95fe355a6b7c36d09e51df6337877c9ad70cec4de4d678d2638a43804d638a4a145c49647998f321552392c7250f9d09be337826f0ea9356e337826f0c321d52647c685097e161436486bc987700a4647463b86d630ea155c5c51006201c3d782ab0f861b64369828d0bf6356c31d461f8c3e1af26afcd571d561afa6a5c36d138902162ae8e810f2a07244018685049a3c9c042837702ee0b740a8484d88362132695c5810aba033c1b0837702ee3bac34dc6411c450a8e24c82a28be7160433881c90be6200c34d4c6d8aba19bc0e48e8110061e540fa85810b8a186435f8c6d0d711fce1b6866f03921f4416887f297af082406d45f38b0215740e48e8110061e540fa86bf069a17f41bb8bd684f7171431c827b050a17cc6ab426f882a0b441b6866f03a609bc1468083061e071c0fb86d30bee0f1c6a58d2a9ab7020c1e384151a952d5e2c0858316ad0a2e106828a925716042c1892a9aaf17142fe46f78d2e1bdc0b447b784de1eda6a8c5650aba2cea6a6c5650aba291a6a5c49308b9351e1eb8c6a8f331e6427c4987894e3fba3a9c7530bf51df64c387f689d3106c1e587b30efa1e0c0bb822b09d20d82679c3cb19e534fe237801c9a7319bc58e4d358a161434245859090fb0cd443e41a582ee0692699c2d106da1c3a697c61b1d2e2602695c2d10c761f441b681c887e319ec1b68c5307e1349e3ca8554967f160c4c049ef967e0b444f74d23967201240d54d1f8c322b522ffc3610bfe0542630c7d118b91ac63e887cf0f86387435c86bf0c7e1ac22acc7d10f9e1f0c70e85590d3e318268dc5670aca28ca68bc6190d0e1ae2689c1c910061ae2687c33115e1342e0e488030d7d1b3663486cd0e8d16de17985b714cd341e24c8e16979f293c66c8cb10a422c86762839707e10e0e08983828ebf0bcc347836103223a220d7c1af0ebe0f3a58ac24b179d16de1a886210b961ac2223cb211629111620d8445088e166c14085b70aa5340e25d8e229673069c0d580e3013d1ec609887b0962f12ec7124b15962e159c2ae8b14962f2c5c2b08b388e0b1904382434d89760d3267fc36b06da272a67ec6810cfa2ae267dc6870d7533e62b2855f16e921be641886e99eb39ec18d4cf389721c12677c05900b605ca3bec55f0ef933ae17c80ce99cf15745a04ce3834e1acc0b74ce180b601640b84cdd80fa00940b44bff81de2ffa66cc58114d1335e5318a57147229cc53b8c3b097e16143368e3099ab0db44dd49c186da2702668c36d137d333e2bc85130285332e2e586170bf9330e340867f143132fe47f8333144d32e62c1858114a932c61b689c6995b106c3994cab867e23d2652cc9d11ea147c52b4ca186da272264ec5270a3623c264bc5670aba28da64ac15101aa01fc17c4c9180fa01fc06a4c8f831205a2645ca031e4e27f217cc2f905f600ba644c07d00f606aa642c1d5035a03840b64c8386760cbc19c891298ff069c0d580e303c931ee5cd82d1142131de2b3855d15491e8630c87a08feb131c2bc87f498eb106c39d4c73898e1fd2029c0531d9d31c649b8e7716b131be2e586210d621bba636c64106ee17f47118bd784962f5a635c5790a7a050a632c67b0c551eae20d85610f56071c740824b0456387463280ce98d3186c31b4c2d86762e9a399c55d1d021e540e3822b0b02154439981770c8a19043008eeb049630b2633c5830a361f5a553cacd0ac22a9a583c4bf160d31961bb8c608ff30bcc3fc4c618c3217ec31f86ba8eb30b4439c8759061e0a341258083019e06b4602c37718090a2e33981c700620a2c04181aa98bf0ddc3b74c5d8c3618e262dc61b18b30b4431c4c578b8618943d681f71c3a07cc3f489810dea13c43a3418b876e062a317ce810d06186c2c1862e98a70e5c775479985721e62628c19106450d661ac8324960316045804c4f867224da625cc4b0ac215745924c4b96ea159c5914c4786fa2b5a3fcc7f9019d31162c0860a98872ddc2ae8b84988316142c08b6291d30cd419f88e8987f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc5018b230efa083413f8a6c87e303e44fa8b1b169e0db45a0866f0f562d4207cc3f101f1262e509820d1515248e3d7898a87e319bc042857504de248c5088b8106da157c0e48e8117d21d5c3ca83c70a6612b44db8c7b07e126de25d855f0aea05dc2aa84e70afa105422181a308b9248e137866f01e233fc49189359406157c0e381c90456200c6378a0e924709bc078866f04f6157c3f98919975e2a2a13dccff010a29b45c1832f15ae1a3c25682d114da083404285331232020c13d491994da02142ba86970786075c62743c3888616fc2c586a50d460f0c726426f96822d444fa836d169e02142ba82d10c3203c4529820d04de15662ac863891d30ce452944b1922a21a207cc0f911d217dc258834d0cde24642748547142124664f58b1f06da1792258c733096123a63378b3713ea0db42fb81b91681223e6938e808d631a1411a86b881f319bc07c8b4f14222dac1b68b810bcb157c0dc427b8e021edc14640f98cde1ac4155855f01f2284c4478b6c81f3157c30c827b0d0a03e213dc27b13f90aae04285750e66280c5ac8b8305a21a1430c88e914da083415586bb06ee033c12585e51aad23a65ac868514061ccc042857511d239e462348e98c320b4435d8bd705552396342868715951ac60428575166e27d45a8868506da2d042c2877f0412083406d8a528ab3186435885450ab1223e1b681b881f3161436486b902ee200c07c83608d931a142c284bf0d921ae238bc37d1d06224237bc619040918ee7418ad48bef17dc2af8561163517de5a0856b164517ce4ee86248a8f2d3c595836d17f112c65ac8cf3164512a60eb8c82888b12b403543f182a230140d3434d897612fc59b43418c2e09ea090c4b109520322042c0850242360c5c2432d8af205320dcc5850e2d04860428121172217645fa4121824202141a08121010a0d340dc855d07e239dc19f893483730d340908085065a39dc078866d0372149c472893511ee103c1b88cad12310cb61a68121010a1764222868f0cda06e4290852713e62cec525892306e22f7c33d85810262096c7758d2b06ee0cb20dcc66d067627140dc8a64888b0cec61e434d824202141a680f1067630e21f8c0851aa10d36090808501e20cec1a6851b14b10d3633689c514b2160c1f8434185e60bb46bf4121810a28242ec8a7f06e219cc09082f315d21a1c1be8b7718862d4a090c0851412176453f83710ce6310c2f94085824202141798c2d010a0bcc176812117f90ae62af8acc82430ae419d82b90242280404242b98242021417689f9151104861a08121010a0bcc15c8e77190639dc17982ed11d10ae61a6808502420bcc17689b7010a0bb46a6812105e6286c15c8521142e16041b68b688683048419d8121010a0bcc17689b70682048404282f305da286c22289c086830d041a6c33b02410d06090808505e60bb433786f71a9a32e41f889b682430d340908e77010a0bcc6418085069a048473b82f305da32fa090c121010a0bcc612812106d60d342bc85c5010a0bcc333866f041a307c3fb855d16f5048604282f305da04845364085868202144478547068202142fb863b1cee1e6619c893c8c7702142fb8b7506820bf431d866f16c612fc6208e31164a0ce46a3893c8eff186416882ab0d711c5e25f81cd160a096c1bb89b10aa917de1a6854786760d0607880850a8e0d0419f88f51cee351c66b4547810a151c0788a728a8f021407889c314922f6c3f98a74873b157c3f9435987aa048a1a0c08501e229da11ac77f09f102162a3808481f3092c3e18d56810b0d642ae808501e219bc07c851b0a4e14841a08235179e297473b88fa868326fc4de8e7711b508d62e2808501f2149c28983590aba03c433783410af2111473b84c702522f7c1b6840f078e08d412d87f7073a23b2222c5c50a3615743378c9d199e33446a383c717be1fdc51a823504b60e76157844504b10d0604280f90a420d64078836d18da294207cc3590aba0214078866f01f2271c66c83f0857319bc0dcc58107e103f62fb8e8481f303e41ac855d010a03c4337858107e226dc34785f71d8a3a14404825d073a169207cc359010a03c44f683110b8a15743378cb9164219ec66884bf01f20ddc0678151032205dc3cc811f064503e625f855d03260d04647824d02ee200c40281690c960ae40f380fd09f206e438b80f89643157459049ed86b2021407889b71383330c2ae8d6e8def146c4208a448b6f146c29089ec86b30d642a3c33b01090d661ac808501e219bc2db8a691382151c64b833f1a8e23ca2dbc35901e219bc53489c11a9a151e2a385b686b302140788a1a810b0d3404284c7176a157433a80f10cde2fb434786f718e20dac0e6825b1a5606441ac4c719512272c1b68cad081e290a5f6c34d010a39dc078828b990632fa042cbb50aba0d342bc80f10cde02141b587f71d021e542c08d2b04960a2c0bb8c8b1c46083425b8645183d0a2e337815106ee2c1414589fc84af0f1c0a140858aba19bc54489cb14c217141b68bdf04b6021470941218aba0d343378a891396289c530836d17be15fc25f82571c6204845218d4711fd2ed61a680f1176a13bc536833918e12ed61a680f10cde29b43998b590b060ce449b8bb5100607246a38c4a976b2e045f68b7c963b313c536475f8a5e16ca196c1910659) (ReplayFast.packedGroup 6 0x156633988988a931a144db4545823e1ac22a1c38b0312042c0d3816718fd041619481050cd10bbe17782f1005d0bde17a82f6894701740618094876301241d842f785ee00ba1e1c58316b10e2e2bc8e1902990e0e35f86ef16fa16045c3434d81321c8219bc13106450c3e39b868f04ff199c192427b8a422a3a13ac1d7088509be49589330b0a24b20d2c1a5072a0e846ee41a59be60e5c6ed416986fa0dec54f41218cf6239207ec1d5019103e62bd84a2814f0dec448409580b602461c58322811f15f42da401f81f2144c0428605012a007c0478a111cf2150a047c0f9012a007c048868f011e029c73c89c30a4a144c3378085067629a447d855f03ae12b474084431c3a15f407e40a79cf2303a047c01f1736021407c8513012a0244347801f0706270c5a782f319ba19bc2ba869705a2233c5448b81041a157c0e38031061e0a341258083019e0ddc1c288eb0382048200fc095012203e40b4801f014e39e42a2868f0cde19ec0d2808f0ff2157c1bb86f6834b186433d839b072218e47328606814f39e46b5401f8a261a3c179866f010a15d434b81a50a4a39e405384ad06da0cec47e8a6b03ae007a053c525067609fc3ac88f30afa075c05341a59cf2152427482f304fd05a604a82f30cde0e0c0b489f519fe24d20b4c16901f202541c180910a260bcc3378cff04f6157c48c866f0abe074c13a868f05e602142ba869705a212b43fc83770746070400fc443003e0f0a0b4c09505e609ba048c09505e619bc1c1809113860694607833b02d1024607c809507060bcc04883371ad6145c19d89be866f0cdc28b834d0abe2ecc13f8a5e869b145c19d8a54866f152413f84e88557391c35c4091812a0e0c179866f012233fc15589f50bca27f2048c095012203e213fc2d10c3215643f94091870633fc179866f012206965a78b810bca2daa048c51305e60214256838319fe19bc2ba82ab0122157c0e681d304b609d40d281d7088615f419b87bc834b157c1a68cff0a2602142ba827f05a21c9c0d281a68e4f0bcc61d81c1074604dc1bb89c0834b0694221409194a62d4459b820d0d0a16143bf401f812215f42c587bd02ee007a1c1c2f301e109fe5a889470a322db204ac0f9070602542ec80850a2615d439386d2812b0e0c2ec8d790bb20e0c07c809510ed029e25684a0812b021404a81d70aea12b4250857d04fe029c19bc177034d029e3378759066e029c51283710f791d663f987a109ae18ee40187af0e850cde33783370f7a0cc46504337865e29aa13fc0850aea27141988ad0812b0254400827e812b02142ba85130c7612b404a8801066d0256333865d05f606e4644805f1cbe0fb417c80950eb10cde61d8085066e240c19788ee866f15d44a783370885253e2ba85ff026a068c4a783378afa0cdc4e2cabd142e0db4106867b0efd253e2da85090d4a397c726463b900218ec456c33b14892006292886e8c77147c19d88ee870703e42ec8d750a26021430288ad0b8a33fc33780850aea2e2431d820d16f612ec2af87f70706356c57a463b9516289c53686190abe18ea3dec4bb0abe223a0b4ca5d0bca29a200fc15102d2007c1b047ab8d6605b23acc3d908b913ae27587fc837304d428640f981f20cec0dc47279cee075c67140f9929e06e42ec80f90cde272439389c314d228fc2b088008e4f02142ba85c502860f1c5d246d3867e21ba300c24b0c0106e607c80850daa06e2090c121078506e64e282f30bb233fc33789ed037203e44e282f313da176467f894f0cde02142ba87ab0f7a050c1e386d303ee0abc0e387270ac227ac3ac8b2c93db03e44a789c9810a18162ba8604803f007c0f547ab951629b43d58a42938b03e42ec894f138a39dc14549c5810a15d44e281a70d6605bc14549c5810a075c14549c386d632c24e0cc51019d26de3418b668f7b33fc3de494f81f214e40424601882a180246ac0bb071906e65c08b6b03722caa3dec66f0f7a08344fe8a03037315840dc484d83ae16fa3dec9eb041a290a3bec5c50bf51c9e3998a030eb22e0a2a3c41b163d115e6878a8681f303e422b82ed05e6151c43b46cf8abe15ac55245478d9e115c17982ed01f20cec393854713911c9e19d87270e7b157c50d47278fe6281a367c0f908ae0bb41798ac08a9b0aec1c645498676291a22bc0f901e2115c274854506da0cec535867b0abe13ca22bc0f901e2115c2a385430cde0db419d8a690abe20022a3c8b9072a0e7222bcc0f1ad6115c3f94545867627222a1c33b138d13a619d8a5088af152c3f486d90fc61f0c2e288d50c3218e42fd854513dd0fc630580da873b1864367854a81f303e417982ed05ba19bc1ce8cff0bee115c2748b7b09762fa41e58b2b155e2cb42e283f089d3290c54489cb109a29b2254c5330e4d115e33789f5169e294c55f8b5116820dc42e286870c320fc422b85490a861cf222bc6190cde07243aa88030a9a345a1f8c6190d0e0e0c3ec87c5100a17ec2a28d16873b021417982ed0caa19bc2ba869719fe2e241ce8b7b0abe12ec5f481cd078e096c25481a70f7a05dc2aa84e70afa10541f886a5095a116a1f8c5750d5e115c39f439d95122a2c4e5839d14d909fe4a78a4e81f303e41f8827f14222e0425d85f70a8d09fe07c85f707e219bc13f84e913d60db40e48e81100607d46378b2884ff)) (q (ReplayFast.packedGroup 6 0xfca1adc83500e216bc209848b0192009c282801c80bf144c0eb8491106a194433a86a90cee0f1c02f83f30afa0d6c27184e108a2162c24780f30db620de4568b368db719ac26c8837133e265c36d899a906f19ac33b811706de29643868a5c87e71244355864d0d4619d433b86530b6a141c7108855106e045c44f435b906a075c248859700e216bc1f980c908ce162c243848f0e8a267430d8bf7184e35dc6c08035087e0d6a4cec6750cee267459a45938b86164a248c9ef09210fce01389ec80bf1aac351805f07e60ed42da848b09c627b40644a018c9a195478249f9867621524f9ca610cea2cdc08b899e8ebb162c3ae49f193de1aac3518e210b7d24965a185271249043e33a867714a624a4087899492731484292893892771484292893a915f19dc4578a7e8e5b1aac33a867719121cb445449c98caa27224f7c64d0ca6016c02f850c8a0b14140b849ed8d5619d43548015010211841ef49c98ff202b24d5c117132d26765b08a5f03ae045c4ce49998226251a44ec3ef091e141a429c6ab01fa032407281ac906b1aac35184b303b616fa3a2c6750cee266452d81171661124633a8677113a20d408b8852879b0b341e641378cea1242082c675065204143a2813692930b7406d428986ce0a22499c5db0b5506a635681a8922b131c2bfc68f0262143211ac67f0afe398a070c685046a1af2022c04501c11b6e33d87430e1a1eb41c886da870f12fc1c348e3826205c22fec6190bf91ae62bc812284ff196c13f401188f2004234dc5811c3a1e5434d86b891bf15dc0a148bd8ce215b40e4483388f220ca41cc47903d220ce1d381b09037231c423820d10d92036101817c9017121c3b048098a721f9a3edc2e506a51dde0ab81c10ee61dda3dfc0e903c9121624283bb00391e2619a833b14291e1609881728bbf15fc2ef4629858e18a23a8c04b00c2088238ec2ef01e11c1e33784f30c7e2c3a361c67d0c421ae2358c7070d7917862f088e30a42237a2fcc9f5140a148c47345e18a4e14944f845a58c361f7431245938c360c2c3d68e1d03e622442f5837704460c9228ec229100d133e267850c89632244723862487c714fc13a43cd8b8a07dc11587db05d10eb64d585fa8753012c37b434b889e17e2171c7510aa9097e104829e8293111c2ac8149039f286c56089010976148467a41498282287430d89811006201c36c81c9073618e20a0caef065e2a1207dc26904be0212062c0df0291004e1d480430025030e23b840c817301fc15f80c8815311c41d68348812b0e9c26d83cc809f02a4027805d00b60cec04a83350652212204ac0c300ba0cd442482f3012902a6027805d00b612c441982f30651013e42c804f0152146c05c833b10a502e605c8e4310b2013c05485270a42144c67786c3103502e602780a90cb602e4289832d0f7d02e642c804f0152149c290868f066a21d473b8814815321a442c804f0a26016c02c80a91c8627b4458851d02e620aa054c04f0cb627bc289832d0281013e4f9871d101621a41b58af910b219e40278933114a159425c84f703921e22027c71d101627cc41c80c509de164c42c80b900ba013c054853d105607940e78dd8815327cc405871d018a13bc2c9804f0152017402d886910b2016445288bd01f60ddc19140fb8f3a0d2a054c0c300ba220c1c68784809f27cc405871d10d22be442c8933114a245425c8565101a19e4027831111920f8c2f385e10d721ac440188090e82192c12e862301f60b8c2d28119015124ce38e880b13e620e429e871d10d20ce44154839818a13bc2c988590cb6017c02e89c91c1e37a4452894910120974499832d107127ce38e89ee90171c7440589ef90d222c44f6c68f1229202e2c188588e3b0cec38e885910161a3c2c188528e3b017402d833b066a212419183770dd50c7e2bc871c81f703ec07a831e939312e42b2805f00ba01646f48e0f1292200c404874104ba0c6c2d183c70926104a45ec859117a03142c988b10282229441585410226370a4a4c6790d72179c46448bd8b0622c21aac68f06a921f6332865906510246061805d00b602840484859917a216445e8e7910f9216619d8858836706cc03347db9aae082412582988edb13d41338c2a89eb184427a414189de1efc4528515117904960a0812481f3026407c40d186d6252201ec0d10079117e3398afa88bb117c356845c86bb0c543ed41b18bce0d743b6412583620492306c5a30c1a1af24e2c66f039127062b087f69373086406d49b785e203c24a7c17b1535243e19f890e926b14ec3f343a386da0b441d14933839615a42d2492d80e204c429b81708dd71bac2a5492b8b0239f2231c07b0102118a085c65b0cba042a48cc82f067221b2409c33f0676204a070c0e1013d20ce2518832920330b4505428b8da60a2a2a4c67b0a9123ae25d834291cb0dec480454385f2150a467c5791911150e2bc8e190a8600ba1e1cc4107862dd2266c4cd07892266097810a85130944144480186c626e23fcc07d00fe0d823f9c7f31692159c58d47f38aca15ac59246f781021bda3d0c18903551dfe3bf8deb1b660a046f0477f8efe09e41438db08eff36b413e8dde8eb30df41bd89cc8e4f0dec1a94721856e0af40c3454796b2151c5b546f7876e00ba092c0f502491afe09186698cce03c22f2c1370651) (ReplayFast.packedGroup 6 0x1fa43d782290c4a08241248253844608b630d85ea83e314dc6bd8d1d0c6a0e5474a41ef8c4a17ac1048223049106c619d800d0cee00140a481670cea0cfc47e88ef036207940f088f501d2038c0c98565039e07bc68c8bd9181610142188d0c83df0cfc354867707360b44383825f11b5073e68e8bef18420b4403941b18d561a8c29985b51a3a15f41ca86ea82930cfc0a441678cee059619f833b11ed057644e8d86824f19343298ca881fb27bc1d98d8681eb0eac07a82d3024d003600680fd02ba0c143268655048608f46268329195e0cec18c8aca82bb193432a867714c20cd411e8329143103f600680fd027e03b4002867702ce05946bd8bef01b200d40ae8a61066a090c11e8f51198e339436f825503ba0acc2818d8704ee109a0aec005060a090c66340fd800a19dc121814902b203f4182833f14c1052633b88f1067624c2006c005048e090c11e8149001a03b46bd8ce517de331c0ac80d91eae0c1436e86df1c7e07741ae85031a6e09dc21e4149847a090c12380050caa04fc6c785371af633945f78cc701b23d5c36e8e3f06ba153469b411b8796290a07ecbcd0822331a062c67711ee0f2c476408981b2035c68c404181ea049a002c041000a136c26c808902260cec044893f0cd6250c1b589ae8113144c32686770ca603145308a7f15162a142e186830c360c2c3d68e1d03e6260404485e8818b19dc32686550a4a23dc47e88f90d22164c4374041800a19d433b80c5008103de5e587f6818b001433a815d067624a204ac9f103b20122045c7e11c3a1fa4114864d0ca61bd44c0808987c215f4283405f93ba0c2a024c6ab0d461d74064404182ba23ba002c51300e200140ba400f872601a2005c0950f3601a2003c0490cea326c5e4803500d21b7438a80a90542327c22883de800b19d433b81ef125a2ea427180fd00e2017c26d8007000a000c01a804117c62f845e6840104722fac5e8846b03623bec5fb400789b2136c28981ef0ca61934271850d025e24b407e807113de017c09f867500162f8c5f0840117d611ac04481e30176032c07180ed17722f64116800f076e04041ef8bc5087203dc0cc808b0dda1ba43788ea30dc20a4c00381f10236031420e832b17ed003e5dc8beb0d561aa433b8be708c210fc0078789022e290a044cbe10afa070409f86750cee064c04481a3178a03dc0a48be70152073c3b288af04a610d408d83031ca9052624387628113064c5dc800f0f962f9a007c0d3015210fc3bc400b89b6138c07e805f00e204fc28980690dba1b7c38a86c50016104c6a280ef0902107c25a80a9032610e46a4834b182a0334045400b80be07bc27184db027e01a436e80fd0afa24b40e086ab0cea1aa433b8401001e031c05e8467090e123c0f1838d0016068c230814880171c5404480a9069235b46bb8d3118fa002c06c82b5036e3eb2044c0511aba35646b48d2d18f2036415a81b708e9003e289805f03de138c26d813f00d2100436f82530d8a1364329864d0a1a24b43358677001e357406c808903c6064c1ec8c17034631e407b811b185a0c0c2908141135e22ba1ecc193011610e421f87611ab1022609f86750cee038c0ea8c17020231e40cc84350116022465e843904ee1d42007c51300e2017c0f784e3027e01a436e871508021b9c0f886df0d8a194c326850d025e24b44e480fd13de19d400780bb0196038c07681d5045a0a841ef843902020f6460e8c810332022a1ecc4d909b619ac33b86b508d6127c29089f7135e0d1e33b8a7f022e26b2150c0a9074a0edc1a4846b1ad908b600c804b03060922007c6dd0e2a02a436f82530cea078c0648193045a1d846b6846b06920e9400783df07fe012c660422d87b20f4401781e7045a1f2c1508715015238fc66f8347044a35dc18a82c91a61138e07e81ef0a2601c428240fd83de24b428989ef00be193433a86770ca6141c28583ef13922ea433b84db09b203f4290890081fb19dc0a088af0cd619dc4d789f7073633fc07e82d707ea34321f9c677143907be02f867703de0fcc26d84d90a4221045b2836b09a607dc18585c316cd134e33581c687e719d433b883686b71eb470e898083df19dc5b1833b14ad017e28986750cee075c02f85af07e607bc1ad88ad09210d6e0388505082507be038805f0b5e144c1f9841303ae165c09f84db17c200d403486e303de14ac282835a87e70fd41e381d70b2e19d433b83f309220d6c45644918cee27ca1f9c3c709c607bc371878f0e2a1e444fd851300e2017c2be81d7092204fc32686550cea19ac33b8653125a143409781010bfe0e245d484d309b210741f98141144e29fc4b48a3114da170c3a5452997ba0e545ec441d822e043408c806917c62f145ee8305015210745e68be717aa07ec1d444e38a26017c2be81d70b2e04fc32686550ca614ac29484d906b624b428681010bfe0cec1f9c67707e62584515836f06f63b121f9c66b0cee1f1c3fb82af06160cd42e18a2086b7193432a8677133a1d1433e835b066a0cec2c98a1886b719dc4d58a5880bf144c35586a30b6a100435585130d4616d4256805f018e01c409f835b09b62f846a983f9006a351403484770dba1c5405483491a920e940c6435b8d56144c35185b50c9a19d433b865307f2141c41b405f8a26075c24886ab0d46017c1ad85b507f2))) (q (q (ReplayFast.packedGroup 6 0x371c0a78d9c88cf057c0a58d96864f196c333832688a3170c31b872f061510fe29885b2887b0f5c46f4435878e105407c441f8a2e107625c83cb0ad60c6a20bc36d13890ffe3088267028d0fee10b8c28821f043c2b6856916910fce67c8ce716910f9e33887bc869b184c1a643d98c361c3a1e4c37d11c90ece03286310912051a1d5c4510dfd0c7618e82248407080c0c0439381da108a1c1c37f15190ace06c806681bf037c008c2b300210d3e1b58a4285470a8c19c833f14850ca635d867b07050c8629b871a852b0df41bd8a9680130df4004427b82d20dec14a837d04f50c0e5ec839917b90b4e2f085f8859f1a3c28542a3923a0cec47642a18f0e13e2030c7df171d006633a801900c10a561bd837d15290a363b987770ee9097e19d885e84ab0cec42742418676214211dc33b107907c62b382a283cb0cec42d41d9816e078a0eac4990b51073e12881ce832f01ec03f8196839f020403d807f00fa021c6d78da7083605ec44941b386c60f9a0d8c41b0ea6154a0d1c07b00fe1a9414e41858ac222ea0b3c66f0ea90576318811c82b301fc03e841682af20bc19988868293030405f808100fe1c7a093c07f00fa1772092c21901d50456097853102e1044e15d80c8821f26542b289a881eb119423083c7082a1cd2074c5990b3e399a065c48903190276133808d00830a74072809c806b19b4387400d86ea15a40e44007806a0cec0068007006a03d4020810f0196044c1828c8d072e32dc15d8cc501ba001466386ab035a039408c872d01d222cc458885308ce14fc0388b6302d62f340e1859d06423eb46648caf07f60acc666411384860102087c67501d22cda065c0e90921010601a83050606001c00680050d5619d433580cb008214dc29f8b3709222d8c0d6856501062db424c8b1f0cae27f416880fd9c4e0a3207ac035065e001c00680c5159500d6003800d0cee00d40628a6081d3193432a8e89026208ec0b540419a3a0e846534035800e04fc00680050cea19dc02080e9148a296419a80cb00e209540ba80fd0a7e00d40348a570dba296c2b284970e2a19f42e187470fc61fa43d785db045218941e482090692092411185ec81d3003406280068197328c1d08d18818b14dc2de4041800e003403881750a6e0cd433b8a190c9a195411e832506ee001452d8a8d14bd001e003833f000e0cec006800702920014020857d0189010600680410196001c00286ea81970e5c1ca8c92818b1a8c33b867511de059c355864d0d52194c2dd88f50aca032c06280e908b60fd4202850681d319dc479867511de105448d40cb8cee07dc3f4874711f1031633b867511de031418585db1419010602082cd000e001433b88fd11f21d1c3f486d918b9010619d80078cee032c47f8305000e091c074804104863312074c2431799010600680cb0cee23fc18183050cea24a408c810d0d5603d40d6800700820374355867711fe03d40d686751252043408c8829105a24fc49880050d463d4436e8eb7024a03a41e483cb036624740f3865709521fec49e8cc7189a167427e8cc881d319dc47f80f5021e0b3435581ad010619d4494810d023220a4416893f0366172407488e70cae0a540f88cc70a660452087c2cd0d5606b4041893f0cea0e942e380e911ce195c14a809307be32ea074c28d0f6e0962020c2cd010620a4416893f0cea24a433b8ca3191a090414a8bc911ce1fec06c828d03ce1ce40d982af0b8e0f2412c4007801a1aac33b80cb11fe03d40d6867512520464498800505160c4407480fd01123d4436e87151d6e01040878ca71946312427f8c9b08d60d2400383a71931043e35586a30742347468c8c5509fa16ec690859d127903f65e483a117b103a607483a108223472074c411194d032e006815902ae001465384111791003600286750cee00340d8872d04be032c0f880e914a623fc0a28159022225a407e8d7b08222faa07ec67701fa29dc24e8499021e1efc5f7410f8cee290c35586a907fa10442028bd917822f8c5f0879f08ca13f41d389cb03462fcc1678bc5030a29b207ec67703b20a2c1508533021d03a60d880cb03e2097c396800d000a0c0c18280f502260ce44a1893f0c4a07dc09380e903b2012429980fd05a503a60c986a903ca045407480e317fe10140e741278cea24a43358d7b0a66071c2b2893c822719d441581131149045649e84991239043e32686531a3a27bc07e863502ba032207ac10f0226045c46c40cb84be06c4065892d07e5032e12f8537000a00346bd8d1d0c6a361c12f89ef000a00340d880cb0e5a0cbc16980f5024e045c0ea80e911c625e2065c72d0cea19dc5298a8b0652032c0ed81d501d2038c53b89690a6e04546bd8d1d17de308424c82d100ce3cac1a743298cee2a2c43485371af634741698635024e361a07ec0c71af6347431a80fc824f0b241fd80c9091a049a169cd1d072a34da150c64d0caa0c9411f852885270e545ee40f5827e0c1412f800d0c9a195433a867717520cbc7448131047208fc07a425f836219dc5308675166e044c248893103ae2d8c2b2830506062d945b3862503ee134a08dc11b14a507c633a8677151626645a840f5979a02245e680f5189906c619d81b10cee0cd40f8825594be24b451241f1867606c400680050cee07c452c807114b619f42e187470fc6) (ReplayFast.packedGroup 6 0x2ae08380aa833b0dcc0ce431d8b2617b2158c2b106390d663428bc6869715841c343498a721812142c53d05090c6e235840c85ab15dc1ac42758a622452126c47d0695030e27880c28173017405c419f86da067a081c017020508461b187268403204c48c41dd8ae611120e8c5730951070e50d8d7081c7038c3dc40218ace0f2c2908932801b2a1c540802114e6077410881c3001a0744100400d804229cc544800d149e14841c14211804229cc544800d149e159429081dd042228fc0e589650e8e1fac12e87e90db208a433e84970c3a0f9c70b85a3138e11dc04c85e90c8a14020eeca89004229cc0068a4f0a421d1c3f1856503ba0f1c2ed8a7a840321844328ef11d4608041e38a89004229cc0068a4f0a421d1c3f486d90fc615940ee81cb12ca084451f84430b920e7c306879e84231d1c3f486d90cfa1264279839f0c790806544802114e6003452785210e8e1fa411487e30e8215943c5831b0c8a12f41a486f483bb2a240108a73001a293c29087470fd6097433e85650b5207542498a3f040217243cf8888801b0034544866d004229cc2ad85790aee25944448a3f14d2072c24c85810b4d00362f088fb15120774336802114e60034289851b0b7229742638e77176e22245418a8104ea0f62006c5e111f600845448a730a961f8c3f08e1d001a28bc12683630422110a006ca890a961f8c336802114e60b544e38085001a259216aca8900421b0433a85f9147e17fc16a41d58ace075231ac2cd0c1b124c31e45ff80423364539430f87c2088c18745ef8b0618322f6c0850b9f184c5f845b9804229cc2ae8a68835f170c2e781ae8b6319f427945298c3616620eec57d0cf600840ee84a189de163a16aca87004229cc2b3849918110a161ed812a8423008453985650ad2293c73b896483bb29ec5438a810cde29740108a731302186c2e1877b0a3a200c40288070932125c3d782d50db228fc312830b0bd618e42078043081a07a452787650aca07740e48285042100860108a888887271453d4021953201c401041ef8a7615c437c40218cf62a1c010857d1502186c4c088070db229ec31c82cd03dd0ec629d832c8343158c0bd888e804316c451f81a100420e540108a8904eb19b45438a810a522242010c5b1147e2a244318867067e0cd447d8a23034216e40eb83b104ea0d8c51782f300420e1471084a084eb16e42d88a3f15120cfc47d81a1150e19b429f844304e90ec62dc85b1147e2a240d0867b07220e5c1d884f28b7316c451f8a8903422a1c33688890b71110e24985ee80430084353886302a2033c0bb8a69191e297409887b10a6a110c64280b8876300841bd8a2f06ee2a0c1798a69019e2a2435388630a2617b447d827503ae0ec4527851714ba12cc25580b90f610ec673b814314ba06b42c283b10522376a2f6ca890a4a147c52786d514b916c625685b08bbb0e543ea45b1951216c42ee896507c62a622d8c5b11386271c5448a8705a219b42dcc3d9150116c6544866d150e16c43cf8965111217740e48a8110060f641ca88908b6329ec1e383d7149e16c42af8a688b632a2419f88fb0942075c444866d135e2a02010ca8900422a6226cc56b17c90f9e3098e17138d02d633884d880430f9c0108a3f0a7e277a010c0b5149e1b5452e8a69150e00842c28a8918ca2a0205ac1a107ce0084338853f0b72075c44480b487cf00842b88a4f0ce215d44b2855b06de02d60e386d9150e31a45404021950e124c2f685ff12ca18d444480210ab615c42b985b1149e28fc534867107ce3a0452e8e1d0c7628bc35a837715062edc17980b502a11ad64488a808c77074c139837b02f61f6c4968a228043124c01085ec87cf124c2f685ff1112068429f85b50ae2293c53486710b0a2c141f3837715060dec0bb876f145d18d62f68493094117fe0eb873e8bf3184c58645ed91f6178619f8a888bbb158c53441a18ac229a2088c3cb097204440d045c9938e0d9c1ba8a2f010a25922e3c18300c6033a2ddc2d11a5d067608b856d033916de439832f06762bd222bc5b308ae186430d833b1501115e22b897d0c420cc457645b38b662e643108b9a8b67186430d8b9681fb0dd4043856f01f914762e189810a3a1bd22cfc61912461d0a2cec14701e6166e16186308b331c9431b45978aee04a21b2c26b040d0c2617083650611060e16281828b27183c5f8455389a21f620f7c5c303dd0bae2be898085a70bac2908a0f141214544fe855305a6275a2c5c36f11790b4e2cb892d05a5154e29085650ce20df438b84b119fe153e10480ea89c7166c4c041ef900607bc40242eb93ea165c16985b713ea0cec19a89bd139e138c175823901b514ae2e1867d0c6e1f443e981ef8f5e0b540f7452990060e6c0e442cf85aa1bd2126ca5d145e0dec1264133859e1cdc09986e48a1b0db41b1894c8a1718ec68b42b3856611ac3c6450989ba02a2221c58b088611fc28443f18ae2053433384c909960fc2282c901174d140e016817d02aa0b0c3e444ff8c22099c14e44fd893218da27cc2ef01b5138e1758d8e843f087c05044d98ada04442a7449d8f8212742928527165d134e49c8924893b1f0424e8b62893f12b4722449d8f82148c59b449196aa160c5b8448f96ae2dca23ac475127a24a428a893088eb11d46b1892088eb1484438446788ce)) (q (ReplayFast.packedGroup 6 0x218604287da90b70dac52f485986d6352a42ac36b143d214e2bc875e90a314fc0eb85bc909f29c42b28a4c909b28f42b58a4c834312fc2c281a0905320a429085271205212656f852115792116526851714b520fe55c8517158920f641e85650ada269a41ecb430ad2264a41bc83712b615ac4ac48378ada15bc51948358a42145c52b474586d21d12418cab70a2e2b0a417c36b152120b629785d6867b2c0419e40fb8ffa03ec06447cf8a42146c59947938f262ada3b3c7cf0ecd20ae32086810cfa33f45558bf915c51efe33e87be905324242928ab4892312442c089568ecf1d9c4c84827866a0cec510482597762932411cadb0a422ae240ec33515b5205639280f110270f6c1e982ee90231b4c406c0711cee14f418f84cb0279201e68d8a490ad628e2400c0eb043a1c723fdcadd0aca2aea3f7c66705e206e23f3c36d06c627323edc36b06da20023eac33f066a240c2b688d68f9f15b42b589888f9715bc43f47c18f822a842b7896e8f8315b42b5896c8f7f19fc3408ac48f7b0cd4555475b866a1d6a3dcc56f0ac62a923dbc36306da279a3d8cab30ac22a823cdc33b14311e661b1836d13c51e4e2af8ace8f230cec60c478f808a06b224bc49712b615a452443598ace3a0c1ac478d85e631ba3c3c93b168e149c49347859482003420d8a6a8f0718dc49a477b8176031c25a45938676164a3bcc52f1a691dde05e81e28eeb0dec582461f88362ec2070c4b90b061594070861f023e1e723b9c33b187d1dbe19d8a5a8ecf15bc58c433d96b62dba137c26f067a01d23b2c809025614bc2c7476386da27821eec577029a15dc31b83dd028514361b7850c8a3f1d8c477851f14891d8e28b852511e1125e2b684968ec3075c0ba41238af2199c17b83db02451d76299807103ae1e1205ac4b901691d5619d8a588ea70cec4b04751867629f23a7c33b14f117d6176821f0b1206242fa435386d20e04495858102f60d4c40143f18a760fc22d1c52d0b451d361b389c48e9716043c9474582f6158c3a243cd8c320f323a2ce810e9a30ba39fc57503ae069c058816e8e73382c6fb8de51bc620e46fd46098cce182239bc2d705b20322397c0bb03c51cb62bc814d099618d636b81aa8bf718d43cf42358aba08d209ec13d02e1013e02785fa8b73013c2dc43f1809e0fc227cc04f09f104ce02781328753013c1d44113809e044a024c04f0091025602780948e4f013c4bd4723809e33aa38ec04f0e39150e02785428def013c37b438b809e0e2a177c04f05dd0bde02782f68e3f013c4c3460b809e182a17cc04f05f11c3e0278c9483d7013c0f544fb809e13ea059c04f0165032602780c88e13013c710402f809e00ba31bc04f1c3117d601d84f48be7170c34485f283ab0e840ea40218ad60f2c010863f0c821c8c18545ab89b216aa251c61301320a721e6c6d9079a18e219bc377066d107620d85f486ab0cec006403b809e00ea191c98f152610720d9c0db02d7199c3f340918c2e316202ec0990c260a7a02dc7090f0501662b6871e809f016c02c809100ba0cd419d804f10920c8c43a81b3106204940b58171107e075c29b836d10b21c3c3e643238a7a33820d9c09119c2064c048805b00b214fc721816a809f0244191853f009e1764251405d81220174027853f19c10176469809100b60164191853d0a7e229442c86710e4e159402e816b0bb207040d9889480bb017402c82cd05a2092410c884486473384048c05d00b618dc191837706aa0cfc19c88690122082446488c30962234a1aac63710560cec40883550122207410488251046315c41347098b861c22393c05d00b60ddc191837d11051c9633486b88c6f18dc19a833f102918de44183331055173630b8636835f17340d7471f8a2e1e2a195c2670b12035433282f3065613d238dc66f135d1c3e33f868110f11c36079814705862032083c2c1020d1bfe2bc81428877185c21d86368bf701f40644075997217ec531405380ea014a37cc66f0ce22d2a378c5390ddb15c40a14475893a11d2374cb8517262e4439d8b76893f184c24f44e18ad6145c2d8445988b21382372c3ff091213d2235c8ab0dca258c30d87c701a2099c33280cf06ee25844b1846b0c720b3404686e7841212c2235c37708d61f3a372c7c701a20ffc27a84890c2a258c4558961073618e43e887af0c4a082471c808c8dc70dac1b78958870f0cec1c346db928e0ce454546bd9c362e345b6851516a11ad6117824889bf18442e98265030d0ebe13383ae807f0c6c26f803e8bf7161452b443b887617ea353cbab0ada15ac4c646499412284c2588a0e8a33192428c89130a2e241228cc5190a4a2b2a324c9031562147c55f440d8d5a1a94426400f881a00e4007463b80e2104a30ec53d0879183613285d3040d1816289816e8bff1a0c2c086bc8bdb19bc38643538e9e1e5c1a986491c45178624c863c864304c4190429780f60a5a0cac195107512f63f784bc85c715b40bd84bb05c61f6a2e4cbc312a903fe1bd80fe8b73084c10d802e8b47131c3044593867e23ba25eca310672245a254c79914ed125e2b2895e88d738743774445971a148c5a844438ece110c19f896888870ce43b343e7867628ea1ecc78917410e7e7b08510870f0cfc47e4383914229f2101c165127e0ce453f41078cba195433086670405) (q (ReplayFast.packedGroup 6 0xd041448ac71cee2aec0108ae4851312642b3867f0a361a4c3f487eb0db2097431e83a10b51069e0188876808f0e5431c403180620cd41a0804705120d243c980310512011c1a081a7066a0d2443483518a6a0d44022801f0e7d0d460d98378834f0d0419a8031008e0a241a4886906820cd4018804705120d243c9828900620d0433d81a68693156c34c866d0a76050c1e381ad10ce1d0c157861d0f7106b636a834903590a26023833506820a241a8873d17510de636787b086a339dc2e4856f081e1e22144c04700620cd41a08289175215b430485c885132044048c5c90ac6286a023c047066a19b40488ae30b961884302837906a2092c1bb87fd05290246023809110fd0846336855309e5025e4b78a8f156605ec108409180620d040488047066a165c018833506820494022887a8123011c14483350cda19ec0488ac3156e20c425c869315c61f8c2e5864b05ba03c2048c43b008e19ec1448031066a0d0433686d309e607240e385ed1a721f4411582090142025c32285170121025e25683c70a2615cc309849f01b6118c22d809705de0eec31d46d380620cd41a0859788ae165a21dc0470cf60a2419a843b106213cc302c36d024a274a21dc335008e19ec1448031068219b42e2860509e607240e385ed0fa208ac3698aa1107e10ec55e46d38a2e0f2c5514645866a1912302c1a70b2f049443d41a783ae15d407581a704121acc3028d6688af06cc00f87e6808f35fc2e28289175200c419a83410cda1b4c3c487270a6a011c2f681c9078e1eec2568071104e104c33e8457177d011e01885731afe0cd444985970c26026402385b68e4f1e6c33f851709e6182444946d39afe0f2c2db886514350a260188341051213ae3348934851335fc19a83410062204444985ed078e1b4a0e6c4130c26121422d4031839a00c419a83410c3a0ae20e6c1cd051213ac19a825b0cda07243f1887f105519164e78a8f04a22252275c12503990a26322803084b7221c43d41cd851214145d481cd05121eac018833504b61f8c3a388268947146c279428980620cd428284a30a360a22251cd7f00620cd41a084a30bda13cc1e3867f09d61e6a251c031066a096c3f186930cfe0a26207879a84b71f0c3d788550e4e17143a18701078e08242518892839b1f3433e882680630cd40188c77154d00c612d866d066a00c414487f70fca0734411882b866a1f6c3a38ae29047096c19a81cd0cda00c414481c70db208ac2e28d390bda082406d82dd04661a443ec84d11046212421d8aa0846720ac27941cd8cda0cd412d8031051207341198e75024a21fc4ba8ad91552274c54b819f02f62b3a43fc54f1a710a261448e7510fd0a261b7897312da25d4010896e8063096c19a866d1142071c01880f101d6176416e82091a722a5c09289d303360e5414448a1866a096c0928887810a1f9a3edcbd3156d096e3ed83350cda221c44981cd04b60d0419d85050f1235fc2f683c70a7a286c20d8e130bae2862443c8110fb714143c48d7f00422ea2322c61d06810d0e18586450685140625c8500853b01fc03d829c873b0f1c1ce45978fb6007c42c44eb8a62131c2cb4047895a03d2022c53503ae15d426281a7008a05b405880a1008e027c05d88d509d5220e24983e290cb186420e476386c61d8a3d5c5050a422ea20d9c1d70cad06b62b8853b119e075c0d681a7036601143d5483596de158c4d2480992b215844ae46ed906a291428d8a488da714ec3764217890a104a0d9c6f11012085c0d946098aea075c29f8ce2873b082402e4341910e0cd419f890b067e0cd41ce83410a32205c28986d31002006c48687ef0c42036c10487010f5a38740fa86ef18de0f221a0c335067e0e74289890b0682228446b836f0c12168c1e388830bd9182646b836f10ca17b41e385d686830cd419f890b114a235c1b78883066a0cfc369890d073a241428d89090a260d042f688dd078e18244dc48a5873a144c450c8750da51d6e1b5836d11b50d061a0875a913f0f2c20e489d91de148447a45fb8f3e1bdc1a6439d866a0e74487405d8bf60172449c36f06d625521cec33511261b4c2a585d90fc238741ce8a9d15da0dec5ce4895957a332c55c4893824a1b4a2ffcab5157217fc559488f86c60db44ec47ef8cba1fbc1f682ee910f0cd4487409195922b1404889d09107158c48347b98f7225b44e0897090ff0dbc1b1896a90f70dbc1b6894a838b071443d48618c6e098c3b8472790c203422fac1270be91be629d87608043148401042358a3608d21abc66d0df1041e1ab810685ab132416a46fd80ae1bf2280c5650a011c8e34b8726822701ec0894509807214220d8c56103610276308809c812b14cc04a401380f2004a0a0c8270281067e2b4819e8c03324439144a38946180407c487b90f6257a1bac563146d0d9e43f837506ce25fa43fc9e506d2254243cc36d06c6276a43ac669065921ce1b6836313c91d6614f8759053921c6251805d0eb30b5c0c042db816e02fc16d439d91720e74168875890df15742b489a090d321a42b6855f12e121a6559856312dd0f56467880107aa1c92433c9750ac62b3a305c60b01d50ae6606856505711a0634084f290530cd44144815919e2052404c3db0c6e2022432c335067e235c2b489088d0319fc340833f1209218e1b5836d1379) (ReplayFast.packedGroup 6 0x1044447414b86ae052a004c29502d2057c004867b0b56223a0b5c53701e212240b5819b03b71dec318419b810220041db85a901d505ae77d8097010220041db87250a8219740408801078200ac09a8510829b01bc0ed8172821f0db41b78952816b0b4407e40978bb2025a055cb4916a2126458d404180820a6204bc125016a02ac04b810f09d600c428683570b6605a40ca816a821f043c1bc871301d61c7410a85d1029906561a08b410ac6265204bc0b5012e0a5405584eb0ece14341ab8e811c3a06545848b93014e2e3a0cac33515c622445734097816a02ac2758195012d0666018866f0b6605a40b5ce811c3a1bbc0b541958f820cd43534097816a02ac275850d01d6082433781d304e61fdc1578e550c12189431f86470fbe13cc04b84d10796065439487bd0fbd065633d87df0d162aba004c66f0fee0abc0b4800902be19ec2e182110f45057e1bd837d151d043e10e80ea815702ac28680eb04120d5c0af8031021e05a407f87f7055e1c04171415f82be03ac10e821506f2053433280f082d700c42d98ad515dd03fe5848ae917220b9407f415f81d602ac104815f0a1a0d5c1b389850fee0abc72a86250fbd057e055850d02be05ac19a87da82d72614119415f815603ac0af8985041214340b583571d0238743fb82af0c4a2074290855282d72614383415f8156261407582090a1a0a541ab87f7055e1894004414d8c1e109416180f2812f0cd404b41118e562e4207fcb0903362822055c50d071202d407580f105e203fc0b481110c160b540518c1b0156053429883d3074105361e1858f1a7637546df8db50332267c58289a2822307640ca40ff816a00c429e80f10cca197433086670cee05341d086ad07e21c3205ac5d9024a03ac05a83c9041203fc4a38943096224fa07fc33507a902d605a815f066621a205ac15f01d6082414680ff06ae143408880310392200c1d1816b0242181c5b589b3016a2d3a1d1c3330a3105ae5b68b51016a26d20a5c121040904460af816b071203ac1468209043a03fc1ab850d048a052c0e082690136053c289840508ce30cc324811103921d5c1d140ff8a1a03fc14a816909a61c1c2b1856d16f1134e1be8518851b057c075821d04120e240b58533051a134c122814e82a700c403285b31c16054c6e644d386ae143414a8169001218940fb87d5038d128e4a28917128e1a344734467895a183c722414b87ca052a146c0f1015a040c3f7813882d703ac10c815f048a08e42ec820907120a341e483d50c0a119c07882f1026a05ac18c44678a6a12c42698942851b0784078828d05e204d2208c3cb093237d20b5c3570a1a07842898541094615f40b583c90dd6250c489810f0e2e251a0b5c38902960cfc0b4415f82be14e40b541a58b8618220afc0eb048a069407882ed02be204c1d041a581e20bb40d28813080e057a0d2c0eb04320bb429782f10272199c0f086bf0eca156c28683890a261044121828d0349057e1c4815e87cb040c09a43d592222434258890a86a71a541f2416b82d603c20a7c3531b96053c6cf435382a6058c6ca41a58d020f540d2415f815a03040f0859102be052c233837b0e0622320afc817104220644078353103d052e2f6815f029636522f6cdc5029e366a177c2ed05de140c2f646098cde2c3a302c93f066a242a2ffc7010c4a2e5a088ca130222251a2f6c66508560bba2e5c17d06d104465968b51136a2e4c0888b6c8b7b14cc3f745a9848a104a294c6830a5110ae215842482131744084452392862d342918b86888b11144a3459787962d422a9c5ff168624ac59e45358f0e251a285ca1317362c4c5c68af50e562d42251c65d0cce0e7a247c60f06d1115e32e86670b22144221dcae1171a2e2c2858b8486cf26b45bb8b090e8a2ba2171caf306ce25041714269936e04d20d4c6d70351013e134804e87e30d4404083b70e390f564988585126d0e86334812a86f30204215871c86d30ecc0c342c3858605f208ec187023a020401d431986d20c6418a8dca86d3189c6f242e393662d3c58882e3170106861b481a086eb1b7471f835c86a3012c075428996ae0a221a4c6650789094612889f4868315b42af89a285132d842c2848e818f031c1c7425b81de12d20e6c8ed0ac223ca0d6c071095a07320d3c8090ade0dd20cfc19f12ba157c4ad419f8ada158c5234031866a00c40228977033e158c569419f80620cd40d38ae5033e19ec022897706de22041a0866d07e22aec57586cb0fee0abc31287a304122524108419f833e0cd4018804512ee2b742b4836f0682187455d85210b622baa0cfc031066a2ab4022897715ba15a41b783410cda2b940108abb034e04944ea81ad098e14c40958ad3078e074c72a826d0412067c050894e835b0cd4018804515ba25dc2b4836f158e1efc2514045808a00c419a825b06822b9414481a7035a06cc55d8351003e2b1c54d851715e20dec5468aea85130cd40188ae5008a096c1a081d708ae30cc28985bc808b0d04144825b034e0494022428984b618241a0425b866a00c456e834105122b1c73b8abb0a421fec57281a7024a096c2a78706851300c419a8289155a0d041a48d470ff50d2619a803115ba146c33f86930fc60a245568ae5034e0d244ea80850e9a2a6a1a4c61301320f542808aba85130cd40188af115ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec61985130ae219ec3b985c3135e0f1c094865b0cc6199c1c38253020905260c68197029204ee336859302761dca0a4c2c30cce1994619851305660524098857f176e0534245857d01923b14118833685870acc6c789ff0b290ace19d866d0392200c1528a4d14a2029c51442a58cda1fdc739813b083e296a04ec2f3013a162400b80ae831b000c01882a501a206343e342a580060a9428283d900422ea43c8828b0a7a0aca152c33b00060f643e5800305160a9429d82b38b6e209c33681c90fa21eec2e189af18d21bd41e3849307c218ea152c00307b22ea40cb82a485430cec15042a5800619b409d882685430cd450c429590061f442718c68851b186c295428980e2000c1248a3d0446170c1164283930213c437a427b8afa0d6a134c2c50491038634280e084a3131c3bc405f8cde017a122c00307d106d633785f280a706d402941b18d0a17ba089c0e50225068e1128a40826f12fc0d840838d2a184409b81a30bc2159c27e8499059a185414f84df0106024c2248637078e1ae20c6c09d002e006c0c68665015e16220c6c3ff0dca063211fc5c318d2263c24c8a48846718441338368844b29d40108a50843b28f41e58a4c84330cec65542178676293210ac4f30676201a08fc11f02a505f60be83950c0d069e19d81a6842326ec5208c5b1479076e117836483531a4c3f187e10f8638740d48c32839f19b40e487e30e0a1a4a0dcc36b115506a644487c70f1a20ba0cdc33b0a3d066633f867d0edd065e19d883682fb186401a416f898e14c434781311a6905b6336867b040905ae135854282c710044b3415f8eee05ba0abc4910c360a220a9c67f0541038e25280e302d9053e5938b7708362e420a5c14b134615844c6414b8ade158c5914145898639a209ec7090b7d04460888b2482770f2c4d74139897e1ca209ac01b086504965ae8b44823b2dac5c58515169d044628a8b1e821321bc41a40ff96920f2c59240f985a62812078cb651696188c5c240eb8b2e2cb206fcb67169a14545c340db91a220ec44b88471136073c45d40d986de0d8c4c140bd8afa1b0a055c4b1072a1692054c61b1a65027e2e1809785d207dc3f480970d25000e73c8002812f19f433f833f125d01862e185ea808b085c22d403f80ba00ae1e387a2804f0e34067400988de395c69f40038bb2000c04b8009008a009c400870b02ad009e001809710a200b4004812502aa025c0228169071201942d98dc10056009c2518139028a3732013c0970012011400181690712019400d8027005a16f429989b902aa128c1348152801300240784023858e0922004c0970cca0524400801b000615d4075821905e20bbc36b8b388007176404b80030012200403f80150046233c64486ad0ab615ec0cb811d008a005403f83890b6605a41ef88c706ae37e46f687df01521a0c1e5888f0409002600483d1013e002404b802d00061f24030804507121c9407c86c10b66350c3d480ab07da00fa055c1210d76200c3d7854f0bfd00fe3e485b31bfe140c6f68df90e4a03e4277803f01be03c201fc44d08a60fcc1948e091b6e200c01f8283138902a65a7825115f9027e04b800300121f24022816880c308644384009812e00241da8725077e0444001838907fa0fe4030804502d216cc6fc8e091c1602ac26d8dc080c3006c015802d013d002605e8097001201140018389102a05a42d98dff1c0601841e38409080a10046d18e0b1c1203640b180ab1eb61b7438a80a90a2a13c421d4061808a16cc0b483570fe60e2406f8df91372036c030850b0dce03fa06fc667069102f61db809700121c9420a8125008a05a41ab87f30a1603fc0cc876310e61cec3994009803600ac0168003012e1744004809f81e60424356861102fa02ec04f4009824a025c1db80030e4a111c1c48135017a03c4075807105ba090c11c85a90a2614dc004858f02760f0c6fe8de71be638346d080df1c0d04ee33d854b09e61f8c3cc887909b2223a05ec097000604d41db8725088e006c0138389017a16a420980db047e0b743f7847500121ce209ac42d0ba200ac016824d0ef612d42e580ef035102f60788097076e1c942a0842d005604d422b4003812e000c088813b0af6322440083b5017a019209dc003091a04ec40080bf0c6104ee0328003077e006c015809702221234052859d0d5a184404fc09f0c69044604083bb100103e65848ae914122d2c0888b84817b183c2bd846301f220042e885030855000e04b80030af619dc360835300c9029605d80bd0c61000e00180a501e2199c32e80eb05e2091409e8efb0a0d029607886650cce052c2028065078a05244004003824a052c032800300da102412280db0cce19941e281490e39000e04b815f10ea0d5c0a5861502d60f1c052835107be0ee420083a501d608241218239000611d413d81b90cf220a43f984450a4608142588798800708241c4819b1bf638047028d9f1be23794152800309de04ec18c814f07a9000e05482b30ed2000c3f883e5063208920cdc29502d22e8c186416b8826120c0ed415f82d6057c400416b817e0304318415f8296025c03285d1102a150420284cc829703ac0408801076e12240a581db0b51052e04b80f105ba04940408801076e1c94289816b076e122430a83890c621dec223800902961edc3cc88790ec6) (ReplayFast.packedGroup 6 0x6c025801d0b5100b6110803b005a07ec052862c81071e4469c835480bb351c074403f83920cec618402b8802118a004c02b020a0024001803f0c2602644968593070e1dcc02e8219095a127c72681ed078e105439a835480bb159429087470fc61fa43d785db0db20e74312403f800600fc3ae8593070e1dcc151856b029900fe001892d010500ae0828009000600ac0cc8593070e1dcc0cd85ab0d26170c04b82a30fc61fa410487af0db200fa015c071020a00240018091005606843b08199009a1a4c3f187e90f5e1b6419d884f024618943d1856504120f1c02e8a748057024434c800303320414004817d0676213401586930fc61fa43d782290db218943d18209035215ac52082890c361cc20d4ca3314a21104366402b8a7e01c400181290352124c1f1857d1302147440183e10f5e00ac20941a98e1601c41468c6505ae15f438483e283471eec401828282fb013410a409180e20414048853f0ec105e6528814d149905b60948845029b186c0a6813387360e4431c8e6511210246001833b03320414004866f009a1a4c3f187e90fca1ebc36c80910c26026409185db078e1fdc099885b0a0229d2099c79f09260e6c31e412394a22934312839d0f4502460cc804d0d261fac12e87e11c3a1fa436c87e30e82068c04881230b5628d459f8a3c8247068c51981d502d904160918009000624b42c98443070e1dcc2b6861b06de0412094c33b02f1048e0018199001204cc11e82390246164c221819b0ada30cc0d4808d0f8d048e0018009024604a409982230ae6066429f81ad078e06f40be81990cde0cec42285c30f4626bc3d681b903e608b2099c003001204cc2c98443070e1dcc0cd856d151a065e1c88c32826700240918129095a15cc00181990a7e01c40d683c707a204cc1248197037b1a4c3f187af0f4620bc0be84f2832f0b34001817d0cde0cec42287a3135e1ebc63081b8826704cc096817082fb0cec0cf41338c26084c1d485b900f63932094c0030332002402686930fc2387409483870ee6086459f81bc8253000c004804d03321a4c3f187af025208240be8071035204cc11e808d032d04ce104800302fa092416b813305e61624119810110f9065e099817d8676125a099c7c7009a13ca094c625105e20f438341238012027e00181970026082404f80130412097a04fc6091caa170c19d821c8107164c15180210431013619d86ec8013027c00481a10879002604f8009009901b603f8296809b03a400188cf070e1dcc15185c30cfa086424c804d0a2614bc34980970fc61fa410482ad0db2020c2e68354809b01342bc800307160bd411782130c1a0d5430b806d08a205f4091406d8cb619640948207078e092c57f404d8126086c03683db0099048e01482f5045e1792074c57900e231ac29e831f07b60f4c3318667099632241c585b9045e081c12488610de6089204fc003013e103c0cc8577001219d433786c10bf21f1c30e83870ee609bc30d87d71a2603a410c409f8006004c11c821b04260824004809f0a5e131c0918201070e1dcc099827b0c49048e13a83211b1e0fb40ec82f6813f000c0098209024608fc289809f0ee50a9619d8ca4847f14f4091c01304120024001812304be004c10487911caa0f1c09541238996132411f40098a72000c004829504020e1c3b986f1078e10241ed83d302460e2c11782130492183416683550c2e1f743d1429580e21be2004c00904a314e421e400984a215c40018013034e0824109821b0ebe002412fc1b9105e0e44258400984120024129c3c71ca9002629c86750b4216a432d865f0cce132c004425188021bc211fc0030026069c10485b902b21f1c30485c304bd01ae2ba81d700d5089629e872c83db1c4c1a684290cae13ec39b82610535076e5ed8d4d149104963e78124837b152c3f486d904521f8c3d7867b0b8618943d18c69151a186c2f585e906ba1bec18d41a1880a2c2a0c6c89d0a4a149c524417d878e1fd20b6c1a30bc228ca048ca571492107c51c403580060cd4048866f0b6e050430d833b0069027604e8728806b00c433d816d006a0812013c267004d05e6528851714bd05b61b7846a8027000c0098179002605b41b7836b12c105e619d8c1282db0cec33681c910061d3c53e861b006a2242009c18d002605b421b86e282db063421b801306d60dbc23588890722257420d8bad105d04de2c281368027004c21b818c8027069c009833b147a29040a6c61b020b05b401ac3950069027617f86088027027400980030f21004e0c68437013a063419d81051866004c28d8a5b0a3619b40e4829514bd004e348833b062219b44af8a711d021e543fb82af14ae215c2e189af0c4a298c03a81a1097e38bc2aa87d902f207b40de8012829319fc2794105813a063408281310d1e094433687f7055e07243e8809d18660cec412823f044904ee35a802e820b063421b809d0cda07243d2833f067608640e288f30ffe12641c3409d831a10dc0d3809d0cda0724401867b067600344be817d0f0a059a04ec1a70cda1fdc157818d013a0524179810506761bc41e383db135e0c2c42f85c103b61e0a04ec18d032e052404e866d067604ec49682a5137a29340548a508293069c0a481050cda063419d81ef0de20f1c4d78a5b12c628b40d08a66820b063434a866d0392)) (q (ReplayFast.packedGroup 6 0x156c0c2881b078e06b444d405d8d12000c4368295117620ec25f85630139008600d80091196000c4368159112e01f445a88bf05c222ec344855d0271006e02e8021000600244fb81d706420024001802100ba025c04789f70aea006c0488cff0a7e020c1e383cb035a0d3a010c0750006006c02e8071125a008429f8009013602f433780df010a071c74080eb0db23874023409b8a7e156c2af8b7d0bee06b41e380e1032901d6001801b00ba01c44968021001219bc5a68b5114a6228c4538b370a92186c04f86250f46083c10583c700ea027404d80a51a26081426084c3093612542c3837f0da101d629f855b035a17da010c00901d2008403a80448043028c06f80210cde0f2c07580a913d503a6051856d0abe17dc02283c716fa1e8c3d787d101c2254c62d89b481c3020c5c140a3969a2d4452980a313e9037e3ef8084817b15cc0d683c7010902ae3d781a2810b19bc4d78a850cde39543fb8305055e39cc1a1406f85e613b202ec92d001201bc04280ab078e01740018cff13ee1e7c04b84930a92186c1c885988157000c047409b8c361c42042c92d0036000c004809b0156021453b8b8716c612e434483f3013b170c04e4085813602142b2866f010d02162b280090cde2d9c06f8084815700243378b49166e2d341f9862e814b170c34486090086082c17f872909820512051c20d0155027e3d687af1c3a1f44023409b80122e345a88b6d0d7a15943378084810f1a0c30d81c70bba0812023c61b008d0216342858318a62e7a037c01b0006002403780970f461ed4127892d01221a641b580850f162982037c0030036021c49680090e3601ba043c00907e5017600d80030012021c08d836b0036002404387df01d601c4496800901fe1fcc04d83cb0222017204dc0090cde2c6c59b861b06b1021e0048003010e023c04b87a30f5e1f441b5839b14ee1784521409786d62a12048c36b14a5023e1b58a8a810f006c001892d00121fcc38d80090fe601be06f806e808f011c448408594ee2104529406f8cde071c3fb81f71ce61e8c5a6834515090176337805d079612640f88b37072e06c202ecb1b163e03841cb8b9e803b0294213401b8036007401fc53b0ae224d40a184cb09920f6c2dc803f0f050076004801b0c3a14ec2b88143078e00740018cff0296008200ec01d0059006e037801b0a7a01c40b88175025a1cbc3bb839303c603bc02e83d307b616e409d403f845e218401f406f8c3a002400d8c1b00dd01d61e3802080df01c429e800301a205d40b8872f0eee108c0778021078e017609583bd082500863378021135e283a00dc05d1a8e006a01fc22f0ee23ac413f40218cde2fec4d78a84803739dc00180090cde006c67f8a03140a27f46258b051d020ddc1bd879513d23c9c17989b0803700240018cff1896271400d87d1151629dc6838a42803715e429e806e8013002400d800304010026004801b002a00940018221004200fc12080750a2e24b44fc407584760054012822100f601fc16d853f0efd00fe3858013081e1c2c009807107ae0112010c0030036079401f82410a42006c001803f00120084068892d03ca09042b2814913f1008600d800303ca00fc120802100ea095203ec1310d1e030405f807f00fa10642c883270aad01d62bd8c88807f006c0f28009002a009411088cf002600fc3f180850a3601d2042c6930cfe01d620789f8807f0024068866f007d01be12b8bfa8037000c00d806f0b2601d41c3814d0ee501d619f833b0abe23ca037c0750012006c19f875b00de19bc37883c7135e1dca03ac33b00360cfc03786f107ae0732037c01b043201d4221856903c20024068806f0d1e0cec0e2808506760cfc46d84430cea131c20780130546028c0438c03048a0f6c416407580360864004833b067e1d6c479855d00ea02160c685b10ee501d6429806f80360a9410c854b0fc6002419d833f11b6105c2ae88f2803724b400d404b83de05ba00dc00300350116256853f0ae6011420986a5081a12140ee85b508ba04d404d401b867601c4025801b001201bc2b9853f095a01d4094884502da170c04287af0f460f1c26b8045137a1a9404785ba810b186c3e881a318b226fa03ac009095a14fc2b9833b0a961f8c3f487e10f5e1d0436c8e1d00ea0214006858b0e021d0c1e380450d4a10342da80bd0ed50216256853f0ae6183c02283c70f461ecc53340758676085c4de8c5b09d101be025800900de013419d886314923534619406f809a0cec03a8bdb032e1baa025c61d0035007629d81d707621be41ee86ff0cc601bc39f84c50756007c13584248037000c00d809f0036002400e804b067605b2025c54b0fc60cec0bc8c3309b2335200ec01b003a002419d884d0b86012c094861b0106135c4de8a450b76316427882cf0fa5020e30d87a308a21eb42498e1d05d60f8a025c84d0a961f8c3f487af0db21e8c0d4856b0421007600181990012013419d817d10c616ac66a401b803613ac00d8009005a034400e402d8ae2075c3c786f8803b004c10486f1034e094a00dce7900120074104801a803b004c2bc8c6b063e348c1e983db0cc6199c26586370dae08bc103816b0109006e038853d001208e40b881750206006c635831f078e09fc18683770f5a387419481571d09006e00480d10eee078c04180ef005a) (ReplayFast.packedGroup 6 0x19ec25b811d02a613dc09484791e4e08d402985e2805f01fc04080bf01820572014c0a5025a29fa000c001012d005e01a80a4800320b426382851cee103c00483d300021d7c2b88017005e00a444587770b2100be0978101005e1bdc03e80ac805314bc000861107a6103c72586c70196143c1f782610c6203ca00bc6110ba60994065400180020f4c2638285002e009427c8e770002103c1e3803e802f131c49a843f000200a41e984c7050a39dc297840f0d5a010409d812f0096057c00b404b8d5a1d640c080bb08b1005e097829d098e0a1473b840f0a5e1c3c0718737053d000601483d3078e131c1428e77081e002433a8209018e0004387860105f204040fd81410f06005c33c803100960fd4363404b81c215f42d9804b0b860aac12c40018012000406383d3098e0a142978675020e07fc017812f01ba05c2083ce77020e04bc470810a820f002406383d30b71031e1e3840f0062046444d88c711761074468402987a600a426382851cee103c004875f0d5a0a7402084e5020e0b041c78263113200ba014c3d3098e0a1473b80090812050c36a85910182031c08a8028828714bc1fa84c70d8e141c32e812f07a6131c1428e7700120e240a0c7f9005300a40174001881e002434b86950d4231cc0c5800082771d7c41686ad07b60a7401740cb830e032c0a340dd87ee101c2674029815e07f200bc029002e17543914083943e045c4ba403f88be004c070814b13ee020c38d8e8103ea00fa029c0dd00a504e62ae85811a1504d61c08cfa81e300242e44033806603c2069c0d302fd04ce0048826826300243c4412d801222da095c55f11d504a600481c281f7049c07d41258d3a0d2a091c0090a09047e0018104823b054c18b86ea82370c240048a9e809b01344eb40ab8796170c3d180ab06450466465862111a104460548a26821b1abc32a80ce809b013457440218c3215ec3098020821304fc04bc003012d041600485b680ef035c03b803706bd040e092811c81eb002455a832f00062922078c421019a10ba010c5c5013203d4249802081df00240018ba881d703ac004832f057103ae00181da81d3002430140e18012000c0a04027804e13b416485f481bf0194163806306d102f60048ba8816b00241ec40a992f2045c55f40a5801235fa051c0090542247c530409f8902032204ecb2913022cb203cc4bf0b0a11a202bc05700f211c4778407b80f60204230409b801200d204bc009051502460048030810f00240a0407d8b1219941ff40758ce60dcc0e340598ac2187a026c20d0006289a000c3890001006e24186308013000c00d800910ba0cec463404b829e1ba200dc0030012006c4968202808b0d8c1b58a30807f2e440a78718803700240258059007e01d40488383009a025c30d801b07ce138428b87d706de1b342be88830ea5006e0048383012e01d422f8b2714fe15ac00d403f80b2012c01f804480eb35f45a54059809a00241c18091010e025c30d8c6700ea2e12026c04b008a002402685730a7e02440d683c707ae06cc03e87531afa016428b88cc80fb117c53f89ad13ee2d2c08b856d0f010136025809b1a8e002421c809700120244344808707062cfc40188050fca01f4026869280fb1d04344845f14fe23144608b4b01e2159428a84b900f9026e0258009021218740488097010e1a2404d8753009a0dbc279409b94fe26b45a581170396145431187410f4a177c5bb4085897202142c1811e812f1d3c5c7409389061672048c75516c9021e5378b8480eb2d7c5938b65171e12642c1862a809700241014045808a24b40434045808a021c038804b0a7e1d8403a800907ce004c104800900ea1d4c73f87510cda02d2022c08700e2012c29f8075001212b43a8875510b201141eb80911afa1d4c28b84b90e9e075c1f181730afa186c2a2404580e20112048c3c707ae35f428b856d039d021e03a800902c9020e5cc8b83165a187c5cd40758012020c03a8a7f169600245c78b930012006c2af8b768107012c041800914fe0a545814083801229fc4d6808308be2e4c00d8b8e8107158c5bb404b8096020c0048a6e810b19ec2c1879d0f4d012e041800910b219ec3e6804b067629f452c884314f1020e0048b85001229fc041892d00122c0a041c00908be29fc5048b9316ca0dc462180090c5e2e3a025c00902ca012c6be407d821a0464180878b035e192a03ac6710ce6292a02ecd47005900862cf84350759006e1b580868013000c00d82010012000c00d802113ee33fc1b184bd00c20174004800300361b6c04b86170265018617984ed0b120e14119803b8ba2062401d85b9012613fa023c17b046d008600480030036011c01080090006006c36d866f00ea2c742af808680bf1a142c2855f1a25011e023805f0b460f1c00d80030a5a002436d80750b861a0c30d87a30f5a38740f9889113021bd403083770afa0c3a02fc009003601f4001805f00ea1a2458e85850cde1b6c30d8d1280fb011c00d800300122c742b082510545017e53083391261011e004800300361b6c337805f1d02072470e87d1008e01d64a183391509017e254855d1639017657b800c804323a4494401b8042000c00d800906d621b2010c02100360024001886d02b2225c170892d1196170c001886d116a1a2429f805d115212e404e81b500be))) (q (q (ReplayFast.packedGroup 6 0x6c6648d211aca0a9c01781bb036e1c246318c8714021aca017c0151a42035c03386e1015a015c23c8d731b16089c03280391a01006e00a81bf003634346a28d4f01ae0a9c23b84f10081008e00a8d09005e035c26e401b802a06fc00d8d1d1ac2035c15384770159006e0df8051002a006c03386dd0e2a030c6888cbd054e008c2398d691ab2089c0328cf7007317c403b401b802a035c68884f1000a30d2008cbef17c62fcc27880051779003e005800f0ef6006c0088bdd17e61adc5fb4011806e100400e83f908161dec00d8011049a01ec03386dd0e2a00bc03f82b5004600946a9401187f2194c326840b0a0e00dc200801d0ef6006c049801101ae00e2008c0151a4202441e1400f806e0054354800f053e0a640738455049a024c0058065006e005425383f9008602e404080d7012a3492007c4390d46002c01b86ab0caa193c35484a7002204340a8859b095e10041fc840b003a003c0278042801f194c3268507002a19d401e8d0d1a2234746908d2508f213c424e800e807b035c03386dd0dbe1c54362802f00fe0a9c0118cc901ae00f4611805b049a024c0c84023837e11ec05640118ca2002c25386a900da1674126844b006e00541fc840b0022022c2478023030d022e00a859b1a4a0e546a04011803a19443548615030e058404a808b05520042045cbe117c62f3441c8bd0802301ec03386dd0dc21c5401780111aca336c23d80548023014423c8011011606fc6744095802a34346888cb51072334a03dc01501ae0334605406d80160054032806d00f60afc0aa81e708020fe4021808101ae34346888d251066334a040c065006e10041fc840b003a00e603386dd0e2a00e403fcd691b0e35540618d8a80f7019433a8493002a0b2c11880310a1603840b4852880db129c257803700560322021c06500722fda017cd291a5a34dc0618d3c80571aac35480b7018200bc009802b0969004e32a87f9002a01b43548012801700dc00a86510caa1aa4240800b00fe020403687f9028e1644009c07b0176004c06d400b806e100400e83f90086002c04a84ad0166035c03386df0d8a02ac06b8439090200f405f83991932326c600844f193e1424277858c817f34a46968c11089e34c42508508816700540594095812a002a059c303179102ae65b83991919025604a80251931025601283991a51002e00a840b07f200dc00e8d0d1a222f6468e8025002a343421c800a8087102c1fc80370802007400a80b30b5e1dec21c80431a1a34445ec8d1d001730d40ad800a808700dc0218395196d010e01b8401003a0a4c06b80670dbe1b1405985af0ef610e420583f9007a02546b08043182d025605985af0ef610e401b8401003a0a4c06b80670dbe1b1401e840b072a02ac69b8043817e025200ec01d17c2010c5e640bf8b5e02cc04c872e812b16bc12681c1090215f42498095012e024c2c6892d0061025633a80eb0cd619dc04a8a7f170a28241b885a6812b19d433b8094815710e42058037002a19d43548677053e30545dc8c21074e035c03386df03be0f3c01f809593160b4407c40938ca21aa404980f2806f082433b8105020200da034c6510d52018c0c385b2807302442d94037892619dc0828029010e248c31240258cea19dc01480bd079602d200ec039006e32ea00ac6a9003a0054121829c802b19dc00e8015004a088405f405b9b1633a40088d64803b08f400e80cb0189007604b813f015601c411e82430cea007407680eb01d2144c202840b00120e3435586a90cee028c01480bd010e016c01f83cb016a119422d80e50192121c04a80688203186c04340e9803a03a2076c6ab0d4614fc09e40ab812e01c411e82430cee021c0828675017a00a400e80a3001203b435586510d52153430d80ab020602d415e801b0c620ecc21384890522118206ec1691a8102c633b810480d3195469e8bf319d233240b4803703d2054403486b30dba318c71f82b0812b0f0c01f833c809319dc6ba401d801208f404a80c5020200741c680dc803b194411e8095018a1aa41b480490d561934329801d0c6608cc148839f016206aa06ec0e1048e08f4121867701ba040e6668ced17ee3504084803706ea01a2080c095048e08f412180650b6633346768bf7021200dc03486dd0a9a38fc1ae8d40818b194432686550d520aec15b8721057a0c9406781690b663502024c049018a03b40f140c5818a025a024c243017e14cc0248100812b090c05f823d0d46032c0818095002607440248e40820719dc05240cb8ca2193432a86a90576032a024c2d905ae0122080c6ab0d46390409e40e38cee00a206ec61b0209032e39083250061031e5e88be30bce2fda05fc6a9053a0b6a052c03f014902ee2ba8c8880f715cc256807a80b7016c3c5404180821bf2056c0411f5901560208054811701041474085810a0a041438cf0810b32cc13e8cb480a71af430b81028083002402980410676000c4254053866a0106020832f000621aa025c00101e901060048884804f0bb4013403f801200fc00180bd024614840758031006a025c0388041079604c42bd854b010a028c29b81330b860414360808b06a50106001803f017a048c29080eb0b5900fe0048035102a002401a80971cee04fc09180a3063e146c2a587eb04ba1f8473687e30f2e319c2c186eb056a) (ReplayFast.packedGroup 6 0x382013c64705ba190c03f4025800600042ac80148003000429784c70bae0cb400583c70066000c068871b01c1004e022801900d100160098005004e009400580e10b8600a4104836d0c1100a600c80a100d203840098005004e0094005866f038e048c36c8105034a341c01c400580260012013c05f0021004e012836d0bb2002c0088025002603bc2af89c50fa2009a009c0190025009e0828c5b01c1009600c80030041007e09082e7097e018c68f805c80330094008800b0cde006400f802704ce162406a866505da0ddc27a807b006e185409c4027801a001400f80370086160420d8c0701c1007e00280190016017c00f800d0c32009c020841b00fa1df40b3805b0f8a00041578e7300ee03d43f6812b04120c1c0508006804f003430c800b0b8a19bc2c08c75004e01240008055097600a41258d891abe317c02940298b0203541b0837705ba0bcc35886870051009e63a84bf0d0a01cc40187c30c962c542fe401f8016006433782670b12035400782ed05e60ddc0038c2d06d604e200cc0190037000c0034019803e1b0400c804100be05dc616801b0f2a012c02b800c803f05dc005866f0012009c003801f001a1714002800d0aba1604014868705be00bc63a86191a2e1b2440180490f2e00046818054805f010c20d846900b212ec0318001005d007e01380070aba05dc00f876d0c2a018200fc027000e05dc005866f06ee0dac00f4027801205dc01380350aba16040068029188a200c3cb8d031e4e012c02340618d36006a025c41b0aa22c1c58b804b00b500163608004808f01240008054806b049c309857b0132087c3d083fb0bf6129c25780fb019207ac15d829a806300c4023803480bf15742b08040802b041400380d100663a0470e800f00290166342807880af0564030401d8ce2017a003c007020900560048ad50079001e008801d001e0054006800708be0724401806f009f22440704015800e117c0e38011001618640b3841b002a013a00ec55f0ac2019401d40158c260f32003c045000e013c008800b00ae007401d800d002a227a003c00b008a0074003800c80af013c0058059003a003400a85c50002015c09b801080b3013c008845f0ac2072440180e10c360164448806f001901f620d85850249001e003806680cb005c027401d820a019c0328089010e105400e807c8113200c032800f15aa018401e408780221a643cb8b0700ae000401d84e702ee0caa037c37706f62b5401f806f007900b6016809680ff17f434f860680e7160c03f4033806601ca028c32f01e100ce00b800900a22e540194051806615b45bf40338006067a010c021006500e6027820d00a100ae1978034801b002401c832f00060032014c02b005100860158020810b00ac56b404d80560132041c02b0235020601580a880ff00ac04e40458056011203dc02b011d01de01580fe80e700ac0a5407180560362036c02b021d01ae015816880d300ac67f4067805627da032c02b10d9018e0158b6c80bb00ac565405b80562d8a02bc02b14c101560158b1a80a700ac5574051805627aa027c02b148501260158b1e808700ac596404180562c9201fc02b146100f60158a26807700ac529403980562bca01bc02b171900d60158a9e806700ac4e54031805625e2017c02b16a1005600a81048057002c04d8025007d00a657a8af318ea2aba012c851012d008e2af801080430024612401f8aba16043a58e810c821e54711401d80760ffa00dc67309a90016002831c803300142e740178c3a025a00ac6190019004e02e80968023000c094400f8c360382005c0030051001e010801e800b025c03880b1002a00140078249041219dc0148087072a12c2002c00b002a34645ec800f19a602240848013002230d433b80090036001c01a80050162020c18a8331151a29e2008c0151816004436f86c50dc21aac33a8193035601cc218803301a609dc68684391a2a0edc00c880b08063484042846d00aa063c6844013802a30d404b8013002e001c00dc6750cee02f2003c01b0cea002433b8111001600540078cd3000e0c4c12484b9041206d4070401b8cea0d1c5a540178026002c00a8d19001e1a8c33a866b0cee01ac07580e3024604141248499041202d4043809919fe03da009c00b0d4619dc009806b0149004e33b8009002d001628b8004801f004c0048063001e005435482990016025c35186770052012401a806b007d003e00980090036018c00a86510d52037c0c3800e80371aa4031865101be061c0184013801207e432886550d52018c31481830b8e061c018806901b900460848f5a801f16cc6928ccd04f23412005c40b0ca219343548653001611fc23e8483090212ac079850701220f0c2d98d8a8017003c005825b02ea025a005c401001600dc00a86ab0d52118c134871e801f00dc00583eb002a194435484b3001e07ac0c3801304d2027a007c4b3001e002c00a86510d5207ac0c380810122035c2d98d24801f002c1fc801107d60fe4007840117c22fbc00586ab0ca2193433a86a90ca62fdc06382c50012009403184ad095e118c0c3809f0a0e014a008cbe317de194432686a90ca611f42418481094e2f9c0798bf30a0e02442788546801f19dc043400b801600dc015800f0d46193401b80150d56194c1fc840b02c6141c00e80110046)) (q (ReplayFast.packedGroup 4 0x6003806d00660044005866f001e000458280030145001e00d800900160074019832f000e01c433781d304e6005c008401d801e00244068096802f01ac0184015801e00040514013802e003e08f8013002a0dac33982fd006603bc011800f000e074c1978271003e020a007c02301de004c00a836b0ce60bf40198009065e02043fb874901060214012800f003a028a011c01500460024197804c80470054339801306d600cc00381c910060024035804e802b00a40018671002a004e004800500460bf405e802305fa041401182fd0026009c339832f0056157c042402b9d02387405380e0804f00ac011c023000a000c01f4023800600ec011803d020a004c2ac81c91006003c09a401f822e014200cc3630ee9003601f80090055001e0048019000e002c019800d011a082407085d900ce0692006c01f001a30dc089401f801a001c2a683ae801b00640038267019e0bec05780d4800f0024006811f005e000400585c50cde00640198003000e019c5bf80751d021fdc1158e1d004e007c008402f803200bc0018066805f002408f800b001a171433780190066071c74081d30456387413686190bfa092c001800716fe2e54017837701aa05dc1cb819c805f1bbc0704029800600ea012c0050012009417e80d100660cbc005804d034a) (q (ReplayFast.packedGroup 1 0x4001802d00bd000e008800900060004002800b0cde0064006400980060052000c00300020df40038013001619bc004802101e202d41ca804d01f9) (ReplayFast.packedGroup 0 0x3c0098011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32009 : (runProg 6 (evenMask 217) (s32009,get4 s32009 0) p32009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h74 h79 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32009 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5289 u109 109) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6042,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7783,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4356,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5408 u115 115),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6274,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),Z4799,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1291 28),(R Z5559 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2226,Z6482,Z2226,Z2226⟩,Z3413⟩,⟨⟨Z621,(R Z4976 u120 120),Z621,Z621⟩,⟨(R u63 Z1566 63),(R (R Z5833 u109 109) u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2404 63),Z6686,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u114 114),(R Z5322 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1893,Z6086,Z1893,Z1893⟩,(R u63 Z2836 63)⟩,⟨⟨Z297,Z4562,Z297,Z297⟩,⟨Z1129,Z5454,Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z6328,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3198 126)⟩,⟨⟨Z503,Z4861,Z503,Z503⟩,⟨Z1384,(R Z5725 u109 109),Z1384,Z1384⟩,⟨Z2254,Z6522,Z2254,Z2254⟩,Z3488⟩,⟨⟨Z678,(R (R Z5030 u109 109) u114 114),Z678,Z678⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5886,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2472,Z6853,Z2472,Z2472⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4221 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z5370 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1935,(R Z6152 u74 74),Z1935,Z1935⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4685 u114 114) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5473 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6378,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z547,(R (R Z4895 u115 115) u120 120),Z547,Z547⟩,⟨Z1447,(R (R Z5766 u109 109) u124 124),Z1447,Z1447⟩,⟨(R Z2291 u124 124),Z6598,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3546⟩,⟨⟨Z758,(R Z5200 u109 109),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z7144 u74 74),Z2507,Z2507⟩,Z3801⟩⟩,⟨⟨⟨Z141,Z4297,Z141,Z141⟩,⟨Z1053,(R Z5388 u124 124),Z1053,Z1053⟩,⟨Z1974,Z6220,Z1974,Z1974⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z361 71),(R Z4776 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5492 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z6428,Z2161,Z2161⟩,Z3353⟩,⟨⟨Z564,(R Z4946 u114 114),Z564,Z564⟩,⟨(R Z1498 u94 94),(R Z5799 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2356 62),Z6638,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3633⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5228,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨Z2629,Z7518,Z2629,Z2629⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5301 u114 114) u124 124),Z864,Z864⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6056,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2769,Z7790,Z2769,Z2769⟩⟩,⟨⟨Z268,(R Z4390 u109 109),Z268,Z268⟩,⟨(R Z1098 u54 54),(R Z5413 u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2019 71),Z6284,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z431 65),Z4806,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,(R (R Z5575 u114 114) u124 124),Z1313,Z1313⟩,⟨Z2237,Z6498,Z2237,Z2237⟩,Z3425⟩,⟨⟨Z631,(R Z5006 u114 114),Z631,Z631⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5847 u120 120),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2423,Z6700,Z2423,Z2423⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4041 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z5330,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1900,Z6100,Z1900,Z1900⟩,(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z304 7),(R Z4584 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5458 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6336,Z2058,Z2058⟩,(R u126 Z3204 126)⟩,⟨⟨Z518,(R Z4866 u124 124),Z518,Z518⟩,⟨(R Z1391 u92 92),(R (R Z5745 u115 115) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2264 u36 36),Z6570,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3501⟩,⟨⟨(R Z702 u94 94),(R Z5040 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5902,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),Z6923,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4254,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5375,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1950 u54 54),Z6174,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4702 u115 115) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1175 71),(R Z5478 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6390,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3320⟩,⟨⟨Z551,Z4921,Z551,Z551⟩,⟨Z1458,(R Z5772 u124 124),Z1458,Z1458⟩,⟨Z2300,Z6606,Z2300,Z2300⟩,Z3566⟩,⟨⟨Z773,(R Z5205 u120 120),Z773,Z773⟩,⟨Z1720,Z5970,Z1720,Z1720⟩,⟨(R u57 Z2516 57),Z7223,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3809⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4306 u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,(R Z5393 u109 109),Z1064,Z1064⟩,⟨(R u7 Z1981 7),Z6236,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z365 71),Z4784,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1256,(R (R Z5497 u114 114) u124 124),Z1256,Z1256⟩,⟨(R Z2186 u74 74),Z6438,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3372⟩,⟨⟨Z581,(R Z4950 u124 124),Z581,Z581⟩,⟨(R u62 Z1510 62),(R Z5811 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2364 62),Z6650,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R Z5233 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),Z6008,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2634 u52 52),Z7627,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3986,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z5308 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6066,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u126 Z2807 126)⟩,⟨⟨Z288,Z4406,Z288,Z288⟩,⟨Z1105,Z5422,Z1105,Z1105⟩,⟨Z2024,Z6304,Z2024,Z2024⟩,(R u28 Z3081 28)⟩,⟨⟨Z453,(R Z4810 u120 120),Z453,Z453⟩,⟨Z1341,(R Z5582 u124 124),Z1341,Z1341⟩,⟨Z2241,Z6506,Z2241,Z2241⟩,Z3443⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5015 u114 114),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5858 u114 114) u124 124),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6733 u74 74),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3726⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨(R u84 Z948 84),(R Z5338 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1919 u109 109),(R Z6120 u74 74),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z314 7),(R Z4614 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5464,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6352,Z2071,Z2071⟩,(R u63 Z3228 63)⟩,⟨⟨Z529,(R Z4874 u124 124),Z529,Z529⟩,⟨(R u28 Z1398 28),(R Z5756 u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2272,Z6578,Z2272,Z2272⟩,Z3519⟩,⟨⟨(R u7 Z710 7),(R (R Z5048 u115 115) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),Z5926,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2493,Z6978,Z2493,Z2493⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4276,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5379 u120 120),Z1032,Z1032⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z337 7),(R Z4716 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1197 32),(R (R Z5483 u109 109) u115 115),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2138,Z6404,Z2138,Z2138⟩,Z3324⟩,⟨⟨Z555,Z4933,Z555,Z555⟩,⟨(R Z1469 u61 61),(R (R Z5786 u120 120) u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2313,Z6616,Z2313,Z2313⟩,Z3595⟩,⟨⟨(R u32 Z778 32),Z5213,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1739 100),Z5978,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2550 121),Z7323,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4316,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1073,(R Z5398 u115 115),Z1073,Z1073⟩,⟨(R u7 Z1990 7),Z6252,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z370 71),Z4790,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R Z5503 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6450,Z2194,Z2194⟩,Z3380⟩,⟨⟨(R (R Z596 u74 74) u92 92),(R Z4958 u109 109),(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨(R u62 Z1518 62),(R (R Z5818 u109 109) u115 115),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2386 126),Z6660,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3672⟩,⟨⟨(R u1 Z825 1),Z5270,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u115 115),Z6016,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2719,Z7701,Z2719,Z2719⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z5318,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,Z6076,Z1876,Z1876⟩,(R u63 Z2827 63)⟩,⟨⟨Z293,(R Z4524 u109 109),Z293,Z293⟩,⟨(R Z1124 u94 94),(R Z5426 u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z6318,Z2044,Z2044⟩,(R u62 Z3193 62)⟩,⟨⟨Z460,(R Z4853 u114 114),Z460,Z460⟩,⟨(R u28 Z1349 28),(R Z5711 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2246,Z6514,Z2246,Z2246⟩,Z3454⟩,⟨⟨Z657,(R Z5024 u115 115),Z657,Z657⟩,⟨(R u32 Z1614 32),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2455,Z6770,Z2455,Z2455⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4114 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5366,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1924,(R Z6133 u74 74),Z1924,Z1924⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4640 u109 109) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5468 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z6368,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z543,(R Z4884 u115 115),Z543,Z543⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5761 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2279 100),Z6588,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3530⟩,⟨⟨(R u7 Z720 7),Z5194,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2503,(R Z7038 u74 74),Z2503,Z2503⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4286,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5384 u114 114),Z1046,Z1046⟩,⟨Z1968,Z6200,Z1968,Z1968⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z341 7),(R Z4749 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R Z5488 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2149,Z6420,Z2149,Z2149⟩,Z3335⟩,⟨⟨(R u28 Z560 28),Z4941,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1487,(R (R Z5794 u109 109) u124 124),Z1487,Z1487⟩,⟨(R Z2320 u61 61),Z6630,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3616⟩,⟨⟨Z799,Z5224,Z799,Z799⟩,⟨(R u100 Z1751 100),Z5986,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7420,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5403 u114 114) u115 115),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6266,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),(R Z4794 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5537 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6468,Z2212,Z2212⟩,Z3386⟩,⟨⟨Z606,(R Z4964 u124 124),Z606,Z606⟩,⟨(R u32 Z1554 32),(R (R Z5828 u109 109) u115 115),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2393 126),Z6672,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5279 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6028,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2738,Z7775,Z2738,Z2738⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5290 u109 109) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),Z6044,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2761,Z7786,Z2761,Z2761⟩⟩,⟨⟨Z247,(R Z4362 u124 124),Z247,Z247⟩,⟨Z1084,(R (R Z5409 u115 115) u120 120),Z1084,Z1084⟩,⟨(R u71 Z2013 71),Z6276,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z427 65),Z4803,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),(R (R Z5561 u109 109) u115 115),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2230,Z6484,Z2230,Z2230⟩,Z3415⟩,⟨⟨Z623,(R Z4977 u124 124),Z623,Z623⟩,⟨(R u63 Z1569 63),(R (R (R Z5835 u109 109) u120 120) u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2407 63),Z6688,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5323,Z917,Z917⟩,⟨Z1894,Z6090,Z1894,Z1894⟩,(R u63 Z2839 63)⟩,⟨⟨Z298,(R Z4581 u124 124),Z298,Z298⟩,⟨(R u7 Z1132 7),Z5455,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,Z6330,Z2054,Z2054⟩,(R u126 Z3200 126)⟩,⟨⟨Z514,(R Z4862 u114 114),Z514,Z514⟩,⟨(R Z1388 u92 92),(R (R Z5730 u109 109) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2255,Z6524,Z2255,Z2255⟩,Z3489⟩,⟨⟨Z680,(R (R Z5034 u109 109) u124 124),Z680,Z680⟩,⟨(R (R u32 Z1630 32) u64 64),Z5890,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2475 u64 64),Z6855,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5371 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1937,(R Z6160 u74 74),Z1937,Z1937⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4686 u114 114) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5475 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6380,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3317⟩,⟨⟨Z548,(R (R Z4896 u115 115) u124 124),Z548,Z548⟩,⟨Z1449,(R Z5769 u115 115),Z1449,Z1449⟩,⟨Z2296,Z6600,Z2296,Z2296⟩,Z3550⟩,⟨⟨(R u32 Z768 32),Z5201,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1704 65),Z5964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z7167 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4298,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1054,(R Z5390 u109 109),Z1054,Z1054⟩,⟨Z1975,Z6222,Z1975,Z1975⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),Z4777,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R (R Z5494 u114 114) u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2162,Z6432,Z2162,Z2162⟩,Z3355⟩,⟨⟨(R u28 Z566 28),(R Z4947 u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5800 u124 124),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2358 62),Z6640,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3642⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5229 u114 114),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1779,Z6002,Z1779,Z1779⟩,⟨Z2630,Z7535,Z2630,Z2630⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R Z5303 u115 115),Z873,Z873⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6058,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2770,Z7793,Z2770,Z2770⟩⟩,⟨⟨Z269,(R Z4392 u109 109),Z269,Z269⟩,⟨(R Z1101 u54 54),(R (R Z5415 u120 120) u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2021 71),Z6292,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z436 u74 74),(R Z4807 u114 114),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5577 u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,Z3427⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5007 u115 115),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5848 u124 124),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2432,Z6706,Z2432,Z2432⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5334 u114 114),Z943,Z943⟩,⟨Z1903,(R Z6104 u74 74),Z1903,Z1903⟩,(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z306 7),Z4594,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5459 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),Z6340,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 Z3205 126)⟩,⟨⟨Z519,(R Z4868 u109 109),Z519,Z519⟩,⟨(R Z1392 u92 92),(R Z5748 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2267 u36 36),Z6572,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3503⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5042 u114 114) u115 115),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1668 1),Z5906,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2485,Z6937,Z2485,Z2485⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4255,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5376 u114 114),Z1023,Z1023⟩,⟨Z1951,Z6176,Z1951,Z1951⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z334,(R (R Z4704 u115 115) u124 124),Z334,Z334⟩,⟨Z1177,(R Z5479 u124 124),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩,⟨⟨(R u28 Z552 28),Z4922,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1459,(R (R Z5777 u114 114) u124 124),Z1459,Z1459⟩,⟨Z2304,Z6608,Z2304,Z2304⟩,Z3570⟩,⟨⟨(R u32 Z774 32),(R Z5206 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1729,Z5972,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z7261,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4307 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1067,(R (R Z5394 u109 109) u120 120),Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z6240,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2965⟩,⟨⟨(R u71 Z366 71),Z4785,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R Z5499 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u74 74),Z6440,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3373⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4952,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5812 u124 124),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u62 Z2365 62),Z6652,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R Z5266 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z6010,Z1791,Z1791⟩,⟨(R Z2635 u52 52),Z7639,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3988,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R (R Z5310 u120 120) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1866 100),Z6068,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2818 126)⟩,⟨⟨Z290,Z4408,Z290,Z290⟩,⟨Z1108,(R Z5423 u109 109),Z1108,Z1108⟩,⟨Z2030,Z6306,Z2030,Z2030⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z456,(R Z4811 u124 124),Z456,Z456⟩,⟨(R u28 Z1343 28),(R (R Z5584 u120 120) u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2242,Z6508,Z2242,Z2242⟩,Z3445⟩,⟨⟨Z652,(R Z5016 u115 115),Z652,Z652⟩,⟨(R u32 Z1608 32),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6749,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u115 115),Z5363,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1921 u109 109),(R Z6124 u74 74),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R (R Z2877 u115 115) u127 127)⟩,⟨⟨(R u7 Z315 7),(R Z4615 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5465 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2074 100),Z6354,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u63 Z3229 63)⟩,⟨⟨Z535,(R Z4876 u109 109),Z535,Z535⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5757,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u100 Z2273 100),Z6580,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3521⟩,⟨⟨(R u7 Z713 7),(R Z5052 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1678 1),Z5930,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2498,Z6988,Z2498,Z2498⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4278,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5380 u124 124),Z1038,Z1038⟩,⟨Z1960,Z6188,Z1960,Z1960⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4722 u120 120) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1202 32),(R Z5484 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2140,Z6406,Z2140,Z2140⟩,Z3326⟩,⟨⟨(R u28 Z556 28),(R Z4935 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1470 u61 61),(R (R Z5790 u109 109) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2316 u61 61),Z6618,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3596⟩,⟨⟨Z780,(R Z5216 u114 114),Z780,Z780⟩,⟨(R u100 Z1740 100),Z5980,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2551 121),Z7334,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4328,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z5399,Z1074,Z1074⟩,⟨(R u7 Z1992 7),Z6257,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z387,(R Z4791 u109 109),Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z5504 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6452,Z2198,Z2198⟩,Z3382⟩,⟨⟨(R Z597 u92 92),Z4959,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1519 62),(R (R Z5820 u109 109) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2388 126),Z6662,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R u1 Z827 1),(R Z5271 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1845 100),Z6018,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2731,Z7702,Z2731,Z2731⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R Z5319 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z6080,Z1879,Z1879⟩,(R u63 Z2830 63)⟩,⟨⟨Z294,(R Z4548 u124 124),Z294,Z294⟩,⟨(R Z1126 u94 94),Z5427,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2046,Z6322,Z2046,Z2046⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z461,(R Z4856 u120 120),Z461,Z461⟩,⟨Z1352,(R Z5715 u124 124),Z1352,Z1352⟩,⟨Z2248,Z6516,Z2248,Z2248⟩,Z3456⟩,⟨⟨Z663,Z5025,Z663,Z663⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5869 u120 120) u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2459,Z6784,Z2459,Z2459⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z5367 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R Z6136 u74 74),Z1925,Z1925⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4644 u109 109) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5469,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z544 u79 79),(R Z4886 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5762 u109 109) u114 114),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2281,Z6589,Z2281,Z2281⟩,Z3531⟩,⟨⟨(R u7 Z722 7),Z5197,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5956,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,(R Z7059 u74 74),Z2504,Z2504⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4288,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5385 u115 115),Z1047,Z1047⟩,⟨Z1971,Z6208,Z1971,Z1971⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z342 7),Z4768,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5489 u115 115),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,Z3341⟩,⟨⟨Z561,Z4942,Z561,Z561⟩,⟨(R Z1495 u94 94),(R Z5796 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2348,Z6632,Z2348,Z2348⟩,Z3619⟩,⟨⟨Z802,Z5225,Z802,Z802⟩,⟨(R u100 Z1753 100),Z5988,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2585 u54 54),Z7441,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4340 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1078,(R Z5404 u114 114),Z1078,Z1078⟩,⟨(R u7 Z1997 7),Z6268,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u1 Z402 1),Z4795,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z5538,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6472,Z2220,Z2220⟩,Z3388⟩,⟨⟨Z609,Z4968,Z609,Z609⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u126 Z2394 126),Z6674,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3696⟩,⟨⟨(R u65 Z843 65),Z5281,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1851 100),(R Z6032 u74 74),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7778,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5296 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6048,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2766,Z7787,Z2766,Z2766⟩⟩,⟨⟨Z259,(R Z4363 u124 124),Z259,Z259⟩,⟨Z1087,(R (R Z5410 u115 115) u124 124),Z1087,Z1087⟩,⟨(R u71 Z2016 71),Z6280,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z428 65),Z4804,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),(R Z5562 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z6490,Z2233,Z2233⟩,Z3422⟩,⟨⟨Z624,Z5002,Z624,Z624⟩,⟨Z1590,(R (R Z5841 u114 114) u124 124),Z1590,Z1590⟩,⟨(R u63 Z2413 63),Z6692,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z5324 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,Z6092,Z1895,Z1895⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z302 7),(R Z4582 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z5456 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u36 36),Z6332,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3201 126)⟩,⟨⟨Z515,(R Z4863 u115 115),Z515,Z515⟩,⟨(R Z1389 u92 92),(R Z5736 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2258,Z6530,Z2258,Z2258⟩,Z3498⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5036 u114 114),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1659,Z5894,Z1659,Z1659⟩,⟨(R Z2477 u64 64),(R Z6892 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4246 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5373,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1945 u54 54),(R Z6168 u74 74),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4687 u114 114) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5476 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z6382,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨(R u28 Z549 28),(R Z4899 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1450,Z5770,Z1450,Z1450⟩,⟨Z2297,Z6602,Z2297,Z2297⟩,Z3559⟩,⟨⟨(R u32 Z770 32),(R Z5202 u114 114),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1706,Z5966,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z7193,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4299,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1056,(R (R Z5391 u109 109) u114 114),Z1056,Z1056⟩,⟨Z1976,Z6224,Z1976,Z1976⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z363 71),(R Z4778 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5495 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z6434,Z2183,Z2183⟩,Z3357⟩,⟨⟨Z577,Z4948,Z577,Z577⟩,⟨(R u62 Z1507 62),(R (R Z5805 u114 114) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2360 62),Z6642,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3644⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5231,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1787 u36 36),Z6004,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2631,Z7601,Z2631,Z2631⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3967 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5304 u115 115) u120 120),Z882,Z882⟩,⟨(R u100 Z1862 100),Z6060,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2771,Z7795,Z2771,Z2771⟩⟩,⟨⟨Z270,Z4396,Z270,Z270⟩,⟨(R Z1102 u54 54),Z5420,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2022 71),Z6294,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z450,(R Z4808 u115 115),Z450,Z450⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R Z5578 u115 115) u120 120),(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨Z2239,Z6502,Z2239,Z2239⟩,Z3428⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5010 u124 124),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5850 u120 120) u124 124),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6708,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4043 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),(R Z5335 u115 115),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1909,(R Z6108 u74 74),Z1909,Z1909⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨(R u7 Z308 7),Z4595,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5460,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z6348,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z522,Z4869,Z522,Z522⟩,⟨Z1393,(R (R Z5750 u120 120) u124 124),Z1393,Z1393⟩,⟨Z2269,Z6574,Z2269,Z2269⟩,Z3505⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5045 u114 114) u124 124),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u1 Z1672 1),Z5910,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z6955,Z2487,Z2487⟩,Z3775⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4256,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1025,(R Z5377 u115 115),Z1025,Z1025⟩,⟨Z1953,Z6178,Z1953,Z1953⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z335 7),(R Z4709 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5481 u109 109),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6398,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3322⟩,⟨⟨Z553,Z4923,Z553,Z553⟩,⟨Z1461,(R (R Z5781 u115 115) u124 124),Z1461,Z1461⟩,⟨Z2306,Z6612,Z2306,Z2306⟩,Z3589⟩,⟨⟨Z776,Z5208,Z776,Z776⟩,⟨(R Z1734 u36 36),Z5974,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2521 57),Z7264,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4308 u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1070,(R (R Z5395 u109 109) u124 124),Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z368 71),Z4788,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R (R Z5500 u115 115) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u74 74),Z6446,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3375⟩,⟨⟨(R Z594 u74 74),Z4955,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5814 u120 120) u124 124),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2367 62),Z6654,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3663⟩,⟨⟨(R u1 Z819 1),Z5268,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1793 100),Z6012,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2637 u52 52),Z7659,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z5316,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,Z2825⟩,⟨⟨Z291,(R Z4414 u124 124),Z291,Z291⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨Z2033,Z6308,Z2033,Z2033⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z458,(R Z4818 u109 109),Z458,Z458⟩,⟨(R u28 Z1346 28),(R Z5709 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2243,Z6510,Z2243,Z2243⟩,Z3446⟩,⟨⟨Z653,(R Z5019 u124 124),Z653,Z653⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5863 u115 115) u120 120),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6755,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),Z5364,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1922 u109 109),(R Z6126 u74 74),(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z2888⟩,⟨⟨(R u7 Z317 7),(R Z4616 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),Z6358,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u63 Z3230 63)⟩,⟨⟨(R Z540 u79 79),(R (R Z4877 u109 109) u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5758 u120 120),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2275,Z6584,Z2275,Z2275⟩,Z3522⟩,⟨⟨(R u7 Z716 7),(R (R Z5054 u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5942,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2501,Z7006,Z2501,Z2501⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4280,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5382 u109 109),Z1041,Z1041⟩,⟨Z1963,Z6190,Z1963,Z1963⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z339 7),Z4735,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R (R Z5485 u109 109) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,Z6408,Z2145,Z2145⟩,Z3328⟩,⟨⟨Z557,Z4937,Z557,Z557⟩,⟨(R Z1471 u61 61),(R (R Z5791 u109 109) u115 115),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2318 u61 61),Z6626,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3613⟩,⟨⟨Z795,Z5218,Z795,Z795⟩,⟨Z1743,Z5982,Z1743,Z1743⟩,⟨(R (R Z2556 u114 114) u115 115),Z7367,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R Z5400 u120 120),Z1075,Z1075⟩,⟨(R u7 Z1993 7),Z6260,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z389 1),Z4792,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5506 u120 120) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6460,Z2207,Z2207⟩,Z3384⟩,⟨⟨(R (R Z598 u74 74) u92 92),(R Z4960 u114 114),(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R u62 Z1520 62),(R (R Z5821 u109 109) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2390 126),Z6664,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3689⟩,⟨⟨(R u1 Z828 1),(R Z5275 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6020,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2732,Z7771,Z2732,Z2732⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z5320,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z6082,Z1885,Z1885⟩,Z2831⟩,⟨⟨Z295,Z4554,Z295,Z295⟩,⟨(R Z1127 u94 94),(R Z5428 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2050,Z6324,Z2050,Z2050⟩,(R u126 Z3195 126)⟩,⟨⟨Z462,(R Z4857 u124 124),Z462,Z462⟩,⟨Z1358,(R Z5717 u109 109),Z1358,Z1358⟩,⟨Z2249,Z6518,Z2249,Z2249⟩,Z3458⟩,⟨⟨Z675,(R Z5026 u120 120),Z675,Z675⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5874,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2463,Z6790,Z2463,Z2463⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5368 u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1926,(R Z6144 u74 74),Z1926,Z1926⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4666 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5470 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z6374,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z545 u79 79),(R Z4887 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1410 28),(R (R Z5763 u109 109) u115 115),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2283 100),Z6590,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3534⟩,⟨⟨(R u7 Z723 7),Z5198,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5958 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2505,(R Z7073 u74 74),Z2505,Z2505⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4292 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5386,Z1049,Z1049⟩,⟨Z1972,Z6212,Z1972,Z1972⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z343 7),Z4769,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z5490,Z1235,Z1235⟩,⟨Z2157,Z6424,Z2157,Z2157⟩,Z3351⟩,⟨⟨(R u28 Z562 28),(R Z4944 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1496 u94 94),(R Z5797 u115 115),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2351 62),Z6634,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3620⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5226,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1756,Z5994,Z1756,Z1756⟩,⟨(R (R Z2586 u52 52) u54 54),Z7458,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4342,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5405 u114 114) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6270,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z404 1),(R Z4796 u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1288,(R Z5549 u124 124),Z1288,Z1288⟩,⟨Z2222,Z6476,Z2222,Z2222⟩,Z3390⟩,⟨⟨Z615,(R Z4971 u109 109),Z615,Z615⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2401,Z6676,Z2401,Z2401⟩,Z3707⟩,⟨⟨(R u65 Z845 65),(R Z5283 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6036,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7779,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R (R Z5298 u114 114) u115 115),Z859,Z859⟩,⟨(R u100 Z1859 100),Z6052,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2767,Z7788,Z2767,Z2767⟩⟩,⟨⟨Z267,(R Z4364 u124 124),Z267,Z267⟩,⟨Z1088,(R Z5412 u120 120),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6282,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z430 65),(R Z4805 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R (R Z5563 u109 109) u120 120),Z1305,Z1305⟩,⟨Z2236,Z6492,Z2236,Z2236⟩,Z3424⟩,⟨⟨Z625,Z5005,Z625,Z625⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5845 u115 115) u124 124),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u63 Z2420 63),Z6698,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4038 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z5325 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z6098,Z1897,Z1897⟩,Z2848⟩,⟨⟨(R u7 Z303 7),(R Z4583 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),Z5457,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),Z6334,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z3202 126)⟩,⟨⟨Z517,(R Z4865 u120 120),Z517,Z517⟩,⟨(R Z1390 u92 92),(R (R Z5741 u114 114) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2261,Z6532,Z2261,Z2261⟩,Z3500⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5037 u115 115),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1663 1),Z5898,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),Z6920,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4248 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5374 u109 109),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1949 u54 54),Z6172,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4688 u114 114) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5477,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z6386,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨Z550,(R (R Z4901 u120 120) u124 124),Z550,Z550⟩,⟨Z1455,(R Z5771 u120 120),Z1455,Z1455⟩,⟨Z2299,Z6604,Z2299,Z2299⟩,Z3560⟩,⟨⟨Z771,Z5204,Z771,Z771⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z7199,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4300,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1058,(R (R Z5392 u109 109) u115 115),Z1058,Z1058⟩,⟨Z1977,Z6232,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z364 71),(R Z4782 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),(R (R Z5496 u114 114) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2185 u74 74),Z6436,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3359⟩,⟨⟨Z579,(R Z4949 u120 120),Z579,Z579⟩,⟨(R u62 Z1509 62),(R (R Z5809 u115 115) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2362 62),Z6644,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3645⟩,⟨⟨Z811,(R Z5232 u120 120),Z811,Z811⟩,⟨(R Z1788 u36 36),Z6006,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2632,Z7602,Z2632,Z2632⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3976,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R (R Z5305 u115 115) u124 124),Z884,Z884⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6065,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u126 Z2806 126),Z7827,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z271,(R Z4402 u115 115),Z271,Z271⟩,⟨Z1103,Z5421,Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6300,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z452,Z4809,Z452,Z452⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),(R Z5581 u120 120),(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨Z2240,Z6504,Z2240,Z2240⟩,Z3441⟩,⟨⟨(R Z650 u109 109),Z5014,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6731 u74 74),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5336,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1918 u109 109),(R Z6112 u74 74),(R Z1918 u109 109),(R Z1918 u109 109)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u7 Z311 7),(R Z4603 u115 115),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1145 7),(R Z5462 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2069 100),Z6350,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z523,(R Z4871 u115 115),Z523,Z523⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5754,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u100 Z2270 100),Z6576,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3517⟩,⟨⟨(R u7 Z707 7),(R Z5047 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5918,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2489,Z6976,Z2489,Z2489⟩,Z3776⟩⟩,⟨⟨⟨Z88,Z4272,Z88,Z88⟩,⟨Z1028,Z5378,Z1028,Z1028⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z336 7),(R Z4714 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1186,(R (R Z5482 u109 109) u114 114),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6400,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3323⟩,⟨⟨(R u28 Z554 28),(R Z4932 u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1464,(R Z5784 u124 124),Z1464,Z1464⟩,⟨Z2310,Z6614,Z2310,Z2310⟩,Z3591⟩,⟨⟨(R u32 Z777 32),Z5212,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1735 u36 36),Z5976,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2522 57),Z7298,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4313,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1072,(R Z5397 u114 114),Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z369 71),Z4789,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),(R (R Z5501 u115 115) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,Z3378⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4956,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5817 u109 109) u114 114),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2368 62),Z6656,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3666⟩,⟨⟨(R u1 Z823 1),(R Z5269 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1796 100),Z6014,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2638 u52 52),Z7674,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5317,Z895,Z895⟩,⟨Z1873,Z6074,Z1873,Z1873⟩,Z2826⟩,⟨⟨Z292,(R Z4416 u124 124),Z292,Z292⟩,⟨(R Z1123 u94 94),(R Z5425 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2038,Z6316,Z2038,Z2038⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z459,(R Z4824 u124 124),Z459,Z459⟩,⟨(R u28 Z1347 28),Z5710,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2245,Z6512,Z2245,Z2245⟩,Z3447⟩,⟨⟨Z654,(R Z5023 u114 114),Z654,Z654⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5864 u115 115) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2454,Z6761,Z2454,Z2454⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R Z5365 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1923 u109 109),(R Z6128 u74 74),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4636 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5467 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z541 u79 79),(R (R Z4881 u109 109) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1404 28),(R Z5759 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2277 100),Z6586,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3528⟩,⟨⟨(R u7 Z719 7),Z5193,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5950,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,Z7008,Z2502,Z2502⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4285,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5383,Z1044,Z1044⟩,⟨Z1966,Z6192,Z1966,Z1966⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z340 7),Z4736,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R (R Z5486 u109 109) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2147,Z6416,Z2147,Z2147⟩,Z3333⟩,⟨⟨(R u28 Z558 28),Z4938,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1484,(R (R Z5793 u109 109) u120 120),Z1484,Z1484⟩,⟨(R Z2319 u61 61),Z6628,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3615⟩,⟨⟨Z797,(R Z5220 u124 124),Z797,Z797⟩,⟨(R u100 Z1749 100),Z5984,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7384,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5401 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6264,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4793 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5534 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6466,Z2210,Z2210⟩,Z3385⟩,⟨⟨Z599,Z4962,Z599,Z599⟩,⟨Z1553,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6670,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3690⟩,⟨⟨(R u1 Z830 1),(R Z5277 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1848 100),Z6026,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2735,Z7772,Z2735,Z2735⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z5321 u114 114),Z907,Z907⟩,⟨Z1888,Z6084,Z1888,Z1888⟩,(R u63 Z2834 63)⟩,⟨⟨Z296,Z4556,Z296,Z296⟩,⟨(R Z1128 u94 94),(R Z5429 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2052 u36 36),Z6326,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3197 126)⟩,⟨⟨Z493,Z4859,Z493,Z493⟩,⟨Z1359,(R Z5723 u124 124),Z1359,Z1359⟩,⟨Z2252,Z6520,Z2252,Z2252⟩,Z3469⟩,⟨⟨Z676,(R Z5027 u124 124),Z676,Z676⟩,⟨(R u32 Z1620 32),Z5878,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2465,Z6852,Z2465,Z2465⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4194,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5369,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1928,(R Z6148 u74 74),Z1928,Z1928⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z325 71),(R Z4668 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5471 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6376,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z546,(R (R Z4892 u114 114) u124 124),Z546,Z546⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5765 u109 109) u120 120),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2286 100),Z6592,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3545⟩,⟨⟨(R u7 Z725 7),Z5199,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5960 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2506,(R Z7142 u74 74),Z2506,Z2506⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4296 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z5387 u120 120),Z1051,Z1051⟩,⟨Z1973,Z6216,Z1973,Z1973⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z344 7),Z4774,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R Z5491 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2159,Z6426,Z2159,Z2159⟩,Z3352⟩,⟨⟨(R u28 Z563 28),Z4945,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1497 u94 94),Z5798,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2354 62),Z6636,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3632⟩,⟨⟨(R Z806 u79 79),(R Z5227 u109 109),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1763 u114 114),Z5996,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2626,Z7508,Z2626,Z2626⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1081,(R (R Z5406 u114 114) u124 124),Z1081,Z1081⟩,⟨(R u71 Z2010 71),Z6272,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z405 1),(R Z4797 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1290 28),(R Z5551 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2224,Z6480,Z2224,Z2224⟩,Z3412⟩,⟨⟨Z620,Z4975,Z620,Z620⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z5832 u109 109) u120 120),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2402,Z6680,Z2402,Z2402⟩,Z3708⟩,⟨⟨(R u65 Z847 65),(R Z5288 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6040,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7781,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32009 ok32009)
