import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s41370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 7822239225953552613400) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 9150539923744552026166) (lf 15503909063) (lf 15503909063)) (node (lf 1153045214162190496) (lf 738671709728833556) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 9150359765465805717532) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 9150611993433217990732) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098538) (lf 8191327228716233981974) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 1008889888475185176) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660481040) (lf 8855491083462813499420) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 119311307415701) (lf 9150639028225121796196) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 999906876395864132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 1008923973335646294) (lf 5972893717) (lf 5972893717)) (node (lf 12550824107) (lf 9150422829054728552500) (lf 12550824107) (lf 12550824107)) (node (lf 136904298930389) (lf 936823496263729160) (lf 136904298930389) (lf 136904298930389)) (lf 2105589))) (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8265060162915189489688) (lf 1351717) (lf 1351717)) (node (lf 114362498449544) (lf 9150620988537844842550) (lf 114362498449544) (lf 114362498449544)) (node (lf 55531981545509) (lf 7305604289999667413014) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 918820095555379332) (lf 3309929) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 8264961085922410414108) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781650092566125297862) (lf 8412724220483030745172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1071985919098699946) (lf 8781415878990712094752) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516339626131) (lf 1053928083772227612) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 8264961094718503436332) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 134704670769240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1666396739890462770)) (node (node (lf 972861642219094152) (lf 1080989263955099748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17181311136) (lf 8855392017465150701620) (lf 17181311136) (lf 17181311136)) (node (lf 14899822746) (lf 7674512144379207122956) (lf 14899822746) (lf 14899822746)) (lf 17249067233))) (node (node (node (lf 10000343173) (lf 3473723) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 8486466127796380549144) (lf 15369412773) (lf 15369412773)) (node (lf 15772278987) (lf 8855392020763685584954) (lf 15772278987) (lf 15772278987)) (node (lf 57731273482311) (lf 738672809240461334) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 8412634117704157593628) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948557) (lf 9150639019429028773972) (lf 16174948557) (lf 16174948557)) (node (lf 62129856897103) (lf 792723701350400036) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7822230218758660702340) (lf 1080962875676033076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187621) (lf 9150539918246993887276) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068487) (lf 7453160220494521352200) (lf 135804653068487) (lf 135804653068487)) (lf 2023543)) (node (node (lf 18143888187405) (lf 6715317487938654404632) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 8486529193584326639668) (lf 1613893) (lf 1613893)) (node (lf 12913288357932668928030) (lf 720652913172807692) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227913))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 8855473066865280729112) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871749) (lf 8486457149184428113996) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108016365720846502) (lf 8781442895090918227990) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 8855401011470265925660) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8634103170363527299168) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994831) (lf 8191147095726255112234) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118209782145171) (lf 963872583899070522) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282290327) (lf 7527091336166825705524) (lf 12282290327) (lf 12282290327)) (node (lf 66526426882073) (lf 7305658325498614562824) (lf 66526426882073) (lf 66526426882073)) (lf 17114783959)) (node (node (lf 1318945) (lf 8264916047727113371672) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 8264979114614571089974) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018337) (lf 7674737324360576057356) (lf 53332690018337) (lf 53332690018337)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8486322012608304431128) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 9150548930943806783542) (lf 14027382981) (lf 14027382981)) (node (lf 7181492323) (lf 765693307493105684) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740957888517) (lf 3375461) (lf 24740957888517) (lf 24740957888517)) (node (lf 96218878664867) (lf 7527082315773431414812) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245291) (lf 8781650060673777647638) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14161207443) (lf 1053925884748972056) (lf 14161207443) (lf 14161207443)) (node (lf 1450159) (lf 9372062967922403770396) (lf 1450159) (lf 1450159)) (node (lf 1098995421161226388) (lf 9150666050922397696102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1657386792259289136) (lf 8781623065464292442182) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5972893705) (lf 1117010364392734806) (lf 5972893705) (lf 5972893705)) (node (lf 1532087) (lf 8265060178308352278580) (lf 1532087) (lf 1532087)) (node (lf 136903762026649) (lf 999873891047030792) (lf 136903762026649) (lf 136903762026649)) (lf 2089087))) (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 9150503878454858579992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 13134550210374361710628) (lf 7231844335302459260950) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 8855256896282189807644) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192721) (lf 9150593983432754987092) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726061) (lf 909815092638990368) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339658901) (lf 954857688062918700) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 7969624018563054534664) (lf 122610110882003) (lf 122610110882003)) (lf 2007219)) (node (node (lf 85231410240267290920763402) (lf 1053968763756265483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644342851) (lf 8412679166894570913844) (lf 6644342851) (lf 6644342851)) (node (lf 794701) (lf 8781316788803793485836) (lf 794701) (lf 794701)) (lf 2105593))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 9371909843336049639448) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 8486511182484352008250) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029808136231) (lf 7453232285785140805654) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 113261375783046) (lf 3375481) (lf 113261375783046) (lf 113261375783046)) (node (lf 1062946280693907596) (lf 9150503880653881835548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 9372062998708729348180) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332299202606) (lf 8191237165519779430438) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 30238650343447) (lf 1144013270459334708) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 8412724198492798189612) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 675614717875765256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147447)) (node (node (lf 86322065875085) (lf 8264843990133075312664) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 9371972909123995729972) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162959) (lf 738667311682322444) (lf 123710025162959) (lf 123710025162959)) (lf 3178765))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 9150638986443679940632) (lf 11879637157) (lf 11879637157)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870067985174806694) (lf 8781532967083465801750) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (node (lf 1433771) (lf 8486511165991677591580) (lf 1433771) (lf 1433771)) (node (lf 1728707) (lf 8634112177562782056544) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 891806191687614506) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 963870386017198214) (lf 1144016568994218042) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1107986125593821334) (lf 8412535051706494795828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769369) (lf 765686710423339016) (lf 66526963769369) (lf 66526963769369)) (lf 16577650871)) (node (node (lf 10625756950164884652056) (lf 7527082313574408159256) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332287299617) (lf 8781587004781436207116) (lf 53332287299617) (lf 53332287299617)) (lf 3195163)))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 9371765728147973521432) (lf 12013838499) (lf 12013838499)) (node (lf 14027382921) (lf 8634085132875273601078) (lf 14027382921) (lf 14027382921)) (node (lf 15369789603) (lf 882786897804951572) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3506533) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 8412526031313100505116) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 9372062994310682837068) (lf 14966989007) (lf 14966989007)) (node (lf 131407411962059) (lf 720660609754202138) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 810733703893778460) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 7896017206044386557996) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 9372063014101892137072) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837136) (lf 8781623067663315697738) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 119307817394327) (lf 1035951066443415563) (lf 119307817394327) (lf 119307817394327)) (node (lf 2089143) (lf 8855355988668131672116) (lf 2089143) (lf 2089143)) (node (lf 16711884953) (lf 5903624713299868942348) (lf 16711884953) (lf 16711884953)) (lf 141304358887647))) (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 8412670144302153367576) (lf 15369281699) (lf 15369281699)) (node (lf 113813212455107) (lf 8412634134196832010298) (lf 113813212455107) (lf 113813212455107)) (node (lf 125909316706469) (lf 7969714098252183502870) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647179) (lf 3285391) (lf 647179) (lf 647179)) (node (lf 1351106279510458404) (lf 7822257242551085383708) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716473473078755344) (lf 8855464092651374805076) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 15906676941) (lf 8191327234213792120864) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 918833289090400308) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 7969660047360073564168) (lf 135804653084887) (lf 135804653084887)) (lf 1859795)) (node (node (lf 10537361555) (lf 1117019159478976523) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 9150548929844295155764) (lf 14161584323) (lf 14161584323)) (node (lf 630813) (lf 7969669056758351577100) (lf 630813) (lf 630813)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8855446045267516456984) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 8634103149472806371386) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526599) (lf 747680008495218710) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 8855446079352376918102) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 8781541983078813581350) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84022336846697872777953286) (lf 1008906381149601846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134152566636692) (lf 9371954890327439704108) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061472918) (lf 6125039683181291503624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798679)) (node (node (lf 86321998758028) (lf 8855139800492854706200) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311491) (lf 9371981916323250487348) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587351) (lf 7969759128750899150860) (lf 17114587351) (lf 17114587351)) (lf 3244303))) (node (node (node (lf 1188963496839159814) (lf 3391829) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 96768164659336) (lf 9372062965723380514840) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062963875027697804) (lf 8412724216084984234060) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528037642341) (lf 8191246163922941165590) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 702645113813434392) (lf 14027071633) (lf 14027071633)) (node (lf 1958063) (lf 9371954881531346681884) (lf 1958063) (lf 1958063)) (node (lf 5704933445) (lf 8855491120846208843872) (lf 5704933445) (lf 5704933445)) (node (lf 8855513644349823500462) (lf 1071950177185366058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768329) (lf 1008922873824018516) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120606745) (lf 9150404814656219037748) (lf 8120606745) (lf 8120606745)) (node (lf 119311441764505) (lf 7969885227341442498568) (lf 119311441764505) (lf 119311441764505)) (lf 8121147481)) (node (node (lf 10805813401) (lf 8412526029114077249560) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 9150503894947532996662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179297) (lf 5903633724897170210836) (lf 123710025179297) (lf 123710025179297)) (lf 3178785)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 8264979098121896673304) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 8486529194683838267446) (lf 14564237449) (lf 14564237449)) (node (lf 15772442819) (lf 8191327227616722354196) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 3424615) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 9150395794262824747036) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 8634040113371674230868) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458690250) (lf 7969759136447480545306) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 46732801187861) (lf 1008892087498440732) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 9150395803058917769260) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470487) (lf 1103463281961631756) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153054011731607728) (lf 1071975465952804952) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 119307817394313) (lf 1117015860944044043) (lf 119307817394313) (lf 119307817394313)) (node (lf 1450145) (lf 8265096207105371308084) (lf 1450145) (lf 1450145)) (node (lf 14966939803) (lf 6493920523659648335884) (lf 14966939803) (lf 14966939803)) (lf 17114718431))) (node (node (node (lf 4630618117) (lf 3309881) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 9150539907251877609496) (lf 12148121765) (lf 12148121765)) (node (lf 129206375243971) (lf 8265096210403906191418) (lf 129206375243971) (lf 129206375243971)) (node (lf 1099004218327990436) (lf 6493992586751244533782) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647215) (lf 3408241) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8855274910680699322396) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 8855473099850629562452) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 8191120070829955956772) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1026919680147488820) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 8412670155297269645356) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 5903633718300100444168) (lf 135804250415255) (lf 135804250415255)) (lf 2040053)) (node (node (lf 1286173) (lf 1117024658043895920) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 8634085131775761973300) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701855) (lf 7969687071156861091852) (lf 69825498701855) (lf 69825498701855)) (lf 3350935))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 8855464059666025971736) (lf 12282290339) (lf 12282290339)) (node (lf 5167947789) (lf 9372062984415078187066) (lf 5167947789) (lf 5167947789)) (node (lf 135805726941351) (lf 7231916392896497319958) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 9150539909450900865052) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 9371981935014948159574) (lf 5839151171) (lf 5839151171)) (node (lf 132507192058031) (lf 8781623047872106397734) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279781031942) (lf 1080963975187660854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691307031) (lf 9150638997438796218412) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882133) (lf 7674566185375712411656) (lf 66526426882133) (lf 66526426882133)) (lf 16712130791)) (node (node (lf 6375612447) (lf 6715389545532692463640) (lf 6375612447) (lf 6375612447)) (node (lf 13758931077) (lf 9150666023434607001652) (lf 13758931077) (lf 13758931077)) (node (lf 1843297) (lf 8191147079233580695564) (lf 1843297) (lf 1843297)) (lf 3162391))) (node (node (node (lf 10268844169) (lf 3408215) (lf 10268844169) (lf 10268844169)) (node (lf 11812520072) (lf 7822194192156302082076) (lf 11812520072) (lf 11812520072)) (node (lf 5436465227) (lf 9150593979034708475980) (lf 5436465227) (lf 5436465227)) (node (lf 1621361844068098148) (lf 909809595080851478) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1543675923) (lf 837753102634795032) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 9150611967044938924060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973385237) (lf 9372026976508780085344) (lf 5973385237) (lf 5973385237)) (node (lf 1974385) (lf 936845486496284720) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346057) (lf 1053958870097805396) (lf 48929945346057) (lf 48929945346057)) (node (lf 172627285393450) (lf 8264979113515059462196) (lf 172627285393450) (lf 172627285393450)) (node (lf 16711885015) (lf 7674755336560062316552) (lf 16711885015) (lf 16711885015)) (lf 140754200477940)) (node (node (lf 15100813469) (lf 9150395792063801491480) (lf 15100813469) (lf 15100813469)) (node (lf 14430036163) (lf 8412670160794827784246) (lf 14430036163) (lf 14430036163)) (node (lf 1153045214564909264) (lf 8191029990041315360788) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293473))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 7896026202248525037592) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127008023044291) (lf 9371900852629469298742) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 747678908983590932) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3342687) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 9371720694350722990108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 9371972922318135263308) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545428901930) (lf 972859989864153110) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161191059) (lf 1026904286984699928) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 9150638988642703196188) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109380) (lf 9150666049822886068324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1657386792662138960) (lf 8191291226307494019142) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214797321) (lf 1035945571099918422) (lf 2214797321) (lf 2214797321)) (node (lf 12550824091) (lf 9371783757939645825076) (lf 12550824091) (lf 12550824091)) (node (lf 123709622493337) (lf 8781587002582412951560) (lf 123709622493337) (lf 123709622493337)) (lf 2105581))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 8412634115505134338072) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760544960648) (lf 9371981917422762115126) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731139018789) (lf 7674539171474529533974) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828891648401540) (lf 3342697) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 8412535038512355262492) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1712209) (lf 8486511196778003169364) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 7453376406470775062560) (lf 16175177963) (lf 16175177963))) (node (node (lf 117108525670547) (lf 1080949681536499740) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 5460866824533992112136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023669)) (node (node (lf 972865490711134344) (lf 1117018060974129252) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1597507) (lf 9150539922645040398388) (lf 1597507) (lf 1597507)) (node (lf 14094516378) (lf 7969660049559096819724) (lf 14094516378) (lf 14094516378)) (lf 2105599))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 8634040080386325397528) (lf 15369281669) (lf 15369281669)) (node (lf 15772246211) (lf 9150539925943575281722) (lf 15772246211) (lf 15772246211)) (node (lf 61029942616135) (lf 8781388851895389683734) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 8486421093999130017820) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 9371999948313946046548) (lf 14027432081) (lf 14027432081)) (node (lf 62129856897071) (lf 972867686445547556) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957683957892) (lf 1116991671687872519) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187605) (lf 9371900847131911159852) (lf 3557187605) (lf 3557187605)) (node (lf 122609976533143) (lf 7674521149379438624776) (lf 122609976533143) (lf 122609976533143)) (lf 8523817079)) (node (node (lf 2214830093) (lf 7526974227183351070744) (lf 2214830093) (lf 2214830093)) (node (lf 55531042086981) (lf 8634103146174271488052) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 8781370831999322030092) (lf 15101321431) (lf 15101321431)) (lf 3260681))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 9150620972045170425880) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 8634031101774372962380) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071983720075411622) (lf 7969876227838769135638) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 1450159) (lf 9150548916650155622428) (lf 1450159) (lf 1450159)) (node (lf 1761491) (lf 8855464099248444571744) (lf 1761491) (lf 1761491)) (node (lf 131407411994799) (lf 792726999885283370) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 819738705199775878) (lf 1008908580172857402) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16577388711) (lf 7822239241346715402292) (lf 16577388711) (lf 16577388711)) (node (lf 66526963769429) (lf 8191102041038283653128) (lf 66526963769429) (lf 66526963769429)) (lf 17114783927)) (node (node (lf 53328528793625) (lf 9150359763266782461976) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111747289221) (lf 8855274924974350483510) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332689952801) (lf 891789699013197836) (lf 53332689952801) (lf 53332689952801)) (lf 3326231)))) (node (node (node (node (lf 286731) (lf 3326247) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8633895965198249279512) (lf 2886000675) (lf 2886000675)) (node (lf 14564253893) (lf 9371909859828724056118) (lf 14564253893) (lf 14564253893)) (node (lf 15504023779) (lf 7969786154746709934100) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 7822230220953321111580) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 8855491109851092566092) (lf 7449862223) (lf 7449862223)) (node (lf 130307900334283) (lf 1071939182069088278) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 12013756563) (lf 1080947482513244184) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 6715425585324827770924) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070629994644) (lf 9372063008604333998182) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132507192107217) (lf 999907975907491910) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054144109948558278664) (lf 1144031962157006934) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1532079) (lf 8412634130898297126964) (lf 1532079) (lf 1532079)) (node (lf 16711950553) (lf 1071931485487693832) (lf 16711950553) (lf 16711950553)) (lf 1720444884563640414))) (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348927598900822020) (lf 9371864807339775852568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175202411205714526218) (lf 9372062982216054931510) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1603336999258325028) (lf 7305631311597431685142) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 9371954912317672259668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177957) (lf 8781559994178788212768) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525703317) (lf 1035922479140667403) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 7822257251347178405932) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 630578721601978376) (lf 119311441748167) (lf 119311441748167)) (lf 2023651)) (node (node (lf 10404098780955983101962) (lf 1080990363466727526) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033746499) (lf 8486466143189543338036) (lf 5033746499) (lf 5033746499)) (node (lf 794653) (lf 5682272791614206427148) (lf 794653) (lf 794653)) (lf 17248952545))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8412724187497681911832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448843) (lf 8855446063959214129210) (lf 5436448843) (lf 5436448843)) (node (lf 108203214782563847118798918) (lf 7674593214670058078230) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 9371864809538799108124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16175079633) (lf 8412724221582542372950) (lf 16175079633) (lf 16175079633)) (node (lf 110621361574202983892762670) (lf 7969885243834116915238) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47830836387863) (lf 918834388602028086) (lf 47830836387863) (lf 47830836387863)) (node (lf 134152566751396) (lf 8634085127377715462188) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 8781325793804024987656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800679)) (node (node (lf 88521223348365) (lf 8412417942723020161048) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295802051) (lf 8634112153373526245428) (lf 14295802051) (lf 14295802051)) (node (lf 140202833862871) (lf 7305658327697637818380) (lf 140202833862871) (lf 140202833862871)) (lf 3195149))) (node (node (node (lf 9739988966106397196292) (lf 3260753) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 9371999915328597213208) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243941) (lf 7453376400973216923670) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 83571943604235) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8634085118581622439964) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 8855473106447699329120) (lf 1728659) (lf 1728659)) (node (lf 140203773452463) (lf 936842187961401386) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 1035940071326973963) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691421721) (lf 8486322028001467220020) (lf 3691421721) (lf 3691421721)) (node (lf 123709622509781) (lf 882780300735184904) (lf 123709622509781) (lf 123709622509781)) (lf 9372063017957162926262)) (node (node (lf 10625756950164884619280) (lf 7822230218754297856024) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 8412634131997808754742) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 8191327223218675843084) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244315)))) (node (node (node (node (lf 548899) (lf 3375405) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 7527109335172172431384) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 8855446061760190873654) (lf 14564253833) (lf 14564253833)) (node (lf 15772475619) (lf 8191246162823429537812) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479126669) (lf 3539301) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 8486313007608072929308) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 8265105231896812109908) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962027) (lf 8781370839695903424538) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004497941) (lf 819740903148535836) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 8264952087519248678956) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 1103464381204840456) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153054011731837104) (lf 972891875701358672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 119307280507017) (lf 1053965467167572064) (lf 119307280507017) (lf 119307280507017)) (node (lf 2089135) (lf 9150503893848021368884) (lf 2089135) (lf 2089135)) (node (lf 9150593986187843240088) (lf 6051198665889813790732) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 140204310388959))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 8486457120597125791768) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893214411) (lf 8855355991966666555450) (lf 13893214411) (lf 13893214411)) (node (lf 130307497435301) (lf 8191075027137100775446) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385031) (lf 3309935) (lf 385031) (lf 385031)) (node (lf 1351106279510458380) (lf 8264979100320919928860) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448525) (lf 9150611997831264501844) (lf 14027448525) (lf 14027448525)) (node (lf 15906676909) (lf 972865487422292000) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 954862086109429812) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 9150503889449974857772) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 666607518621007880) (lf 122610110881943) (lf 122610110881943)) (lf 1859763)) (node (node (lf 12550643867) (lf 1144040758250029158) (lf 12550643867) (lf 12550643867)) (node (lf 15235326147) (lf 9371909858729212428340) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 675616916899020812) (lf 1826911) (lf 1826911)) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 9150593950447406153752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996941) (lf 8855464078357723643962) (lf 5167996941) (lf 5167996941)) (node (lf 131407143526567) (lf 8781397859094644441110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906966672) (lf 9150593984532266614870) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090799) (lf 8191291208715307974694) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517438318590189256710) (lf 1026920779659116598) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 7231844327605877866504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986798647)) (node (node (lf 87971467526284) (lf 9150287705672744402968) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377182403) (lf 8855491096656953032756) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587343) (lf 8191120057635816423436) (lf 17114587343) (lf 17114587343)) (lf 3260687))) (node (node (node (lf 10268778629) (lf 3473749) (lf 10268778629) (lf 10268778629)) (node (lf 11812520100) (lf 6641602571436743295004) (lf 11812520100) (lf 11812520100)) (node (lf 1062962225558880396) (lf 8486511192379956658252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1621357445551800420) (lf 891795196571336726) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14027202705) (lf 774702707851493400) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 5704933397) (lf 9150639026026098540640) (lf 5704933397) (lf 5704933397)) (node (lf 9372026984762365821102) (lf 882802290967740464) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214797335) (lf 1026937272333533268) (lf 2214797335) (lf 2214797335)) (node (lf 171527438237720) (lf 9371765743541136310324) (lf 171527438237720) (lf 171527438237720)) (node (lf 15101272279) (lf 8191246156226359771144) (lf 15101272279) (lf 15101272279)) (lf 8121032793)) (node (node (lf 123705863938201) (lf 8486313005409049673752) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511622) (lf 9371864823832450269238) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 141302345490641) (lf 6124994653782087483412) (lf 141302345490641) (lf 141302345490641)) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 9150422813661565763608) (lf 12013887651) (lf 12013887651)) (node (lf 14564335753) (lf 8855464076158700388406) (lf 14564335753) (lf 14564335753)) (node (lf 15772442787) (lf 972858890352525332) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 3457383) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 9371756723147742019612) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 8855401042256591503444) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458690218) (lf 7969786158045244817434) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 86321931657363) (lf 1026906486007955484) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450129) (lf 9371756731943835041836) (lf 1450129) (lf 1450129)) (node (lf 47834326425623) (lf 134700107366420) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011597390000) (lf 1071978764487688286) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 720660063086346376) (lf 1144037459715145824) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2105521) (lf 8412670159695316156468) (lf 2105521) (lf 2105521)) (node (lf 14161633435) (lf 7231790286609372577804) (lf 14161633435) (lf 14161633435)) (lf 1153061708850118878))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 9371900836136794882072) (lf 11611185285) (lf 11611185285)) (node (lf 15772262603) (lf 8412670162993851039802) (lf 15772262603) (lf 15772262603)) (node (lf 9003074083391570215076) (lf 7305649325995941199894) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590002182) (lf 3441009) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948559) (lf 9150621005030519259220) (lf 16174948559) (lf 16174948559)) (node (lf 62129856929895) (lf 765702103586127908) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6641530511650192507012) (lf 1035926879402246196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 8486457131592242069548) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 6124994647185017716744) (lf 122609976631495) (lf 122609976631495)) (lf 2007269)) (node (node (lf 18143888236557) (lf 1144050653854679160) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8855446060660679245876) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 8191048000041778364428) (lf 69825364418639) (lf 69825364418639)) (lf 3482023))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 9150611964845915668504) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 7896161338824648720460) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143297191) (lf 7305703369191469744150) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 9371900838335818137628) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9150666042126304673878) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735759) (lf 999890383721447462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615582834835) (lf 1116992772206690358) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 9150666019036560490540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603545) (lf 7969714090555602108424) (lf 48934106603545) (lf 48934106603545)) (lf 16712130775)) (node (node (lf 2080595991) (lf 7527046284777389129752) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 9372026952319524274228) (lf 15369674949) (lf 15369674949)) (node (lf 6510338137) (lf 792710507210866700) (lf 6510338137) (lf 6510338137)) (lf 3211543))) (node (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 11812503688) (lf 8264916049926136627228) (lf 11812503688) (lf 11812503688)) (node (lf 5436465223) (lf 9371954907919625748556) (lf 5436465223) (lf 5436465223)) (node (lf 1925227) (lf 8781559988681230073878) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 918817895927611416) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 9371972895929856196636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704818709) (lf 9372063005305799114848) (lf 5704818709) (lf 5704818709)) (node (lf 62129856913489) (lf 972874283515314224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893719) (lf 1080980467862077524) (lf 5972893719) (lf 5972893719)) (node (lf 172627285393434) (lf 8486340042399976734772) (lf 172627285393434) (lf 172627285393434)) (node (lf 14564384921) (lf 7969903241739952013320) (lf 14564384921) (lf 14564384921)) (lf 1153058410315284696)) (node (node (lf 10805780625) (lf 9371756720948718764056) (lf 10805780625) (lf 10805780625)) (node (lf 15503777987) (lf 8486457137089800208438) (lf 15503777987) (lf 15503777987)) (node (lf 1013431976446263456) (lf 675621314945531924) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326241))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 8264961083723387158552) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 8265105215404137693238) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913040483) (lf 7969759133148945661972) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3375457) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 6715425576528734748700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 8634112166567665778764) (lf 7449731147) (lf 7449731147)) (node (lf 1630361895557480490) (lf 8781623039076013375510) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403111059) (lf 1035911486239457304) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 9150666010240467468316) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109332) (lf 9372063007504822370404) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1657386792662138928) (lf 8191327255104513048646) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48930482233353) (lf 1035945568885194763) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550758555) (lf 7822338320538517733428) (lf 12550758555) (lf 12550758555)) (node (lf 16711885013) (lf 8191327221019652587528) (lf 16711885013) (lf 16711885013)) (lf 2007277))) (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 55528357404677) (lf 8486421091800106762264) (lf 55528357404677) (lf 55528357404677)) (node (lf 118761216065672) (lf 9150639002936354357302) (lf 118761216065672) (lf 118761216065672)) (node (lf 1603338648727339076) (lf 8781343815899115896854) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 918828892453732493) (lf 3359083) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064422562) (lf 8486322014807327686684) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192783) (lf 8634085149367948017748) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726117) (lf 7674737335355692335136) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136283283) (lf 1116978478555529244) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 8633895976193365557292) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 5534653800828964536328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007267)) (node (node (lf 972865490711117960) (lf 1144039658738401380) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4765294659) (lf 9371900851529957670964) (lf 4765294659) (lf 4765294659)) (node (lf 122059885199514) (lf 8191020978444014092300) (lf 122059885199514) (lf 122059885199514)) (lf 17249018097))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 8855401009271242670104) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053955576194228418) (lf 8265105217603160948794) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61029942616103) (lf 7231871356900223533078) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 8633995046589074866204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 9150666041026793046100) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324327) (lf 1071946878650482724) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230220957885309060) (lf 1116991672695062580) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557072917) (lf 8265105209906579554348) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068439) (lf 7969669054559328321544) (lf 135804653068439) (lf 135804653068439)) (lf 8121147495)) (node (node (lf 88521223397525) (lf 7822122132363240767512) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868503918561476612) (lf 8855464075059188760628) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321423) (lf 7969732107153134878732) (lf 15101321423) (lf 15101321423)) (lf 3293449))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 9371981900930087698456) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 8855392030659290234956) (lf 130305886871693) (lf 130305886871693)) (node (lf 1108012517094375590) (lf 8191237156723686408214) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 9371909845535072895004) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 140203773485263) (lf 882798992432857130) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 963853893275631750) (lf 1035930175722176523) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577388695) (lf 7896026217641687826484) (lf 16577388695) (lf 16577388695)) (node (lf 53332287332377) (lf 747672311913824264) (lf 53332287332377) (lf 53332287332377)) (lf 16577781975)) (node (node (lf 53328528777241) (lf 9371720692151699734552) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 9150422830154240180278) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510288977) (lf 7969930265536739541004) (lf 6510288977) (lf 6510288977)) (lf 3375385)))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 8855256894083166552088) (lf 11208532131) (lf 11208532131)) (node (lf 13356277897) (lf 8412724203990356328502) (lf 13356277897) (lf 13356277897)) (node (lf 15772459235) (lf 8191147083631627206676) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 7896017197248293535772) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 9150639015030982262860) (lf 14027448523) (lf 14027448523)) (node (lf 130307900334251) (lf 7453205266386399789082) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 14161240211) (lf 1116976279532273688) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 7527082324569524437036) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 9150666053121420951658) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 8781650087062056714310) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929301) (lf 1026943869403299936) (lf 88520954929301) (lf 88520954929301)) (node (lf 2089147) (lf 8486421107193269551156) (lf 2089147) (lf 2089147)) (node (lf 15101272217) (lf 5534689831825006821388) (lf 15101272217) (lf 15101272217)) (lf 210015244697710))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 7896161310237346398232) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 7822338323837052616762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1603338648727093284) (lf 7453205264187376533526) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647185) (lf 3539307) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 9371765730346996776988) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 8486529211176512684116) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177933) (lf 936836690403262496) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516071190661) (lf 1116987274648551468) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 8264979109117012951084) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 5534689829625983565832) (lf 119311441748119) (lf 119311441748119)) (lf 2023635)) (node (node (lf 10404224882845061103626) (lf 1080990361923141643) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13356277955) (lf 8634040095779488186420) (lf 13356277955) (lf 13356277955)) (node (lf 696397) (lf 5903633720499123699724) (lf 696397) (lf 696397)) (lf 2105585))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8486511163792654336024) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 9150593969139103825978) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798886) (lf 7969741119849947774998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140957193) (lf 3424633) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 7896161312436369653788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206673) (lf 8486511197877514797142) (lf 15101206673) (lf 15101206673)) (node (lf 132507192090855) (lf 8191246172719034187814) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832447000599) (lf 954863185621057590) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152566751380) (lf 8855446056262632734764) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 5903651732698609958920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800663)) (node (node (lf 87971467575444) (lf 8486204919017992585240) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369543875) (lf 8855473082258443518004) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862863) (lf 747674510937079820) (lf 140202833862863) (lf 140202833862863)) (lf 3162383))) (node (node (node (lf 1188959098322862084) (lf 3293521) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637129) (lf 9150666008041444212760) (lf 11879637129) (lf 11879637129)) (node (lf 1062963875027697860) (lf 8412679180088710447180) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66527500755045) (lf 7674737329858134196246) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 123154362793995) (lf 14026940553) (lf 14026940553)) (node (lf 1433767) (lf 8855446047466539712540) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 9150621011627589025888) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 972870984980430890) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 1117004866834595916) (lf 1253401) (lf 1253401)) (node (lf 8120623157) (lf 8633895980591412068404) (lf 8120623157) (lf 8120623157)) (node (lf 14564384981) (lf 7453376393276635529224) (lf 14564384981) (lf 14564384981)) (lf 2039929)) (node (node (lf 10625756950164750401552) (lf 7896017195049270280216) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12027664488512300269574) (lf 8486421108292781178934) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179345) (lf 972854492306014220) (lf 123710025179345) (lf 123710025179345)) (lf 3277083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 7822257240352062128152) (lf 11476983971) (lf 11476983971)) (node (lf 14564335813) (lf 9150593966940080570422) (lf 14564335813) (lf 14564335813)) (node (lf 15504007363) (lf 7674755343157132083220) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 3359079) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 8633886960198017777692) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 8412679184486756958292) (lf 13893198023) (lf 13893198023)) (node (lf 131407411765419) (lf 7969741122048971030554) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 954848891969896476) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 8486313016404165951532) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 1103469878763061256) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 8781623070961850581072) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520954912905) (lf 1080987064931844192) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114292407) (lf 9371864822732938641460) (lf 17114292407) (lf 17114292407)) (node (lf 14967005387) (lf 6124985642184786214924) (lf 14967005387) (lf 14967005387)) (lf 17114783983))) (node (node (node (lf 4630585349) (lf 3227961) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8634031073187070640152) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 9150503897146556252218) (lf 129206509478091) (lf 129206509478091)) (node (lf 1099008066820260036) (lf 720658410730946582) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 8412553052910864777244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573325) (lf 9371972926716181774420) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906480301) (lf 1071944679627227168) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 963869285364187188) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 7896161321232462676012) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 8781316786604770230280) (lf 135804250415303) (lf 135804250415303)) (lf 1728691)) (node (node (lf 12550627475) (lf 1144040757645852683) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 8412724202890844700724) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001999) (lf 8781325796003048243212) (lf 53332690001999) (lf 53332690001999)) (lf 3252619))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 9371954879332323426328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436448837) (lf 9150611983537613340730) (lf 5436448837) (lf 5436448837)) (node (lf 127008828350631) (lf 7305676347593705472022) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 3539321) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8634031075386093895708) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 9371954913417183887446) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 8191327237512327004198) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546404981246148614) (lf 1035927978913873974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405351) (lf 8855473077860397006892) (lf 3691405351) (lf 3691405351)) (node (lf 1777753) (lf 7305631303900850290696) (lf 1777753) (lf 1777753)) (lf 7986667575)) (node (node (lf 2214846491) (lf 9371648634557661675544) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 9150639001836842729524) (lf 14295867589) (lf 14295867589)) (node (lf 140202699579599) (lf 765688909446594572) (lf 140202699579599) (lf 140202699579599)) (lf 3293455))) (node (node (node (lf 1122437) (lf 3490133) (lf 1122437) (lf 1122437)) (node (lf 96768164659336) (lf 6715389547731715719196) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062963875027648652) (lf 8634085144969901506636) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1621361843598311524) (lf 8781541974282720559126) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7674638256168252833928) (lf 810731504870522904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695688749) (lf 8634103132980131954716) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 9371999954911015813216) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762097385646) (lf 8781541988576371720240) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 48930482233367) (lf 1035944471588290644) (lf 48930482233367) (lf 48930482233367)) (node (lf 171531867439128) (lf 7527109350565335220276) (lf 171531867439128) (lf 171531867439128)) (node (lf 136904298930391) (lf 891787499989942280) (lf 136904298930391) (lf 136904298930391)) (lf 1693419988264484952)) (node (node (lf 10805813393) (lf 8633886957998994522136) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 7896161326730020814902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 7305586274501646270484) (lf 123710025113761) (lf 123710025113761)) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 7822338305145354944536) (lf 15235113123) (lf 15235113123)) (node (lf 118761216065732) (lf 9150611981338590085174) (lf 118761216065732) (lf 118761216065732)) (node (lf 8634112179769926238370) (lf 1071938082557460500) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552966797) (lf 3178857) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 7527091322972686172188) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 9150548947436481200212) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458493610) (lf 8781559990880253329434) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190675) (lf 1035913685262712860) (lf 99516071190675) (lf 99516071190675)) (node (lf 1974449) (lf 7527091331768779194412) (lf 1974449) (lf 1974449)) (node (lf 52232641372183) (lf 1103469879702585366) (lf 52232641372183) (lf 52232641372183)) (lf 974947)) (node (node (lf 7969714099905612644488) (lf 1035953267681312868) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2105505) (lf 8486457135990288580660) (lf 2105505) (lf 2105505)) (node (lf 14899888330) (lf 7305577262904345001996) (lf 14899888330) (lf 14899888330)) (lf 17249067257))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 8265105198911463276568) (lf 15369347237) (lf 15369347237)) (node (lf 13893198019) (lf 8486457139288823463994) (lf 13893198019) (lf 13893198019)) (node (lf 1099008066820014244) (lf 7453223278585886048278) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 7822338307344378200092) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 9371981933915436531796) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574827) (lf 7969786163542802956324) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822122132367603810436) (lf 1035926877187244043) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6863008549520194945170) (lf 8634031084182186917932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631447) (lf 7231799291609604079624) (lf 122609976631447) (lf 122609976631447)) (lf 2007253)) (node (node (lf 15944730714125) (lf 6346382606463792283672) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 9150593965840568942644) (lf 15235375299) (lf 15235375299)) (node (lf 69825364418591) (lf 7305631306099873546252) (lf 69825364418591) (lf 69825364418591)) (lf 3178761))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 9371972893730832941080) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323595) (lf 8265096220299510841420) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805189808295) (lf 7969786155846221561878) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 11142328842871013457958) (lf 8265105201110486532124) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1745107) (lf 9372026971011221946454) (lf 1745107) (lf 1745107)) (node (lf 140203907735727) (lf 8781650069469870669862) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118207768879251) (lf 1144014369970962486) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388647) (lf 9372062976718496792620) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769431) (lf 720650714149552136) (lf 66526963769431) (lf 66526963769431)) (lf 16712130743)) (node (node (lf 6375596059) (lf 7822194189957278826520) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 9372062981116543303732) (lf 14295801989) (lf 14295801989)) (node (lf 6510338129) (lf 8781442889593360089100) (lf 6510338129) (lf 6510338129)) (lf 3227927))) (node (node (node (lf 1253513) (lf 3490135) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 8412490002516081475612) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8486529206778466173004) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 936831192845123606) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 954846692946640920) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8855473069064303984668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544182333624451366932) (lf 9150621013826612281444) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 62129856913457) (lf 8781623053369664536624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214797333) (lf 1117009264881107028) (lf 2214797333) (lf 2214797333)) (node (lf 172627285327898) (lf 8633913994989921583156) (lf 172627285327898) (lf 172627285327898)) (node (lf 136903762043033) (lf 909801898499457032) (lf 136903762043033) (lf 136903762043033)) (lf 136905708437720)) (node (node (lf 123705863905425) (lf 6863008534118911098904) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430101703) (lf 8634031089679745056822) (lf 14430101703) (lf 14430101703)) (node (lf 1153045214564909216) (lf 720657311219318804) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195173))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8412535036313332006936) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 8486466144289054965814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181475939) (lf 8191120062033862934548) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 6862999529118679597084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 8855473095452583051340) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245323) (lf 999881587628425238) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013723795) (lf 1035911484024225803) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 9372026939125384740892) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 9150639029324633423974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792661942320) (lf 972886378143219782) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972959257) (lf 1080981567373705302) (lf 5972959257) (lf 5972959257)) (node (lf 102816283967642) (lf 7896125296833490157620) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564368537) (lf 972852293282758664) (lf 14564368537) (lf 14564368537)) (lf 17181868268))) (node (node (node (lf 1597587) (lf 3326257) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 8855355973274968883224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118761216049288) (lf 9150666024534118629430) (lf 118761216049288) (lf 118761216049288)) (node (lf 1603338648727339044) (lf 6125039690877872898070) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 918828892453707908) (lf 3391851) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 8633895967397272535068) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8855446078252865290324) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726093) (lf 7674755349754201849888) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321931657349) (lf 819749699241558060) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959857203) (lf 8855256905078282829868) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 7674476113383164837896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2007251)) (node (node (lf 1269787) (lf 1053968765702455398) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8265105214304626065460) (lf 5033730115) (lf 5033730115)) (node (lf 794709) (lf 666609717644263436) (lf 794709) (lf 794709)) (lf 17249018081))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 9150548914451132366872) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8412724206189379584058) (lf 1679437) (lf 1679437)) (node (lf 57731273252903) (lf 7305658333195195957270) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907620) (lf 8855355975473992138780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 9372026969911710318676) (lf 123709085556881) (lf 123709085556881)) (node (lf 110620845065368920025317422) (lf 765703203097755686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 1116991671687872523) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 9150548925446248644652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804116066455) (lf 8191029983444245594120) (lf 135804116066455) (lf 135804116066455)) (lf 8121147479)) (node (node (lf 88521223397517) (lf 7895909108658213191704) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940561512599404548) (lf 9150611980239078457396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114603743) (lf 8191093036038052151308) (lf 17114603743) (lf 17114603743)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8855491081263790243864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 9150539935839179931724) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108016365720617126) (lf 882787997316579350) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8412724189696705167388) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 9371972933313251541088) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 8191246174918057443370) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7896026202252887867526) (lf 1116994971229945914) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 8781397851398063046664) (lf 66526426865689) (lf 66526426865689)) (lf 16577781943)) (node (node (lf 10625473221738958618640) (lf 6862999526919656341528) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377182341) (lf 7822338321638029361206) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510223393) (lf 936825695286984716) (lf 6510223393) (lf 6510223393)) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 9150404799263056248856) (lf 11476967587) (lf 11476967587)) (node (lf 14564335815) (lf 8486511180285328752694) (lf 14564335815) (lf 14564335815)) (node (lf 15369789635) (lf 792714905257377812) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8264952078723155656732) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 9150666036628746534988) (lf 14027448519) (lf 14027448519)) (node (lf 130307900137643) (lf 7674566195271317061658) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7748434236364146507923) (lf 1143997877296545816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450157) (lf 7822230229749414133804) (lf 1450157) (lf 1450157)) (node (lf 48934106587207) (lf 9372063010803357253738) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507191877809) (lf 1071965570348154950) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520954929289) (lf 1035951068658057312) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499311) (lf 8633995059783214399540) (lf 1499311) (lf 1499311)) (node (lf 136904298930329) (lf 5682263784414951669772) (lf 136904298930329) (lf 136904298930329)) (lf 210015244697694))) (node (node (node (lf 872488965) (lf 3473717) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 8265096191712208519192) (lf 12148056227) (lf 12148056227)) (node (lf 12175328513094792527882) (lf 8265060181606887161914) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130307497681061) (lf 7674566193072293806102) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 385035) (lf 3162479) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 7527109337371195686940) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 8634103163766457532500) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177901) (lf 8781587015776552484896) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108257235077) (lf 819754097288069172) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 7822338316140471222316) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 5903624711100845686792) (lf 122610110881991) (lf 122610110881991)) (lf 2023603)) (node (node (lf 102814874558611) (lf 1117019160485757030) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 8855401024664405458996) (lf 13624713411) (lf 13624713411)) (node (lf 696349) (lf 7305586270103599759372) (lf 696349) (lf 696349)) (lf 2105569))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 8634085116382599184408) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996997) (lf 8486529196882861523002) (lf 5167996997) (lf 5167996997)) (node (lf 108203214755541699262988326) (lf 8191102048734865047574) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 8634085150467459645526) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735787) (lf 891803992664358950) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 963870384875814966) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098977826827436180) (lf 9150593961442522431532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 7305604282303086018568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800631)) (node (node (lf 87971467575436) (lf 8633778871607937433624) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111747289283) (lf 9150620987438333214772) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 7453250294686092181516) (lf 14967038159) (lf 14967038159)) (lf 3211535))) (node (node (node (lf 1188963496369373188) (lf 3342673) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879620745) (lf 9372026936926361485336) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 9150548943038434689100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528037642343) (lf 7969885235038023893014) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 126452897726475) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 9371981940512506298464) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372026984762366017710) (lf 8781623050071129653290) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910037) (lf 963886877550231636) (lf 1677910037) (lf 1677910037)) (node (lf 8120623129) (lf 8855256909476329340980) (lf 8120623129) (lf 8120623129)) (node (lf 136903762043093) (lf 7674737322161552801800) (lf 136903762043093) (lf 136903762043093)) (lf 8121147497)) (node (node (lf 88521223381137) (lf 8264952076524132401176) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736546106338197510) (lf 8855355989767643299894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141302345490649) (lf 1071933684510949388) (lf 141302345490649) (lf 141302345490649)) (lf 3326235)))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 7896044216647034552344) (lf 12013854883) (lf 12013854883)) (node (lf 14027366537) (lf 9371954895824997842998) (lf 14027366537) (lf 14027366537)) (node (lf 15504007331) (lf 936830093333495828) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3408231) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 8855247889082935050268) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 8486466160781729382484) (lf 14966972619) (lf 14966972619)) (node (lf 129207851638955) (lf 7453250302382673575962) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801155093) (lf 963856091224653852) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 8855247897879028072492) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 1103496267042521096) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445818464107209818288) (lf 999913473465630800) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119307817394325) (lf 1117015861950873696) (lf 119307817394325) (lf 119307817394325)) (node (lf 139650460467374) (lf 7896161325630509187124) (lf 139650460467374) (lf 139650460467374)) (node (lf 14967005339) (lf 6272559594774731063308) (lf 14967005339) (lf 14967005339)) (lf 17114783967))) (node (node (node (lf 2483134469) (lf 3277113) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 8855392002071987912728) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980291) (lf 7896161328929044070458) (lf 13758980291) (lf 13758980291)) (node (lf 1099008066820260004) (lf 8781370837496880168982) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647199) (lf 3375473) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 8633913981795782049820) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132505178595533) (lf 8634112170965712289876) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 7969759141945038684196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 1008905281637974068) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 5682272789415183171592) (lf 119311441649815) (lf 119311441649815)) (lf 1108019663920054450)) (node (node (lf 102265051635858) (lf 1117021359509012586) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161600707) (lf 8486511179185817124916) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701911) (lf 7305604284502109274124) (lf 69825498701911) (lf 69825498701911)) (lf 3318163))) (node (node (node (lf 73735) (lf 3260743) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 8486529178191163850776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9150620990736868098106) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941383) (lf 765694407004733462) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 8855392004271011168284) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 9150621006130030886998) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058063) (lf 972868785957175334) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279848181766) (lf 1035927976698888203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405335) (lf 9150620983040286703660) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348821) (lf 7453205256490795139080) (lf 53332287348821) (lf 53332287348821)) (lf 17114800375)) (node (node (lf 2214846487) (lf 6641602569237720039448) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 9371999930721760002100) (lf 15369609413) (lf 15369609413)) (node (lf 1144037465621446862) (lf 7969786150348663422988) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3326223))) (node (node (node (lf 10268844169) (lf 3359063) (lf 10268844169) (lf 10268844169)) (node (lf 11141415048) (lf 7527046286976412385308) (lf 11141415048) (lf 11141415048)) (node (lf 1695823) (lf 8855446073854818779212) (lf 1695823) (lf 1695823)) (node (lf 1621361844068098150) (lf 7674755344256643710998) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1204243) (lf 819738704125280280) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 8855464061865049227292) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973385285) (lf 9150666047623862812768) (lf 5973385285) (lf 5973385285)) (node (lf 9372022478413690945710) (lf 7969930285327948841008) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910025) (lf 1035944469373550603) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 7822257255745224917044) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 8781541966586139164680) (lf 123709622509721) (lf 123709622509721)) (lf 1153058410315284696)) (node (node (lf 123705863938193) (lf 8855247886883911794712) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893165251) (lf 8265096208204882935862) (lf 13893165251) (lf 13893165251)) (node (lf 123709622460577) (lf 7969669061156398088212) (lf 123709622460577) (lf 123709622460577)) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 7896125281440327368728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972891882010476680) (lf 8855473083357955145782) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523460) (lf 3228009) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 7822239228152575868956) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040845519) (lf 9371909876321398472788) (lf 16040845519) (lf 16040845519)) (node (lf 1062978719843958954) (lf 7674611234566125731872) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117108257235091) (lf 1035913683047514123) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686353) (lf 7822239236948668891180) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 1103490771094913056) (lf 65426780905495) (lf 65426780905495)) (lf 811059)) (node (node (lf 972865490711134356) (lf 1035953265466703883) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17248428193) (lf 8634031088580233429044) (lf 17248428193) (lf 17248428193)) (node (lf 14899888282) (lf 7453151215494289850380) (lf 14899888282) (lf 14899888282)) (lf 17249067249))) (node (node (node (lf 9463472261) (lf 3440955) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 8412679151501408124952) (lf 12148056197) (lf 12148056197)) (node (lf 129206509461699) (lf 8634031091878768312378) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892455) (lf 7969732112650693017622) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8265060165114212745244) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 8855491114249139077204) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574823) (lf 8191147092427720228900) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957885309074) (lf 1053941277911760948) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7305586267904576503816) (lf 118211661586583) (lf 118211661586583)) (lf 2007221)) (node (node (lf 1946378261) (lf 6641530511643681980440) (lf 1946378261) (lf 1946378261)) (node (lf 8338874188302428700867) (lf 9371954894725486215220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393488019486) (lf 7674566187574735667212) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211529))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 8634112137980363456536) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 8412670172889455689804) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720846534) (lf 792716004769005590) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 8412679153700431380508) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485287) (lf 7969786166841337839658) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 118209782161559) (lf 954865384644313146) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388631) (lf 6863008549512073887796) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348761) (lf 8781370829800298774536) (lf 53332287348761) (lf 53332287348761)) (lf 17114783975)) (node (node (lf 6375596055) (lf 7895981166252251250712) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 7822257256844736544822) (lf 15369543813) (lf 15369543813)) (node (lf 53332690018385) (lf 8781532961585907662860) (lf 53332690018385) (lf 53332690018385)) (lf 3277079))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 8855211860285916020764) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8855464088253328293964) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098570) (lf 8781587010278994346006) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 963853892201398296) (lf 10403094675) (lf 10403094675)) (node (lf 1369155862660497424) (lf 9150620974244193681436) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311307530389) (lf 9371981942711529554020) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 1071953475720249392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677893641) (lf 1144030862645379156) (lf 1677893641) (lf 1677893641)) (node (lf 1414162721943142426) (lf 8855274923874838855732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272277) (lf 8781559980984648679432) (lf 15101272277) (lf 15101272277)) (lf 140754200461528)) (node (node (lf 15100813465) (lf 7527091320773662916632) (lf 15100813465) (lf 15100813465)) (node (lf 15503843527) (lf 8855392018564662329398) (lf 15503843527) (lf 15503843527)) (node (lf 1153045214564843680) (lf 8191093040436098662420) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p41370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd644044863908a218a847c4c108d91f9e46b87e6a11b009c1f4508b80520fa2844c4010a9d1f4e24d866881771f4c05d50878b1a1802842c0f32107123c064508181e61f2624880c8811f1f24047507f81d6032283ec49d019141ee2658600a0f3015c7ef50778dfe12b283ac8510f793d5e02b8f56a0e71bfc17f5071895e16a42565027a04e07aa837c3ab20993f9e7f380ba9f770b5c7dd506b81e641aa836c85310bf236442f506b85be03223e6c05701761f3446b87bd00da00147df431986320322834c04b0141419e07990129fd302ec7f48152a0cb0d841cb501380c60b84064407180e2404c0f5506380ae001c03650618bb212ba82fc0ef0191417626180c8a0b7035c24087b49eaf0bfc7ab8fba9ff311e402b8ff8a0b3015c1f7505781761f3446b88650959415626480c8a0a70bac152406b80ae001c03547d78fae02ea828c5d903d5413e02b817102a5413633e842ea097178c79f47b580ae1ed23dcc51d090e1ee41f950498f9a02ea3e0c7c1118e208c17f504780ae01c2822c0bb0f9a235c3de806c9f7f3efc128504382ee2022820cf5705fd230e46d88c30e4140fe10782cca073015c81c503da022208a81dcfb900e140e60198068a06f05c406a82d3101140d602b806a9fe7015c01a806a9fa3178c257480980ae3fcc4408809049e003c0028fd09fe7015c3e287e11fe53f9e7f38254a0670b8c1cb50319fd61faa817c0610a660592426c8c71099216e422885a8f931f2405d47cf8f9e02ea79fc0bb095e3cfc3e6502d85ca1c42815d01303cd0a0e0418282a053238441ec8db1079409e7f587f4a00b039415f9004a04b07c40e65023842a0b9c152502191ce27d45cf81151529239e4738113022e2b52473ca350232273a466c8cf11991f563ea80ba90fb21f444388e690e3236c438501f8e9a16dc3c7501d94160dc45b6501b9f6e0e8280cc32906f53ede0718fb691bb237c46e8f9ea02f03c480ac49301912d560708b54901b235c4064805918e2012809c7f52023231c3e0500b80b6402a807c17103cd3f6e02c80bb1fd2056241dc8df10751ec6142880d0f623f6a806c80f1fe20bea805c03100d11f2e46c87caa0133c8c44450078c4e3f2e3908fcb11114016024809e9ff7020c02d820b1ff60a1440188d9101d3f9e7f38804a00707e41d0500180b63fea3e4c7cd11ae1f227f1c04b01452d5601f809e90ab00fc02081d090031af45aa47b990b602ec3dc87d68f6f200440487b10f6e1ef442c8fe28fa31f4405d47b581761f343e887b10f6a1ef442a8fe39fc601b27ffc8c710a93ff6404888110b13fee10582509ff30eac1f74ff7875614741fa4ff585d20a923eec05901ae05dc05d87cd0fa21ec43da87bd0fba3fce034800302a10bf617e80ba9fe323644104fef891a03227f6cfe901753f967f280ba9fd7231c3ee4fe98fba3f9e46387d09fcb1f4c7a7815085fb1f5417e88258f6e20927f1c00707dd3ede0e58fb68fb3235c3ec4fe180b200cc06a81711fbf01a47dcc0bb1f721ef23f6c8b10fd93f367e688009fbb076c0a84fdb903e0be27ecc38f01913f5e46b88008fd323643f4485191ae21427eac39705c60e827e9c0fd02c51f7e3ef88b1100d3f460a880691f9f1f647e6c8d70f793f2e46f88c09f931edc4044fc783f217fa7e2c2ed06d13f0e47088a791b6229a7e0c0dd03cd3efe40480bb0f6e1f527dec2e905413eee105824e9f73235c3e64fb7808e027a45ec0bf072d1eee3dd88bc9f6b1d0c3c68f259e4a1dd27d9c4a308d93ec6120834a9f5f1cf41ea85029f133e2441d4fad842e086439b4f618eae1ce47b047778e7216143bb4fab83f63ea618d83a09f4f01f413c4fa580f207ec0d14fa382be0da27d0c09308e93e7e3a1878e9057236c4154f9d82523e6639f8f989f37133c0644f9986560d327cbc75d1f053e5639c87a50eed3e4e2bd854e9f2338640154f8f8e9e1e3a7c6c12b03993e2e39e84db0ae204ac2824f8991be20a259cc5a716713e1e39e832d02620d327c2c75b0af23e0e3d48f7a918b23143904f8189921c5a7bfc0f107413df639c87590ef13dee39c87769ef307e4300487791be21da416c8cf10590c36190830d01913dde01280270c393dd604981f7039d3dce0fa8093039d3dc63aa855f029a148a7b7c7250f0d3db6174829c9ed70b9c14f4f698d620f842364f678d4e10ec2364f658f161c0c46e88df116d3d8e39d85029ec31e743bc4f5f870e083c7aec2e9053d3d6e2a1853b021d321e1a4810102750d2e39f834a98fb31f463fcc7f0cd619c46444c7f991e19b46434c7d990231fc3378c7c8eff1e9c3bf4f5985f63d5e40088d7103d3d563d187869ea703041014f5190ae3d3e45887de9e9b0cb41a54f4b818a00aa70cc21104261cda709c49f019137e670c8df90a2a384a7a4c7a90efd1df63ac877c9e8f03a40c782029e8b03f409e4f438b161dfa7a0c7390efd1dee39c87570ef53cfe46b88648aa30b9437a454b8aa21cb42a545f38be61e1a79ec2031e771ebc3c34f398812152a11bc249046e00aa79bc7270f0d3cd617582a09e67085414e4f319196222e46d888a9e5f1c9c796c6b50f0d3cae374865e9e53196c78e4f27897213340644f2591923c8e46f88dc9e433c84653855919a13c862ae856319353c7e26f84e100553c7610a82e704cd) (q (ReplayFast.packedGroup 6 0x45d44c88081010616b42d88977123e171c26e859f036625941be89ad010a020c41f8841119a228c341868522d61ae438e899f0f36462439787630eae15544ab89b123231dd4338836d133e3ec449e518f8e4e42ba8c6c671133e462e2bf918987b6140a8c3c7750aaa15841b68505120e04c449e51858ce21dd28c1d16b2056267a8c0c4a322ff15fc2fc517d862e0e828b6c84322d945ee392869aa2f30a4c34d5175a2d2169c8ba51778c1a18da8b6c08101060df48b6517592ee45ce39e8786a2e30c9c1bf516f8d4e1ac44d4916b133d45b61c68964a2d702140419162a2d3021403f80830b5216ac2d3896b123e25dc35a86a70d6224ac4d4899f0c0e1a14456881b056a0884111893d026e0d428b3c8cd1151459604280830d561a8c4cf89a922c7181c342516185d20e141cb515f80b621647ff8fc90fa2002c128515d810a1214443515b81c603228acc3ab22af0fbc8aad07500d9454e07887c8a2a3016428e88c11ea205628a7c035229b035c036514b8c261a628a4c03507de451e83a9034a28b00fc0505143820a427a8a0c5cf227f138c2ce513d820a06da89dc6b508e544e606080bf21aa44de30986f2a26b1bec32186c6a26716342fd513182160cb40db512f8e6e3864015860f049544b627185c30b3944ae0b1816b0a660692894c0ff038a06da893c7730ced438e35290e2a24b06dc086859ca01b0aa4104900ca23f1e8488f50a18c364282891c0270202040c20386518ca2195c39b51218c3a1cda88fc5730b9617e21dbc3b9076e1cda88ec467221d446e42d83eca2333f3412851178db61e6a88ac32b0695444e24d8406a2231f1c43784aea21f0e7c3c3510d8d4e1a7a885c60d0c69442603080c880d303340178068a20f18143155105819a00bc81a51038d5a1e1a880c2e3210143fe1cd87868fff082414287ff045143f609e814502020d2a87dc6f50de6184c34f50f98ada136c7d750f7874a0fb287ac6d1019143ce3de9046a1e303f40b550ef80c24292876c25121d7004c1f750df893e437a874c35304a9439e1b2835f0e6d439616986450dfa1b1a709c2f11c25438e306869ea1c3184c33250a38556034485150b7a16e3eea86fc79921a943761ac8fdca1b70c9c1bc42c385861e1a86cc447078d3d6616986450dfa3d6412850d78a3a056286ac2f10de9434e3c183a0a1a30484117802aa19f209417f50cd8d3e183430d824aa1970eb420350c98f460e82863c63f080d431670c824aa1873f243e29046a183191c7e89000a17f0e941f750bd891e101a85dc6a9058d42e607e8162a16f201c40e8372a16b132c38d50b385e241f2858c4c10e354036168900d050942be3538786a15b0094083834d049542ae1eb86b11ede18d284dc3591f761f7c7ee508585e20322837c7d91fb9416e8089046a0b311ec443504f82fe40d2826cfcf20691ec606882ab010608243d8504987660ec439b503780920b0c23580a29ffb40d47e78fdc8ef71e743bd4ffb8f421d842e5879a9fef1e947a04811873a1e1a3ffc7ff10213f9e02381cb21353f860b690469fa33ff41f74fbf8ee60dd27abd01100d901c602b80708f630b443d8408f80fe023a7a1c05b1f7d237e02d8fe691b7021482d48d985a63d5a3dbc05d0f6d235e0eb8fe0919f11f47e848c7810a4132462c08520dd23062418ff6917f019484248b583ae413a459c1d7206d22c623d9058915f0b5c7fd48ab8e723d0a036c05700d901be02b806e835302040d4424f80b6093a142c083050906ae04081aa835b02040d643f180ba0fc21f7c05d07dd10b6042842c87db01741f643f580ba0fd21f9c05d07e5094e02d825284af016c12b425180b6094212ac05b04a9056602c815882a701640a9415580b205520abc05902ad054602c815088570214215408d80fe0232143c083050d10be042842e914b233c4624899919e226243dc8cf10f520ce4678832911b233c446481591b6205200ac8c70029227e463889e906b231c41a47ff918e1ffa443c8d72091217646b88ae908f235c42e4843908e210a418c8471061206e423881a90eb221c43a48a3917e22aa44dc8bf1135223e45f888e8e43237c39048a191be229244ac8df1129211642288b4910721144514881908a220a437c84510dd213e422884e90ff2204459484b9102228241cc881107120de458887e903b22c441b47f791621fda3fec8d910951ece46c87fc8e43230439042dd903a0b7200ac7b3002942a606a806980ae01a27ddc05b1f753f7607d80591fb91dde3ac87768eff1ce43bf477d8e721df2643c04d190d3d2639c8f488c6f1cec31b434f8e7e0d3a794c0631e51099e03182668a0b1cf4282416380c2058a0b4c06102d105ae030816a82cf01840b3416580c2059231ac73b0c6918f639d863c8c731cec31c463b8e7618ea285c73d0a15141e39e85068a071cf428145098e7a14221a6c73f06990d4639f83508ef31ce43bc50a78eb23e527a6c73f1e993c760318f1ca14b0bc480a50a385a2020c3d8502b8d621e1a034d02b00d13f4e030818d1fa501c62f48070a14318640154819917e2062805c0d72015426e07180a1013e426c101509f80c2063c0b1509d8d6a0b1a7f8c0db05f1203e7f8880ea1371ebc79650998d6a11b284bc5f10405101e0328406a12b175c849c4e30b45410e06b9042a123) (ReplayFast.packedGroup 6 0x26c42d785b10b5625dc4b589910b0207da40bc7310c6901fe18c89b10e7201fc8f741f789ba3eba03fd165135a07dc4da878300fe267c8d786a5114626a447286bd03ee26d418c89b10ef21d043c6407fa2ca26b418c89b103ee26d40408085010601fc35486b5135225ac8d686bd115a210c8b485ad132225dc8d3858109ba259428181b307963a5c2cf85c508890ace26e850280ff24ac74e8111063226c403f916f12d645a42d6899112ee160426e81370a0624f41e0881680ff1e0c03f8083115a206c159916905e6400c4c851659d3a0c644d8873900fe020c3d287870d5e1aac8b286ad1256267c456896b103616b415a919512ed3a7618c89b11d3a26442d389770b0a261274ec31913621e9c74e89770b5a25ac2c584bf1ef147be3d487869d3b162c4c24e979d2e3a7417586eea3db1a8c3c351eb8c0217f488083a0a3d3140c3968f7aa3c7189444688a8a38f1e943c3481780fe020c11182b5102e20b444683470e3e18aa8ddc6ab0e35465611181371279255e07380a2920f1cac31b48ef8eb63dea18cc31912ee23bc4ab89070b0e261626e850486330c644d485ad12d6169c4c8919522d615644c2495791de0dbc1b88956a32b46ec4cf9195119607dc4da8743238d470e25f91b983fe1ebc300516b887644b218cd16b12d60c648b5896b11de1374282857f0b5226428b5d1bb133e45ac454888d0c0e465446581f7136a1d0c8dc897723861dd427b8624a38746ec4cf8671135a1ab48dc897722d622b440d807f0106169c4c887ab21620bcc18982b3125546e647791e6a32b46ec4cf88a7232a45ac4d45195a3c646e44c887ab114e45948dd899f2386247c2d885af232a25ac4bb83d51ecd470e3c387270e7a470c4bb85ad12d546e647791b8a3cf13741ea8508a3c723bc8f189912373169c4bb84dd0a1216a48dc51e391de478c4b5831909ba47962bf8504a3c746ec4cf89ad0ce2229c44588ef03ee45bc8f1897709ba14241e086250c0610ec34f86990b3a0bac2e286f4a3c7229c8b7843b23c60f048e551e3a376267c33881f7136a1d0c89689850ab21dd44648f231116189430186990d721e328f0c4dd0a1146be0fb89b5010a020c35586a5235e26b28efc32d069947760d981d0a3b7183411e8636a3b313741f08508a3af09cc30682ef0ded47563b48552a3a31ae48e7c7ad063a1c4a8ddd1bb132247448e789070b0e169c4bb51d1a37623bc8e989770b4e26428ddd1d12375474e1ed850aa39f23bc8e751d191de16348e851bb91de46ec8e8c907239f0dc449e91cd84820d428e4c7af0bf141ee3d5907a92af24f47cc8956a37707fc477919b80fa06928ccc4db0a09204e450881291df466c4bb85ad12d64664477899ea33346ec26a9199233625dc2d6896b0b4e264408891c9119621c445384fd22d60f044d491cb897e3d9a8e4d1bb2332466c4bb85ad12d6169c4c881f7136a1d0c3ba8671135a1eac3568f36a37746648cd89770b5e247c2d6896b0b4e26440fb89b50e8646ec4cf91c31196471e3ba8671135a1eac8e2c6ad063a42c28e1c83d114e469c8b58965135247060d991bf8876168a8ddd19b12ee16b44b588ef87ae23ba8ccd19b12ee16bc48f85ad12d6169c4c885550ab2159c4c28907097e170c0f985fa91df466c4bb85ad12d61ac42d7891f11de18f431a804d0c22183c015811b024246628cdd19b123e16ac4c884dd237646f62bf8502a377466c48f85b123730f544b551b787c218ea8dac7af23671cfc3c351b18b66167a8d7c9a9235b1af434151ab8f561e1a8d4c60d0d31469e040808306f9469621d859ca3471da40af857b0a9946863b4815f0ae215328cfc1b30b3d4676308802aa33704dc0959199927a0dc4483518f80fa109a8c3c7ad063a0e82433c7fd10cd45d611c8f4ca2db08e488a4dcf8f5a1e1a0fbc7a303ed36ee1e086249b6f04d42844dab8c22183c01546dd898611c22cdc4dd0b390c662d68976860f0c1c18c41fd8e461e1a0fbd16d22ea26442e391870e5a1e6c36786db0dba23bc040808500fe020c27484e309d6101c4c281f70b42111426285ff22b603246dd8db703fa14740b28daa83ef13ac396879b0db61b742cd81f7019206dc26883850bfe456c6e75187a31e247c8b691751322171c47780810106167c0d9896503ee1e6c391918706f907de36e86db019207dc26885fea32f1b74064518fa31e16bc4bb518fa2da1cf48cb916d22ea26442e3873d231e1e6c36d86dd11de07dc2ff870b0f0d07de0fb80c8a31f1cbc39e916d231e465e48f91970f0d46562629194a32f1ab48cac5b112d5463e39e807f01061e1c35586af22ca267c49588ad10360ad41108223127a04dc1a7518d825614128c3d16d1082228c8b28786a2db45d44c885c70102020c8b6918312d616b42d88977123e13742cf81b312ca0df48ba89910b8e45b44d6918312d616b44bb873d09ba167441f88cd230e1e1c343879aa30f1d043b087630eae26144ab89b1231a461a8c1c43b231e16728b6d18322da464e396859ca2db26a404280830f361ae4341916d1159460e4d491830f3612648c8c2f10de1460e8c9896b135a1cbc39187410ec21d8c3ab898512ae26c48ca89770ab2460c8c851958eae26c43b189570ec226143a087230e5a464c4b589ad22ea26448c691872307232c4539182a327))) (q (ReplayFast.packedGroup 6 0x6b279fc7011e7d37de025809e9a6334c40bb8df6a5c3156c2af856119514b7e96f89710aba25ba96fc5630ab2260296ec90100ca01842ab856311fe24342a585b31b114a6e324929aa577031406186ad25754b6e0ef851d02a54b663988508a5af019403187650cc9192e35f864aa5ab082c7a1500185ae4002969c7b310414b463578786a59f05d40eb81eaa59b007c00b873f0e7a0502965c8571ffe3d3c3e8800902a54b263058636a58f1cc4395854e8ccf181431246638cce1cac33152c58e861e2a960c43b0d314af635a809d08e9486e06280231d0d455e1d5842a9e03076c90d4edd8ec24af2764c2230c593a1e35686a3088938ce009800522ad362696085851d0e1ea49608e330eda4abc3bc87590eae4ad496292c71dba4acc7648d889dbb164447b4ec981b23b7437c84a300c6008c00b847b1d923c0476d90470f8a1f1c425886f0cf212b430f844707d13c0676e80c50186019478186f70d4648fa764cf010c8e3b22963c59112094b16251806500be0f042104d8980c6017c6c48d629e3700d481a83c70ffa1efa785c06100be3c6a769c13704053a1e3d492c1255e161403087790eb24ad46b98f0b1b123b4c32381771d0d3b4e4ba85a7131d3626030805f1a8e36241ac8ed29ae70194030805f1ae605dc73852c38d661e1a960ce330946019402f8424a57f1d749555149874a452295bc0c500ca018495b85d6a57b019403084db0a9d4ad6062875b25694aee35386f0a5730194030805f1b0a351c28a8d729c6738cc7a452b789c6153a95ac7570bad4a960bd8d389e3737c478d817d226f05cc6964f1b80c237c402f8d2f9a7205bc6974df1830605fc0bb8df09e2f095c3ef81589da7191c4aa4e339e2e4ad42c28f61018a15e42eb8f0b0aaa0194031805f255e44dc7198ed31e061c3c13c4e33818a175c030805f1c653c5e95a8f61018a15e42eb85850aaa018402f8edd255e44dc719c955131e25d44c18e3309ae07849524f0b80c6018402f8d6302ee393a76ec0c501860194031863f0dea3c0c76d8ecd0c863b72781cf031e1619147864f038c8e192478d4ed380ca018c78b8f030c8e3b4a95ac591256144de06280c300ca018c3ac87790cca199c3d29136a567019403180611ce20d6476652b19ec203140618901255e4924396875b0bae0e5c2d5919f11e14abe3ae9248a55b06cc0e652a58bd64a947b852ab80c601841958368a553019403192a78c161992952c877110908ae103885310b21ecc7e4884b0456094c1b6867480d71f0c42b806b07d94a8e34a86970cbd4a861698f42a12305dc84847b78f6e094294fc7310e6a087a94ec20725370b6c12852998a06050294bc4ab1eaf3d5c434484d88560f144268860a22f1e7c88b506585da419294ac0c1017e1e6437b529383b603ec0ac529180b2077c3ea528f81c6071c04f528d89ca4a2e1de8736831b06340b2471985ae095a38ac7150f061c62944c1c902894a1e2199140a50b15cc2fc91fd1e4d4a061009280a507126434883bd08894a0626385fea4ff49fc94089cb022e2b42940c113023228c293fc9f1152204545cd527d93b2022c4e0527b941219b450352798daa49de3af879aa4eb1d143ba527389b649c63b48736a17b108c85e8426a4df16147d7526d8c0e1892935c67f1f861e2a934c7430ee9499e0e781cd008e028a932c43b08e5498e3058634a4c31da42a4525f8f0610d423851e38d7a181c8f1867ea4bb1aec304867ea4b71ad404e82c8a4b30f341ef802aa11b006484652578b06261292ac04b014d494e44688baa4a31d64924524f84720b12926c7a90b123dea88cd11900d9492e03e827a9c3f387c0c18d369c67053471981831a8d49263d4877891df15e447745758aea23ba923c1ff033d49160ff83a0a4873c8c3c652418d561e1a91fc31d0e3548f62c38504a47701f42bd8401084548e63668712a46f01f40d15235911e20ba919c56b233148c63038626a45f13742d1522d84fe0dfc340922b914621028acc48122b10dce1b988390f8948a60f881cea44f0c3c1d0457d8eb615f47c1421b8436087439b52258e6e08741c3522389020eac1fa906d085d48862f885d6a43f03cc269521d8c920fca90dc0fb1fd148660428483110d485e0968350a42b011c15dc0e50576028a909c385036d48463a5878ca41f11843c3520d85be0ae4905c20f0539237646e88c8a4130fe401551fd80c247f2903c4e3233d4816303862aa40711342248d9aa4031c148ffc7bb11a1451e8a383ec82f3368c0bc8d8ca3fb01942a551fb81e2038c6d04e759ce639d43228e46a2ab11ec8aa83f2a01b19f480651f9805e47de226808ca3eb01340a051f38cb6099a0d4c1db01f606a28f8c2e9019147ae353869aa35f03e407d8d8e9fd301647f451a780a200aa8cac6150ece1cda8b7c0c1017e1e64379480f862a1ad404a82c885070b4417c880f05050a16168820905520a128b4c4890c860fba8b2c10502d53fb60eb8fed02ad401e1c28f6c85830b0474ec0e501453a5e04e81d2935326a41d049b5893e15424d8c5911e9126b60ff91ea93534404300499f8c0a189a4c8c64d112a22224bbc605200d25ae11c834a92cb04a41a6493d82620d32495c4e30b3d051607f81b6827f051400c813e923f1af43c6458187ae18d218cc3db0c6901fe03f891f0632) (q (ReplayFast.packedGroup 6 0x181c90283c108ea1c4438d80870d720bcc33f8813056d07be04981cf03de0742a13d2812845509618e92eca8470e2c0645421898a17faa0fc30d074150763ae8778a8371d942008548a82f13043885413977e1b145db53478eae1e6a22cc459264a505ca098a8b071247bc9a3541788b2504ca0487ab0b622e14a0c941718cd50661c493e8a8274c942d685af15124c94a0287ab0b5e16b4a098ac9282f1ce43c354138b5e16b49f3540d8092029aa00c36d17f14fa61b68be6a7ab2b2c9958ac2a65f07fc2fe528b86da2c921ddc3bb25154cb62ac856319954cae30486c50cfd1166975842904fa4cac9ea93e928024cbc990845915a94c86995932d2642505a22cca79157a2b441119163115222b4446881b240a116415a5401837216c4a049401165e2e1462f9163044622b440d82b105e642d29f4d1c70b5a169c2d793e9159231e40d987ab28254fa69759321265a4cac2d685a70b5e50343b687ad282a4fa2a06ca89281a2e22a0bc1b3039e07440f88140a65f4bac99593d5265a4c849ed8a8b265e06cc0e7843d091a07441f48141032a065c20f54158366504e3c387270b3d50461b68a74a81f1264064540d836607440e781f302814fde396859ea6570094013932aa7ab4cb49ea844527623d2a975d3f70f5a4baaa05d40528122af42d48acea81316ac2d88c5ca80b16b42d385af157d4fde9bf940527ed501e02480a0a80b373c39383850b3d500e56c85b118cd500663185b115a94ffe91a8346a7fb19b493a53fb891a17e29fcc2610cc94fde3d68317058e0b2402480a101ce1c6a9fac23d058d4fce7989268a7e30ef430e53ef84f6451416653eda4b218d29f5c4eb036a167a9f4cac927cf0e249f2c36d15394f8e2468444a7c31b1490853df8eca197a9eec3810e6d4f6e1da849508894f6620e804508494f5e24c86f6a7ab0ef41d78634a7a7156456e4de98e861d2c67e4ccf8ab2333a6eecde91bba1c046f753d188b60aca9e7c7610e6d4f3678f85030a0a0ebc091802aa7974e247da53c9a4ba459c9d54b7393f60dbc5b953c787c636da9e2c36d18354f0e89485fca7830f547d785090b0e04ea9b1c7af03f24d8a9dfc7310cbd4ef6272802aa777057c98841ef83de05029dcc73b1b9d4ede3d1879aa76b1d942a453b3897e47229d8c21d041e18da9d7c4e700554eb61b68bfea75719bc93a53a98e621cac2a453a787ae498a9d2c6bf0cde3ed29d1c6710e094e8624c86f2a73f08f431e539d914e22e4381539b8e5649229ccc30f047a0b329cbc74b0d7e1e2a9cac19904054e469c88cbea72709e415c8276a7231afc65b538f8d7a1b14675538d8d7a1b1465c538b8232045c4ea53898d7a1b145e6538780560cec9c2c4e70e6d4e0e07e8368a3ab139c0b091d4a0af037c82b51c78e72471a982d30503454e0618a82cca3df1ce48f7537f8366167c3938dcea6fb1aec65e537b8d7a19c4792537991521a129bbd2690eea1d1c5d95375894611d29b9cf2326c14dc635e8fb4a6df239480f536da35a1af49b5c8a311ca1e329b4c4c301e94d9e123863aa6cb13041eb8420a6c712fc2ff52eb862e4baa9b0c6bf24214d7e1b68c0ca6bb33cc1b68c109fdb01647f6535b8c8e3c929a0c55d26814d668b39274a6af0c3c166535586da2a8a9a9c40f0cc54d4605f82a5004a06da9a7c36d17f94d361b68aa8a69723343ba53498aba28b29a3cad906da2a7a9a2c97d06da25329a1d0290f194d0635f85b71e494cfe17586f2a67b1d0c3a48b72a52f036494b50d1847e4342038c0d900e142b607e90aca677036497b49918cd62642325c74b0c9501ae06c806aa347138c8d1507381be41ca99cc4910bad455606c9154a2a3077c8a85135891244d2891c49d2245410e169904291b3035c46c52e38d524b8a99bc1dd035949ce39e9272a43b122490e533585c6417a85ac7ab21694bae35690b0919f037446748c7890a231a462c4811189230602e88c0a4f311e4975517d8f5a45f28f9c66b133d22ae17791f28f4f1e9c45551a98d4a46a22bac7a70ae93cce3cf927885cf0b9c7995321a6424cb405153338092092a998c44509ba0ebc284532f888a00a41dd919f05454cb600d801d26570a7c0638444a65319243db532783661682992c1b30b3e1cd41c353238f0645fa990c0bf01820a7c0148444a63f127c17580c8a63b088c15a531b83664bd298cc2f3074147a63c191e8a30b1d1c8c253178ada140a98ac57f05654c4e45c8704a62315ec2a54e339c66094a987c76706d24c363998664a61718343528636a6130bcc13c504f81ae1eda07cc35902ee03e4018904f02a202d405482551f9a40d2827c0310fc23d3c7e487c304aa02ac82753078e6a0da2982c16921e20692981c0e701491ede71987b68e33082c38c53018ba224aa97fc04d02854bf61e192049a5b1d443a3874d1a1506060c08d2c990b267c313860719094bee1c382b91ebd4be631692530e094bde2f484aea28b03848a252f589ba167a047c0d308fe023a979c73720924bc630b802a9e4b1d0c792878aa5df28444fd836d14e14bb63d68716a5d70e9c224842aa5d30e1c1cb4f6b842a3daa1e3c03d0c460f1a973c6a70c3210e434c52e58f564b421b3c6630cbe0d9c3b2816a8ddf083413346ed8dda031c37752e385260b1a4c8c605133e1afc4c85031a062) (ReplayFast.packedGroup 6 0x53aca15833906764962a7bc60b0c7153d620093dea9e707c48c354ef8ece53baa78c6ab259153be2008664a9db07340e880e3014553aea708f5f0c6d53a6121863ca9cf174490354e58d6206cc2c0d4e10b01538e655856914753ce67e98f38a9c31ccc3088f5ca9bf1244a6ec43308d9536e24b85d6852b008410f8295019153661b688f6a9af07348b2819ea9ab45940d154d380c2017c0d054d186da25424ecc36d13b1308e3a187490e8a308aa67c05f00c609e2a64c3db071a5322a66cb6706de27baa65c6090d761a025b2c7490e8e2d92a64c4dd263606cc28185a3092e15b42eb54c78cca197c12f86f2a98b04dc1a654c38a061e0c40b54bfa97e27daa60c9f306de2daaa5fc36f16dd52ee02f8065017a0314a5d54bda97a27bc2b08ba6a97b15a42ae89eca977134c21054b98d7a3c92a5bc9e30abe2d1aa5ac1af1eb952ce19c833b005552c61218638a95f0db44ae54ad92b652ae1b5890c94170db41b88a0aa9530ebc22254a78d7a4b12a45c36d2915529626d9316a9470dc44f252ef86e24bbaa50c5851e91527e095949d8b0e142aa4dc7430d7e19bc7b253d782564f5a6efc76704c2182c330445388a6113c6ef542b8c6a50ac31e549989aa140aa4bc6bf0cde1c0aa4ac3db28bd4e9e35893a6a92716dc2ae8f24a92309ac331548f86d6294aa46c36d182d522e1b88a04a643522c2d39320a91732942d58ad4a9132d5421053218b5e2baa0f7d32526421ac40f752f38ebe4bcaa43c36d071230429a3c60523e622244478f23112a23449cb864b0a224eaa3cec79d268d52162aa8506a853058c2a94ac58b5616a45624f4198ea16c4575445988b250a43d285851e8149be26e926ea9071c7c1a354818ece185c39b547f81ca027aa3ecf5d0e5e197a7aecf5d070d51ee1b6947986e2281aa3bc73d28eb1ab46e7547380fa1082a38cf310ee951b62d88b92a85350a4a368458a8df20b4446834728ba18aaa36c73d1b9e1ab498d932328b151ae1b58bf0954b0db4552542988b21cf46e786ad263650a49919448a853116439e8dcf264650a2a34c36d06e22702a14d46908b21cf46e786ad26360e249f285a9285151a622c873d1b9e1ab4a3484dd28d54c8e2659322a8d746f41d78445091a4c8aa34c5ab0b620e24a33c36d17d151962d58924a8c718441188636a8c316a4574545f8d56498aa2ec3c102221422a2dcbbd0b562a62a2cd459159216a457754598b6216ac63c545799f64cac6765455a8aa16a42d58ac0a8ab31c4a29c5b115cd51463b392f2a89f513c63d85b115e1513e2d485ab15955136673944b8b52320aa24d449171216c454754498b5216ac5445447971616c4548544589ba0144a21c04d0a11510635691c6a87f0c74139543d8d8a4caca1dcfc3242150ce33f8fc325894efe9df8548a6b34cac3369358a8334cac7e1919ca8130dbc4f853d783e2074a8cec6c50e961e2a853c36d16412af603e842492f304544fd458fa05a4f5a22cd43308b21abc356919d214e50243568abd12f22b641c48a9f0b522b3c2c7836b13895026a0c943308b2429c2d886ad18ce0e245f394090b1e0dac50e5419a866429c22c86ad0b625062a1cc5b1165d50d62d88c5ea867116435786ad233a429ca13cb850b622a2aa0ac5b117094f9e331826d0841429e1c684590d5a1abc8ce90a70b5e4f562d68ac4a14f16b4853458f8f06163c997537f90962162853d41526fe116435786ad233a16bc35586ad0f0610a485393d527ce3df456453e78d5a4f9a9eac6ab0d5a2b0411186070f062b0c9ea88a9105a22341a38627064a19b454e941d1591429e56082230852045c4e1942727ce2b242c890a6a84f4f54454888d09f64812a0ac4590d5e1ab48ce85ad0d5a1abc9f5c5af14ed4dfe22c86af0d5a46742d686ad0b5e2a229b7c5ad16c14bae2db878aa33b4c8499250b18b5a2e324b9c5ad172924a62d38aa088b30e3422c4921864a1d4c39048138ac62eda22cd3b91252248422c92eb085225cc26287ab282a29e456a8a8b15a2088c4094973a38e10a4490892912e64dfc56c897986da0e2454f4973973e2a2c5d28b9b1732481c9928b9704fa458c451936e925311649f592eb216224a21f2c63d0c6e0f948ce49299242116421992eb286a1eaca1c892912e6088ca198979284d25ce3d58973284d24a63d58929284d50e63d58933284d50d68e38921286a16ac6548389286f0db45fb5435924250c62d58b98a85f16ac6554921a5d6116449093eb216140b6816871a83df4fac21981b3264a167c39887351ebe18ec17483e5053e07bc01091f0a1630f5c85886350c7a06cca15c7331ebd504619993658ece0da2858c3d7098211d431a8b550e664d9403290b0a25f138c93050b18e760f5c23a86350c7a1cc43958049225d24862d7845925d62484a1787ab282a42c4a08942b044650c4a19c7ab098a10a4409c607102550be49085af285d50c68e38b02a85f4dfc8e3942d8b4e2bbaa15d1c7150150468e38a98a1634dfc8e38af8924316bc22c8433216250443d594151242509aa08d37f0b4e2baa858d0b10b5e116421992eb28561eaca0a942d0c0e1eac262842907125044111881390262224450867f0d721c42a16c7ab1236509aa15d0b10b5e4dfc1c485a728530db455050b18b5e11643d694150866244418690b09027)))) (q (q (ReplayFast.packedGroup 6 0x31e4a7285a7269d539694589d9065a52d62d38b9ea95b540c4fa53cd84464ffc902520786de27a24ecd4b5295a4a2c19983230e6a06cc90385a30b9e53942318111279a3e2c4ec931784460d1c417888f240a0f0498b53cd8e6a481c2e781b30b46118c09a8f8b085216cca73860706660cb419c957d2866506435c958306de23d49e6558386660cb4497957316d555f67c58b72a9cb4a2ca5694e52af9507e3d6941ea9cb0cccac181b30e6a168c199836d0b4e16a44a694e517cd560e2d3958186da0dc4500557da96a539c0d9928b0e6a168c90394ad065a1cbcabe85550ad2158c95b89eb29ca5412abed28b065a52b4a5a94e7240e16cc39485a72a0a2e94a3a937b174155ce19d83390e661cbc09a802b2ad7100c32f54ada96a31e49458333065a0cec19c873306461cd47c2931b0366168ca7385cf08c6044409a956b1f1652b449693cca95b10a42d98607044651bc1a388a9105e19fc2d4888f0d7248141e085030a5e52b49ef802b086e3244a0c8c88aad725149e6c56d279952d694594878e6a0e34a9944638a1207442319330a5174894945543f8eca1cdc978c61525e1423e35683d5211d4a2eab9928b18f2521ca1f855518f24a2ca5a821d071255f40b581f1246d50fe1c68c79251606cc1c4838704fa3d7cab9836d182e55ac9348671287e304aabfc61704b61992abdc55919a955ce9129572aaeb3e2cabf5225843a4892ab9d573251655d45dc838912ca30441b78a4eaaeb55cc945957b173255d42ac821d174d55d694595732aea55fc0f89187177619c49b8557f93de0dbc1c48b66aaf755cc945957b12ca0874abed54b19261584517557baae655d43a1928b071225941a5834d04423d7caa681c50ce2461c609836f14a152661e09498aaf3158452a5577879e1422abad57325160e345df896514aa0e241b78c16aae74a2c7c294c5177955c643e8522a98b531463c47fb90de1fea4ecc37113b1540e1b7838916d953f61b789f6a517087494551c58f5a4712945d2252515523e302866d27fa3cc4313528baace523ca8881b307123d7c1c39503251615742b194fca5170e24ab8928b04fa06cc1c4956b06da49a4338943f164d55c61c487430446169c9a783892a9a0db4338943f17fd540e1c4838d2a661c9c13e85a72a0a2d8c5cb8b9f28ea16dc3039503174155be2358786aadb0bcc139556b919623244538f2322c63e7c21485b30b4155a62ae85631669559eab3821d83663d7c7ae83871ed60872ab3cc79244b06cc39e84dd263654cc3cb9224aacb15b48cc5561845e08fc015555f8ece098430a83fb0cc9544e7af81c50699523e2d3948ea87f3daca1f548f871a31e40d983891ebe300c1b68f4d174931e67c281ef18f25572a3ed47527b651f263ccf852abe544cab08bbd2aca0ccc60a8735132e06cc2d185ad18f25394a4755659f0a5584a898bbd071a33ecaaf8f85169e088c67981b307120e1c7af8f5d182a3dac192874f043a54fc669421d83660e1c10e8029240e138c2e785a3052a3dcc22254178d5a505a8cdc57b2335558e200841c9f471da47d155618b4e557e7c2838d1952544c5d1955f07123002aafccc11992181c0d9897d071616a46338f73019210cc94385a3193a1354aa088e3203d540e35e95031f861a02aaecce52ab7169c659555986da2eeaaabc6150055555603e8422aaa7037c37f82d505f95546107834aaa9f0c7c2678714aa9b1dd47989230aa97159c2ac8a3ca2071e7c88155498852458aaa3c36b149554b60f781b3071a339c7b98ce1131a332ca9684d70e5a1cc439a83871ed647c43c6843311c24c9c461849b093e18243348cdea487490c45b5545a4a233a2aa1c4010cc554fe30384d70e422224414920509f60d1aa5ac025296954be04c81d2a9cb06cc21b952f29654e3e9c794e519f13e167c2953eaa830c943aa88a4aa7f0e34a9ed5330e5a4922a9dc5a7198554e62d38ba49f2b1d6c2bc8f948f4b1e94a0e553784420d2a9b5d36b2a6b181c34048018d8a2002912d2251eb954ce0d9919f29b7536c2d155319036224aa97c12701320742a96c1b30b46467c21985d6aa5711940e755298b66467aa88c1b32a21549e2c8877aaa4b0f54a4f550f8ba610cc2d0505d89664172a70c06520f948be0d9922ea9931adc3c353e9876e101a3bcc1cd039e011c0a045818182175a0f7c1b30b02544c1c694c903de4fa40d994e10e761de43ad857d09c6173c39b85a30676543a3bcc7a90366175c24b85a30e5a1de2a89c1b32a25548e1b78a36aa4304240b3551f87f6197aa8ec4e5279d3ece2148fb2aa371d144d95519865a2592a8bc2410c7154562728736aa270cb4a88cf5f1e99543e222801d028253b2a86c5b7272d542ea76804b03a154261ef863898f732ac2d68c7aaa0f16b463b54e58d7633ba2c0c6b10b0150ae1eb846ca7d35324a7293e928562e4c2d68ba2a85750aca6494e527d254162d385a9170950ae0d994e527d20e245b3893706de50ac4f7878303e20e8418d9266a7d35394a6493e92a0350dc2d39500aa071af43a7878aaa0316a46335437995216b463c53e9a9ca50dc1c494c90b4e16a49f45467a4b218e2a1bd437071253942d69466a86f0e24a649436a9ff125c22254fd86da2fd20f7c1b303de1682a7dd49723fe4eaaa7cc60b29e953ae3558634a857) (q (ReplayFast.packedGroup 6 0x26b2965c0592595451e3b495a906d23364adc4fd18c923f4494d406b82e201ac7a788b50022000c8a34f0181023c02b0cc4010af61092b0bc315060a0322afec7a12bf958568ff87470ac21dd2b09c7a11ff60e4c24980c901e60e82b08c63528c64962b07c331069958361009600ac17160c28251978db6465ab04c4330b39581e24c9605a24a1682b01c2e520bd58061c980c8abff160c99755fd8b8e17faafdc07d02be15ec0d054b1866e0cd43b392a90c16557c92c94b12b29237646e9268abf302449c055f7817e030437955f5ab2a5682af9c15b06d157c618586d90e2957be396872f021d57b6049847081c3038405155eb8c1e0f4c31a55e9ab92168aaf3c335043d57962bb92c6a95b1d0ca5655e38cb21cdaaf0c1f903a5577e8a080c8abbb1d9c332551583ea0e82a5bc611046a18da9d8d3b105494e160e981cf01fe47d276fc04f028134b627283be99b31da4a8a42499a5a336211bc249046d31762b48c5c856309fc1584ebd8b8624aa75bd4b7169d375e3b2938498f7564463d4dd19ba23b7c6eb82ad1d79374675b82a9055e374275bcdc505563adaaedd59524e1576684993390b41575e2d9892aaacf06c4ab355d585be0a82938c4e324e1574e16f82e50d35574616f829cab9f1ae47da55cd841e0a8a698cd3102fe05bc6a255cb820a058aae4c3af0055571e0a98009110d57161788396ab87158c50a55c1ab4a2c62adfc06102124ef40b555bd8e6a0d32addc16506d156e6030802aab131e3c7c79588a95b34b4a5655b78e664b1c4b2834d0242058aadac2f10ded316662c8b5cab6710dc23655b189d606c4ad195afa9fe168aad1c59d0b3e11140d88f4a846f08dcacd95a2ab5b1d9caca8736ab570eb4acd55a986d2569e0848736ab4b2e0413f8bd498b3343c13f8c58ab4704841a645298a5214c470c55a18ed24e12acfc69f0da60a72acec1210055566e19783310055565619a95948a7314e42968736ab33056c0ce5597817e030437b5595866e00aaac9c1b10b4556462d385a918d1563e3b484e7066e1cdaac6cf1f0056048c282558b813a11c2ac4c74b1841561e6118774ab0b1dac39b55838202040c39b4f858e863e12abec327064a2f824b0c9630b6e2582abac1070a9d55ce04881ceaacf13ac2cf4cd98e8a3362ab1c6a91e7554fe04883150591544ea89834aaa63005c011805f00ca0fa42115511aa2215642b38a42aa5b158451b552baa5615642b389deaa572cd42b089dcaa2332642b08a34aa071d9433054e787f210925a3cb41168e156c4f154e582c6153a66ec7430e8e3372614c7430e9230a2a62d16503992f363368671179952e60d985a2a95b1d2c66b548788521a12a3ecb5704462f3aa3cc1f30c0151d6303867ea8af12fc20f5413880215cc211540189961c529bdc5732ac54d7eab0834aa4031af49009268857707bc15d846383f2461a15dc2bb0e5207bc23193198d6e3cea231c7290e6a07bc0fc87af08c61e1a912c2232a7d118e0d9952b0b450aee23181b303de1ebc0fc8f5d070e073c00d82bb0741421e03e858d084d0adea9882b69f0b1d343a78c089eeb4c643824463871607bc0d98f5d1eea008406484330b8a4c9a14ac4bf210d087626384b5019107be19c81ef052a3e146728463244a08729aec37114954a2e1b68bb4843b0ce40f782951f0a339423195110712087419c829503de32841c695330e4e2ed42d68c711f0a3394673874319c2303419294752a5a1af467149b7949615846654463865a0ccc9af8bb486770dbc5254295867207bc14a85a7195e07bc7c28339052a340426e81b32636168c24b8463026e2f0c4db9224852b4d7414a8333065a0cec19c81ef2516169c14a8333065a0cec19c81ef262d4d76a438295a44a0a52945cf8b269d429e2ae928a852b0cec19c81ef071a169c2d48cb518be06cc10e95331ebe3d741c38f73214e3254393872d0e623dac14a85b728ea10cc6589327297219bc24f849b0cbe32b29a7d34f28f22da29a7c36d28114c5ea008b9aa51715a451f50a7a65a31e62ae8c94867707bc19c8f8506762f1c1c695670e6a0ccc19c81ef1f0a307463c95331f1627661b58a5a86770cb4a6243399f0a4a2c196833306760ce49ae8bb886734d3c1c689d906720cec945833306461cd40d9919f2a66168c2e78463214e044498b534f86764a2c19689d9071a0ce439a95752a6527667c2833b25160ccc60a87350646181c19c832d177a2d3c1c68cfb0e9e088ca3788a9132e06cc8cf95330b4616cc2e7842908c649aca2b86b92ae50ce64ec833918f20cec945833306464d3c1b68bf709ee13e49e6534fa516276463c833b0666429a4ecc33b25160cb463c83391732159c4f7833316ce1d241c68bbf0c0e1cd40d9919f0b4607c42d98429230e49ac35e8bba86730ce463c838d06764a2c19987290e6a467c2d9836d17ee305c2d6937b17d251d4609433998f20cec945832d06662d9c3a4838d177e181c19c87330e521cd40d9919f0b4616cc214937b24d62eec35c947d28250cee94589d9269e52b419d89b786661cd40d9919f0b46125c231812b14150cee1c689d91f0a26dc9a7928b06760ce439a81b32a66467c2d185cf08c604d401585a9086e323291ec12b247952b6945832d13b20e347c28bd5269e1cd4a998f8b29594d3e945833313b2) (ReplayFast.packedGroup 6 0x1a941f4445da436019402f842108ba52ea3aec7570eba24e4030805f003e005c1b58e2112a24c12710c90f0b6e23fa4b3c0c5017a019402f8faf09a61092255c5bd0e5a017c25587570ec6256c1b5890d0b0e4c147d781f128b112ae3968031018a175c7108d8913762624255895b0712407c4b388e1064e20f41bd81a70b3d12ae031805f06a60dac486858709564c12710d4a1132f26ec2db89889273253c2db895c8b7b00c43ad87690b7a24e44a2895b06d624347c59464927316f43b087650ed224e4018836d06e223dc7c589818b56244a49cc92f129224ec4c0857123fa16cc15983c107b624e4302866d0c4a22244c7cf231f1d2606497897186de23d22dec75b0062018402f801f002e16f44c089451266158c4b888f5028234c24b8c06100be007c00b8970930316f44c0898f132d266e1b68954932f1da4030805f132e068ca6c49978ed2018402f801f002e2544a6c4995828606824c7c371130316f43b4875b12b624dca6994aa926f018402f801f002e050c0a0890183e2068a2dec7690eb616f44a2895b06d615ec48645bd8ed216f4497836f0af623d22dec76906da0dc42bd88f6806339d44cb80311302240449b85bd0ed253422dece75132e16f448089370e6a018c030836929a125c60d189519c8a06822dece75132e1fc44ca85bd131e00c44c0806500c2153c2a985550b664eac4648f23272e264c4cd49019cea265c018898100ca01844c6895106de240471089710e6a3e4a4b8ce75132e00c44c0898d12a20dbc4b889009c4339d44cb8031130226344a8836f12021cbc4b8c93d12ca25c24c9c76100ca01842718918931b1da495549198ba2154a3f8c06300be1fc22dec06300be16f44ca87f1863a09e22dece75132e00c44c0876500ca018c030805f25ae4aa413b8613258e37cc4c68221132615544a886710e925532018c5bd126e1fc44c7962b0b7a24dc031805f006209dc120898d04f20bcc3f8898f00ca198c35c8e75132e1d1c1ac831d132a19c49d18ecf117614549a545bd8fe2263c03280631c4216f44a847f19c7624644a8806300be1fc413b4e3b9cea265c031805f0cda263471d89371c8f090413b4e3b92322544710ce7506da265a6f9c06300c2258e399872b06d12466031805f04f200c42868e75132e03141c8831d1336175c4ca863f018a030c03286f90d7e4e9437a85130a2a3c32476c3270e411fc611080311cea265c3a3835906da24dc120898d0c0a189c444888f112a2344327851527f916f6030930e8b771e5474540319be6155473a8997006224041b7837112a224dc19592ab222a3ec43b38221131a523c4c74055933e3cc493a4031806239d44cb806300be005c01080550b7624dc1b6895107220e244cd8963064e16f4323827904ee263c18787672552092a2decdf30aaa00c473a89970e8e0194031877511ba3ed446485170d721924390898f0c0658822ddc70f00c2017c2de40559be639d44cb806100be01541b689370b7616f671d819a8b7702f40328061003e005c0cb81f11bea477c1a88919036e08e4710809f037a36ba02ac06500c2017c69f816d0062143447680c500aa25443f8819b1bea0e441cc899b0bae396c73880d705a6402c2dd85bd1f711fc6030816d1be601940cb87f11c5538ee094813112e324642d789708fe30194030805f1a7e03544a880310a1a23b4062805507220e244cd85d71ce207642dd81eb0fea1fc48088805110e40e47dd82d31c7639549068e5a9be7143473a8997018a018402f8df3120215846988d4506de060c1b889511c6224dc1c883892556175c89493f69c8b07c40a14df380c2017c0d1870f80c6017c255c39904f100c62868e75132e0314032806300c2391c76980311be612ac726851125be393c09885d7126e0db4b1144ab80c601840188df31da605b42c3819712e2389c030805f00c634ec06a90470f8e21bc0328e471ca209e43878e4b08f616b4255470f80c2017c0318d3b208e1ef442880651c8e39d44cb80c5082a39141d291691ca61c3c4ca921f0ce2111c78d403180c60184769816d00ca391c02f8d3b1cea265c0628111006206842c3806f12e21ef43df88510ffa394413c9625082a39141d291691ca61c3c4ca921f0ce24362b12c06300c2017c69d803100ca391c725847b0b5a4a5a769c06100c639d44cb850d1202158472685931202018402f80631a7639d44cb80bd02fe060c1b88df31c4e3b4c49b4e75ac4a018c0308e751b1216ccb1a898100ca391c2888e4d0b2224042c2805f1a76007c00b817f030637cc713813d249207149fb5625a55e25446c485b32c6a260473a806500c61474289814d2c4a3b2a73ad63306b239d2b1ac57923f939d673a89b1120139d66c480c501860194031806100be4abc4a89635126e09e413b8f61044209044cd898d0e9e0d549249251063a1d6c4c789950dea260430291f31cea145c7e5563586d658ce9578950ac6354d4110827d058d58be35787ad062e1c4ab16c0a1059958ae4a896298ece4aaab13c44928e958962c88900ac470e444a851798d5245e2b10c7670cd1587e1ed9262ac3b143496f897d0aae265a4c8c74b13213f9e3c28fe6a0e70b54839504386b2410ab0dc09d227556e63d78fc6a36f1ac48db52658d4e4992a5bc6b3296d063607e818c9fcb01647f249ad8f5e))) (q (ReplayFast.packedGroup 6 0xdb41c88911130124be1ea841e922f2454480806900620e444aa49158fe2549c034491180c2017c6b1490191f224cc3f8803100c2017c2c381a1025616ac48848f98b4e00c23f8c0690fe223e41c8892e91f301a43f888f506de3d844a247f18722261c3f8836b1ec224323f8cf6112b51d763578f548b7b42aca5d45198e06589c936451787b61acc93140f98f8640d2062c06500c6198a034c0c500d2117401880f91292169c49985550a2e37cc4a8892e8a2f0194031866512764e946b940f986e200c407c8971121d03e61b8836d01f2261c2d38587129903e62aa806500c637cc2d3866501f2145c2c3851881f315549d289050b0e25d2062c06901f22624062801f002e16142c88140818b03e44c48069018a164447f40c581f2262449a8069018a045c2c2896e818b03e44c48935131603142eb845d0b7a0dac4a745bd9b12018c030805f1e160da448a838907321cd44b0859f034e0dec41f882d0fe20d1a07cc0f900d203142eb845d0062018402f875d132e16f40b7817f1a8d1d760188d890b6e169c2c2897e8b7b25142de836b12b516f64a289bb00c6018402f83690646407c470882b068e16ee110827681f301a401880f90b7636242d3858712f916ee07c8069006216444cb40f98eba00c2034c0c50bae1174018806100be01a40d080f90b7616f43aec90d1c4236222dec55f1a6116ee7c1898881f3018402f81a101f223fc2b48d3081f3018402f81a100ca018c2ae8d31121e388495c8f051daa3a046fc875d01f101a649b80691316117401885bb0aba157c4dd924d121d16ee49b80691316252406285d708ba00c403180610b7a4ae476a8e810b760d64487895d06d20e2439a89408b7b00c42de8e2106e20dac4dd8f97127116f606285d709ba167c018801f025606dc926838913760db449c4069803e005c03481410286018402f89008b77157c0bb8e8080d303142eb89310b764ae46c484dd0b3e00c403080690956249447c918d038a3a0448681711d6112ae2d5803080d34ae43a6806500c601842ae8f051daa3a0428d84ab0b56018c76a80651e0a1d7426e859f00c2007c034918d036e2474a08891280d30184740801f002e04ec0e281c91d6237ac0b881d700d116ee6c484dd126a26242dd8917231a16f22ddc4dd126a167c00f8017037216ec09d493189ba03142eb859f0062117400f80170b6e24d449881b9027649342dd8988926313742db8917231a38841b88f83132d245601885b7064a0c9c4a7838912c123e62aa80312c3a157c8c6890c8fe3088413846418912081c7e845bd86e223fa28cc7f11215145e4ba93a50fe225ea22ec517006211742de89150a3215742b492df11fe16ee4af85ba8a33245428c851708ba190447c893106e2243a498c95f295d23e6320872d11f2161c3f8896691f3117447c89870a2d23e63208915034e24c428b845d0e82257c1c4878f06e2238447c883d1305257e030805f003e0e2471d4641922a069c2de85191262145c018845d0e8219044b483890f1e238441e89830b4e257a4b4c76d12ab169c9a24641931625fc26b8741295e1d9c1c489b312d20c9c4c1883f119a21ec45287750c82148248ac0c50b7a14642eb93f68a3300c422e85170b7a391428c47638b4e16ac48a45198ebe1d8c28c88cb11161e8c391878706da255472589270b52252c35686b112b2254c11191f29c971ad42d4894a9c8b1d8c018855d0b75266e96881ee9263145c018845d0b6624c43b1899b06da169c4a6838d0e5a018402f801f0b3e38ee0db8d6383e204ac2c3819c93371d8c4c3c36d06e223da4c1c32706f5146628c899a926316f449885bd0b66145c22e872d006216dc1b6837112ba38841c4894112e3161c01885a712fd2506030805f128124c62d9851708ba1cb4018806100be262c1b6894f06e238841c48931128306840d191290b3d24c62de8767130611742aa93a50fe2261a2ddc36d129d14669d5836d0fe2256228bc03108ba16f4391872d018a02f40328061126a15744b8875f0f4624ec6b185b30b76146428b859d0f0e10a490d8941279224fc21d893109a6129c73645bb8b7a24d40188d6312e211743b1892f0ebe24ec2ae806300c2392c4648e3b0b7639341b78e4511e916ee43b87410aba14943af893b00c2192432385ba9c771d8c497851d06b2053447a855d00ca018c7228eca9ac725c403280631ac638ec3cb8ecc9c7700c42de845d12e2358c3b1892f126a157471d806300c2135c28d893312a2393271dc0311c7616f449a845d006215744b8875f12761d8c4978e4b119221dc7b888f51ac6018c2c387971da9392e9d58d738fe225026b1c763125e1d7c49d80611ac619243cb83590f2a3a226b1c763125e1e5c9594971806216f449a80c50bae25242db89711ac635cc47a4d6382da018c0328ecd00be0184738802106b224bc85b8ee707124e4c7b64971806216f449a89490b6e03142eb845d0aba018c030805f12e23b546b18e4f1c8a05dc47a4e458b0e38ee2d3893292e31d04030875d12761d9c49784ab09ae146c4998e8112a3161c4b8475d8c924d6a255cf9f06b255c222ec5bd006211744a289351b121d5c2db894888bb00c4255845d0b4e25f222ec5bd0e5a00c405e8023003e005c0108d890eae4ad43ae85910282388478582030b3a47bc22e84612b46) (q (ReplayFast.packedGroup 6 0x18cc4538aeb0dda2afc053845324b918a6110878904822b9c3148aef120e39545764907a4a20c748c386a324923d24397834d032e3d4c10195b501e21c52314c23914f60904573822100621d0c22a8ae90c522bb418e91870d462bac56e87152be21ae436b936b019209fc0fd8ab313920e244834add897603c4064820313670bb47d3462984420904573845515d219c4314874304822b9c117823f044200c4934954d11962bac44586130d4e18b47448abf078255841e18acf2abe3c7c2848975954204c41b789c88c5309045738671045e08fc11080310aaa18a4470888b0c5a48c41e08aeb0d4e2afc1e1850f159d18a62aa874300621e3448f86b91cb62bac550861306de3a244e4956100fa0fec9ef842315ba0f2c2ac8ace88ab19b44cf88891e460d144b48aec868b1a8c9f08aea85ef0d143148a8f08aa26cc17b8aed0f5a1c4a17bc22104822b9c722824115ce08844d9897515de19c43a18455047229ec11f80311cea0bdc7408eb10e66184c30a834d15d6558408e954d215a27240bd8e8a9d6318fc0188e892ac20e8caaf8aa106de27241fd807d27be3c3c32f8d8b15ba1cbc823893d0f7a2b3c428855907de121c7924e898e7e0cc41a6811d2b0627243b389069d0308e401886bd1cb62bac550861322961a6c1b789c91f4e0b9c8ef811d0886558273ac24115ce08844d9897515de19c422a8eff0442090457389b312ea2bbc22a86bd15d6184c8a5869b0d7a2bac1208ae70ce208bc11f82390062396c550836f13923e9c1738f8723be2b3c08e95612b924b9c77983c3157d26ce22a824115ce088401882f3063a09a45768e5515de26cc57486631ce21af472d8aeb1542184c8a5869b06de0ed490689c92ac204748ef4e718e86490c9d149b38d7e47cc92993a288ab09045738239045e08fc110845505e609bc18e831b200a2bb44d98aef1cab4944722c96915d126ce57686b9274619c445c88bb25f2222c46683c1246239149348aeb0aaa109c93284d288ab115457682f1136511563c4897515de1ae439f86f90ce2388422a80bf2bee01ec37a861304f2098432c8aa106de27240fd83971f6a0cb42aa87372b7e068a22ac09f08a939168f9923115d21b845754e2195de19c43a186b912d21e3457488e10dc2222c9188aea88ab19c43a186b90f1a2384472888b0f7618b438183c108aa4dd455f490786de2a82314c3451c42241c576862915de1e94722462986da2a841c789b289eb2384471888b1056230c4668629068e135427a877507820444a428ace93670c743d680310e361c4c2498f9a920f2acc19382211caa2bbc1b683711542272472d8e7115ce08c412187430f1a238441589b3068e3ed427c81110aaa241c567919915b939c672d8743044239c43c688e50f764e8c03e93089ce30934130899115d1396e35c86bf0d7a2ba457582610ece184c3304e55a55e3916550836b13622722710cd7323de2bba6b9c36d07122a824c0c66f268d241e2aa80310ab22b3c1ed850f9e3e140a1a2c98115de0d14573850f120e2bb43388d7305e60c3c1848e2115424454547837113920e2453d8aed1566391445c87050d721afc57482611ca71d9c3304e45864e088c445882b1d920d1c1e0811109f652745674e2193022bbc3a1803106de0db44e48a8f06960d447a6832f06621cd4096813115660a740158acf1c4220f480c9405034e10dc2d14e2191722384382891f0d721a6c5754d73868a2b9c4c08aef120e2bb47228e4f04e235cc7108aa09ae709c44c08e5315de0dc46b94e4f95de19c43a1824d1c9e098457486051135394e88a8a8e9c9f2bbc3c48e4d95420db45478e4b9e9a0e5a722c2ed04e239141c78aa09c8b26045778e2186de35ce03e89c88a1f0d14573898115de00c4399834b151e0db41b88aa1139238841c48ab3064e35cc3998fa315ba1cac1b4815b0e4a180c39880310ce2143c5749481232a00ac03982768a1f1d0c9b093a511c2238c46188990a1e192a710c981068a2bbc399834b151e0db4550860315ce1d0c126826115d219b44838aed11371afc326889b1c41241e01889069ae72bb4483c7ad063a1c6c389827304f6124c17780ed01910d164c08aef0e861e24018897f15da35cc48394630c6e18f430187330c1618343078fb115d21bb4547866f1d8a0db41a28aa11c3a013c01580fd06d2093432692111c77226c472498193022b9c4839248930338ec4c08aec9c774944574866b0d7e38ec179870526e622da71dd25115d237e4710c8e526c137e635f866b0c0a1d2c44d864d1bd7093413949818f520c744c0871a9ae71af48bb8aea9ac7090488a4d47888616724d9c66f15d2498c9d383db132f2afc2d68ace93033d2420d827a92ff0c743d694f10e361c4c31b849323ad25ee273854e92eb00c492887a915d20e844b48aed0e361c4c4b8c2f1202d25a69b0900923e5259e92892af12c33c74139495f8c0e223c45196310c4d257635e8743123e23943dd8f7492ab4e7433f495180a257224a4c5d1227d2516169904e92830a6414581ee927703c47f7493981be41da49bc05720890f1e22483c6926b0d647dd47c981da017c3e4493389020eac1f6491783be435a48ac6a923b52446306869a92031fc40188915122e2404488946486331a94306831892630e640cd490180d2240448b87f10062) (ReplayFast.packedGroup 6 0x13bc1a68ee508020fec8c29561024a28ba772c423083a01ec259960089df293c4f0873506460cb428187211432573451784ef04fe3b92080c9e1149e3d341a8834b1432040439a832f04fe140c1518a2f1dda552c20094e4a7fb1c1c525939d14a219c446a86a7149e55343a49326a28f09843c2911506563e64117823f06d203f4aab9146a72b1e0c3af8f7a91ab288446a92df8b5a28ba8c2c5552a961dec52948d594424e545108785273a29443838a4b0ebe00c446a918514a60f2c1ee92df13de566c979812506994b7e1ee83cb0ce20f043c280312916565496f87370aaa15b43018a3d0c4a1d1ca3852df80624b7cac693fca7f71b7c32f51858f061dda46ac7850ebe140c46a86170e6e0cbc19a89ef29164fea46ac5030a1228842c288d502464ff246ac5090062294c46a802b0272010402689ef2916098413b48d58e0e4e74529875f11aa1aa452785030c2a1c1c525939d14a219c42aa875f07f615b41df8a3d08521d1c3ba88cb114e51d435c865e91ab142408885030aaa1e143c18a511496278435b86130e6e0c8ca02813713de088c1a3883111aa1ddc2b68a53230a28f2a02ca2127fb16c44e453fb8b0a294a9f0c047014d4e7679986d500620e4c18e871522a6461a9cac5ad09ba28ba9c9c27f149d1c1e305803127261c1c4f7539387223d84a458a52a6eb08f49adc6b30c6d4d2e0748202a68f0f842815345abea00aa993c39114094c4e24f9602a61f10ec9935309893e125c8a552f98ebe1b7c33052df80520094aca9450a5a715fc1f44b7b962a2dec13f8bca9deb076c0ea8d3885f311ec23f8ef4844f035c168820900660aa417c92d3044d4b5e06b87011dcd3dd67ba9038a5a319c457952b989b61da40af854ea56b1d34ab8878e81c3135c3a6901f0b6e155cab8403f807e03828d0c4db23414aa6919856b24c7013c281524d86520de290dc6bd0d0147a6027813aa3b7127c7e851d78d6218f222fc45f008e255a8cac0ff22ef040c2cf51378cd61afc3a58f64a24b131423650e18d9a452a86cc2eb202d435e66b8a630ab632ea845c437077d41de3238eb0a09f1d94abf8975005541162449328a07b0334036502784c209ca805c5f901e217f2748c6f321c21bd20e0c1c1037a3a427e8c2f10de535160b98183030e35127dcc6a51e753e9eac1813a9f37086c14e4f93870a44927c3c2ab05a20be27bad03d05f13dc61d5848107dd3c6e24694a89e1f10a42ce4f0d86da27da0bec17d03c237c489b4f059e1623c26f0c47f09123782318c6311ae50a0e10482a905053bfe1b689be9de7075c0b9902702a13b9e16882fe8097012cab780a29dab27bc4f685b713f53b4e08281649d9f01040a04ecd892a0ed42034ecb865601341a64ec58c8a4a7440588830ce508ae323822b07dd3ac68af83ef1d1300340098f429d030ebca7f4e758d56473a488c6a5122139c62e3859e9cb703f40b34e558b8a4fec2ce4e4f83fe172cb0985fa9c9b057c0d14e4586d209e41c7831b22113886028908b049537e623c84ac9ae701441254b47ab3600ac08e834c95df198c208827895d7132c56ec7ab22fd2afe2068274932f01f4b0c49758c2a100c33247a58262161c28347079f620904198832f28cd18be09b8f988a33572c2a944f58e62167c2d183bd29fd115609b8984868b0d144f0856313b9114e5a08b4f0aca278a1a2c5690ace2cda17bd52b168d084635391ee825b0bdc108812d068a2bbc22a845315d9115618e91871e9209ec074939488a72ba435f845305e60c3c53d8455157e1ac43538ae715d619ac28c931288ab2ba422982f30d7e115457586a515ce181433587051172222c31283c107862b3c2c291e888ab2ba422982f30d7e484447088e5114e1eec92e844b0e0d114e9b088e51bf22b9c9248f4904f61cac20c8638868b04b457482f704220d1457684530d4a1ac45758abf26c250f447287bb0896525a229c12d15d20bdc1088ae70c0a0d14576866f0d7e1db422a84f50c5e1aa4353888b14f62afc312822307862a3c5678351222a25d21a2c6af0d561a8c53d8ae715d619b4362851911c20d12096c2f704221e249288aef025a0c74139825f04c23932096d25115de1e2417b8211025a1a94358860b08a62a841b7836d13922a3c1a88131132d04b617b821115da4944577803109ea184c3d286b91cb62a841b7836d13922a3c1a58351065e3a24397812d2a3e00aa3d2d25115de1d0c92182f7042249445778aed15ce4e8c179827304be393a317c74311c21e3227acaef15da2b9c338874315d61af427a86b514f61464314c8e1123d146644588a7246254d4111827f151e3d3455944f595da2bac35e8aef15ce19c43a18abf123e2384472888b114e1eec28c445384c21d9c3d242118f1218a4547845324a22bbc1b68d73154209843b3821109ea2b9c352862f0f4b5774330849d071e1bca27ac629151e4944577836d1542084457683711392088427a82f31cb639c227ad25115de2acc193878300620e841c781fb01923884338876704c21d0c72d86610f1a180c27a42118ece0984357831d0d56461c13c80431e8e092c108836888a718a4547822115d2114c576831d0d56461c573845515de1e947a48aa106d627240cc890784f20bb4377445395d208843c486f90d7e25a49b08ae711c21acc35282430d62))))) (q (q (q (ReplayFast.packedGroup 6 0x59fe009929aacfb037cb3ac2db2089554e6cd8f1b88b63c6a872c47b0f923682820c0a90c8a400440588450f8219f4b3a8d9e9ebb10446ce4f598dfa1914169805b040a002c00980050416365c174829f054a0a9c1c282fb1b1e208c7ff901122d201b46ce8d231eb2369424581dd07013d6603282e909361f248f88da101d211fcaa981d51b211f0637e82d321ca11fc2458da11b4a3d64002820b1b2e0ba43e487c11a453d6637e864505a641041284f438dfa19141698381010602040058d971b1e3d64128838505d20a9c40582a1108a19ec363438185a6016c7a187d505fa0814105887f054e365c36390071eda19ec1c08f5cacb3191488c9658aceb02dc49c84a32cea47ecb3dcd9103aa0764b3d5675892a019437e864505a647c46cb900110163f5c42287bd0d8e19ec9ed845b1b36453c2088d2292731bf432280b705a636848398d9d00ca12541da967523e2365c800880b10de211449c86c7088e19ec222567bace63692436c87f10d959d66d082f30dfa0b4c12696751b1e07546c880e904f159d632280b70b3236940ef81d91b1a364408281f52426365c800880b10de211425785b90d911f366d0863f05a6446403382f30f9a11ec23f847d1b3a36a46d28065096203d470951198002002c88c44b18c7e126c032865b1b2a0b4c2589153019236840748d232cf259d46cf5679810a11e43e65675880203a424d8799244259d42135043a0863632258cda70cb63654169863f05d61bac3718d970106082c8008f43101621bc24d84010bae17642fa8da10e0211e42588d9f088e4f6ab3bd0471a4559d61d68d192cea53fc3438810aceb34642308810ace716646c756718f12175ab37cda720e741cc32182d50dfe037c23d8823103e209c7ff885d10de45a41f991350d9224e425783a3075616dc33d84471b3e53fc6d2566d9b320b5437f80df1b4e433c831c8590f8a418c8b447c18f8201b2b35c47b091236846d48e130f324a0c2649138acd31bec37e8da11b320b8c45f566788fe036437f9111208d59961b08f1d20464fec83240918122074ab31c505231a0512952c31f0e3603b413d4d1d86963e6468ac04d0279344e6898d1502ee3472689c18302e6344a718c5670ad2328229ac57b246d14ae29a852b0e6d14ee29d85411f59356e9528d5b02ee38c2952c1892549403e06a900e88a71bbc13d4345868a114ab30d27b141d38a64bc8a3a9c2b1da42a649d793ae385453c811714e538560898115161d275e4ee89bd0232275a22bc18302ee38a2224c4491c2a11446d0444988ae11246cf4f5781b23d5c6fc565f82e2055a97bc47b25ed023e22b808eacbb01441f4565b809e050a6fcc4491bf1596616d87ccacaf3d3c3e1806ea71727345698117152525e69c589791535574e5b38b21044630326f8c7330d264ba26b4c10b036d34be35195d30da61c4a0becdf102fa34ba6b2cd691e3a3592b2ac5af0b623182b29c07d2c8d59461eb92d8a3af0f5c8eb507b8afe41ea40bc3db102e46f2b27c3db294959362bf91d28507037c141564b84d6108ab24c72f0e66197ab23c26104f135de3238d76ac8b1eb48dd53998d664e62b21c7330c714c36397930cac83364c3118d9aa7f71d7c30993fa87cb1ac41f2563f8052009c19e52d98d6218d28e3c6af238d068608f815d0ae20682559c3e125b246da558d63f1566169c558563f8b5616bc61c563d804e13a4b1dc1b70b4558e6a38926cac6f1af433887430eea48044af88d0a85b50b456c56358b56169c56856338bb617947b2563183e204ac74b513b879e10dc89d562b886617142ce56278d6a0c14b0b821d086611c2b12c5a90b622aca9b3c6b307ce4d9ab11c611046a46dab10c5a7174558762f181d903d5586652984a71451584e51c85a714a5580e21a8698abef0db460c55f586e22922ad1cf3123e556062d389eeaae32d8c2d38b66a7f31c94391840127f155be3c087850e35555e3368a60aa3f0464ac054d99f9e0552a68cbcd178219bc5e254bb87fa153aa57c20704a552ae0fc85fc9f973f2c31254a98f024a14064549d86da2e6aa4bc12d15e1523e83a806e88d311a4834548583fe461a942c5c92509519e3378a58a8cb328c2b48a32a8a327e41118a5aa823158c2b38a4ca80b2b6408b8a98a7fb158c2b38a50a73b058c0128266a72b32c43368cb8a64f19ac58252f383e20692185c30b04ba09e28c2c567147d451e5318117179d42b6193837f84fe0dfa772c91f201248c24afc2f312bd04060808ee489df560c0154101820213ba46ac73d06d256a4939816482031cfc0808f548e0f13742828339828a168a080c707149600c43c288d50d4e1ad4856810108c2451c50c8339139216bc51784dd0a0a0f3c1f185a3296603fc979514791aa1ad44f086a7149e09fc856810107824e74528870714961dec529867124da222441d837906524c9a856c8d50d6a27843538a4f273a29443838a4b0aaa42b44f78f6114a619c49fe8221222a3d341a58a0514320c8c3a4827f0eea232c41e8378a15b155446a86b513c21c1c525822327fa3b967b08a5282034e54529810109df27bc1c8948a8203235435a87070ebe00c40808261222a0cac8a38369047e42b40b24101a72a294c3838a4b273a294433888d50d4e293c30386b50ebe00c4502874902020884918954d1112) (q (ReplayFast.packedGroup 6 0x194c32c92cf1b1a05c428e8da50f3241442eb52cf86c205ac08395a691af015c46b88871b1a07546c7836122c914ee0778d9101e6368401996890c7e08843de87c50f8e3f5c425886f0a76365432d8da91b4e1bec339933b2c8241862058da28a77082416b82508a5703ac691803301de36440798da1019602fc0eb81712d6a3654295847908f614ec6cf8d9d04ce3b341a9850d206a3f3cb2f452b819603ac69180ef1b225ad46ca817103ae00cc06080bf1a3241846ce852b04ce0d4c81a87bd0fb2055c1ae83630a1a4fa2830c0ef1b2203ac691817103ae020c02b80f31b42032c060806b0a3a40e42868da50f7a1f1c443886f05b236a486f87990df241842eb452b819603ac69180f31b4203bc6c896b51b2a085c10c802902e2030468c84070a56368c81c85e90f861fdc967453b9a3211e423d847d1b3e36746d2853b1d995ad60eb82d721215ace0b681712d2b058c6c64f7585a20aa47ba52198a1a1474b4a514383be07740ec8d8d1b1e36448a192191a4541f61768d19004a042c83e87372b421d94133507d81ee00940a3850d05da018c395865304ce0d4c83e81550fc63d3c42d87c32d6236748ea8e13252a1a444998d9ead631274064967780f6032cb3b507d9b1a05ec0b981771b46364469190c101d241f42a956ad90a21f64b56835306c236340bb8156ad5b3ca478e8d9d2d4718fc1f9569b85e6128c0f0807b01e9412e23e904aad0f032c6d091fb01da103c6c88d231b46061482346c79e4e1b1c436c47f1b411b1e16a85d91e4e368437f84af10da1b1aae3c6950b453fb61c2859705d2346481182e70d520a9c7f68f55072d3fb6032849b23e2032c68c835306ba0d8c1b087371b1a1a5c32a86931b3e4fa46d48085090a01ec286852f05aa348c0bc90471fda1f146c8882523f61bfc17d5353a122365293cc67b05490046008801302a61f7c12850c390ae21647a78fc902a6003c128486590d221947f595c6a0ff017c83f507586a60d84b438d8c9f9b06e40db4f5d81e636840658d9b1fe61ef4423927884cb0fbc83a904680f301840b6835308ee5a946918fcd00f209946ce84892d465a6c6d4426580c2057cb528fcd00f2348c056847702da0d4c1328ecd2196367c6cd84851fe603246d487bd05de0bac7eb8d950e333eec6cb426580c2057cb528fcd034a12c46d08d23015a05b41a987191b5212142458d9f1b4a3d748a982651b291c6631f90d90cb6365c6ca90c30e3112c605680b708f611e423e847f1b3a367c6d28da91d9a4c4c2588d989f9b5a9469180ad0172057c0b6835326a6368423d847908fe36746cf8da908163b346cd863f0cb63fcc7e68d94a6a7103cb568d9c9ebb09340af80672d5a367476684092d624d4c7ae8d9aad630d4c0b6815f2d62369423b80611d9a103c03c81a5019217d437585d6ad6302b405c848b090e36a46ce8ecd082218fc32d84091a4636546cd8ff31f9b3f3412a506b85a60b5c6cc906b1b2d5abe24987990bda175ab56c15f00c211dc24384891b4a36a43cc8e130bae17b403c56a5ad4a36842088d9d09125aae43396a985e236a2b52c0612d4901e60af96a700f20692b53c0ad016e47ec077847b08f211f423f8d991b3a367c6d28da909623b32b51c0ad017211dc2448da901920bac6cb820b2186093a7aec15f00c20d4c1b0835f06ca3654b5181a52d4a368407690ef1b5212247ae56a588fa11fc6d28da900f2384ab51c06102da02b405c84771a32063c6918035206a1ef47eb8fbb04aa365c31f91f127d247ec23d8d9ca34f41248d356a180c6346481c90351b2600b41068035005641246cd569387de191cb4950c180be03a420c8d9b0826106c6ce8da1074a11ec6d3968b093e032416782eb05de365c8608d948327075c0ea8d8d1b1e064c2998ed2a05f368c0c9902ead3b0fbcb3ec6471b4d486602e8d9901be00cc03687bd10a23f5cb4e8d9505a6081cb3e824f1b520d4c24f84991b4a367c90c893303be07742868d8d22ca363ab4ecd9901be00cc03687bd10a25a7431f966d1b52127c24c8da51b3e24cc28e85111b1a368c0c8969f86c24e72b4ecff91b3e1264b378da8ad3300cc8ac569582d63632872c47f1b51219e24390e51b490f1e1d2847b2d1600f43118d9901be1c0411586471b2a0bbcb4a84991b3e37e443383c6ad2b03a402f80c8ad130364036422bad120fba01ed68f1b4610646cd83a508f609bc6c99641007a08acb49c26d1b295a2eb478da30832366c1d28da920e61bec6cc826f2d155a3e074805f2d260eac6cf96952d1e1264b4c86472d37365417780c8ad3303a402f847b07e61444b4bce131b495a562aa847b07d636a483986431b321dccb4a83f30a1a14546c6818f02d205947cb826d0212141433190d6ad2b1bec3219694ad275a4c6d4864322d21becb4ac859224f212c893569381d211ecb4783ef07da191c28a85111b2a36346d282ef093e4422b47c0e900be21647e4968f1ffe21a423d849f1b4a177cb4883991b315a4606f8701095d5a3e06482cf05d60bbc6cb8d950416191c128568d9b4610646cd568b8c8659048b49689a6fe19ca430c3ab118a21847ff9168ad0f05cc7ee52d581064b52b42c083010a365c6cf848d23e15a066d386fd0c92122420d8da30ee619dc44e88511fae5a02b41c64909123ffc402968187de) (ReplayFast.packedGroup 6 0xd4c8a88d8c84130054167801f004a032416b82a51b2e0b446cc830704124bda183c31f0de10b5e167801f002a009c00c80251a3252cc27580af04ce0e5437b40af8ca6578a00ac2cf004e006400f80251b2a0b6c16982d71b5236646cb906b1b42005499a80c920fe364469180af29660e142e0829f25f60c1c6c9916f0de61bc40198da50f2a178c275863f017202ac68c87370ca236748ac92971b3e111c94145c19b2a0b5c6cb80af070a0b6c6d480b389d6571a057cd9505a636641678015003e032416b8d97004a0c547b64015803e36548358da105ae365c1698d9905b636a405582cf01ee009468c849f1b4a0054057839707320a941a983371b221a4c2f195a906ca3bcc6c640af85b636a424c8d9f093a36741d5849f1b4a0b5c6cb80b901ee0ddc1c28d8f266e1fac7ff969c802b0b6c6d484991b3e12746ce83ab093e369400f906b1b420b5c6cb82d31b3202e405a80b3015e0b3c07b80250f121b9414f82a505720ddc1c28d931b1e081c99b87eb0fde005444080330b82348c2f19664a0d70b6c6d4849320d55b2e0c48da28b73191416d8251101621bc42285b885fb192417e56c988fe12246d088bf1b3942a6ad381509f9b05c40eb80f7000646bc7e690a8ad8f369cb63831b20255b1e24e889d1b395b162d581eaad8759bc81a56c180664bde1348d92a1ef216c6cd966f2d36367423d92f7074a43dc37c86ff07de14446d4863f21be3692b4dc5e92d36369423e96bfad22369ab4dc5e91b4e5a4423f969b1b515af603d80c8ad370194b4d8e12ad771274b5cc2e520fd5adeb378d951b3a081c94d880b10de003c6c8888325ed40561729014ad6b202c7eb885b0f7a0fbc003806ead2f09b433156939b4e22746c9568f88fe075c02c966f0bd21bec43284aead1b3fcc6cd568b82ea368ab37c0d901ba5872b32c00f1b21596616d9658acbf086c1525641854a06b61bb81ac81af036c06b961d9b22003c691537f9b4e4a4e6d4883985aa4a4a01ecd931fba1f8441c8fbf1b46104c20d84191b3a36846cd9641074a00f49bf55a79e9e1f0c823548f82ee348a9eec1731b214dfe380847b04554cee0198d92a59f05dc6c652a1891211fc3ef8d9ca52314741f950cf891609b46d38d9905aa1bf406d90cf25214a4e37e82fea18310246cd504180ca03248f882ed05c6365c6ca8d990106082c29d80d720824a822dcc2db08ee126c24784950d9236946d08d9f01b259e42dc84aea167190ca4783f2a0e3196c82bc49d080d414616c8da905a23664104852a9e2f02e405582cf00c60eac78b863f1e3a099c3778d97004a364c16880331b3201b43de885107da14340b58d8d0a3a14acb4b4f178156414478b8d98a0a30eac05c83ef10b61f1c1f580ab1a320b448ac90471b2e00b410a8f1d0cb2194c0bb8d8d2cca56fc9ee4f5981560b3c0799013117e124c2468d9d1b52367c321826d1a463c5e13496991b253b163238e3291af03bc884489d88f600ccb4487c710de036444e8da90df641c244ec0332d121ef44288499093e367c6d28ff91266144428e8da31b1a18fc01996890f861fdc170969f032222746c8442b835616c4215489d81b2060cb0e48838df6369a435c2ef093a1bc2403c26d2cde366201ec03d1b520f1e3218da6807b201c6ca803d08f601ec0078d9100be0f1c4358e131b4a369c2f19690900f59f41038253078e201a33acd9f08b70eac1f743c7801e364406e817303ae1fdc2f381ea807b09b46cc400f878e19d46d1800f08263672007c6751b4643046d284191b36116c6ca8da701d2017c32383a5090e0fbc42c8fff1f9221a48008d9705d6003c6c69109202e12646d08d9f007a366406f87011bf1003e6ca8da70c8e19d46d184191b360e948608da5090e0fbc42c8fc910ae3d3c1ac8253001e245a33cd1f11b2d19d622d86751b42017c4b8467588b6369c074805f2d1e367424e80c905e2116e22d84191b46369c20b840d1b425a3c6ce445b9b4e36546d4864505b619d44418da30cf209bc6cc87730cee22747eb885d04a2116c7ac867b0f81220e6d3841b08263684b458d9c8ceb366c6d38d950c8a1bec37e8da11b3209bc6c99641253a202c42d88830cea368c8608da50822122c6ce83a52d2519d63b986748cf3364cb208ec4878f0bb4074805f04d609b46c98d991b4e19e40648d9d11ae124c6d083c72d1e5a3246bc05f1b525a2c32186fd1b42454c20d848d1b4a368c6cf87730a2224cc9bf86768cf3017c07482ed0192123c6d0849d1b521bec24d8da508ee0e646cc80df0f661dcc2ef84af10d2227c33c826b081a59023efc40f1b411ece2098da28a77191c3228d9d216636a222dc0df1b4202ac065805f200209546cb83591b1a47c4877848f1b525a046ce40098012002c78b42fd84ae1f7c94942fb8dfe415a142c1d704530d846c642098106196c6ce805d1b4e032c06080bf0412348c07680e920fe36846c88d9908f61c0416882a905fa0bec0ec88271b4a21bc0c992f71b45082610482210cb636746d3863f01960304019806d22b21ef43df87c51b3e203429d87b3104a366416882a9050a08a417d867b2c821c041d78da108b6111229dc0f31b4214ec23d847f1b3a196c6d4453b81de36440798da101960304019863f0106346429d8d9d22aa5a2428687c30fee235c05a82d91b52))) (q (ReplayFast.packedGroup 6 0x218c4408d9f0de202cc26487370d2637c46cb835302c23eec401885f085d02ce082810710c602cc21546f19a320414083810910c622046cf863f0ca21bc46ce48818d221a54215873690c7169415c8109020e009c68c95b50de618fc3288d9d0de2367c7438dce8de3007c15c80c9019600f46ca81051b1e00542408eb103aa364400787b71a45169608281090f32167a217c67b0c2610bc82b83ab1b3910ae3ca836525d10ae601e8d950b4a0ae46cb847700b604146c78081002a10ac6ce849b092a12746d28d9f1b5207748ae867d0fae1ef443186f0885700f46ca85a50572365c23b805b020a363c040801501ee22046d4849f093236946cf81dd075602ec3eb87ed10c610aa440c20b08ee04146c780152536192440592d510b607744408da50756125c6cf45a5820a0424b3785a488b70e646c842b988ee00f46ca81051b1e005415c81dd03aa36946c8849f0936003c6d48d9d2652348a15cc477007a365402d81051b1e020400a80bb0faa1f443eb87ed1f923ffc43182b91b52116c24a8d9d0c9259fc440c47707dd116e0828d8f0102005423b803d1b2a016c05d87ed0fae218c15c8da90fa23ffc07b80251b3e22041528377266e116a440cd9f08ee020400a805b0fae218c3e890110cf61bc222dcda509363674324845a8de311dc21783ab074e36746cd840d0816348c268d6cb208d0ae623b80f7004a127424f84991b3a36946cf933707560ae2264c4c91b4a121c6ce892b20ad132668c88811b3a11ec6d084c90902367a264c6f109921344a7f92830d9e1cdc2a285d69103150c82b46f18de21bd434887930e6d218600f80cb2cde03242498da08fdf19146d34257a1d6095a3edc107020a122c24484851b4a36746cf8f5b1d991a1e013801f08ee11fc222905d1b4116966d0848d0922169201ec3610079195624488071a460f1c3da42659d9a101c24d85a4807b042408380251a32099c01e8d9d01b7195432e8736807b34640848107004a099c0578da90c7e04146c7801507d600f406d8d230d0e09940ee8da5092e12446cf8da10fb659b2343c48901ee0094b378da1091a12446cf8da51b4e0eac1f7886110a6365c3f4885f266e0ae6217837724f1099668c80af01b6348c6d484890c7e02043da40db9b52122402e83eb0102003cb4b8d911b32369c0ea80db0faa08264128838807b34640848107004a099c0578da9003e032401e8d23100e03b46d0403d803e03240658d190212041c0128267015e36a4244863f020a363c04080150f6a007c06481d51b2247ec82f966c802b009468c82cf002a09946d4803d04ce08246c68107021202ba104c2cf003e08241328da9004a005401e82670dc2032436f82b91b3a02d407b868700f6348c0bb85eda5b6054c6d2850d0a2a175c6d185f10bda0c6c07a4159922e05440ac8da50a1a14542eb8da30be24f72343c2cf041209946d48025002a00f413386e10dbe18fc15c8d9d017202ac01380190fc63d3c42d87c307de4a441f9800707560e946d2850d0a2a01b46cf8d9b0bae368c69186870b2a16648df92d304d64b2218fcda123f603b46c88d2302e2411a01ec33706a609946d48209002a02d405580f71a320c7c6cc82d11b2e1a4c1b083630e6e36340868d8f0fde348c007826b1b22369c0b9803c8fdf05dc854431f84d209b46c98d231b4e5b1c7ac8da084cb0ae46ce8015017202ac16780250d720b546cc831f1b3e0eac3ed83611b1a09b46918da702ee190c13247db9b3a099c134863f2d2e364cb4c8d22863f0b546cc82d91b2e1ae415c8d9d041200541678025063e099c13496971b26348c6d393fb25463d648b095ef1b420c6c44e9108863f082416c8d970d2e0b546cc8015015634641a9833706c20d8c39b8d8d021a363c134826d1b26348c01981771ff90ae610480151a320ae46cf85c1063e36a22e0c027004a22ac32d8691066e170218fc2cf003e0ae46cf849501920b5418d8d988573005405a80ab01ee0ae41a9833706c20c7c6c687db1b520b6416a8d971b3248346c9826d1a4605dc3f5c033209a05423edcd8d004e196c82b84e720fa043a2e0d5a120ad0c7e1bb82b906a6005405a80f706c2363418f8d23001e36440b981510fb61fa42e0849d093636a46d282d9266e365c329c3851b1d1706167801f2d790c7e15c801506c236341a980b5059e03dc00f817702a23d3c3e1831f1b42123cb4380c8863f02d415c801506c236341a980f702ee05447a787c323be10a4167801f063e5ac46d4431f8412006401286b905b246a46cb82932d86092c99d42b98852082400a82cf004e006400f80251a32099c4558613229619746d491a90d421a9c3548da705aa0a746cc94b32cd222fc134826d0e6e36846c98d231e3e00cc7ab83e91b35082600a82cf01ee007c1048da905b20b546cb8d9920463dac1c283770572363c6c9831104da369c0648d231eb200cc6d0889d2d1236743de849b0fce4cdc6d242d78b820562104c015059e03dc0128209093a127c24c8d9d1b4a367c16b826706a60c7c6c6851d122e17067a88932863f009400a82cf05ae0d8413342d7841212746ce84991b3e0eac24f8da5002a02e407b80270032007c68c863f07de214c3f482d706ee52cc99b80af021a363a16bc2090dd218fc24c8d9f093e369424e8d9d002a0b3c07b839720ca) (q (ReplayFast.packedGroup 6 0x36340ed80810002367400a80f7003e3f6c286851d0a2a36946d1849f1c26437c3cc92952d5e1a8c2eb85ef0e350ae6b54815581f2365401e8d8d03b600046ce80150c9212240aa80011b3a03e46ca8649007a363415c835902a50ae601e8d8d01f236541ac80011b3a122401e8d8d03b6005404080590fae216c3ea8fc901f23654324825682a700046ce803d1b1a03dc00f80cb2cde03246d08491091a36948a88d9e81f30bb401e81a701f200941338337021f13ac0874101807a36340ed8081002a03dc7f287dd02e6587207cc1a7007a000407c81531b42069c1768101007a36340ed80810002367402c801501ee007c24990170192364418f80ed0f7a348c3ec888702e2121c2f687991b49054e0a98d99034e0bb4080803d1b1a076c04080011b3a016400a847b0faa20946d3870105fd054e0d382ed020200f46c681db010200046ce801502a63684134865504da364c6d496c71a45054e0d38001007a007c079901501f10406000803d10c203e6af796490cbe1cc40874001807a363402c81011a3200040a98d950572363c0ed80150102369c32d8da904be197431f80f906a6009c00c801f2cd2101ca5984eb01b513262478da0880f0e5c3c493b70d92126c42280c901961f5a15cc10b021a036a0cec03d06b236320aac2e305d236646cb80d725a9054e01e8d8d06b203e2080c1011a4611dc00f807b01920bc46d4841110d9040601e8d8d02ee04040569046820303e401e8d8d0202368423c8d9f05720552080c47701ee02dc01e8d8d0f7a1f640a9850d00ce00042078da31b4e144c6d283071b32101c26696a70bae06744c2877b0202155c2ae8a38880f1f1441287bd1fae02b423b8001080e365432d9292880f000431f801f200219e2183c01f2201000601e8d8d01ee009c18384070a1a13246d0840f0822348c0bc8001016e02b40a98fcf0b4900060138307099236842088d230812366c01a840f007a05e4203850d1b1a03dc0008da503be595c0a940018992368400f800122023662000c307099236842088d231b4e00f46c6801f01ae00040eb8d9123f6384c8208da88993009c1838407007a363400f85c11b4a14bc2648d2302f21a1c05b81d71b224cd43638d988d9716646cf46c79a46368cb378da7208e1c043e3886f0bca12ba343c027060e101c2e08da50a5e00f42648d2302f259bc2868d8d01ee569c0a944c9804e0c1c20385c11b4a14bc6d1850d007a363400a80f7001e13246c88da703ae5a3c0a98da90fc65aec437969b1b311706b3784a3004e0c1c20384e70a1a00f46c68059002a03dc2d981df08fa0004691800f082613246c88da71b4615342fd8fe910ca233c2f0875b00fe19bc4cc4001804e0c1c203850d007a363400a80f70b82054c0008fe88b8300f4967430781f20d4c01e8d8d004a031c133815586b2365207cc03d1b1a016400a80f701f211dc24d8495091e12746d28d9f1b4236a40ef80852cde1f5c7ed886f0a26368c2058d9b1b4e1bec6fc40f9807a05547a787c30b82348c1838d9501f2366432881790816453c6cd465181ae411a2d2c40f0812169215cc03d004a11fc23e8da91b4a22ac19b85990b2a043a07ccd1901f20b8480988bf2d920ae46d043078b82348c0aa8f4f0f861f847e480150b2e0c1c6cc80ad01f117060aa87e310de003c208840d082636446d08da321ee366407c96bb21c90c1e00a83068b4b05e4b464307860e01b22cbd14d060f00141274155807a36340138d190b2e02a405b81df03ae076c6d28d911b1e003c085810d1a460c1c6ca8155080e169432891fb016702cc6d44155807a363407b850d0a5e05e40aa45a581f2366400a80271a32101c31f865104aa36a440586ff10de211425786c90bb259c2183c0a9060d165e01e8d8d01ee0544a4784c9801e104cb458d9081f30b8c01e8d8d002a03dc00f80c920fe032c0778d231b2205c40eb81511fca00067a7800101f10c1e01e8d8d01ee009c68c81df03ae076c6d28d911b1e003c2cb810b1a46036c203850d0a5e05e4a6c9046857311e46d48d9f0cb61704183403d807a5aa401e82b908570b8c6cc42b9807a0ae41768d9487030ba46cb42b9857211fc95084890fb636846d18d9d0c7e10242088d9b1a46369c37e914f224e1f1215cc2b901ae3d0c6d342b9807a031c05f81051b1e005400f80a9016e07740ea8da51b22384c00782ed1b52348c6ca80b3208a3672059d0411b4d00f600f803d1b2a0ae406480cb016636a42158d9f0992364407888d71b320e0449c8da68703007c15c80c9099236448fd80b31b52235c6cc86ff08fe032c01e8d95020a363c04086f1070113262648d9d0856367c0598da9003e0ae406480cb007a1bc42d2848b08fe5b243ed86871b4a36846cc86130cf6150c36392f9267116960828d8f03aa1bc40598da9003e0ae406480cb007a365402d8081002a03dc01280bb0faa1fb443f85a525aa1b2c6cb867b2c811bc60598da9007a1fbc6ca45a5820a363c0ea803d1b2a02cc6d487890fde00f46ca805b020a363c0408015003e0ae406480cb01761fb407b88df035b0d4c0d68396899302cc6d4801f05720324065803d1b2a04146c780150c9212242648d9103aa3ac2264c0cb085f003c8228d22885710a408281090b4502ce00f82b9019200f46ca81050212041c0138d190b4a) (ReplayFast.packedGroup 6 0x367405680ab1b1a4b3c008851d1b4a42040318d950c8e0d64b5a825480234b3c6c680d71b3259bc6d080f9117e367405680a9015603dc6d2908100c63654323801121860fba07bd2cf1b1a035c6cc966f1b4203e445f8d9d015a03dc035929100c6191c6ca40f790ae216c7a787c701ee4b6a07cc0d7085503de001806e80d7032cb378da101ae366480a8da9117e03246ce848d22d20eac6cf4053918a365a00ac065002a36a40068278802b00546cf84091b36014c45f827880a7369c6ca8645074e014c6cb82df04f1014e800880310be231a00acd951a4610246cd80151b52014c2158da71a46035c8a782090f89014e2048d9b006a369c2478065019222fc82e80cb1b324f6c036867b0f7a21743e04015876a019483584091b36348c24780011a32003400a8d992ac2453c3de880d1fae0bc4064905d099e4f6c941867b0d2a365c10590011f760a1c31f835306ee415c37a84e30ec24f3c70c833c807b348c05684091b3600d403687c3103a01940008d190916120c6d48d9f001a005413c8da700ca103c6d182ef0cb61bbc80b83531b22061c7df4015876a01940068409091e09d402982ef0cb600ac06490570432085c26784e3279e1bd2006c0f32029002669180ad016e02e4004806326a500266c88d23001a365423b82f101921e6479380090b32367c2408d9d0cb6133c86a400988ee1e642eb850d05e205c40568001235e363c0048377116a0e5c7a7835d06c61f0cb50400d815a02dc05c909080131e6405b84770bae143481888b4800300046ce80f91b1e002424384810d963692004c14b001236940a98da9035a0034085803d1b1a005407b806b1b22075c2d2406b800236740358d95003e054c6d480091b4a4c4c6cc800f1a4659f44a24153829600246d280011b3a01ac6ca8649001a042c01e8d8d002a04040eb842f1b21052eb5480f91b1e00246d285991b3e042c0358d950002367432492230cfa0e02085c0091b4a042cb3780d71b420c1c6cc410b8002367401e8d8d0a2a368c286806b1b2a00246d280150216075c6c8800f063e348c8228da8821700f46c6806b1b2a0d640008d9d007a363428a8da30a1a00246d2801501ee042c0a58da9035a0c7c9ee8fe4829701ac6ca80011b3a00f46c68059002a192415c87d11ffe201412b410b8012369407c8d8f033a01ac6ca803d1b1a016400a87d1100a042c6d482eb0e31042e0008d9d002a192412a406b85da00246d280f91b1e0434085803d1b1a005407b801f004a3464006814b00d636a405781ad093e099c06483531fb6075c6c8879920fa08042eb406b8296054c0048da5001a00046ce803d1b1a0f1c691806b02aa36420acc177208d05561e38d230002367400f966d04d25a4c82f414b82a600246d2800d01f2363c0008d9d007a363400a8155029605646d485991b3e021432a4159807a36340aa814b029a00246d2800d0002367402c801501ee06b424f80bb1e9e1e640ac415582a600246d2800d01f2363c086810b007a363400a80f7004a34640aa8d23001e36440eb83c71b5202bc0d6826706a63f921e3c001100e36720aac0011b3a00f46c685151b4614340a980091b4a003400a80f7004a0ae40aa81d71b220c7c6d483992cd90c7e24f879924410ae60048da501f2363c0cec0850d95055602c8fe50fae41e41a9885b000e099c31f88b082a700246d2800d01f2363c01e8d8d00b2005400f8da122a612446c880c903ae16646cf8085110e1ef418f400d803e032cb3780c909223682004c0f91b1e043408580011b3a00f46c680251a3214740048d9505da00341a98267015e36a40a980d71b3209a41368d931b4e348c01981772165054e07c8d8f0b6600341a980250012365417682671a32043408580af02a6365c0418da90c7e00f46c681df0002367428e8059002a03dc00f8fe90fae195442d8da11182367c0b9893b1b21054e8b087a324ed00360048d9505da00f46c681df0002367428e80f91b1e0434085801501ee009468c89170fc6216c0a98fdb010602140068d971b3e0fd41c2863f2046099c34b83630e6d054e0008d9d10c236a41e38152801306740aa8d990002367415c8da90c920b8c01e8d8d03be147400a80f702a600247ed42b982aa366417281ad0572116a0d6c0f91b1e009404180851b2e06b46cf42b982aa36641728861007a36340ef80011b3a147400a80f70b49055601e8d8d03be00046ce851d002a03dc06b81551a46003c6c884071b520ae42d2c1731fd10ae60128083010a365c6cf82b90d2a414a203c0d7007a36340ef80011b3a147400a864902010ae607c865282ab035c0aa41ad8d2a06d41524155807a363400a81df212104068af8e8907e903e60008d9d007a363402c80150102076c2d28d99080e035c31f80f90f72369207cc5a5003e101c07c803d034e57bc0008d9d020212046cf966b0cc904060aa8da90f3216946cc82b901ae00f46c681db0102016400a80f70f9e1fa40d685a51b32035c08045a582aa36a407c8d95007a36340ed801505ca21842d2907f2122348a2d2c1551b5200f46c681db010200046ce8059002a11dc24c849f0fae367c6d2885b075614741f64407807a363407c8d9506b2366415c80f91b2a00046ce803d1b1a007c203847708f6219c06491fb1a4622cc6c844079b32035c0aa8da9007a)))) (q (q (ReplayFast.packedGroup 6 0x35c0058d230192124c6d4820920c501ae031800f05e6002c6918da7019201ac1438d9d20e636a417d849f0932099c6d28d9f06a60ae4114851d05ae24cc00180aa80d7369c03583ff1b3901ae31f800b1a46003c38080d720e636a424c86e11b3e3fe442c882525ae0c046cb82a71ed5016e0199688801f36640078da680a7128c2248f57074e5a2435d87bd108e10b2008c5df22225a22007c00b1a46003c31f80111b2a018c0ab82691b26014c6ce86431b52003403540538016348c14284c88023003c32286471b52367417294e0801f003c0058d23002201846c6817712622412008c00f00ca018c030930d26ca003c031800b1a4636540308d8d02ee0d6449888f6801f003c6d4801100a63652008c05b001e36a40058d230002404c23b83ff1b3a064c6d0848d09223d646cf8da5075645a442d87c703d609a46c9803301d601bc008816d02c507ae0058d23010a0ae43da83610021064eb3780eb25ed02ae42d87c72d11016e0058d2300b636540ab82e104d2364c05580eb1b3a22fc1428da08157002c6918011015605b4b4f40eb8016348c01991591b3e1234035c89d1b41016e0078da900a7014c17180c880a70b6c0058d23018e11dc02987b71b3a22fc24d84951b4236946cf86fb2cf216e40ee820b1b1e365c1c2920d040e364a029c00b1a460004008806b015621640b68fc921d2058a007c00b1a4600341728da1019212646cf849d1b3a3fe442d87c710b23f2423b966f001e3654036800b2d82348a007c00b1a460004762904706a65acc22d400b801e59bc6d0841100163664029830920fd014e6ce800b1b3209bc6c9826d1b2a369c02f800f2cde36840068da90c8a4a74405885b015a123433a400f801636641378d9304da365410380eb1b4e003c6c8805f0002014c83f847700b602d483582db1b4236a4b5d8381093e14ec6ce8d9f1b4a0eac2f183ef10ae216441b8fc904a60d4c90c85be80b7369c0058d9900a641fc23b826d1b2a003c6c8805b1b525aec24f8d9d1b4a191c0ec8eb080b7369c0058d9900a641fc23b826d1b2a016c1378d93001e3644322929d100a07ac3e881d91b4a12440c9849b1b425adc6d141eb9b4e365432286b9010a01fc6cf84950cc5014e215800b801636842088d9d03d636340058da100ba03b406b8da7001e364402f968521de36a437e82d509120bfc410881f10be221c0ec81d51b4a363c248859923e2014c6cf41eb801e36440eb800b1b4203b406b8da700be5a140f58d9520d6191c1ac96812d56237a0f5c05f01da5a140078d9105da1f240648da50926433c6d4400b801e36440058d95062236340eb817303d60fb46ce41eb9b4e1c0406b800f1b220fd40f587f50ff23fac4128ee7060220e46cb82a71b520854794900720ea363a1fac00f1b2217a43d943ed801e36441888d8d02e6075c06b8da700be41cc6d483ed0bc6369403d8e1287db11ec0f587fb2d210c460058d95000201f4058c36102c5002e6d38701001e364400082d30016363418880b11b3a0bfc413886f2d22233c6d285432d4a059217fc0d705fd02c6169847b0c8e5a444348fff100a43b2005c2d301ae369c0078d9103ae002c6ce847b20ed002e1f6800b001e36440eb82d300b6369c38080d700be412c6d2807b016205d623f8e131b5102c6169805b1e7d002e0078d9103ae0b4c02d80d71b4e0214058800b1b3e0ed424a84131b4605d4b48886910ca201428690c704a10fb60078d910bc636941f68085010259cc6cf43ed801e36442f48da303ae0b4c02d8da70e02035c20982ff1b3a416440f43c781ae07aa1c0c4992d710c460078d910002178c2f4902f1b490c1e23d90be85f70bcc6d484991b3e127c6d283ab010a0174b3784770002083410a8d931b2e0b4417d87d11ffe0fb490c851d04510bee06382b922850a1e6cc870101ae127424a8da91b3e0a1c10682151b2640346cb4287892a367c042849b1b4a12746d480d70002099c15c82871a46003c6c890cf04510ae60ef8228850f015c04282d508ee0bec49b9203005a0eb47a5428581f2369423e966f04d2364c0198157093a12546d48d9f1b4e1bec0368f570f8e366c43784af0bbe418207cc49b02ae0a146d1849b00c60bb406480f91b4d0a1624d840b0a5e366c76680351b3e369c0ab8d990e023d5a0abc217202505466cb8d9905a2020c0c1828506a6035c000836106c60d746c687dd2d4211dc1a987bd0f861f643fb815102ae07ac7e6850d0bb216d41ca85d71b4909d66cc8183050a0d4c06b800106c20d8c1ae8d8d2d421ef41c487d91f9a054212bd05b1045085e0778d91030609a46c9803301de36440798da100ce032c00082171e3a5b1c6cb90351b5214ac3e388831b1a21bc467912b1b49085e11480cb04d2364c82387bd0fb20d4c2958fdd1b2e363c10a8311200d06b67ba8d9681f303e43e1881d00ce02fc0c4845306a63efa07cc0cb01f10676000850d0a2a36341b0816a82ab0b4c06b800120222014823859702da05e41a9816282a7128c06b87cc8297183431d410b9b2e484c6c740f98312411a07bd0431a4502ae03080d51b22035c6cc966f1b4202b405580cb01f2405445f908100d636a46ce8da510b2190c7e480f72166001401982511b2609a46ca40f78002143428881650322368a008c0d71b3259bc6d080f9117e) (q (ReplayFast.packedGroup 6 0x36740058d2308fa11fc6d28da90cb603e2016c0111b3a00140058d2304d209840168d9123f611f4037402d801609d46914013800a032c41c4011800e3634002800b08f612242438da123f636a40048da48007001c6c6800b1a4605dc0038d8d0006055c00291fb0006014c3e28825000e36340ed8d8f00d6365403880131b32002c69180010022365c96b8da6802307d4909400380d6365403880131b32001c6c680050196002c69180571fbe00b4001803500663f946cd8d9306a60042038c0050002346404180811b2e363c10a83852426401c81186a910220242035c00b1a46001c6c68177000e363400280cb0016348c02987bd0f8601ac3fb8d9103ae5b14807406b9fae1f640038d8d000a00040fa893521ba042a029d6770009004e0038d8d000a03bc6c881d70196002c6918057207500461068005017e02f40058d230002099c31f802b2b920eb46cf88db1b39003e10691a6800f00140058d23000e03bc6c8818300a636540088fd700260d4c7dd8d97001e1da4002800701de36440798da1017e002c6918d19062a01acae88f9b040a14b41278da3016a01c2035c3890025014e1b080138026014c6ca40138002058c002800701de003c005801300222144002800701e63684007850d08f659f41f940538002058c003800b1a4609a46c98033000a002c6918007042e18fc0798da101de003c28691550027069429b8d9c80231ef4002800701de3644065800b1a46060c8234007801e001c6ce85431b4a14dc6d1800b1a4636640088d9502aa1fd443480131b4211f42ef96be8027003c0038d9d0a86369429b8da31b32002c691800501e236440c281d90bc20f1a003cd9900223654169800f0a1a001c3de88511fae59f4128801307e1001e0058d23000a032c00080071fc2058a003c00b1a4636640088d95001e143400280cb06a6001c6d2853309a1001e169800b1a460014243805303b236448fd96890b2e001c88d880a80a7001406580f6802300040588d99001e001406580bf017a002c69180011a32057c0358d9d0a6e14fc2a385431b463eb46d282671156100c6d4802b1b4e122c01686fd0022014a035c16d000a032c0058d2321e62144007815f0a1a01ac6d2800b000a02fc03c863f08a501e6243885107e501ae007850d000a02fc00580011a3214f42a2912b1f5a47ec133847b2d45003e0078d9d000205ac0b2807902da0d4c00280cb0016348c1b08d95208e1ef47eb967d1c65003e0008165001e002c691816b00f205b4002840b020201ac07a8f5d1b3e369c766863f2cf6366c0658ff30f7a3f5c1a9836106be36547dd94af2cb2365c6c98da9241a1a541c292fa80d7103c007c00102ca0014005800f00a747ec0d2400f80020594002800b00a6003c6cc40538016128c0008165000a0bcc0fd80f4801f03bc0d240058016348c000800f015636740a98da100fe001424d849d1b4a36a40ec81df1b223634029806b0202368c2ef966680d701fc0558d9d000a126c6d281df01ae3632029c07f01563674002849b1b4a077c6c6800b1a4600040b6818902ca14dc6d1400580fe054c6d080ab1b3a01940358d95001e002c69180051b1a077c6d291f11c26365c6d486ff00a6052446c4053815636740358d95000a363403291f11b2e06443de8fd71269001605981531b4203ac0558d9d00ca003c0358d9505a6002c691800102d605941a9816d03221ef47eb8fbb049e09546cb80050c7e3b3486580c91b3e366c17580531b5106460058d230ca2003a059c07f01d602ac6ce80650016348c06b8d8d03be369470980b281af054c6d080eb015636740358d95001e002c69185370a86368c6d285df02aa21a4b5f407f8326365c07580ab1b3a0194007806b1b2a0b4c0058d2301ae015c0c887d1010a367c24a80c905d636a403f863f223101fe0358d950fde01fa0c9c0eb001e01ac6ca82d30016348c06b805701061f440c8c00b1a46003c0358d9502a6368480881751b3602ac6ce840b02a905d601a968882a7054c0558d9d00ca123c842415783ae36420a9cda901563674007806b1b2a002c69180d7081e05546d38823107103ae0558d9d00ca003c0358d950016348c06b847701d6054c0bc91f11b2e055c6d081911b5210246cd8035206a1ef46d38fd70c8a40020abc1571b4a02ac6ce806502e906460ab8da5015636740328e1282af02ac6ce806508fa122c2418da11b52367c1788fee82a702ac6ce81531b4a11f43ef41538156367429787df0016348c05b80ab1b3a003c0358d9508f2367c0a98ecc81d702ac6ce80650016348c007806b1b2a0004075816302ca0d4c2a18da508fa122c2418da11b52367c7f782eb1b2e3eec7eb87bd229e4302075c0ab1b3a000403c816b0a86369423e848b1b4243bc6d440ab8002055c05b80eb015614340b2807902d5055e0358d952cfa003c169800b1a46035c3db414986a600040b681492d2904060c88164815703ac0308101090202ac6cf4101801e01ac6ca82d301ae03deb3e8100815702ac6d08fef001e01ac6ca82d30016348c06b90451b52369c17586471b2e40044058fd710b61ef41f88007229903ae007806b1b2a002c07b40ab801e01ac6ca82d30016348c06b847b2cfa1eda037c0f91b4901ae176806b00de3672035c06b1b42018c841406f80d636840318da7001e) (ReplayFast.packedGroup 6 0x1e640e781d301fe127c1f185d71e4e166430090fb0b1a05048fa801b2bf2401a1f1c3c70e521e0439e87850e7e0c5c1788799039e074c07f849f0b3243ec0d991610742585c17390071f46006c0a043c785e21e640e783c7062e384c3cc849f07c6175c3d78fa887c71e6418b8e13093e507c86f913924e20d74200930c862f073c03280630f320bc424f83e30bae06cc1cb87691d221eb418b43e38f5e0c5e032806300421e64178849f0b3206cc1cb83a11be6577486f95b5062e1c34acf43c783660e5a1c0c799093e437c12b95b486af14cc0b4434182b218747bb801b02750af626e843b06721422029c60d00ae1ac40a59265041e012415e8052863f1d7c2e683118dd21e6a180ce1524c2058490442ff80ca56aa17dc01b004a04f2170d38b05c2045408c89f285c328cc0898b9c85b71af4a9a42d781d247c2168c1cf008e073215cc27f29950ade08193bc853f1a049158378850f1aa48f742858d5e45ca13ac0e3008e028212bc7ab23d9094e2bd908884a306cc9569215039d093e35392c0845300a414e82a305d64b9a10bc2b70c4d08563548293059508362538702841715ecaaa4209ac22518c6d5925929d1081e3d686af062e1c6a0f5c6d321e9077eacd834e83b3590c7d841bd8c721ccc1a741ad87c614220cec60b2a11064e7659114832310040c2c2610cc5060630a956a82f3100495341718ae6152a0acc027003a04ea0abc157022a045c54b415795ae044c5d0410ba5c2042c2b385691925055603182ef281d054ea08946482a3125c0644007800e376c6e482a91ba9016602c805d1be9042e970810b19a5052625f847482174b842b28c9c8203352437d8d4a81f303e45298a390aae291a07cc0f92a9628ba07cc563269103de50e8a210ac628a207aca6f06e22f6a079c66b0c0a1c0c929862481d72f2c3378bd2801f018c00740d78a5e126c2eb40b99a8a356a05bc4dd0e862614284855501670f04b1c40b1864e088c856827f263a06f41a340ab87aa142a048c6b30c750206396918880f31aa434c407184fe4932037c7670e5e01c403c834d026e2fdc7d88c0d00de19c460991c5010101be03887670e5e01e41a58965140a3ec46068765180a15841a6813717ee08843a0954d0b5a30440378be880f31d9c038872d16ce522c91e876700e22fdc03c80818b5a2fa203cc7650ece01c46028bf709ae1cb45b3948b00f207c48c38c130e824e9c60686710eea232c0408c1100df1a9c03740819116181c9188341118501be3b2875f0e5a01bc8d240798aaa15648c68bf680e31d94396836d06de01c45d389ef00f215542ac918d173101e61b6836f00e227bc3b2876700f22ed404881f10eca1d9c040409182562e649d380838b5a2e2203cc36d06de27bc0f8918717762e9c3a0872d0ce21dd446588c910e221dc03c8081022204ac5cc84d709fa188446183570652148ca948b7880f301e4040c07d00ff53140cd40798ce21d043ba88cb111618b41e0923117721cb40958b9907862e248df81c924c901c601887650e821cbc1a6834b12ca044409b8221145e552c7d890d1149601c44398875111e234c3ba867114a21eb48e28a2123664bf43518a4e80e31d9451e84d72a961cac39684fd0b5a0f04510843707f60efa037d3090bad01ae35482930d3d015e21d910c80a7027c05f80e71ece0a7a01ed42d0b5e16ac65440338f0611b4239802d81ce027a00ac09907c611ca009c6b52b150046359823d2591002e698817b03120602004c05f08325632003c0071dc60ab47604007855e0aac75d40058dda1bd424c869e80071a9c8a54001800a0c6c000835300d636540038d8d0016348c0088d9102e2000c05c80050196366407a82d505a200246d48d971b3a3c7478b863f0cb2367c8a492a32aa500060358d95000e36340058d23002236440b88003000a032c00080151b320b446cb8215208e004c3de906f1b1d00560358d950006001c6c68005002a365c82892f6802b01ac6ca80071b1a002c69180111b2205c400280cb000208540098d8f2d823ff2009d2130122401a008c003000a03bc6cc82d11b2e0b546d482d31b2a02e405a80071b1a002c69180091b3a00443de96ad0a1a067428e8da3063e3692008c0050016348c0038d8d01960562004c00305a2365c16a8da905a6365405c80b5000e363400280cb0182002c69180011a32196c794835d06c64fa40bb850d2d425ab43de4003800e363400280cb0016348c00180b7001200b48fd40098006002c019800501ea36440088d9d002a001c6c6800b1a4605c40198d990012000c0088d9d000a032c01e8d93041a22ac6d38da904ae004a01ec0071b1a002c69181710066366400280cb207206b43e288250066366400480030022367400280cb1e524dfa019c003016e001c6c680050196002c69180f31b4200b601993528013000c05b80071b1a0014065800b1a460d4c0048d95005a03bc6c88171101100b6001835300123654016847d1b4a128c0088d9d016e001c6c68005019602f40058d2301ea12c4404852f02f100b60038d8d000a002c6918da123f603cc6c888b31b3100261a980111b3a02dc0038d8d000a032c0058d23005a364c0198da123f603cc6c881710fd605448d780531b52002401e8da480a700140198da101e636640088d9d09163fb46d240338022))) (q (ReplayFast.packedGroup 6 0x1a64354885529da00ac0ca95511d9d26662e285a0932b1e0ca3c45a58b6a16924bfc0d5019a36f2405c80b20da24ca4bcc7af2c1a0e82072c7ab098a1c6c23880e512eb11c46fb846c8ceb19d42cd8587088a25160ac9330800710ec001493f89c204ea430c4e110c124e69a38731236d24d61ea82bc9263096413b49178b0e02aa46fc6b9049d236e30d821e91b3161c0fb48d78d9a505a29ac15f0a69234e36f914a919f5654015861b24e5231e4bc8e2915b6044c5d248c5802e007c02f899491831b8c8a548bfa96e4fb2459d595116522d6116823b005522ce3b48fc49163136c281489d913a501408a81131745227651c89d3023227e2443c37114a9220e61785ab155d220662685ab157521fe2d485b115d921dea178ada90e7169c54748719e464842436c733066e4fb2435c56718b9219e262871a90cb2194075405387ae014a432cab7023230fa431c4e30ba24c043b0913d0a99218604d813a90b7105420492c682d74f145e24107820e05aa42bc7330e5e1cd410d902320a61982422c7490e86302a41ccf850eaa30aa41bc7432c71209e08f812f005514f6309853c81df42bc07744d18cd61342129c76504a5076612081d890431d34975481f886e58f2068c0d11f0d20760eb900e901b1aac4bf47db804a1f6a15dc61f0575202e24091568e1b161c38648098f5e57fa403c7af2955200e3d6828485af017c16b41818eca06023fdc65b10d51fe63cc91da8c631ab48924213842618c23f7c02f207915c62b892b88fdb1d944ba431f8f1252b2124c76d049109d63d0831e8397072c13a47eb8d4a442a3f1c6a321c111a626d92a881cf039c23447e19f3e56223efc3372b511f762c189ac8fb70064ad847d7865a544a3eac55525b909263a182488f9f0cd4a4047cd8f5e4a023e0c0e320d11dee0268f908eb704ec09f804f05651bbe39693068cf304d409192f08cab1ac425f942a8c9304ac2c391d28c43128c38440ef9e5a07ba075c0ef177218845d686550c422eb43248bd701de2ee42db86ef0cf22f543ad8b8f01d6237233cc0ef0ef62ee2324c6491ec22f52324c0ef1772192426e94b48c9319e40778bb90b4e2e7c2c389f506de192233cc0ef177216a42d38b8f1f5e2e7a075c67901d51ee618d95148a6f0c748dd4207ac5e14dc10347b78e7649023dac20f20a51ece2e991168f3b069c2d146558aaa157432a477b8ef616a45c7477b81de2ee493794b48cf319e45e9475b81de16a45dc47298f5a45ca38cc4dd24791c3609783dd0a0d1bbe3d680ef177216a42d38b8f173e1ab48b946958c164a9c34a865e8d931d6c7c1469585de1a1a131c263043d18860778bb90b52169c5c790f9173d03be07787a717a903be07786c913ea1a54100862106de2db449f8561175a17247ec46958d9227d434a80ef0ee6061e0bd81871c691a5636486210d2a051c2e18bad02ca1bbc07e8985173d1a562aa80ef8d9227d41b78b6d0d2a18840778bd30e1a03ac3388bc323b6377a386c69517ae18842d988dc8d93163431086c90b862eb2378c7af13511b263648b9f03fe1bbc0a392368ddf156426b869517ae18842d992b48d970f2c28146c98b0624fc4d646c78b1a069234ac5c70c411a1e24f86f28d031ad48b946218f5e1882329c401277d194611e91d68c431a043108b8f0b5a1a52310c6810ca24a043108bd70d8e15543438bd524d2232c41e92f509ba58ac0d3893f28462df40649019071e2db2328cb9f0ca619440778bd30c422f5c36386810aaa1a1c5ea926911a21eec38482f320051b1e3108bd701de2f4c3438bd50ca21a042aa94fb179619c42bf8bc3173e4e9c2d68b8e8d2b15fc5cf46878b161a022a4c4010eca136c2a44681a9562a542d785f90cea2e7a33cc671274e2f0a33ac2b31e36166a32cc1f30bfd19463289181173d19567a48bd48ca31944329c5af152919462518fc68c8f1cec96146218c42191c2c58bd48c8f191c324c39116d9191e310836f0b1a27d2310c93f201617f42fc81ff072227d45b690a50f3a0dbc5ea45e1a10a3fea257c4af0a0503be31084cb0bc21eac49f90b50e2240b42ff80ef019212642ce8727221d18863568b8f0b5a16a45cf8bb90bc24c8a2f7d4c709264f7a2f6c7ab2841178626585e10f5648fa2f1c2010c0117868c385f10b8a07fc0fc8a950b5e2e7c15989850bc203fc8f445e189ba26142d181591d0d177e359830f27e9170639a8333066a06dcaf445bf8c4e48d424445b986da307a2dac5b51a121b1468645b58d7a1afc68345a59a16344435d8d0e8b2f1ac421b83d108e5151e3b2854e8a8b03242a1c5d30dca4eda29fd5df0882032229ec6df22961a8435482e68a77184c30b82a48a6f124c8c380f1210914be306852d87ae53aa295c43b067213ac09e804f008e4992291cc9f0ace2922268c605272e38ec32544c98d3e1a6417586f48963490c38140f38d7e03ca257c5f91e7217f224ac54f01fa5392245c24d2ad912261938346890f09c4241c2ed04cd11feafe903288fb4dcc444447b807e066a22dc5ab14f111260f8842f8252466a215c1290349052e352814a880f0ca446144038b664e5a1fac5d123450fce2e884e323490fc60fd83a087db088c445882b2906189a1f1c0570e6246fa1e3c55d2a990c5e24f8317283e0f1c3c0873d0f0a1cfc18b8e1305e2) (q (ReplayFast.packedGroup 6 0x108c88e953080d31d8c034492384820c744d08923134226723b1cd311a3235343b149a18cda19c44d54923863a09044d0491d8e86546a48dc6a723692406a38862c8ec71d8c01848c59246246c8f9891c80d3353448080691a8a23123f8c5870fe1354e1b7836d11e9348e3d79002918b01842bd8d2303e2231269ec90d1216243c9d28904869f34f41a741ed97ae1dd20f4d1ed03dd02a60f680a903d135362c68d4c9a33018402f81f11a313536030805f03fe068a4b7c96f11fe156447e4d458ada3b7269ec7350a11262e487856113152676337899c9a6f1cc4396806500c6199222ec09d0d6a0b32034c45d00ca0184034857b256e4c42698c5870262534a691c06100be15ec0d14d198252066a688c5f125591fc62b6857f0fe125be2b3856112dd343e09b95bd0a11336e2c885790b161fc222bc06100be115c69e81731aa53366304829e98cf1aec3814c5d849e1cc48d24c3f8c0a19ac3124c0b83ea55ca4d3c7751196222caa6899f134d2f5e3a38749129d24f62c387a58262534c49e873517ae1e925edc6990d3e0bac7cd447ba2ca11ea3d2c70d168e0f2c3d24bd7865e24f25eac329064e2d9a25bc4b720a92f4e2149418821b0434a764bcb87b61614a618f7a97871cb42c29188977355a45a28559166d2eb6013801f1f32434488a4b9f8df61c0477e481b90360ac25c7c08b00012df69db839696db0fec7954b5d8712408a422c74710891abe35790b496b715fc2854b1b9e3e1422085ccd9268903e608580f895b30fecb244507904e141a1e3c747078d1e9678f87a495931cdc55dc4eb1575094e12984e5275d2aee274802a82931ad40a44a9582064bfa477c60d10ff230426448558f4217f44b885f880d701ac24c91788f6316a42d894968aaf3c8467b8cdb0aae3312345c371178919a61b88bcc8bef3bd46a681d71a6d13be354861b05221a6a22cc4591c6e0754712445983b6075c749438384720d42167c73127524f6c2ce42aba71e33c2154c5592a59081643f8ac70b5631da0eec3831ad106569d591672995034e22c859a811f017c02084ee80ab03a4069805500fa080a02cc4e30a9901560d382050b664bd40ee80d3032a03a402f8ebd055e16842cf82d708761cb4398873509d64cd406490850d360b3c17689110f061aa4351879b069a07fc0b2838f055217dc2c584190aaa4514209866900aa275c0008059011e09cc1108a950f61023e70b8e111c3a00e40474055a28a0aac93f889d05c219b4003822100a90aae8a2800105562a5463e808b15762bfa154c79b228a17e47bd84110cd209cc11088ef05522154000868b21ae2aec155ce0f0556382255dcc7d01164c9c57c468b952a1a2a42ad27f113a0b84336868b8a521a2c42a899986da27aa154c999113a2a541548ab782de3a0a4ccc0011c0a0aac70548ef93ae0bdc3d88a951c351f8647794028f632d4c5ad8b5d12d22d5a17ec61908861a82102c07d04090aa67418eed21363b5a102c0d301d2017c0d3820305520abca118fd904090abe220899885530e4c738872d0a8908160d380e901a6080c75e81690732065433d8397018e0ba417882ed07c624448a282fd0f0a1aa4351840d0d421f84396873509ba16541a682a90086092c10287a70cc24fa415780011c0e428c70642afa4fe2274170866d1e063b6a154c7b113ae0aa46e98ee1055e3ae2154cab71bb20aa46e34ab785560ab475f47b1800237fc70387b11c191f860d38ebd01d2167c84b85050fc126b60ab89d1023227da3f0d1451e921f82345c5290ace15641b689ec881b1cc434585a285fb0bc417489ac832b03a402f81950082080c75e839905fa168c2cf8e711c2611042d98151212e0bb41c7840d05ae26b68bd8810881b03a40ca8f49031a080c3c286a90d4a1a8c3538fe70d161f848de840d04e6198c64395848fc31f844d69403156e16c44e2836f153d2ade50e836f17cd26b647785af135a2ab41b789d4935b23744d6867113eb16b456349ad95460dbc4e548ef8b5e16b456447e185ee14a4477877328061f842ad8c6f0b622b8a477c8ef10aa26a64e285b1143921561b7817b15b2215463348ef8fc20dbc2ad817b15c631bc42ac08b1b651f863f085af138d1f862ac85418b5e274a294c5290a82283c2ac8a028a83156c2b38c088a5328045fa856118010bf626e84eb0279034e074805f034e26a41f189f5135a110c064908505da034c97a859f2ace1cc439a869b0d522154a76802b032a3b3c868821e81a7069c4d4805f01d226b406987250d162042069c1a700be03a44d489ad0b2a16cc4fa90851222032417682cf266a110c1f1869b0f061e1435486a310aa53b401f819503f2134c1c783932172175c28688ef04e6540c11090d1049600941028e190a524a642a083c101a628f455b934f0c5a222479187e105f3528c58d40d3956e2aec17e80d31bda0aac77d40d396da376c72f82f901a605ec7804b6d81be0aac5b642fd9d8e3bc47748e5706b20bf25b6cdef1bc636cc6e68de1243a076c0bd92ca95773bac6f382ab1df12ade63e8a950b523054529836b17792abe78a86fd1ded2a569a78bcd0ce219b42dc4a8f9992159467d4a3d96522c641b589e2915f0aac45749f5888226b62d085a31c261cc435049a981d2017c16b84410b42168c70987310e6a137427584e9049e) (ReplayFast.packedGroup 6 0xfbe3dd895f0e090f3e40d88928787002cb0096172a290e7e0059601063625e2128c735297106ee0dd8385237d07b624f909483771a9c21d80570d3a184c86f40c59a222612061c43b00ae3e4c2d040bd80162aec6a3802a8173171c398872b0b3a1a44493408980164282034c11d00cb002c9af4063801608bcab086191591018636f927680bf171c3d085fc80631aa43c3402380164c948cf828f157500863588474803f0f3c2814017801604ccace400b80163d2400b85850015005e005801719b63d2200bc06900161ea439c80c3003e005c95f80211b1216cc38783a100463c2c09e8031072e03bc128932480633d840054023a562002a010c00b0b161dfc005c06500c2017c011801700d206ec018806307d2022400585550172109447e84bf0fa9002e0448031002e06ec011806307d201a401092cd299e43fc233839f2bfa002c01880170376008c03183e9299e01a401092cd21fe119c1cf95b90b661a9c05e80c50a3a088400f814103da247449189a711ba26921cfc05f00ca533c01880170376008c03183e9001601a401092cd21fe119c212839b003e05040778593131a264c81940bd8062005c0dd802300c60fa40348021259a533c05e90ff08c24aec69b859c817b022428e800b006201a401092cd299e02f487f9037062d0226a67800b0062005c0dd802300c60fa40348021259a07e40e2910f0ec61184849859280c7005c03481bb003e00840a0806300be391a010c70f004200c40dd800b299e008c00b839f037601a43878f0b11fa0f0c018800b299e0c3c05e801707ae028caf087d501110f0e3878021006206ec00594cf0046005c8e6839f87d2074c23590fe8043533c187806300be005c010873f0e7612aa036c3ef015a01b2018d4cf073e00c41cc85bc873f1454a67831d00d20bcc032805f121a242c48985130e92108421184a30aaa1c248ff877480631b0402f8065299e00c4210836f073206ec28a81d912fa268c22b83c312da12fc47c40318a2a07642dd8031299e018402f9115072258a41cc81ed1246060e6a481831c6900c60dd800b299e25341cf85a70b5a00c44a581f9097e11fa1cfd4cf063a25644ad851503b2254c33881bb129a1cfc005806100be35247338183078638d44a5839f03f203ba360c51506b21b04289c1bb00d2243447b83911be626344b785128d830d642dd851503b2533c18e82f300ca017c210842309461b0c4ad895312b21b0433896150e111b0e031805f04ee533c1c89629073207b4491814e8d8306ec4a6894f0ae623e22ddc06300be16ea2dec06300c216f40c181771c4d16f6031806100be34ec0b98d508a3b018c02f82768a2b14542aa801700d206ec00f81410016533c187831d00c6017c010827704960224785839f03f216f2044c0690112243228ac06500be108a0ddc00b0376343c3f882b283770f541ed94cf061e018c02f8017004206ec255c24b04ed07063d78f788377533c1878017017a028c00581370732074a044cd5311ee0e446f98512801701a400588f1095602242b985c323f9002e0448069017a0194030805f003e005c005813d0ada47f405c82030bea1092005c0bd00c2017c0058f0b0ae6080a044d4cf002e007c0348089027607040dd41c38cc61daa0ddc1bb002e007c03480890276018c03081c307221bbc6f985130aaa14144b7451380c6533c18e806900ca577469e41c3930e23d20ddc017003e01a4044813b00d224340e094ce8113533c0348089037624340e0c3991e1506eea67808906a2018c032834d261a44c411091cd12460e64a67830f00d20bcc7858f0511e6240c4828605042e07040e18dfc811302246b19115072258a411081bb03db533c18e89b9134626ec4b489ae8377007c0448061071206dc9558741299e445411083992c520e446b18069063a017c49181bb0aaa262c05c890b120625a448241bb802e02f4a67830f013e0c74034806100be1dd469e88cb111623140f68e1f1c6a06ec6d941ed80be053e0bb81731ab90226034801f002e04f405e94cf061e027c3f7851d11e223dc48988fb06b207b448486b900d223fc0a794cf061e23cc18e890b11d60194031805f0a2a03146b08dcb120a0e644bf80890d861b0449b41ed80d2533c18e890b11ee23fc5eb82f300ca018c38288bb116e233479181ed0f1a144c28a890f25661e6476848fb922601a447f94cf061e23cc032805f125a15542ae8031125e022c49288fa925f01846d9492d922601a4a67831d12160bcc0f688d10f761c14484c6b9122601a4a67831d12160bcc2d580310b6223ec48d890924021aec48789050ebe249e2e393b6922701a4a67831d1216018c02f867104ee0904481451d8fde01a400f8017027a0dbc489851d00c2017c05c85ab0afe00c228ec7ef06de253c2b094cf061e249c4898069003e005c09e80bd013e019402f8203125a05dc2bf8d711a5214740458d85129617d4497492d80ca018402f857f1b62022c4a5892587aa515a3f7c069299e0c3c486892d124a26244ad814d00d2007c00b813d09da02f4a67830f013e018402f89a1030606244d5870f017236b4280808b0fde34643df87fd011226724d5c0bd00ca018473789ab1c55346605e806108ae398c4d5c57f04052686030805f073202e469c857f03ca00c24cec3a507891d8e032805f084a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af206bcd470cde2bcc6c880d714ae367ca529565079636846d4c1251a21367e3378d9e81af351c06b8da58ae601f40ff8e4c95e719bc6a380d71b222bcc2b986f090ab172c42a4d9d8b8644ba6a3cd471b4a29646ad8af701ae16bc65883711b3a2f126d3c3cb237936966c88d9b01ad0ede1db84229b4704940154da186e22f026a3c66f1b22356c57980d70cde366c6a38bc11b3a367e2d78cac9b3b3e642bf812505660f2c6884d478cde351a6cdc1ff0b1a0e3c367918f157a44cc88983f7219536461c88d909b3301ecb234d919ab6035c6c8876704c2557c69d84f51b27364c6cc85af173536662d78d9786e228c26cac5610ab228c26c9ca9106e2272a6c8c0d71b1f1d9c1308d8503fe557c57a858d00fa1cc439282770ef606926c6c7310cc136261e5882689eb1cf42bf81f7130a1d6c07f95830c2613d26c2c3372be521563d088549ab7035c6a9c7af03f20e841c7831b1aa31b3c06485c52b711a2e3458a589a6f16343784d199a460b8c18d80c90d9e0ffcadc876303092bee3f68afa975b17142ce962b2b7210f422093e281af2eb406b8ce30cde337c3f68bb515f64d725d6cd191a6e035c7cc81371a99043e0d8810e8fdb1d9c7ce832b1f322eb488a82610efe0da43f681649a6f34645e28d371a32035c38c8d4d8b4e32c269bc37114b11bae37586e90191346606b8d190cde3e6488a877f026e557c2d38cac9a3334643378d371782351e1b88a569a8b09843f6876727f234e420081910e66184c30b87f91fa2124c8ea8f4b00ea09dc49b84209a6f346469b80d69a7b28fc1b88ba89a6f557c69e85a90b4e2e2c69b8b9a9a7b557c1b885a90b4e288c5188d3787aa137439e87cf0a1234a69e381230055346606b866f0eda2bec2d485a718fa54946564c5f8e7a51148624afb84c21d9c1c881f100fa591c13b830f15ea1cc43928617218a4ccc09381d295eb01f4b23830904c234a468c4ab58246002a53ec5a90b4e317a3b7cd390cf2559206bc3891a6e09843b3876f01ae34f455a8af52abe0e4469d8afb15221af41b88327139601f4b23830f061229f468c827f0c060a7a69ecd3704c21d9caaf8d3b0b562ed41b88a4b28aa16bc46c8ca09a770cac7cc93831a2134663b386611a32577269bc76f0cde337c3378d318b562bca3b7c76f15ed34661ff86f28edf16ac67140d79a6e19bc68c876f0ee60e446988af315f61d9c30982611a721984aee8adf0d720fac2db882111c621ec29085a909aa135c56091a515a2035c0fb4d3984c253ba69bcaf71a6316ac68c4d298ece0984b23866106121b8469482789a33338c3378cdf04c2557c3b386130cc21b843718d19176a0dc4525807d2c8e34a618d80c89a331cfc3ef8d1191764452573d6350b5e2b9a310c8dd11a216cc3dd86212b71252e272894a99b71ebc47a8bd784023ea25a3c32d069608fc7af91df01fe04f2141c2830e050316062931a8d9b1b348e74b1ba30e2b2645e82028f4b160c3d248678d5a219a257c4db095d2aee2b588b0895f48cc2b584ae80b3170c02c49bb885244b24dcc4430d3126be04e81ce935709fc9b549a784be0e5a4d2cf2310763e3c2d99019034e4bd24d1c27f05b5268618789938f5e4912403c6bd28e90fbe35e83ee8de307e43788806931b1b8437180c8928b2514a7f479d84360a8a190c3211f010a16214879c83d30a1439e81e892030f04480498b84fa015a4c4c31b061203224c3cfab1211215642a879a92ff1e8426e89851ce2171c9e1497d89fe04944a6873692f319c4102434f8a120d3c27084df048a08cc015497182ee05bc699496f8baa0322188c7610baa0c424b6cd8702ee3a0a4afc43b245d119e21d846692b709cc83f82768017002c58d495980164c7a25bc00b096d254e0058ac892a3002c55d485580162152085c00b0215141e005850684a7002c12948cf8016233a3bdc00b0ef522d600588b4904f002c41348b3801622ca45fc00b117d21b6005886c8bc3002c2f04679801619e22e0c00b0b8114fe005853e929f002c4b846f180161bc22a2c00b0a89081e005820683bf002c0ef41518016054215bc00b056d253600592f09297002ca1f430180160c020f5c00b03d524ee0058fee926f002c8d3492f80162542006c00b001924b60059084924f002ca5449258016589a491c00b2b5924760058daa9227002c9c3450f8016143a487c00b209d243600590d89217002cb0b490980165802482c00b2c19240e0058e4e91ff002c5a348fd8016465a47dc00b26250826005820891f3002caef48f78016576a11bc00b046d23d6005942291e7002cac648f18016566a10ec00b043923ae0059594919b002c82e48c58016507a45dc00b2ac1206e00594b287cb002c1f247f1801649623f7c00b23e11f7600593348fab002c3ee47b38016456a3cfc00b22a51dfe00590d08ec7002c709470f80164402384c00b21010c36005830c8193002c06446cf80163c9a015c00b00551b0e0058f1e84af4b9412b82ba8d831864a8e46919e5a42bc15d445f80161e7c36786a323da1c8c39287b3276e1a64b008599064207d40e68c0b039e117c38b45bd8e7e47b22ddc2230b7d147635a8f548a2b002c74b92bd1276586a289c603049d12ae00582752c0111fe35a91ee88cf1a9c46943cf879e48c222bc5cd2b710b2e35a809d0595) (q (ReplayFast.packedGroup 6 0x366c5304cb99ba637546ce8cdd01ae382c51b892f197e331c9c6807d194e326c65c86090b6e1ac41eb82090b5649ac56b84291c0a06c4aec4e0b9baa382c2d38a509c1737546ce8dd3125e01f406b86b107ae381ea31886d04124b640ad872b06d209744668e0588423b342364dd39baa035c24ec76704c2377c953849d1fa1367606b8dd3066615cc6f88d9c9bff358c5d04dfd861e348a6fcc6b31e7537c63b486b10412058402c4d9da25a4f6c6ce4dd381ae37546f38dd3048237c46fa866f1bef2edc2d38b9c9beb2e842d38bba9be3035c5708de71be219bc1b88df39466169c5264df19baa2b841b887ed8fda29426e9c0d71bce475c6e9866f1bdf36a463985ad1945374e6ea80d723ae24be4978ca70b523192497c5a72a0d0ec69fe8ca70ad228da199c7690e761834352930b0fd6374c9ba94631bc624bc49b83b106662f6a6f3c60b1a71378e121823100551a569649463048600aa31ec6c30c7910562d98f0e881707fc0d24409a9ee102420a92c90f0653dc9858601081617fa204d2c90f0653dc98586010bfa102434a4de18c721cc428141bd8c7206f4307861118bd22fe35988be8e23233438884209bb702fc06384d29a7734ec31c440b88161a526ecd21f1efe134a31ec8272c150f9e00c83e70c7a22c6af5873b0c6a1cc439588b09bab363c06b4dd38e761834ac74d8f863a363cb224dcf8af652ea6e6cc370aba30e26e5c11b2b3132ae655855d193d2b3e9e98ace8e233b34237463d8c7a18dc1f3891c8b1f163c38843e58c7a0f441f24dc9a9be175a6e3d5eb07c2476431a8611104d36566ca9185192936de00e90569b63495401f84269b5b126c2fc4dab8b5a2b0a6d4c5a70b523182520c55d148136267bb958e897b161c4c28d890565051e5258563146103b61e588f281af0e2406b814701da0e3c18e8463230e080406484bd2ade1c544a7c3812c0d1bde5e8837114c90fc624f84990b4103b606b831d071e0e446d487ad028e03b41f8871b0d461bdc24f870b8932166a1f8cd8f01ad03b63b680d7028e36a407683f1063a0e3c1c887ad0b26363c38d86a30d5a1bdc24e849f09324f6420e83e9076216721f8c31d071e0e443d68d8f0e361a8c37b9597093223e2076cda901ae1eb46d5893d071e081c18e80ed07e21274097c587157903b63858493129e032407692a504f20d8412c819b025e092a6d5cda901ae0e3c6c783f1093a0c748e2807d2ade09e4210827b06ba0d8c846800e9b53035c18e8d8f0e29369e97a84971b3d36962d68ca09b47292409d4da18b0607fc3004d918b0e067a1f8c7ad061a0fc40644adda0f6364456e4d9f89ba0ce26ccc6c30e6d364610083990ec61c526c7c38f1a31356e39e84dd0e6d141e2c386610cc61cc430b86150812141a6a3cb950b522efa6a2c73d0d86248a020c3dd084e01042854d3b84d6108268cc4bb099e0322057c0af0e2931e663c8ca0815f55bc0574cb1a11a108263fc32b02ca03f41a640e58d5a039262fc1391b452ebe04980c8960f04944a64a49a4c61412458c77b0a11051e06b814704c2064445886d901920c346cc4147828e035a4f6c9ed13d615845cb49ed8ab2159c4f6431386261aba291c5230ab2158451d48b18dae0ffc3314147863a081c8139647008609843b3955f00fa34ec0a3824a90e721cc66a8569149121ce2ae95788cd3137462f4147804a0cd4add40f58b5e21ca06bc0d70cda19c407a8147160e15cc6d28a61175e32e491988b1079636a43344baf8ce219b437885af15f92c1e3b6814701ea035c338866d19d62c1c65c90f90b5231fa583c0d70cda19c40a385a719d52b860af857b0c5f01f41c78fa51c9a03241fe93bb0f3e2af21cec25904f1064e1e5802a828f03d41c88d4481eb035c338866d01ea051c6cd839d179a44540c98f99045e354c57e85af19721b0c6d38da8873b19b4338839c8bc71b3c2f180c8828f2b840a380d70ce21d9c130955f1a7618bc0dc80f509ea1d9c130955f1a762bd62d78ba095c30dc40a380d70ce218bc19f81b90ece03d42d784f5146d18be130876701ea035c338862f1a322a5c43ed55f1a7518be0a380d70ce203d468c82c386e227420a3c0f50722363a07ac0d70ce219b407a8ceb0b56035c336867101ea33ac57e82c3179a18bc0a342c381ae19b433880f505860e761b88a608587035c336867101ea33ac16185ab15f90b0e33686710e32051e2d38cb881eb035c33881470ece0984aaf82c30b5603d2161cd3b0a41084e1b88a36828f557c3b382611b0a01f413b88b51176591c1c88af50e66084c72283ff030a003421040f58ece035c33882612abe2b8407a8d3b028e27441b88a96828f1d9c130955f1a7619c457d8521028e1cf443e88d506d21cc433c8ed3039a14240e88399073a0f54a8582c3204d21f639a88eb07ba36da290cbbb06e229420a3c7670ce22c1c5d08baf09ae16dc290873306d2051c07045218e861d9caee866107d61ae4290887d25892c1e33883710fdb169c51b40f595c2035c33880f507222c1a07ac0d70ce21fb41c880f495f72bec668856114a12bee2b4855d14892b86130876701ae19c46c28afb15da2b841c88b0715ea1cc4399894d06d21c340a380e115ad035e3b68d4701ae36446ad8af7196243e42d88c7c99632bdc2d78cb095e715cc36780c907fa) (ReplayFast.packedGroup 6 0x1c3473a831d2c8a12ecada45378a6e2b742c784cb0f5615fc7bc458f8a6e07bc56e80d70e1a1eb445e858f1d7637ca76ec1372ac937ce7628edc95bb14dc231870d15ba471477a836f1be619b451885a714953bd606b8be69de715eca734ed194fa36966d28c7095bb53cc29bced10f56132c29b8ed109962b747798ed1290a132c06b831d168e571438a4ef38e1a035c76d8edc95a350d45684eebacaa2b4a774caa106da5122773d5972a9d3b8e1b88a249dbb035c9a7866d1dba3b861b68e149dbb035c9a7866d24f60dc45b544c18d5a130487c83d5211e38c623a8ecd2911163e35684c10b1e423a409c8131739051e71881469db701f44834ed18e1a035c8c3890700fa4d2a483c31d120e09ea765c1dd028a0d32763cf8b1d7d3b1609b8d0f069a3b061ee83cb11e13afe3b284010ada136c24a95649d77527c09581f11fc6074a75cc36d01053ac635593b8810754140418b9897cf2f9c5f485ad17ed3a46099823f045e2b6a6c6cc110b4e2ff25f3c5a90b4e2f9a634c66327b631a2386c70d08c63632215c07d08553a2615b84949cdf1cd419894e49cc7305c2b18c0282670d2c1a8813311e1363638681ef01ae2bbe72786d9863a0e5c36c825f15de57c2634c59d0e5a363256dc8f1002e0d32550caa10b5616c45f44acb98d22b6c2d68aca98d316bc2d88c68953f28042d789c0925324a45fb85ab153d2b062d785ad1581384e05f82029b4749f44ff470d8e1a035c7279187063a269c117823f1c26398c6d186c3040602fc267807b1cdd398e8c38e63168e2b22709c31d0f5a01f47d5827904be346470980c89d0f31142b08a189cdf0e5c13c832d015d398e26594852be22d1c1cb49a784e63d344d3470da38a398c7378da32891068603e876509b610040d0870d041655fc0c94aa1953a16a45504e6fa38a398c73780d71b46393c3d893e49cdf398c8e2836d0b6216ac06b8be91b470c74265907b2be21c541008da29cc7471471dc0d71c6638eca1380d71caf0db47194e4f8daa391e18e83931c8b346438a4b859c6638ec5c2836d15152e162d8836d170938ee2d785ad06da2a22719ce3317ce16c454f4e338b5e16b454e41798eca05e2573d63515ce3282714c57f03ed3716111808b1b8936c69818db09c4f16c4a304c078e8e1d246034e258b8612ba70fc3711411385e1b68bfa9c2b0dbc4f94da38dae03220dac1b51b462612709c6d70e2938465f785b11551383630583ac9c173814703c36d29f938165b78b1786e2283223dcf8b025607c40e9847b039925160758b1700e22dfa0dac1b5128937fe62f834c928b137497a85a30b8a2512618cc470b5230c26eac7430f19046608c800093eb16bc4fa4af18b5e169c57849298b5e24a2482c909120a3ea2433c7ab10cd36a606b934e918b07e40f741fb91ea07ec46244058dae10143314d9d87a24b6240bd58302791a5604a847081af0e4406b449d809201340e940f581ea50c454543e58d620f921d6c3e125b1035e06b8dd5075a1a541ed87eb037a127440b866f14a22edc2d485ab171a354c5494a5187b6367240bc0d7075a0f6c0de8dd50d2a205c54b8d5314a22e442bf85a91775205e40b85b11721205e35888171b3716ac5dd41bd848206f234ac3710d2929466f08d9b0a051a5634a8a510cde0eb46ea80d707b61fac24e8a5f1b5227346a98a250b522934b26857f237a048c6f084df1bc536a63378da91ba716c45124da98cde1ac440b85ab1499294606b8a510fd60f6c1d64a5186e229426cec57f237a37846cdc4df14cf13846f14a5181ae0eb46ea8dd30d2a297c53389d11aa6289c2d48a511ac715fc3784d538d624764091820894cf297c2d88a2714c229bc5338c618b56294252fc3db00fa161c85e84df1ec51a561d6964f01ad0eb66ea80d714be354c9858241075a2e84337869517390eb606b8d530fd64c2c1208a5f18c219bc6cd80d7075a354e52f8dd501ae36743378d531ac612745ce4d5381ae358c6ce866f14be374c2d38bb70b5e354c5494d9d94be375406b8dff18c3035c6b180d71baa297c39d8c610d623cec6fa4d9b87ae42c2630c5ad1721297e1b88a5e958f1acc9cf4a5f94be2b1c3378d9d01ae366c3f583ad18c228ca6cdca5f158e19bc6e98a331b3a035c6d48c6187ae31842d48d9b194536a63378a330cde01f406b8d9b194636a43588e0694bf2b1c52f869501ae1fac35294630cde082443683d70b5a16bc5128dcb15851a5606b83ad8d4a18343f5873b0ece098495383ad0fbe1a5252fcac70cde36746e98a5f14ca169c6cd8cee94bf2b1c3378dd31b3a035c7028a5f07ae16b46cd8a2494bf19bc06b8d9b14be1af42d685af144a2734358865525b2082421486032ace16cca194e05958e374c33780d71c1638141eb8dee9c1719bc6f94e059b3a2b1c6e9866f1bde01f433780d70d62082470285a7096616bc2eb956715d1372e0ad8cb98236043a563c37101ae32e43f586a51baa2b1c51b820907ae01f40ad8c65125e16340d181f319bb16c456b4ac799ba32e406b87eb0d4a375410483d70b5a16bc5138ac700fa16340f98dca99bb035c65c87eb1baa0f5c4974cb986e237546e98d9d197233746cd8a3699bb375466e8d9b14dd337666e8dd501ae299c2d68d9b144d299e32a83d7097e10a4766842100fa50f45334cdd9baa))) (q (ReplayFast.packedGroup 6 0x1b6c4828af78f5e2ba457ac57f056607dc26e8e550e0e0f2c2224ae98afe1ebc39f878722ea3d3435b822f047e1b0c7d74a45aaae296224ac76508021254737834c920b1b6c06b89050b56304a2a4c56d0a9124161b7890492d71cfc11c830f22ea25ac42b82c6920b1b6c63047fb84ea24122e5c6db0b9617d6a918f048b97035c36d85af097327441b78aa88417029c1b380d70986163403e86db07be01f42c694130eca10044cb820b211a12e42e594c7129a57949d4804f0bea44aa034c06923bd0f7e0ff930486cf182c16195171f620f344784253932e082c6ed8765080255fc0738253129a0d9c2498f030f463762073c23f242d029e0538a4501ae039c1ef866f29810f7e05386db01ae52fa073c0a70db6291409794d114a2039c84383df0ff529160978a45014e4e9c5288c649583182c39d85730eca10049bd957f0fe2139caba87368ff7163403e87fa948b029c09780e701ae2b043388b69148a5022560c0a70db604bc07380d716de2914a7e4aa595ea2a5a458c8b10cde4b42522c58d2371029e5528a450ce219bc053812f01ae2944afb4aa5948a19c4053812f0afe039c02080d7154a51ec2bf873d2c9a182c0408fa6948b0db406b8a45154b029c097857f01ce46e2053c0d7014e2b043378e170b5e2a92560c6db01ae4eb436d80d70b5e4d32522c6db162d084e2d689c2814f084c00893a70586029c06b8a4528d204fc1b8951f06da368c0004a4580fa04bc2c6821305861fee0ff840b1e16050a161c2430339084e06b82130ce24d3c09786db0b722b02109c12f0db6194c10982c28ceb138c2e1941a842716bc109465393ea16e63d781ff05290aa61548c9b0ace2912097c12f01ce130c2dc8675289116e6329867101ae3c5a097c4c30ca619bc07380d70ff604bc1ed85b91c751fee574812f81ae130c329867101ce04bc1ea85b9269d04be3b980d70986194c33880e726aa0dc4097830f063602941b68c0d16462fac503808b094e161c6f2412f8ce21b6c06b836d181a2fac50384a70b0e04bc03e8aaf0ff609e2512c3d7231d163e2c785630ad22802495c92b180a2fda495c5630aba2fd233ac3db21f24e9c3588f6908ea3b34210865116a9194e36d80d70ca51746671866d19d516e62c3918e82bb16e40ae45198ba2146449540e781ce19d478d86750db6035c329866f0ce23c5c5129449274e2edc2d58a92944b035c5748e2706e228943588dc706da2822512d64f14be2892574c0d7274e0db455048b195fa19b457b45b981ae16e433693c48ceb035c26184bf1709130e36d940b15d22b5c9d38f2687cf12e42e58f0e823f035c60d866d183d039e07386db01ae047c33a86b1097e130c9d391d707ae4b64611860315d247646e388b107ce027c2399195085216cc329866f1dd603ac5e8938924d53bae06b8e3b86da387a574cad70cde2b4e56985a70b5e2ba2569cca30b562b4a33ac11f0cea38ea6d5ceeb2caa36aa632cc65151616b45444c658b5e50525e6cbcd27aa2b525e6c5af0b62318a4fac9f518c919d61ed84dd0cea46f4b27933885df0bbc7814ba78ac615645d3411f81ae047c3388bcd097e3c5e78b8a910b562ed278bc36d1e2b30342d58aa2979b047c338944701ae0db4563cbeb0b622a8a08fc11f0db6035c25f86538ca63c54aac46539e2a304a08fc11f01ce1b6c35b873d1e76081208fc6db023e12fc56b411f8ca60db408f8b908ca7035c708411f8b622a5a073c0e7023d05765e68bc4823f047c0ae80d70faa05ac08f815d01ae1b6c3ea8e0a82bb047c25f815c8a0f12e4266890882d719c49a7415d8db62b0208fc11f01cf2b1c0739398823f194c06b811f1e2e19bc338815d17821d94200957f0a0d0576329811f1e2e19c433786db01ae0574afb87a321f205aa0aed0f90db6376c06b8f032bee15b40ae4f178db6194c08f90f9040905ae1888dd882bb057475f411f81ae05ac338811f1e2e2ed208fc0d71e52194c39e851d02d619c433786db1e2e337c08f935c82d7194c39e86db01ae05ac79486b51eaa3cac5e68b6f023e53f2795c66d0e7a1ad47aa80d70db616e41b6811f1c093ca636d86531bb60c3c33a879f21924ce2105c7650415194e3298f278ce22b9a329c6db15ad0576200876503024f7c3298663258e1244833815d116a492a78fc49109262df278dc4bf0b8e19d278bc5ab26aa2a4278ac5ab15db2aa41b68a9684171004105957f07920f64015815d04a52b5e5768ad70b56329a576c5a70b5e2bb2787d1911ff5172e26684010b963fec2b990ef0a9533fe35e8cfe9e17069407e81a28a0f12f475f411f8966161c48b8faf023e137c45a850699bb1cb4abf86c295a3272c2d88a228a0f1cb4413825b253e4cfc28346cb8d861b2a4bcc97928a919d62cd848d0ce92b065608ad10ce2319666e8c64958327d43388ac09e0b035c5ff867117f13c0e24986f29e030f74026850a9dfb1b0c365813b00560f2c00546cb8b0e14142c386cb104d3be6200890e9def1d243a28c189deb158c2ae8c98980b15646024cab9956158cabd4ebb8822524273ac425084e0fec1f44e47803608b4b1646db840e14da229c07b08a609e225dc4bb0db61c52386c609245914de386853701ae241c03d8df391fa391a63ccac115a1301e9968c7895bb1d14603458f940a159c5fb45378a6e) (q (ReplayFast.packedGroup 6 0x26549b88a350b5e273a4e5c74900de148ca958d952a220dbc314888b107a49b403884f714291e962b987a48f431d24037876d06ce2b9ca0587751196222c28c87a106de26544dbd37111ba293c2db8a428f4310043b287a08a33180c39995370c4d0d9e2aa87a501f1089e3af87a3044e039c7d5887d121218545b642279d960e4c7de8691067e01bc3b6836715ce24a4a058749119a1464a8787750b2624244658eed00f60c6c44584271b0e3bec1e082270c590d9e348875f0aaa03e42008366932b28ec2d789d48a331d7c20084e30a3125f655385af17f923fe58f85af14e921f647888fe82733b1430b813909c22ba410591bc8c2f1d9c130887c827324f4037849502723d348ef838d044208bc4228c5f0796133415985550f625154aa68ac518e904e6270893d0c2e1ec44be83d50a1204e4092894d132a1cbc47883fb077e10c4a634995903e01924becaa106de270c2d58a208c2f1e8c30b88b18d6e46ca30bc3d50c2d1fee3af84e10e7e0d2c1a68737047e2c1a30bc4e10a1204e4281875f0c2e207c47844e18e6a138426f80648c2f1cfc1a5834d047e25f210fcac51e81082e1ee83cb11e2145c30b822f04b6082c10f451787ba0f2c62f86c323c9127611e830f04f5094e5cf8aae821b1cdcac1810c84173cd4aea8abf0cc507ce2c683de837b45d40f7412f84be047e3439428814f1ad44b5406f825e06f4037858d0a0e1bc4053406f83e6047c337806f01ae082c5fd85a7181d082e06b81f300de145c09741f384a606f608f866f00de035c0f9820b03e6029c0de812f14a212720dec11f0cde01bc06b81f3037a082a36dc75f0f464edc1d086e906362422363c37113fd06f609780d7037a01bc28bd3a717cd0cf6502837116cd07ce283812e837b01bc08f866f01ae06f40f9820b9c3e2daa0f9c12f037a0f6ca7b80a7058608c400581231bc60fec30586c3077e354c21e873b2c3e145c0f780d7067a1cdc3af87830db6376469d8fd10cc506f60de812f80de047c337867101ae30640f9812f0b1a1b1c378820a825f01bc08f80d70ce21b6c606812f0d8f07cc129c93d0d8d07ce08f80d70ce24d3c06b811f0ce201bc3378c190db607cc1298f050b5e0f9c55142538db6094c0f947a588021d941b3d57f06cd07ce06b811f0ce201bc36d8c0d025e19c406b8c0d0b522fac1ea8d0f0ce2035c78a412f8b4e3c12037c12f00de07cc363c719014d07ce097893d00df01bc08f867101ae07cc9a7433ba14e26da0f9c12f1d8a07cc08f867100de0dbc19d46758d7a20822e8cccb0b562b7a19dca4b0b56272a0f9c12f01ae15fc19d87a5014e04ac7c581f329ad130e56f85b118d90cee36d812f00de047c33880d7269e094e7628af6825f04bc037811f0ce2094c177c2ef293901fe0f8807e85df169c9454253825e2b04097806f023e19c46d4412f85de04bc19d84c30db6035c129433b85de04bc037811f0ce2130c19d8ca114fa1334748433b8ce2169c19d44cd8c2a0fec1e484e921150d9e737834b069a08fc74442ef825e0d9c2c682ef04150d9e03786db07ce0d9a215c5730ce90f9e3d783e703f23a4469184bf0bfe0fec1e487f927cd0d9e037811f0ce20dbc51885af139504be037811f0cde19c4656812f0b4e337a097c11f00de1b6c2d7812f11610bbe0f9842a825f1b6c337867106de295c2dc83e680df0bbc26685d10a2e0d9c09781ef0c920f6ca7b93a70c161cec06b836d09ba47840918231067a1cdc03785a9240d174626693a705de3ae41b3c367099b047c33782ef0a0e04bc26686491dc1133608f866f05de141c1b68df685df1b6c28380a70ba20bbc00893a701ae1fec2c681f300fa1b1c08d8209132a1334a6a92668ff7141c0538a51093a174628380a71a6e141c08f866f1dc1047e36d811f0ff61744579812f0e32035c4b2c96518252bce36d80d70ba21fec6098af31d8a2592591cc13162f16ac55449658b4e2ffa2e8caf3023e1c6436d87fb162e2c8c57987fb023e1b6c06b85d104a72594198812900fa07c412981070335174676285d10b4e4e52591c11f15e6141c32487fb0db62c5e1b68df495fb169c5d04af38ff6047c053893d09850bfe2bd807d231e2af477982ff11ff23fc0128064930f1e8c4c34ac19a6e029a3fdc7fb023e29163d781ff07420b8c7d58af2944b163425f8a248d8f01f40f986c6920b32fc59f807118811fee06b811f0beb16340ff81d980fa4c1208fc6db01ae076408f8e0483b31b6c703811f83b23b1436d8b17023e17d23d0d287298d047e08f80d70db61fb41b785a71825047e58b86db023e17d2348c7a10ff5047e36d80d7023e2bf4482811f8db6035c58b81d91582047c52c86911489047e56086db03b22c5c06b836f023e306c348c73f0f5e348c3fd869120652b0636d8ac106de16b45134ac18db6035c2d68bee87cf348c18786b723690bbe0bc94f915820f9c1774b178a0e1b6c06b890515fb3c3450649058db6035c1b7837116dd141e120850706950f9e1f3911e8a0f1ccc19783310fe2545a24ed3a703f2348c24e92c9033a0b040e981cf01fe050224ed385093a0afe15f8e9c8973141cafe42fb8ae621520ecc0a7097207640dec3db0379076625c80a7239a3ec40ec82fb06621fc22e5c1671cb61384282449589b615b424a44b98db6035c25c80a70b96) (ReplayFast.packedGroup 6 0x229c7918c7b0ff62bcc6f7404fa22a0c241a58331009e3b14099811f18bd196e67b85a71989047e18d83090e5e492439a83fb2c92047c2c98423084a0f24249921e823f1bac4c6811e809f0d2c397924906360c241a5911518be013c48486eb07fe5922027c277222a0c2462f8f4d06960cbc187829d0e661b8465a8593009e108c21383ff0cb6487c8f58cbf80ca00f265ad1150612317c1a5832f06621ccc39a8a431d820fec2109649077e3c0c2498439243d1b8688a830918be3d341a583310e661cbc39a83510272100402793df0842047c370852b243d328610f820528b24804a274c7f858a0b34354965e848b1a9c0024233826608cc1228ada8b7b16f40f74c7599ca23746734c6d8c321ada631c01d0e661cbc39a8d2d0aa6166421b94ec98c3353467145fb8b9217ea5ebc46d08de1e0c35a86a717ae406a62fc34b04ee0cbc1334c379ea60e843d18b9e88a334ac6b58d7d1aea1144405494b8c26252a619c6a30e35252e6eb894b005530b688a8e4a985304a4979410783e204a40834c1f97f20bc4331496d9d6605cc741418992da06240bd8d48983310f40644c13a00a406a608c8f11bfd3036136930c980b10e443e4183830635843218d668d3710fc0644005800a1a6a601c2eb05392ffe044869a91fb1ea41d04645840223f20c1c6451aed053e0a7818297fb2c0c2d78cc0865b1cfc19689528f433a0c76b83590f412fe630a866327420efa083c34d020e066a5fac48304f12b2656483a097af1adca3f846e8f4b1ebc5eb46ff948e29c43d284b18d7a12c2129c2531e323bec37f8f1297a309fc5a04ba78bae2e7e063839696db0d2c1a6804d1e892ce620087651cde153c1a5834d09ce3452590ccb712d2330a58fccf10b4e32fa027c04f06a12c06a1c8a7895ef12fc8434adf953616bc5d2484d992a16bc56f448589ba25ac1d785a2874f458ca9a83a7090a2132579d32b082a4672567cb1f0b4e2c82559d36f16c51fee3fd85ad0b4e31d24d3c111134d091e55983e12c46091c0054abf8b5a2cc255ccb0f0b4e2c4a53fc5a9185929be5d38b970aba2e624d6cb770b4e2de24d3c3c123c1107e766841e83bf08cc0ef4721a9321c824b5c4dd2b5e4bd24b0c5ab0b5e28ba48ec9eb0ac627ba1e8c6b107a256ca482cd0f07a608da3bcc60f03661de2481c1350246247242bc011047a1acc4b082c690ab16ac6084839824622d23fdcc630b5232920abc9ad02ae28da3edc72f1cde0fe447842138b5e084a17dc76105f501a6196806886431ab419047d78ec221523d2c74710711b5e3d78da08c1f009c3ed435f8c1e3672083c35f020d170619b85c0808b0cac68e4009808a0022329c4dd2cc5185e2bb8902846f08dc09945ef959e158c2ae8acc809f013c87e41679cb6583c0b345d58d6218da053c0a70ab2159c50b40a7942a158461b406580ca08e47a680a6892b1ad404a938088930efc3968664880b367c22281451b4d029e03282390e7e25ac1c1834b061e029c3c18857249e072c1d043e7860609ca0fdc73503ba39c20c6c75f15e504e63b2840109b615b4a7240658a0e019409c8767065609841b48f99071e0c748c39647031a03a420291088273019409c80e7063a461c43e802915de07ec1c586d70e2a254421e879f0b3904e6032831d230e04e44d3822f0db20cb43eb8b4709ba02bc105c517237902be10180e901e202bc13c41398daa3ccc1c9879f0e29019609c806504163e7449e865315ad082e0328139127a039c43e820b0d221ebc4c98fab06122afca8c80c913ea13a4b15420b80ca24f409c8ad70252082c154c07d00fd082e032893d0272112456b41ad8baa261a032c617027201bc3fd8c2900ca12541548775119620f40d68b4707ce082a0d6c1ad0b4e16bc58383e714fd125603281390ff61e9456b85ef1d21082e0f78ad6835b24145ff406582721cfc270806523be3d3409b8125117606b459c8f3a835b13341024065892a138409c87fb185201bc10587751196232441e8ab915ee049409b8a7f0b6206b453780651c2129be1b789a514dd06b66198065903e06b40324af789c20d341a88331236a2bdc45d4ab9960e16ac7628a7f95722c04554807114fd2ce666d962b0d6d082e2aa8afb0416140a583cb4d19e2304c0388c4a8ff704e434887fb0fda0dbc4b247fb8f460e3439f84e10ff60cbc1988a430f0e1adcabb8137103d2bdeabb86b695e725346cc4ae9aa7633d2560ccb50b4e339a55fd03313252abe3dc890894eb2fe42d38c0c949f2ce45a44a4398be22ec1a849cb94ea16ac59041ad865e317c0d688f08273185c09c47a19dda42dc76b436786561d9c1308c7f06d1089e2aa860101f104e609c822707ce3a4430a83fb0f4217bc1b389b780fa04a403f436780de1db41b384cd17ce31ec1b789b68bdf0fec30a80270eca17bc9ef84e5298e127ca1447a18ebe197c1c987f90dd203240fa86da844f04e439f8227065a2d1c03484cd0d6e3ceca0542278272089c3d080e710fa18541fd85ef01ce21f44e5858d139f207ca0549cb81ce21f403e842307be21161e4940a8bdf1d942f789968f4304e4113806f0eda1e8449487a5108a14a43ba88c9139625f4b1c954d0c0e08841a58351064643f4390807509e209ec60182f32401272e5fc85af15451e8609c822700de1e843d289cb06de)))) (q (q (ReplayFast.packedGroup 6 0xf2440585a9286d047e2148437286e047c2d4947519010d6611f822f056e04dc00b83490e7e15e41ac90930b3a07248948531074241243c184732a010d6621b9500823f0d64646406382ce04840b1804f047e08bc15b801707f204dc09781330482088403195b70a9616cc08f83b102a6163c2a8888906de3c8c9cb8a3b0ac6295208fc5cf077201bc2d9876d07f2561c465888b023e34b41e083c90c5a31d446e944a823f10dc037811e8773110c26490930f0644a41d040638eda08fc11c822f056e04dc090801706920904110873f0aaa018c03783b9212616740e491290b6614c41d0895320921e0c239851887731554037958711a21eec465883d184610dc1dc8449099a1fec35d8cfe899b1c0c7da8c83094e339a224c88b00de553464285ad16410ee60378b0718c216a4aa68c8a80c708fc117873f00c614c405e42eb8b4e33b216bc6990d3e0bac1cb4181883209e2097c04f02ce1dfc0908ec5069208bc11f873f24a225341fd812f0b260b5c1dc818085af1cfc027823f045e0d240b381210efe0fec09784cd05ae2e9cae2839705da31a21ded4db0b3d0b5e5d380bc83030fec824964b0cc904be15b890f0eca252c097818082cf04cc0278349045e090411f873f0892059c09e810301fe0ef416b876b12a619747bb83870d2e168a019c033119a304c23742d7809e08bc3d488fd15922fd47a982d7070d0ef6027823f02ce04f407f844902660d2412082390e7e49442c9865d1ebe03fc1c382e90206184c8df9583211a0ef232ecc370bae46521dec65d00f60ef406486ff87fe107232ec2790cba108a1dec07b131a3aea129c41d2246094a0b3c04f045e13840928a430796140c0b38125009e08bc52183cb09c211241a48241047e16143b586ff1ab60ef42ce933917ae516237fc44902ce16143b58555024a013c1178a43079613841a48241047e1cfc6ad8063077a01bc2ce85b326722f5c28c4167824a013c1178a4324a2059c266945882cf013c092822f1486059c1fd84e1079608fc4a683bf0482019421c897882cf0494027822f14860fec27083cb047e25341df92510892059c12082390e7e2b6422184cd183e1adc13588110842053c2518a690dfe29b256cc125009e08bc52183fb09c20f2c11f894d077e110c0324a8f94c632ec2b28cec92b72a3c5384913961216bc664468d88824502224c1c3009e112411f813d01fe08e45a3822f056e46fc346425f84be322228cc2412b0e2374465888b0a32512c63a46d599ca16ac57c41c3809e08bc0e14449809e08fc11782b702660d2412082210e7e2b243d481c3027a2db401380ff08922ce42d19195085216cca05852b0c3a560c3a086d50dc301bc01e46d58daa00f41d8858f02a61544444836f1e4622849cb925d14d51b5601e869b95ce5534990468d809e08bc0e1940a8c830ec45364551828e47cc0a9444982662b24027822f038608e42a88bf50892502a2a8c13315921ea4027822f038608fc39f8349129632fa224c78316aa106c20c84748387049452183cb294904ce0278349045e1cfc1378309063609a409981210efe40cc064826507ee11247a48423084a24dc00681c288933b14a9e859287731cb4a9943a383761ada132cc1911f106ee1e488cd084104ce02783a3037604cc45d80ff02060c6c184826507fe03221d1c1bb06360c241fe80c884bf16c457f41bb809e04cc120822f047e3044184826f0376108c21288cd07d106ee02781331176040c117823f182209bc120823904be0e8c5d3870f168e06ec658425f84be14c41d1c04f0266465445d425f809e08e409988bb045e08fc60880ff06921cfc8198b47070e244c34690fe8267013c1378349047e1cfc013813d09c20f2c0998f4908460fe412f4133809e08fc013813d0ada1614184831b04d213841e5873f069209bc12f842102661dac12082390e6e43fc4668c6c84bf0fec1dc95848267009c4a6866317f21124249843909a5013e39f91151e9a0d441a5872f0e660cbc027808f02660c7413984830db21b5456c4155879210c41df413382661cfc1a8834b0e5e1ccc1979115009e023c03d827309061cd412f83fb2c9203240aa849f0b3904ce39f835106961cbc399832f009e023c03d87350266242421e85d30b390d662d68cc0853b3a0c3d081731d6504ce3708ec50696013c39f83510e5e1ccc1979115011e04cc7a68309061e0a7413683a324921cd419f85510dda1a6c0b3859301f2190403785a51db23a141ac8cb48c833b5c78c8e831d861e8432081731e0e3acc7668cca8d370d2c027873f06a21cbc399832f222a023c184826d00ea1cd41fc87db08320efc21e895a8aa31b84762834b009e1cfc1a8872f0e660cbc88a808f02663d34184830f053a01d403d9249000a1a9c34d859318be1a845cf8550999744a42d14cb5980232862d38c1498bf3b341d7843f181b134c20e469b8e661cd41fc87db0d3610641df46e19e9a0d2c1a8804f00ea01ec87e86e1121207746d346e1809e01d41a5835121fa3b0439a850306961cbc924804f00ea0d4487e8ec10e7e1ccc197808f1e9a1cd420983bf08861b84037881f28b11b861a5804f0e7e0d443978733065e023c7a6924905e601d487e8ec10aaa1cd420983bf0886207c650413387f63032027c04f063a09ea027c04f04f5047eac388cb1192) (q (ReplayFast.packedGroup 6 0x1941c48ecb014e01143b191771f31029e0318055063a132c38a82f1014e30b2032c055063a018c265871505e230b411787af18661abc231839703ba2d1a02ac0630e7e01548e683831f320d441a691df047e23c40578065103e4c62032c05500c60d4411f8f9923be0d3405788f106621cd4221963a80ab018c3d287af00aa01940fc838f01921b3c2e285fe80cb015403187a504a60114081838f019258ac02a8253008a018c3d78193071e1b3c3d280c90482423414c819304420904129806300ca015214ccdad0839094e0318193014f08bc0ee40658ae60d9c14e40558326090411c822f00c61e9439f80551a46005c184826f00ca02bc47a8f3b07ee0e8a032cd23061207e411f87a50f5e246c05782bf11ea073c367843f070a17fc18b82a280ab018c0c9822f03ba0d2411f8241047208843d287af027a03fc14c826f074201545a38387071623d448d86cf211a019420e83ff0539019620985f1236a1a3c34484a080ab018c0c9822f03ba09043d7823f027a040c013873f00aa0fa4907833880ab018c0c9822f03ba09043d3823f027a03fc39f805500ca3ddcac18ebd0ed5019602a8063032608bc0ee82410442246c14e405580c61ebc0c9829904de0e843d28b9f125a08e41178f6d03ba1e9c135823f027a040c07f8c130e7e3aec331937b08260154032859f0b66048405382530a520bdc4898f850f1e238441e83b7198201c462143b78ab616bc57140a7998a16bc5824055882618fc08180ff0cf6246c02a859f0b660edc29487e1014e148c194837b20523e7a1dbce9b1b723a644578e94876b274c1d7c5b114510a660c9824100c608bc0ee834904720ebc5a3891b047e04f407f838705321b3c84687a511ea10841ff822105390ebe0c9823f00c608bc0ee813d01fe08e41a490331eda4ba41acc2ed04f10a7663c820b93ea36ac4b48aca83bb145c27091bc8327018c39f834b222a3d3439a872f0e660cbc10580af102e01d413d91151e9a40ca090c9d3019716bc51c40afa066348a031c33f009e08bc11c823f00c63e641a691df0e5e1ccc4788331249202bc8e287ad063a461c58d81f51eda2e7c76281630db20e5c4968907090634bc38a84170836104463180f9019614dca8040cb8f422adc70d40af80c60d343979249009e3e6411f88f10e6a477c11780af173e2e9c065848302423b142c9898904f201ec0c983b50b39064e2ce83af086e3032090c063069a07748ef8f99015e2e9c39a859e81972e7c399872f07f65924a6386e3072d02be031834d0662013c11c8f99047e23c48ef8241045e1f6c1fc80af019640cc0b1818118c502be39792490ada0fe40578f6d173e032c98690d505fa1b82057c72f249215b42aa83f904423db45cf80cb261a435417e80ae81970bb41cb40af807a308c34d406380c602bc3d6831d230e0e241c791290196346406483f10e29032e267807b1866591c77340af80c60e2405781370242018c95780cb06ce164c0c980d71a220e3c1b995008327018c95780af026e032c2c9812103261cac1ac4193809e018c057812101960d9c0c98239045e3db40278241047202bc0318367255e04dc2c9838f024234441b986b702ca03e41a4823f045e1cfc19f895310220d8c14e43738792233420e8ecd07ee2ebc2374193847208bc7b6823f1a220bf486f80bc819702bc0908063009e0d2411f822f0e7e1da41c780cb1a220adc18083f92092070c3e4841c8197013c03180af02420e3c3b48137255e0d2439f80cb01ae34441fc928d11f201ec0dd95008197013c117823f00c602bc090838f025e08e43b4850d06a60d24120873f067e064c1b4826b076e1cc404493f10c3a41241fc84210aa606ec4ab84910f3e134c0a780cb08a20dcc82343b78e7e042a0c9c73f0a6614e404493f1227d04be2008d3904c2198c30a86131e961bca092c61917fe3d2c37a40af80c604941c4804501fe040c05783bc824b04941c48062824b04bc0928063015e013c11f822f06b21cb40c9850286b3013c1a4816506d209ac0e1c22f0e7e344449b83b682cf10e4886412f89fe02bc76583bc815f013c12080630ed20d240e18b6d06d20984022873f1b1214aca054063809e0d2411c822f0e7e018c3d6831d230e04bc05780170b7a22f40e28b9f0db224b4483871508363d243b583bb2bb102be0319187063a013c1a4823f045e1cfc057872d0e621b0c40b412f80c6461c7e9831d0f5a47140278239069208fc120822f04421cfc15b8f95015e005c09081370b7a22f41fc8b9f0db247b449689070e2a106ca72854b0e8216cc0b3812e85af159c52a416782ce256c731836f01ee16a452a41678f1e238444582d72a02059c53e42d78f1e238444595011b4a059e3fd8537246104be63d95010a6e2372057c2031c2602bc2294063809e08fc117816700c604bc4a8953282671a3c1c3412f80c6013c1178167002e04bc0998349047e1cfc4a883bd225223f45d3876b07761672151c6190d41047e30c82d680c7013c11c822f02ce005c11f82b700c607bc22194b880c7013c11f8239045e0adc0b3801707f204dc090812f02660904110816300c60d647a495b729ca152c3a085b30b9e0ee432d86ed0b4a0a8c08f8a8f12b61e2c470888b23e6339452d85651965047e1fc850d1e123bbc62c878b11c2229c08f8d2d1e22) (ReplayFast.packedGroup 6 0x25481f8ff487bf159c50c43b7876e3a1a1ddc6cf0c010ee621d91bf0b421cc43c8824e876f15a42ae8a1687470e8c604875118410e8e3a9875519ad0e166678ca487070e0c2b4855d13bd0e0e4f0856116890dce3f5806e86cf2c0c1b2c5ab19e50d4610e8470869b2a042d58b4e8697254421b85a30b3a072499c847086931aec66c4145867253fc0a2859e865f0f6c6f0432d8d3e1a64373920a86570f048de42ff8e5a479217ec3dd23c10bde1e4961a856f00ac15b80fd0a990aae0988f9880d3254403440bf811202fc01542a3811226e4015429d8c06018a14ccc671f664f22129c6050c9909164c6866084832bc443b423f883e11b211ccdcd0ab2158c622422f8ada218a061c57f12fd02e62e380b9018508a62d38c4683f7312c2d38c4083e716b461c41dd887657b429f41c384fa069c1f141bd93a616ac52941bba50e10ec26441ad9b561afc4fa41998b661ae462e417187f205c20cbca2b0b5a28ea0c9c61323d60b9c330418d8d4e024c21d8470830f29a453686bd14e105cea0692a50149059e30988c124161a7a0aac18712d904be0978eb4827b06cc27484430b4504be0b98e8a824b31ec6f786c50ff5047e03c85a705564e3c08f8ae8820f33045e88c4280f301e49c6939081cf186405fc22902cd029e7818420813f02fc06086f4811f00fc0cc81d280f3331c9be8cc280d3110c1df40638d4e44346018698808b19ac53640338b4e2712014c0450722011401987a5009e00a402ac07d0c2e07ca027c39312121b3c22b4029808a00cc014804f047e22ec478834d020603fc738404f805201141c680330f4a1a443d1873f06a20d2c3978733065e2424047848707263c7c2e683990bfd00a602280330052009c00e81dd027a07ec1a64033809e01f401981f1085e041a019c04f008a0e3405380e710fa141c3d18fab00fa01540318239013e01a41e480790e5e0d3448480c7006501e648483931e3e10c4237406980fa01143d18fab0a0e039c43e8063047222c2031c0450f461cfc1a5827b0e6a1ccc187890907ee0554a64404f808a3d84027822f048208fc1c680630e5e1d7c3b0834d00d200ac6088adb01fe164c092807917ea0c2418d950f019101e684690bc80d3018c02287610ebe1e8c7b080691d8a1ee42c98df300f20e4c1b9411d89762422034c04500c61d7c027823900aa0e34120873f024a241c3d18787103e1ada019c4310065018e02287a3009e0154117838d047e09047b0873f0726018c034802b18222b6c4788593024a0d3440b81031eee0474466842507fe036c484831b04f104768468e75084634642478dd880d3018c02283930f46013c11c822f071a3d8439f802700d23b143dc859312120fdc78f841d079224dc7f1834903a60e6425d8079808a1e8c027823900aa0904458406980c601141c9804f071a3d8409280690b2601e41e488cd084d01e6a058069808a013c02a838d024a0f2c8f08027008a0e4c11f8241047208bc3d1873f069206341dd890700665322031c045009e0154117823f04823d8439f80630056304456d88f109ce4f3c65f8f7680c7011401383f909ca058c48c4055808a1e8c02a80e71f5621f430c80291212018c372843f00f1015602287a3009e08bc11c80551d221ee4031c38d12123db40344055809e08fc1208055008a1e8c7b0873f071a018c397875f069a04742c9813d004e049485e90af07d1049603d826f186e242208ec04f008a08fc08e872f069a0e341178c110886367a08ec04f047208bc02287a3071a3db40318e910f722424034c6e5087e0a8a031c045009e0e347658239045e3db41f1940b009e08bc11f873f182213841e586190e6e0d242844055808a01543b08393071a06b44c386e516f90156022804f00c60e34765822f04723db41f1805480c708e40228761071a08bc7b68e91004e0fe427281630aa61e6417e4055809e0114117823f28161cfc2b68c110fb61b02022c055008a1634031807d03fe068c1b28993061230b420583491e16070a031c04500aa264c184858d00fa039c1ef86cf05fd0156022893d00aa018c0de917501ce01a47a691df281610dc1c5803280ab011402a8f9d127a039c4e7887c80ab0114073887d00fa0474614881f00a9047e35f8ce8823b0114073887d127a15ec4db89ce80c7018c1c4811d1e92018c02280690c32009c01480e700fa047c196876b07f6109499c80bc80670f24019411f80c6011403486192a3224f41fc8443108a34b208ec063008a01a430c80292a3224f4073807d0af616441c5811d07f606eca05411d8ed60cb2031c73f00c601963d691ec80c701140328f99023a445411780e70056049408f8065222a45b4022807d025e018c173827880c701140328619127a3e74031412f8c32557c03e8309063648341228c5f01920a8c1fb84930849049602280651f32047488a822f01ce00ac02280651f32065c88a822f22da557c30c812507421e0c094cf6d071e0012092c61900ca557c022893d222a3e74184920d048a502a08fc04500ca3e6408e9115045e0cac7ce916d01ce1cfc1c781b71eda04bc085840d02490196022807d00ca07c4094919b00fd029e03e8aef120d0196022893d00ca1a9ca054065808a24f4073887d023e3014a05406382ce502a02ac93d2815011603187a500aa118c18e84cb0e2a))) (q (ReplayFast.packedGroup 6 0x232c41e869f0f620814360830f043e4dc456292e30d5210c4163827d21b5087e187804f040a4dc410f86a90d1e0b1c14884bc8d83222c36085ab0d5e29da360c88b16621abe1f689a71d911a7e344804f0f620c74027924b0d371a3c2d5837113851a3e1b88a208d1300a402794488d0f0c3c35493ee8c7300a431c44cf8af6133a32ec26109e9194e4b98ba48c970c749254639976a185e2d48b8a8c2b1db41b683712cc11546a05804f8aa20e4402785510be307fc1c4807d0b1a068c83284f580fa09da027c551222a1ebc027838909ea0dc41098577880a2bd227ac7af0c2a3192027c5510722013c1b884f513aa16c451544f5809e0dc40038ad1009e0dc432986390be2154488a85110446185c2bb876709e9185e30b85b1143e2604513461793a226044e34511937a16c44ed417ba72e1444325404f8aa244540278b950b622a6a027c551222a173c0038551222a035c31c94470ca61cf43d7804f09ba15842bf91e5036a292430b81590c2605ea329c551222a19266328371042518e60038551222a0adc63c8551222a0adc2f8857318ca18e456589f50b7a36ac322c22312d118e681384011a72064418486130d0e4ea230ec6031a71084e10989a88be315441c885f08c2f49a42b288cb056618144458dba87031cf418e940107022baa2f8c551071215e418e87af09965004ab78c33129e56d215bc57f0f5e1da455d846923320f2c09d802501fa0adc45985c90bc515e618e90268acb2e342d88a9282d705ac70544cf80fa466c267923a8aa31ebc2a8856503fe160c03e8e252609159601485f10aca0db42bc4615880a15fc0da45f1805215942e7c9e90b6226fa2decb010b5a4faa2c8c5550fae14a20dac1b515e915e64ff85b1138115de6e989cc8acb0dbc1b88a850b622d82294c76d13da0db4294455b86de0dc42b38b628aa72664500455180522e1203bc077063609ea29cc645230d12e635284b889bf1cf485743218f5a0c8200fc4df003d14de5e18bca8a571dbc76344b9818e23ba243c33510d900261e58008836b13740da4451a7ee4eda1d8c3b11721112613f8b7880bf1554014897f00bd10761e0800a88132eb406444058e7a558a1d8c5ad17410b5692a93e123c107a63d681e884c729cc2d88b0c833b1ebc2bb932e82f71374491410d8b8a11042cd404f970e16c454640378222495a003c04f261600dc003860b29ee06743b3935b02f607bc7de8263079a1cec475810d0fe10b060f883a082f71d9ca7881f909721022003c037000e0f6c048863882a713748f091290779024639889030a11001e985804f000e1acc29585de800f024401b930b009e11241c78391101a001c179831b1aa214e40a983b102f61c1445b8f2326c231ea003c04f0722203498583891f7a024401b84490eda09ec691803f000e0d14156c92f18f606b69d28dee812300dc985804f089234dc1c881ad24960bcc29c8555012106b6a798037809e0e249858029006e0f6c20280370b0e0cba0bdc0790d7e1aec2284037806e502a0a1c143034900de0d68555065e4c2c0d68555009e0e444068389089200dc305876708124d6c6d8839903fe3ef40038de72a5500de02781ad071e1ebc01b83990aaa0eea048c39900fa068c1b08276806f4c2c02783890f5e00dc35982c71fea18441608090806f00a4027930b035a15541c88993027e203437683890892187c7de82731b62001c83289d71bf638740008e091c02383c0bd82d5006e1ffc40089e4835b121c0d6804f07220c740d6930b08920bcc29b41ad8e7637e40278391083a4c2c156858d009e0e247de9027261600a409f84490dda09ec5aa800713ae06b470e42ad8f5e191c98580290892264c1398db11ed60ab2283c4dd0a0d11ce26e84731ab515360fc92668a7324bc3fd920118f514de5e689f524022b2a156c13f1dda3b0c6f68e1b055a275a298c5a31d02167a202c40523c1098e19a82628a570e3c1c493b08a330e247fa41ad835a2b2a28bc3610335141e32983bc89cb49a493a86f689c307c472644bb974a2e845cb950d17310b0616687c10741013e027808f861e215a027c4bb0052013c16084e109ca0dc428385a909ba023c4ff450788f62812272cb610b522d9a270c04f17ce0b0625d930b009e00a4224836d058213943a48775119620f41b680eb06de07bc27085a909ba023c4f444e186da2c4c0388b78858300a475c804f8a0e12ec27082c1015e1e9402745078e763ee2168c7a322e5023e0958f8b231a023c03f42c183de07e40d981cf05a20b0469144e7967a169c5a544e5ac9e1924a5e44e18e763cea269c6ab0e7646aa267cf0b2cb513363d792ed0c0208040f5440582b2101202fc55500be1f5c0ff89ec8977133425d8e56899b12ec0148c648977121c0148ee889431774381449186da2de2247c36d17dd121e1ed857f1bc1120ea468bbe88eb1db49778b7288e735a41de44578d7e2b0a229c43b049e132404f849312e90b5e2b182d688a3159c5354449a61601ba218d625110510be5a685a7167d108e4668474883f2334212438387063ada20ec6ab2169105e36f8910882310d4064440d88de10cc06442f7886e0bda1f8ce1922410d3e37386e50191077e09b834f07ba0f2c0ef802a86ff0ca41bf42bf8b52169c597404980920afa1f4c5692b850f8e35a890b101e) (q (ReplayFast.packedGroup 6 0xf8c48444ab8c5208bc1b680b901d614e4255803689e31e4401b44ab8c0e1d243ba963911962a943ed88a70b8e101c3e684ab09e22c3c15c8b9c8a7308bc1b680370c5214e407a40b9845e0db407a8629017200da314c22f06da0a0c56f422f845e0e34314433d8d4e0d3cb01422f867a00dc46c822e8c531dac1418c170b562ab219ec76b125108be3b58037067a08bc2b486290b1d08be14184750ed600dc494873d0a3a00dc494833d050611d449a901d045e55342d589cb04462a12117c22f0ee51dae14180370ed616e41c684748ee71d1c5b28371140514e635684c50a7250922c8c5b90b2211d23b5c0370ed61dcc36bc5830dae4f443834773806e1374b15828308ea171c3e689088ed71c6c54f8371150a16bc5b1471b8b7200da314c55d21f2280a1f7c92906da1f0215ec92d0fde47aa141c0370c521fc43148029006e1e2415e86f307de0db4075947709ba1abc1bb82831b362a5a1f7c037057a18a426e86af0f121bcca3b83770fe2187c01487430ed60fbcaa68283162e574a357c7a52c5623d2141d26911a21eec46588a70e86553435e920105060b6a314c0290d5e1c6c01b82bd091e00a43a187af0ee60db4075877f0f2218a44ae86bd114e07fca3a89bb0a511e462dc8e0a8eff4dc45524773806e0af438d848f00521dcc2aa87a10f211dce01480370ee625f435a89a12c6e382a38dc0370f120af4247802900d61abe3eb892880d71a9c79d806b0f4a1c94229898d049d123e35687ad063a0e2c25b871a857b180401b80290d5e0af41b6836f0efe123c01b86af057a0db41b7877f0f121b1c01b86af057a0db41b7877f0f8300a407a477f80521ebc4d086810def27ac2d789be857b1abc3008037057a1bdc49487f107df00dc35a926911a21dac1f78b228def00dc30086af057a1e243638928857b00a43c487af13420af43408e0b0f824dc44be46af8052180401b877f0d5e0db437b848f81d61f5c26e80b7067210a43f8848e8def00dc21d86f70faf0db407a46af805200dc3eb89290d5e1fc62aa81f68d5f180493488cb0d5e272a3ebc03708761bdc494477f8052180401b87af0fae0db43bf85950fe1123e93488cb1192229c403848e8fe31ffc2aa87a10fe11ffe0759269119620f49b889448fe316e44f647db950e16bc5bb47d78052180401b877f0f8249a446587730d5e2c949b88b268d5f229c44586af16de03ac4d18b5e8ee749a4465874312fa23fcaa6877304462d8a3e0c5550f4207dc3c847a18b864eca3bfc03708761bdc01b916b00521dfc3c8c5b90a511dfe0cc80368ee7222c2d78a850edf3b2427d83ec8ed72154553472f941603aa0f5c7ad03d506667da819911b91bde383829d0aaa4fca379c1f70afe1b1a373c0e50dcb1eac0f544c18f5a235c2604601a38a00da2cac4bf07aa45fc2bf91bd16b618042ca8fb708dd0a1614291628893112458946e3950e09fc53946958aba43e45d9406b8d6a3cec392806a857b1ad479d87250f5e3cbc8df916100ad07ae35a843b215e1c9412786d303d612dc34a429d89ba10ec15e963b0782009414e862481cb10ec07246e1861e492a190c4c50d5a0c84976897508660c32035c29300d6203c47a46c788761a9c87c83d51b92166a247c9a516fd00de01480368863267c4388888806f1b841b68aa1006e19c437086c7091e19b4037836d08622fb201bc6e10d8e1b8c1b680370d222fca01bc36d02ba268458e8743006e23845c288090b661e3a01bc3ed006e2e12371c6e30dc21b1c027822102ba0db45f68bef133e2224791936100aa2fca371c6e10d8e52140ae46e1a8921b1c5b0836f13d21f5463244cf88622dac76d8e14834307fc2fa81a1099d1b1e2d886c68dbf18fc4cf8889111e3c8c46892690ab6247476d936107611b665b5836f134227ca0ecc1ff0b060762363c6c706da0dc45c289c10faa2a82363ca8506de26fc36385ad15151b3678592fe8d8f1f54a24469f84b23e8a34dc61312451a3e3098d388d131a8c91c468780524d3a326c371144515c61b689fc8aa316a40ae421fa91653320aec36d0d8d01de338815c809f01dc027868906da0e4455040a593e215a45da4077809e001ca2a80770ee60294027944e840b221c5df40a5843e0c3c92580a500ee15c42ae85690d12087c187855106da409c75f8a02814b01dc2b88743009e1a7c05282048ae3087c187924b0ae21a24027821f061e409ca4545718d12013c10f830f0e861a7c03b85550aa2115c03e8271049a1ec463b8c730c0a1afc3268897111630fc1e082b289eb0c3c343827b04e645141628b5d1e39115e3d8868e843f1a2434f804f00ee0db410f80a50ae2115c27a82611541115e3a18205840a58cc2d584568ae3013c34d421f8d121a7c03b85550aa20db402780a518ee2cc43478be90446087c63589810cba31ca10fc38f234215c40af849b1f4a03220b9c61329e9029602787b080ef087c336867101ae01bc03b80a5091e01bc32586a30d9a3b8a052c029172210c45c64077843e19b433880d700de1544003868702e60db430a864b00ee2aa459380a50b0e371230ac0d700de00a40b5861508631a8c366417380de035c2a88029000e05cc0b594d109ea096c25e41738d0e00a43d6831d0d461b34619827304f605cc58a8f1d0836374210fc04f289e1a242a8804f24d2) (ReplayFast.packedGroup 6 0x73677a8384817b559c05e416b85ae538a03bc0370c3e01dc336806f02d653cc30a84ce82d700dc03b86710c3e05ac69b87191bea19c41b68964838f0274353830f26ae496c146815d07aa586c28a84391071057604e86a726ae163c9c24077806e01dc6fe81c7043e01dc0e3830f006e027492d845d041e088411d81cd08ea0574154855505cf007c47942a98e861dd4aa688cb0e5e222c31683c124c905760e3803700ee073423a8743061e1174110853902ba55342c7872e839b0c3c22e925b041e1e8c1c683a10b1e3fd20e3c03703e207340958f8b038e3e320e6c2e7039a01dc01b81f122fa0bc41d88653267a0cf42aa859100fa0aa43708f0b0346049c11088b5045a56fc36f8ee507f2204c07593b50c26265c2d994f509461ae47b2433d87624dc47da88dd274a03ac35c833d0b5a16a45cc433d97122e342db861329ea2e1a178c1cd03410b9e01b80770f4618a20e6c077006e02ce0f880b302bb02740e7830f09e102ce0f887a31e5e0e8436e890a80ef00dc19e86f10afe02cc0e6833d05ce00dc69182e30f4a0dc40ae85ad00ee154a10fc2f1043d0cf60e6821f01660bc62a885a913d20dbc5b042e795660dbc2a9829b8b5a27a20e6c0371a6e00dc059847b0166020c0d0c36d17cd02ce01b80b328ee06843d786f10faa137c2aa8e0b0e5e4dc41748474838f45946c841a18342071c37980b2838f06840e384751c1602cc01b876d03de1cbc30393710aaa43e405583b7070652f408885ba838f02cca928036834300dc3d180b30f721b8c48441418f2e1e6424d865e817f1b6416840b3806e02cc0d0803701661bc42aa8d2305e60bc405f8e0b08ea188493440bf8b7202ce8e28037017e07c40fa80b302820f7c0f6835082831a9c3d18f6f067a2422059c037017e07c470585390e5e02cc9b88474816700dc05f81f10e5e07bc29c81f50f460e4c48492872a1e18040e38add016611ba05fc1410a520f8c01b81410a5212ac05f81cd011207b20e6c1af0236073205fc037028212ac03e82a90236022405f805705ce083c13b4141a30e05041e0829b072e11d43978539106d0e5e01b81ef053640cc01b81ef13660e5a14dc7a307420a6c79b86dd13110a6e01b87a307420bcc0f78141078211ac23081cf1292069c2c889890ba618042ce8add0e5a1dd4b1c93b71196234407586b9107a1eec1b6898327462f8a0a0d1870536050429483e388ea14e40cc429b806e050429484ab0d2a1c6c0e981cd012606bc04483e305361ba486a471b8d2a00dc25581410d4e046c044829b0dd200dc1c580c90126108a374c6a7086a124c2364695806e0aa401b84ab028214a401b811b011208ba294c6a70f463dbc79b86948283461c0a042a9a3360aa20a0c1410a5211d470585390e8649a44648f23123e1cba2ccd28713111646495836d14dd14a601b81ef00fa11240a08fd50f0614a41ac83968a530c2425a4141806e1e8c1c988cd028207f42368fa11212126424b879a828300dc3d183a10a52050404c81270b222622294c0370f460e4c46683a105e61db40e981cd0126119448485991292164c37f85290dd20dc4a4585a70aa505063d183a10e3605044c480ff2a1d1c6e01b81ef0f460e844c483932a1e10cc2cc846e8dd303ac56e877511a21eec6fa87050d7637da0ddc6a70375112603d84488dc7137436ec5d32c111b6609593d708d6478236bc6b50f463dbc7978695849e1e648d2405fa4b6017c22e4629861e0b02300c5d30dd249da2ccc1c912920aa22c8c38d0726074c0e780ff1dbe11be2e9843308de16743968f1e8b1f07d4187925b051a032421a84b30025159e00693a1002514e62c7836d07d113c68b0925a89831ab43d68f6e896b032446694dc85374b9c8f5829b00550f8e4c683e28957049ca97448388761a9c04986dc8893024c18d936887d324742b3856917310f8e35391eb0d32250420841ed8876093c98781b303d90f7e39886a7087646948df81c72b964994238885b26710d46353843b049e015c031898d12b2243400d84c923061684947925e862f1a9c21d824f131a1322178c03705d3171cadc87cd096a2422141c1f9013a073c35a89250b32496c1748350845f0e5c17482f123d506860fc85ed098a1ab4a12876301260c5a07bc76d10d603da0b9c3e907be30e2099c6b901f228cc0b98a34818b03140d9813d245e04d440d813280ef1374204405f841e3fd201bc029006e017c33880770342081c70586e10b0e245c116801f104d068603b803700be01bc33884c111b2382a03bc1a106da01dc07a41a1925201de02f86710c3e180470581a100ed02e6ad1927480bf00a41418037045e0db405c805f07c60e3423a87d509050f8e1c6844880bf02e4117836d050600dc25583e300be236487c94bc80bf0db402f43e3806e0f8c241c695090512ae05c822f06da0a0c01b859101e9112623a8ba50ac616e424140b9845e0db414180b9071a11d454d86290faa16ac24143e38e3611d205cc22f06da1d2401b80b90e7a0f8c28e84ab0eea232c44588a709ba0a7407596390782478419c842922c61b8c2d58448895702e4714803687c702e4117836d050600dc23a8a9b0b561b5c24142758e7a440a05cc22f06da03d429c822f06da02e407586290e9200dc27887752c7223441e087bb09561ad414c86d904ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3c02480b904d62d349b8819909cd09ae06b80b924d2232479185a7166a2cfc41093712a1a1ae42738003167502e615f8abf166d01261c4816701ae49a446581f1230e0e4438c800f009209ac05c8bbb26e2066407540b981ae49a44648f230b4e12ec5cb8ba1173a20849b887670d72064c075404980fa035c041892f04460fb405c81111bde074c32e80492c8d09ae06b926911923c8c465881511161d0c0f8822307da3b24aa68627022213ec30181d3010e0ad413e80571932407c65241678e3207c41c881670a6a32aa0b3c00f0e320e440da825d044606b40b3425d96a2169c5a1416787220e2463d81f1230e035c224816719f2335405c874719de55343b38ae9131a064a0b3c0d70b4e327c66383c70172330c65e86a70876059c32e409b88d248cc09d80250496026a12ac7670c260e0c031420b91160fb4a2e8ec883db553413f8225074d06d6a9c8bbe832f0cd434f4161a1f23e2c15587690cd2013a0abc6a70876059a0a4c6a708763d9c25984c90e624ce48d240e39116199c6fb40a183da0aea021c7751196222cb1c8ec901d500c69c480ea801f00a4021800f040e035c18783910f4a107469180310d6a1aa402794070a320884050813f01c6055c46387431dca4082071c3531c1e382400080d1104640444028fbb1c0609ac1b08d331bf625c488240a18292010a018c043071e1e9406480310ece09841ff86650e4a3cea018c043061e348c00780d7013e04fc20e8391040e00c428c82c704423cec68d80e3118d00c6021830f1a461e943d7838f0062013c79783b68063010c1878d23001e035c04f813f0f5e0e441038221014200c4071c15712d20b82050c13f01ae231c018cd1b0061027e39e8f3a80870c3c021409ba1f2013a021c09f0136003c20e9647204e010c05087830d6a1aa43dc838f0192557c3078f4a8143038c81396470086098415380a104c218fc06b876d06a603e42c98d211df63b5c1698255100a208c7f888111d65038e8139647083a0026aaf80090679028620081911df201ec3b191d4813f003c019809b001e591c04f878326960e8204fd0272c8e010c130841d0ece1b0c050809f1df210042b681610a8d0286361914527820f5400583372705027e1c7838907221d9c164853b08e5026e187809f0722026c22e800f040e107413d819701421e0c35483a10a320b1404b8fe70012002a050c2c7059a025c36180ed00121424209812300560e241c28ff481370c3c04f804f0d6a0b3404d8095058e003c20e827b07ce00cc1a883d5083642641c484110549027e187809f001e08b4050925b01c6057428c40e3847608b4173809d0d6a0f5495e842308360972050c00f040e0e4404f80d7032e038c3c186a907420e2405084db0ada466428181c50909028605083cb02a5038e06b8207001e027c1c881970142009c11d822d0d8608841c4838f01da155427283cb1196222c313860301c61bd4064953f05463fd2071c3f7087a0efa050c23b045a22d447981230415027e187809f001e00ca04fc0a121f20284103822d07220e24071880f013e160462e8ff481c70e3c35a83d509690286103800f047608b41c8861f0142065c3c187850d520e8410180e90d8609e41b1835d0e6e0fc41a083b30015028600782070722065c0078391047608b406b873d0d86038c3b480a1036a22244478f23112a234427285550ee2141477e8301190e03f4ac185b306d2153c0aa86030f1e09341f5864f14c906d639e823b0442189c1fc86031f4d028611d80a1047608b416483891c260a943b486c30e7a15b41808f3d0f3e01ec21387070b821a5c4a940e3847608b4361800f040e0e4411080d701c61394465888b07f206d409d40e3a97a21cc57d837108ae25a452040a181c60282105c55507f23cc4272400f93420c3cb29800e83470d2c45a400f861e01f4925825d045a12f4007876902be15ecafd81ad1f4a2a541ef400f861e492c11684bd044201f413c825d0346082c31481f1013a1e0474b836306ba1c4408d800e8417081c56b839104920c3c13c824d01ae0ec41c88cab13222b4a0d1c207061e492c11684bd0722082c0f881a2883b0964116827286071d9c1308d852abe22d432e425d84ba0c0c13c43e784ba0f9a1fcc221045a08ec20e862c87c70e3c06443df9b9e0322156c77526ee1d1cafa4271869600aa0cbc02904e2065c0414271805203dc1f483710b524b7a0d6c07d0af613820cbc371032e06b43f641a3855a01f42aa8f211956068c1b08271044225a46f7417b912e23840bd403381ea0dc44b0803313910e5e18786b50f4a1ebc2b9839687732e845ce93a517490e5e25f83a10bf20e3c2e48396876f58ac06443b18eea232c44586b515a6199c4cf83c104421254138825d09690e5e0a887b308e1042e2b980c9124e17241fe830127521cd4085420b8722013c110820a870b0c3c35480892bf20b1c1df843f0fdd0e0e012833504b256ea076c0ed0a1d0d467d7893f015506d607f83bc829315fc37889a1080a1ebc0da857f00520f547d780ab02922bdc430413d8496083c86640938d4e11c434c910d01262562073c13d01cd0cf6116823b156a22d2178c2a903db470439881ec85af1cf435384dd12be10ec9e391bf234a06c4044824f0f262f6a154c6a705523cdc8e042a983660ee210fc02900ed) (q (ReplayFast.packedGroup 6 0x4cc37b80f702920394035414981ae49a4465888b01ee088c1f6843b04aa267c1704133937a16bc4ee40f7a4d2232c3a1822307da553447340b780c6026e3d780439a461ee41848d50804b006c031800f00861554378861f0f5e165404d8555009e3c041258025070604ec17f40738de213744c28a4902bd010e031839100e60dc43d7800f1ac60e2402182630de62bd2021c01b00c60e44007807306e2358c30f809b0086035c39e83910c3e026c9bb88cb114e222c26e80b7044251141259231133e1f3c07586f30ac902de1c880d7009e1bcc07580b71b3e10a49ac916328ea09fc5bd86bd0af22dfa021c0d700e60dc49bb88cb114e006c0078bb305f22a6c3a385b1172a0e243798b8301d6010c303827f07821a148f084291b3d01ce1c480730036018c00780d724d2232c44587af01ee358c288829d15e903de06b8d6324d2232c453888b09ba082c4f389bf0b6227a414e80eb0c0e02dc13f94871b3d01ce1c880630036003c06b861f05f227ec6b1809b055a232c26e820a80c700a41c880630036003c3b680730ee20fa41a2816b06e2088c06b80f7145e13dc27c8ec9112620c4244838902e503de3b685a70bca176c2d480f7238a1904b1986bd293604ca039c063003601cc01940e38c2634e412a4073871201cc031801b001e035c0da808324d2232c445815701c616640db81490c3a189a0dbc0831bee4e948e28bba8293088481340e38e86035c30f80e30ece06dc1c182211ae64cccaa681be81c749a446580e3078247145dd814926e203aa0dbc0d70af22eec9b880eb087609520abc00f01ae01cc03181b50e860e2493488c91e46020c2d381b709c64a1c2cc81cd204e0884aa6815701d507360da926911923c8c46588a7010637dc1dc8af30f5a130407587b9057906fe93280ea836f169c0da901f172d01ce031801b06e2003c039816193ba169c4f0407386e2035c1118073145e295493488cb11161dba039c0d70b4e16a451d8a1d0e8655340cc8a3480c70e4426e80730aaa29244c2801b001e187c031815f8eb6009412581f7009d048e130936480c701cc00d800f0fe2057c1c480730aaa261408882b30782006c00780d700c60584a5e8123090a03ac0e2926d230e222445081970ad22de44d18bba832f27bc2d489e882c30dc41118ec9112620c42448a190b52284a039c07321f201cc00d800f01ae058493488c91e46065c0db83711622407c58941b7a4d2232479189e1203e277a0cbc0d724d2232c45387430712111c26e84ed04164714363804301d655349b8822516fe09fc1d341618712006c00780d7055a232c17c88a7088e137427680d704162e0c5d987470d8e010c0f680ea80e7006c00780d70c3e01cc02782210cd251143a0824b004a04ec48091e080e7035c031926911923c8c46588a7107a222c3a1800f0712137400d861f02be082c03981970ed219a40b08123008603ac57989a304fe458c2278b8d0af22e42091c123026a1da41c484dd0e7a1a3446780891312110c8498bdb038a434a0b0c0d723c20f04a858625034e1c7c1bd415f82be0dc458985a91619057e4f085a913b501ce06b806324d2232479188cb11161374007861f041601cc1108669133e1d9c5db901f175501ce007838901ae49a4465883d09ba0ef40d3820b032e06b40d8873d0c3e01cc0e2918702be05820d6c27d06f9065e5bc85a916e9058635b80eb01ae43fc81393ca82bf04d426e83bd036202240af825901da02f4015850100d3175c1fb806882bf035c46e85b32bce02f2039c98523c20f741e58419126200aa031c01b0093351c1b88a550b5228aa00dc029009201cc3ea81ff0f5e006c2aa85fd23720e3c10e87c9005b013c366840a803701cc1c8800f00921f540af801b0b72319200dc7d5003616e42de401b81ae49a4465883d11160e243a187d504460fb4764954d0c4e267c1e084fb0c06058400d886515aa06fc4c1401b88763d9c9328063003600b20b0c3891b562f343b382611b0a06dc15789891325057e03980490faa04b62dc8aca816321fc10e40738092003c03980b10aaa04b40af8bb914de088c0b041678ece0984122416180fa17bc2aa940b0b5616bc8e28c931e4226045699647061226241ff841e82bf057c1c88caa82bf1554096c15f0c5d02c6039804902c2035c93488cb11161d0c00780b10712065c07a81670446067c09685af166d067e2d3845a82cf502caa686272642180c21d80628163035c007838924d2232c41e882b102a222c07a940b1562059c09685af166e088c1f680b10c4e06fc9908603131645c20b3d40b24d2232479188cb11161d0c2d385ab159a29e441082230d725534313851326410586039804907220902039c00f00e6187c2aa816107220e24283407380e601240b388d92891059e00780d724d2232c3c487b111b21b02039c00f0092187c0b0839100e62efc2d58a9a80e701cc54185ab16a101ce26e80d70416232c3ba874715ca16ac66a40499a6e059c38c81f1001e01242aa81ad02be065c1c784e1033e3e94039811b04ca00aa0d6c55503e22ee4537807d034a04448c38f2101ae0fb447093610446155406b8389047212242df882f0c06181c44781cd1d920f0427b81ad19461d9c13096470cc2003421341ad8e8616a42ae963311be316a024c1ad02ce035c0f891870e32) (ReplayFast.packedGroup 6 0x82c3b3865d2abe09846c28de28417041c09483890b4a169c0978cc51682327465d8c43198220847e182b88253041c3f583d72a01041e2c38a5f065e557c161860b0462351205bc0b701f2164c07683890252169437685a72a02041c8eb95cd1ddd04a639d8767058652c4305838312a503b639d930b0c1a1a941188209071204a43b382610fbd02de1ed87eb071208042d285ab0b52478410580b718de03b4571420b817a03b457f40b78b52082c07680e3166630d430480b7064e069c916420b8b562c241b38d9f0b6e2f4a100c7672962098430588d483bb4abc031c00f0b5616a457c8c810b4e018c65941cd8c1a00120e2c6c501d5067e0cf8bc8837f1ae40cc811e837729341b88bb6836f1d1c3a28ccc803f007c49c8a67268d06b63268c80833f29741b88d0483331834127418186be183498580e509d6378a0bdc24b1ae6510a0bbc1a7130505be66085a719e5059e46c945882cb1a8c39e84cb0afe41ec88784cc82a7067c59b85af14f5052635381dc821b18640d78089116a025c10a40fd8f5e2bd2079d3ff23e5002e3b3802907060f540b38efd01fa002a050d55f0ece0e0c130802902ce1b0c015824b01fa09dc28284190a11018e07691e680370b24166820f0a31003e031801b255e003a02cc57300b1003e050800f01e6026c0868389027a0e3c3d280c8827b1714219960481e74abca80803d01e60c3c92d845d045a1462079c03d072254040799287071e03240fa8448825f33ec2d38cc881e700f41c49501005203cc09791c5029104be2d38bbd19e6313467d8b4f19a60c9c18f922481e7098409791c501e504be1308e530e62258c76983bc81e73f4424f84990b3a559c0b286ee8037018c079801a81ef00a40e640f39ac61ebc1c48af480370e44957806300360284014800f238a43e48f3817b0b4a03b4a2d80f3061e0e2435a83670c0e13744408339064e10a433f88a928de0884163827d053d03ce1b3838901ee0d32076c3d521f213741c4838f119a0ef40a981c90892103200dc73d001e006ca2c84dd01c6089c097850d0ada5294ab280ed07820f2c24281c50f9e23dc8c380bd059e082c2d9866b01e6478c268844b101504be00780a102f65164113838909ba183c1de812f063a461c773815322520e3c1e5898501923d2c12c8180825f003c26e9459077a006c07180bd0d8a02840d2838904161bb433581b72c3204bc4c281c502a904be33584dd077a1b14745812f02de05dc0a99129083234d2071ccf300d716a4646406387220284007861f00c6038c957810d0d4e066421d91c5097e01ac7b3960508e20f642e28989027a02541f1413d80522d5409e827a83331a9c3d78d231ede0c244c4821d086a024cadc410d81361f82071d2af0052540401e8389087605748e2806901c6026439684e30706254204cc1bb037e0392034c3d901324992031c0630f5e04342bf838f0bc5018e00780a1255e018c034873d0ed2136c0d6856d033106b619a82591c32086c46d40bd99da16a4644406380c601a6363945880c70804379822709ba0ef40d8808900c6096401580bd079601a2031c22709ba0ef40d88089034e006c18f838900520e3c031831b00f609e2031c0c90882166c2d987630f1e1a84470883d035a018c2d48c34844f04d417e420b99ee16a464742018d1e05ea0f6c1ed2c2628e4231854083db1a8c39441cd8ad61bc415b41bb837606fe8df81b1011106de3029137082a25520d2ced3016d068e23e8c3e8333292407641859a7206442a486130ff105ee39e955f0ece0e0c0b386c3005623ac34d80fd0246142476983d50909059e1308767003201d41ee95bb04ee1cd4a214133ac422ef207ec33701fa048a050c133014207fc1c880291a6e01f42c685f10d9a06920afcbd90cd62f3a050c3910c3e029c03e813300522b84050831d0c964714103830b1a32055c71094731b6e1c52050c13315c2187c05392af001e00a40509501007a059c19b8dca8143003c0a4800f2a0200f42d380a1177a33dc5a78ced189a057c11186050cd613ec2df4149999232ec6628c9d174632a45a086050cd6543411190090c4d029e03e80290ece0c0cb23865d07220c7418d8309131205241ff957f030a35cc053416b83e212aa0b3c6b5061e00f40f884ab013a11740e9822d0345057e00785a7177a33b4302866b187e2224448888b1e4621d40af8cd309ae1d447e588ed0686313427e839502f633ea0afcced07ea468c2018cfa82671f540994157863a00a403e864b073a092a099c8d902661c6400794588293184c0b341338b123e5a07bc6070446137419c888108520c9c13f946f26f103968d2824f00ae16044ac40b789ba0ef2031cc4d13062ef2012c24f234a1b4436985810191006e67d85a91921003e014800f0aaa0094031801b00b227b41b88025001e006c05b806280b31bc43b48ebd00b20e2489e40b78aaa1bc410987a1042615543d7876d097e089c2fc82010b8a0f8a007c0b7004a018c00d800f01ae0e4407284e301ee0dc456f8c6502be49a48b586af119603ac3ed88a702ad03de109899502661bdc8b580f681cb018c05b80250036003c07283710712057c06b839126ee232c4538c6515be1f6c0a4815701d5057e53985af161d055e632827f134654d455286b90641052606b819881cb0e4406b8213132a))) (q (ReplayFast.packedGroup 6 0x6c0078059009e08b411d810a80b300741cb80088037194402c400f8012002c00e89a101ee15d4007807915f1002e00e800b0036018e11e803080370024570800b001e1db403180a5001e1db4031800921f2169c053400b803a002400d823d0666002a00dc00f00364abc021c0b719c9006e00e80090036003c67290f92ab5006e35a830f00360274021401b861e1ea41d0857d0e721ad41018095215e006a004c009040e0072018d1d7000d002600e8031001201f424e40738e96226a018c009003a2684018800f1da2002400e807d061e09ec116823b0d9500c6004801d1342007400480730012003c0184073813a1ad41c881f102d64d5c74b822d023609c2021c2110035002600e804300120074007830f0f4a348c1c483e300e631e43d7857680e70e241878d2302790166359830f0bbe1e9472389150a31002600e8009008708f448a800ba96e0f9c2ef838905490026005801d001e4abc1c8804300c6016418787672abe591c8138383116a01ec1c78009211a03242c986ff09263aea02cc00f00b216a463e4063976a292c1b88ce480b302dc094819280870c3c35a809d038e006a005c01d0016010c11e801109e9010e007945480170074007800b0ca22b9a005c01d0d6a0e440078651255e0f540cf800b1bd21b5406b868b067634f427288c91e461b1c0218d3119bd010ea86814719c100b62c1863d0d860f4c281401d803a016402187d503fe34dc2dc858d00fa00b202cc01d0136010c02c8649003a010c02c8a51001e01cc63c4059803a026c0688059003a026c03180d1801e010c6c98043003a01ce2bf8072814f365c5cd40a1a50a032202cc5731be1010e00e8059008501e62d78cb2808700743d78079283a294402187e100c74e9c03140818d6218342294079803a003c957807901362be203cc5af0b6232cc7148c8080c712fc32a86b107ae38c2024c6b10c1a052c21d832c8067059c01e401d80660074031800f238a363c5da8c7106e2292ca7994528067012403c83330ed2018c076873b003a035c957838915c20e440dd964f0dda047c102803309c61e74778808107d20d140b98371272502063a287751e4a232c46485b3114e3c8cab38af304121ac43fd4079803a018c02480ed036e035c957839100f2041c04086ed023e029c3ba8cab0aae028445b8f231ba9029e08380ed0722020408f86ed036e234446487bb014233446758ca7177633c456b84d70c1207bc47681fa814301f406b8d8b020e02040b687050e060bcc06f84a3249609e4823824304623dac3e283891de220940688951077a377494792890a2d020635287eb0412121c1eb815b1972502a03cc391040a06ec29093a50aaa03e4040832f07b60e0c121850e80930074031800f176a0dc45258ae1003a003c0318bb506e2292c6718391001e029c66f8ce700624e9438c8c06806300c4a2a401d87220072018c8d915cd007600e8d8f003a018c06b80a101da0ccc57083892c9e00c42d585a7036a0dc402440318e8601e401883e90eea3c9446887bb09422bf203cc74306e2169c50a807913ba28dc51a8a3304fe58cc0ca40a1803a02840ab85ab1a8e06d409181dd1535055e031801d01da092405080d706e216ac2d38049020e331cac88cbd03021ac41eb8ae91956051e3ba88d10f760a62024c04913aa354c51d40a180c6007407680d7014216ac2d385a902461fac0189493151a2e5c6a98b8682470f5c1ed808281db1cecaaf93a72962182c09180068143018c1b8801d0b56169c2d480a101da041c64b8c9b0e86035c35f9633274903b65168a1f1aa6271a050c0ed00c5007605092af001e471400e861715c247140078128803b003c05091c5063a4abc052815700fa192c00e8051061609e468c8e4520e21082052c1290c2d028603180d7255e003c0508ae1033e02940c28191028e573a052c00f01ae06b45e280a517821afca7d85dd1e4906b61b885a7146243e4094c5a90359028603181290141064e5e28bc917524d045e04129801e04a4a2688d9158104a600785a701da174438c8c9481db035c2ae85b711b9028603180d7255e003c0cf833b0e861dd44648f2301422f145d4950d0b6e20845e085a90d721d9c1c48b8b0326529c07540a1801e0dc452c8a3f2a1a169c52b80a11461018e1c892af001e018c6728d8f255e018c67d8b4f177a003c6728cf701da379c1998ced0b6a33cc0948389189904a6304874b064e082a076c063255e2d3c67b8cfb001e33941a980ed02da041c1ba8ca9106a1fd40948cf30d7a00f4a8085af03e20e249d391d701523134ae686ed04fe3a82076ccfb19a61d3467b8bbd169e03b46798389189a0c9c1078ced274e0804a80420f8d7a1824105c2b9245a22a445181a7114a239426a91b1272d018e0318d8f00c64abc00791c5016f16a464040638722018c95780b7001e2f1c6f38bcf06662f745ec80eb0d762c641c495a52876532a031c0b7255e018c6f38391255e02dc031820b0b4e593c662420b86660e242d3964f1982310c6648b41197618243a586bf064e0ae491688a3034e2394aeb878a80c70e4403140b7872202da091c1231bc6042487341dd81220eb205bc1dd255e02dc5ec8bdd1762082c410950d0d72377c5e7420b9632238445385a917260f5c96c87eb0c060e2407595a5243502de0ee92af016e) (q (ReplayFast.packedGroup 6 0x16ac79d8cec810b16ac57f407f86d6298a03bc00906d6300202ec009269d016e2808ede8097057c5e3402f8e1e06440f8831b005e012c004807d011a35646ab8d5508f20eac3b18d5f1aba1bec8b486430456216410f884b0ced012e03f800900fa028c03b80a90fea3ffc499850d1ee21fdc02580dd09020eac02e808d010a00bc02d80ad0176075c05a8d4a815b002428685f50c7e3ffc03e80ad2d0645a416c8d64815b0c3c004898903e218fc0c883091b16060c78e826704321a840f7839b0ba63f52054c04b01ba01dc0518481075601f4004802f03e205b40dc8fc103ae02a42bd805b033617dc6a581c91a4a11340568fff016b45a46a440ad90d2040425640a980fa06440f8831b061223e4982404b80ee028c1d5807d011a00bc4c4849f1b0602a43fa804b0af62af2025c16d037201f400481f100b6066c6a181d703ce0e6c067804b0392349a054cfff22d23602025c07d011a07c40e78d17061e0c6c0258420814701f4046802f1ade0c6c05185d31211028e06e807d001200bc0b681b91312126c05181e70152075c2f48d3f1ae214cc02d40a3893601f400480a300b614cc55e40a3893606e469f81d702e6353c0d98b9e80ef00bc0c8807700fa35b4046c49b131101de046802f032205b40dc831b06120c74004807d0af6265c4b78d791af626d42f48d7f015201dc3fa408d801201f402d802f032205b40dc800900fa35e46a080dd03ae079c3fa807700fe35fa03bc89f005201dc6be402f832200bc033831b0612002447c805a80ff127c4c4405ba1e201fa017c067032207c40dc830f0636066c093802f015a035406680d9030a3a9c6df81c90146262474784470936127c7528eaf075602d442987e910be06a421683770cf619f4aea8e9e805f07c4033819b032205b40dc831b0052411c3de87bf0f8a21443e5884b005e016c0e489890ec6064c24d808d1d4e3a8c0048ea900ef190c37d867700ee19ca046c08d23f23a941d580b5a2d23ab2046cdbd075645a46e0405ba45200bc0b690470f7a1f9c0f8819103720c6c4c4876308ee126c02d8e8d1c5a076c07d405b861e019c0f8819b024e0c6c0518447073605b482387c710de1ef442387e70fb2214480881b906120bcc02d80b507563dc4499808d085a147c28d84591d26182407b8fdd21ba06a4140840705b902d60338d1f21fe11ac210408d888e0eac7b8842d0cf61aec33e84ad1d3e0a54068405b9c5e38ac71b84ad07563dc435d842c805f05b482387c30fee06e40f3881d0152075401785e71c4500be0b690470f861fdc0dc81e7016a20743df87cb0f7a21440f880670336064418d81c913121d8c24d802f1cee39ec73596751c9209a473c8e3d0c86016a017c02f1b6a36bc1d591691b6500be017808d089a39fc73683ab22d239f20c9ceab1b8600bc8fb8eae8323125c4c4418581aa03647174181984e01dc60d41738fe61fa407dc0fb03550036006849f0bfd05ae36783fd0ae610920b3c761276d056e39d87a32055055e008860b075a11ea0a5c60704460d1c9e68721105104f6362843082374d0c038410b8c16175400341079dfe270207bc05d010a12043e840d783a6073c07f8ece81a307bc15040b18012087a053c009006d024e0f795cc80a7014c615809305d23052049c02916e2012415d8be5064e3094594827f0c0e03dc2d38c0109ba51bc41f90da80a71e240498c0100a6309c35687ad1e6e169c60a8049175a07e426285ed05760c3445e87630e2d014e024805281270124a3b8c2700a72ca415d801d803a2f92024c049184e1eb4353805322e63002029cca10876012461387e318421a9c8b587ab0dca18c43738c09074646cc59483c1014e03445b88c0117ca135c2978c1d01da181447688888093042c555804905d21be40858aab009210ec3538f3b26c61c942e280b1012501260248c150b4e0f5460040498092042c5558c1d08761a9cb0d8b2901ee472c1788be500522dc4193805311a60fcc16b8c2107463024600866b09ae25da029d1cb182a1b1c09e40498876041c0298aab07ae0aa421d961b0091014e0dc805281a31a9c21d91c1261e1c9c39885f301250076612801d17e2046c60e89a301ee22a42d4888d01ae305200ec0d1182a007409ec5a7180100760688c15184a007487c8c1d1812268c7e1867481a3034460080a702162aaa068cc250d7a0a9c2d685af17e22aac0148b7101a24d8a094d0e30972482a08dc5a9182a16b45288c00821716bc2d58c011c523052083c3d70c1a14b49d386b109921ba48d4401d87ae1ac400e8aab14a216ac60a40f9813a165c26e82472c4634a207bc22300522dc2076c223220d035e97e920518020f0498a40d18cf62ca42e38c2b01a22384453883d01ae30042d68bf101ee2f9415d80ec81ef229c13f953501db307406fc7af2155035e33d84dd01ae2f94856827f034e1a0c21485a281af137405381b30a6246f2068c5b30b863e143c540b784460c9c30381a709ba42b4a37883e814f12fc2bf81c0814b278c13f8a1a80b71bec02d87bd0f8a217442591350cee19ec0374095861e08f422e4091a8a2278a007c49f0fa5002601480088017003c00591bc80f31b3c2fd405987b60076048863480373e24244400f8d66184411a863a80171cc49b386c2801300740058dfd0012002c00e87a5071e) (ReplayFast.packedGroup 6 0x6c0b7860704fe474414f401b89821eb422f80251a5e12dc0a4401780661e0c3c2801700a24abc00d8be7064a017c49791ed1336028c3fd8607002609fc14f92490eb21d5c092405f8cd6017a00dc013054e00cc05a86a70d5a01cc193801b0c0e09fc14f92490eb21d5c08f401b963e19ac00d407383f619ac9288c3d0b4e3122028c017002600cc1539501016a1a9c35680cd02de00f6303827f064e088c86d829f107e2104416888d1032122490282b109f61bf466240178026088c1538033002e540405a86a7019a00f40b740178f06005c10886a300a224ba02fd2511bdd014601982110026088c92887b91bde25a463d87570a86242200bc01304460a9c01981ef002e1fec051803da46209fc444883b21b5005e0198013054e07bc11180170012006c3039231112620c401e805106d649445fd40518f06494461e8a33079e0bcc160403d8b4e55f41a384fb022e13cc7e59251149a303c2be87551999006e00d85a72a89006e9288cb6802f004c111899f111218143568033054e07bc3c187b9002e2c7c4b48ae9072224246c686dd09aa248200bc0130446267c444883b002e07ec193827f06f1005e01987830026088c4cf888b1172224c41888891142181435d82b90e0a0bcc1608009002a0c94490836b068e13cc50a401597be169c5f04013801201cc01e8033002e0bc436b80130e4a08ba009c43b00260bc436b80150926027493280bb0036015c148805f00a20f24061405f8d6a07acafc831680371ccc395861b0d2624dc1654015813a499405d843b0d6a093c277869d0e621ccc392872b051a005449b8c7e802f01cc01e8033002e147439386dd071a242c02f4017806601cc01e80950172005c560821f025d005e01e80b901a2087c65a874f02de006c0668017034e406442188e90f1a247c35c962f0cb5006e01981b3002f02e465a803300e600f404e89af1816074408880d501ba031c182909524b60a2422e843704fa0a2c1108017019a04cc00d924c81bb05443cf801281a300cc039803d012a034453a40d9845230ea06ac073007a1ad42cf87271021034605c803300e600f404a955d017b00a4177403d817201cc01980bd016a00f40048acf043e1d24527815b1d62097421780cf00de139c25884a306da0f4411b8ab8819f066435c8084817302e40148ab90f5250744d88acf06d6058205cc47f00e702e40678f6118f6033c8e3892f050e1fec3d486471da2181c928830f1bde19ac09e8073044237aa067d50100122f9c0148eb8819b310c2d38c4c81872544ac9802a817b2d042d38b4e817706c427591be816b0bc40f740a3814607cc61740a38b4e29fa04cc07f05ca159a03fc45d0f6a496a01ecb2b0b4e2cb2019d40b001201fc5738037007a00cc120847f02a647bc3568ad70052494407a864515a502363a789aa810b1d3c3c688e1107a49340e1901880ff502c358807f23de00f203fc00907dd00cea05803302b62b9a019c009006e3d8401e401580261c242ce40058176342400a8c5700fe0024610838b071a342c3a7800519fa1cec35980331a0e247c47088a7011a2bfc04c827d26da486c3018429010a183c45f4099802a315c03f86b32a7e032405180990e6a06cc1c340a3892e4c9204cc0152972315a042c8cd002500ce35982930399001600a8c57071a0e2c03f80330d520a4c00287330e4a0e1c08680848067342400a8c57071a342c0048c210e9e0e2c0148bcf064a01fc68385b50c0e247c9b588e104fa222c45388c328ea1354214830f0066322484e88cd044218ac1e09098806710a400a8c570b6252e457f401580fe0054359873b006602160468afe806700cc65d807f002a1acc39d8f3b01f202f2019c07f002a1acc39d8f3b05d5005603f8033014632ec2028ced010a01fc0518cbb100600cc35491730f46137420280bd0876005404c40ad927a04dc0ef8edd034a0cc408740a3815a01fc01986a9016a028c68587a303fa150c1e140a3816a0cfc019800918421d3c0618843014640640889147034e4092061c8e90f1a1e3c2d686b90b66317464440a3806600246108329014601fa05ac5af15fd028e4188843068e028c926403399fa341c0618cbb017600a45e78607016a10a40668d0b0f460024610807f06d6298c31489a1006503366848d0700123084194807f0e9e247c47085af0b4e16b44618aff19da322426a82830b3902d605a8d09017702ec05640b5818632ec67e82eb0df2341c00487af019e033426b8cd7225a170c2b98ebd033a17e4ae587a10169033e683883f115251d435c85a50052171c5e7817708a103363038c21065222943a783a305f6342a061c07f19fa033406787a30d020ddc06180bc819f341c303800918420ca468585a50e9e1e34470883d114e230ca3a84d50852168c0d39018819b200c03f40bb801230841b58edb14c501fe03f8aff017616ac67640bb817600246108029179e0dac2dc8a62817701fc12f40b582e24f8a03fc07f015902a6184802f043a196203fc0a90012308469b807e815302a405e40ad80522f3a054cced0b4e32eca3b80ad015204dc8f340ad89ba4f1c16b8098815333b42d38cbb28ee2d5c0048c211a0e07bc62b80a919fa056c68585a50e9e046a054cb5704fe2f3c19284dd0c0e51f4a37883f11520a141bf40a384fa088418790ba811b)))) (q (q (ReplayFast.packedGroup 6 0xc02880530b5616a402d89051aa614dc008405b80122a74039939b0759014e0068003009216a42d580512942000c2d585a9001201cc5f88c1d00a61ad404e913b26ae0f5419e4051809200243b6837100e6087c3438009120a354c5b0404980120124507821f140e0034502803707b616a42d589ff03ba2702024c0370b0a00247b08a11006e0124501800d140a3fdc7c1877d141a1cb450485032a1a0f04470888b187e14dc50340498ade1b2201bc003001b00dc000800d00921e9c4e940498f4e000401b85b1145238a401b8001019500de014800d001200dc000805d00920db4028804f13fe08f4a06927d14a2270409f811914010146004800d006e037c02e4049801a002401b805d0e7601243588f3a8093000400685ce80830dac60e401d80ee2e8a008c00928d62e4a000c0010aea00a40068073001215cc020803706e20dbc02e8a5109a6004409f805b0ab6382c00e8e1b0cde05e45b540418002170c0008575005201041b587af001a01cc00484af01090106000857300820c244c4839900f10106000857500520024008801d001a01cc5b881130f4a1ebc13982210082178449688f5185650045f28c27091220a479193612a860012020c0c7014100762b987a50f5e002413683a105da03241fe85c90a9601449ce40118f4a0044064898906b10046063816a800300a400080110f4e0dac0068073010a003400e857f097e01041a8401d8f4e0044000836b001a51b403940018022020c00687a700e600245b8811301121a4400487af001a024c51e801d184e0c74344886717e20b54045800102b213740a2896b01a603fc3d29187212e1d6a00ec009185600242d88bf109ba0124357801c81271ebc00485b10d022fc2044c00900221e9c006809300e50046041800d0f4e01cc004803706e20dbc044802916d204fc02d801102164e9c5858b61281a2e3a044c02906de0dc40068009006e29445b44083801a00240418029011200dc1b88b69014629445b140a3801a1e9c2d780728113020c00687a700e6002404480938b5e3002044c00d0f4e01cc0148009010600142bf8a510702172c60e81810cd6062403a83510b622fc2041c7a706de0dac00680730052020c042c5af1745020e014836f06d61e9c0068073001215fc52883810b96012c0c4807506a251b2039c07306d60dbc0148a9880e70024555837100522a1202dc11502262d8a006cd231312031c367800c807f2df43968408801b1e9c0048d232b7200342e69032801b56e424d849703f21ebc691800d018200240e095b906ae07e43d780291bfa00fc85580730f0a1c9434c846d0576106402e8d1314b500fe0e0857f03f215340d7803f08423f8c02d95e0807f00fc06b4073801242ac85782bb00ba30744ec8bc680af0e4c02b40718e7637e2023c04701fe072409d4069a38a27da02bc60b0d4a105c9058636809753440254051831e427c0b48109276901160148b99008a00245fb836b136228ba022cca900122fdc1b68029173100f6165845d0d6a586c95e95f905be24ea019c03328ce296a019c66d0089006e89186570ef5005e09f813b0206140a00acfb72132072a009c43b0d4e021435c8c5d0d3a16cc13e8f8f20524932001c009000600a404181a1002d000e0048013274e004c01980030d72005c10f8015003500ce00b821f002a00cc01e801b94ea006c560403da74e004a019c01700661eb410f801500264e9c5608c610d7a00f2019c017043e005400990ab14ea2b0400d86b9000600f435e941718c1005600980330f46180455740138066004c15380b500a23ac40ad8015087602ec09483e4802b01448eb80090066004c15380b500a2015c00a8d8d04fe005c037815b1d621bb40df80931de1015e00b802902b63ac41b6803300260a9c05a8df5036a26b4067832900be03aa028c0170012087c05e8a74803700cc00982a7016a036400b8dd5010a238401e883d00e1005e00d8017005204ca00dc01700364abc02894410422005c01480eb1bea55c41948051002609fc1bc88411146005ca6592511bed014600b803300260a9c00d80b5005226b200dc0290105005e0198013054e005c39d801b00a21ea48f7902b0d4a07bc051405180260a9c0199501016a033200dc0171d62006c0349501025e196c02b816f019e014202bc01304fe006c00b8069025e0c9c02b4069864e3ac439d80130f5247bc81586a5125e31ec3fd805f84fe015a00dc327002e056ca80801302b61cec3d187870d4a1fec13f8eb1125e3df41a48dee802f00cc00982a7002e3b44aae80b501b20c9c00d803300260a9c76880b501b2084401e827f2882318456080578d7a0de414f88430e3a23a448f401b8066004c1538ed1016a0364108803d04fe006c86d403d99c2169c657401b8066004c76882a7016a0364a208c61072229d4a9382111082228caa385a7195e09fca6592511959005e019801723de004c1539501016a033402b816f003600f401240578066004c153801723de540407380bb090601a4044802b00ae0a5c29f805f0e4e1c8c2a280e480bf00cc8f7950100260a9c05d80b500d2022412786b9019a1e1c3d1812f010a01460048048803700cc00b91ef00260a9ca8080b5019a0c9c00d4025864e088c918827f111220ec1bc401b806647bca8087ad1e6e004c15380b5019a) (q (ReplayFast.packedGroup 6 0x24405b946f0b4622a4aa4403d94d2181c5368a71030e1d3433a926b11c210a4453922f2c36029416d402b8096006c2c3858514da15b4523857f14a61cf42d985b714e200a426e822726364bd4ab3859b0032286c0d3842900b229a42d48a2907aa479c21b8111005600f492e80050ebe4e9c10d877b14b60b2c05b89e2807b00a400c8a1b115222b44168843008e45c4110803d0149016626e91a500a316a4514404b8036161c2c2857f0379011e1a38009064a283a01cc02906da0062013c6ab00b1006e2bf85850b0e01742c3802900320db40284019804e00644f840158036009c4f8801500d1006600d815b0031009e00c80271ec227e200dc00d032d006600c803913ee011c4fc802713e2005400d4047a94200664f5829b007227dc223804b13f2009c00c89f0807300e4023804b8f4e000a023c03913f2009c4f8803b89a6000a01cc9fb008e00e44fc802713e2134ca4a83db1daa52f43f589f306e600ea01cc5370b0a00e44f840479f2a27e401389f1008e593c4f540479f2a27e401389f109a6560201dc1c51e4900e60138f4913f100d693284dd23c2011c8df40278c3e014a00dca51032d00664f48015802a4e9c4f9874500321dd446887bb07ae1ac43f5829901d5006600c90f9001a0fa200cd4bd14a227b200ac66f0ce227cc9d389f0802309441c3400182da00a400c8bdd00022f1c04180a302da4e9c8e2804b000900060b680010052009c014801b0022005405a945a803705b400040118012006400d802917022dc4008801317b90046014801102da02e200dc00900522dc400c8bdd17020ca400a816d01d65704303829f0d721af45ec87ad063a020c38986ad014500560b680010052516c00a802902da071c0b6801a802b081c014816d01122f1c075800916e200645ee830f0e9e2f6435e936b04fa496c30781630029009e0518bbc803b09fc1948348803305b40148083003a024c00c401d80120c747278907230e03a408e401982da00043d18009013a0054002838d0ebe0e4c00e816908020c44abf80191fea0c3c91383c312121ecc7a380f1101e058c1628421004e3afcb2e40198ebe00243d18169080255fc1888029072600d40b1896f0032262403d824b04f500d62a48002803b4fec2008168802b00a4024836f06d602740028083001a005400e8bdd0006022c3d187b90db60e84375890907fe0504b4b867902f90076014804906de0dac5e3809d000a020c00680090f121d3c01a8bb1007205342af85b717023e3c19488e301c220cc43d801d06b6149c2d485ab049a0fac00880730de6198c07586b90132023451e403986de02843c485a7003a1374a994015805201241b7836b013a001404181e1002a00d45d8855f00722f742db85eb131e221201cc0830f4616ac03981f50c02242201ac00d00920dbc004809d000a000c2008765027215b44bd401b810600a4024836f01450056014804906de0dac5ec8083001a129c008801521f2000a00ac00d0006020c024836b06de00a45d8855f029a2f642538011002a1bec38084a3178e027400283d5006a188c00d8e3f084e09bc72e403580523964734831b11f61bac73285b717b9006e014804906de020c1b58bd9094e004400a83d51762053437d870109460274002803508420ffc1fd803923c21cf427f801a8073002413b8e4304b622aa00dc01b0fba398201ac3d50e7a157c0f0802900ce01d42098cdd0a1204440c587e51e4620845ee875f07321474abf817b1c710056014804906de0dac04e80050106002405c8011006e13b439e80bb017a2ec40b4814d0abe3a0c1ea8e6700da39f401a84131ce60c1c1d288530ffa0f1401c803b1b6637ec00a8465102100d60a68e7d1cce3a0c3aa873d09da3524210817f02ea00d41f58dfb0f7e13fc3fe83c509b20ea4292887911860c8c1aa80db1ca101b620d840f1a9239cc01a83a5133a212442788510f8e01b205ec0091d7d02ee014804906de02e401b836b178e027400280091d7e01241b5836f00522ec40a68011010600241ea80bd029e055471a841b03ca39f405d8072817b396ca908508817701241b5836f00522f6404184a50952128c00883d517620534276809d128e250c00492bd147a05a40a781551c6a399c20981e31ce60c1c1d288531ffe1ff43e883c505ea089472f826f1c8102e62d48082813b01241b5836f0052012c04e8bdc814716a4008409d805201241b787a3010600341c980a10f720272050c36f06d6516a04ec0c90b52000c3718010812716a40ad8010811f1cec3d181ef0d4a1e1a044c009011d012e024836b06de00a45ec86bf26c2238c47288990f76012c0498089178d024e35f875312d2094c110848b0e090226014804906de0dac5ec88e50f76020c106801111c2229c00680092ca219440448603147a03ac90d80932b49012e024836b06de00a45ec863f26c2238445380090096022407594cb04fa177c51e95a5005201241b7863f06d6012c5ec936111c2229c04480eb299609f42ef8083001a024e0f7808b8b5601ca044c04906d60034042c1230fd5020e024800d010601741b5836f00522ef202ec00914a6522c01489ee80930034004804900a201740418c1480bb00241b8805c8107003403ccf4900ef1614001405d80522d9a02dc02900a7002410f934e80a3012400685a90b56) (ReplayFast.packedGroup 6 0xa01ec73f00021cec39c8053001900e630286091a0100ce02e800c805f0004083402b9e16050a003c0070ba6261c01c4021805e0b02003c007008e012c48484412326150a003c035000e069c026400780920e3401e80070722087c037802b0e5a1c8c3a087610ebe00843ba88cb114e20f42ce875d0852260c019402b871a00f40288391043e001c01a93b728aa011401a802b0005012601e838d0092014628e87270e461b742cf93b712120c54407807f26a101261c8821f000e00d431c403d800e00d43d18061007a1adc8b98002807b011c01a80070722087c1c6802900c201242ce8051034e3ccc77b80650d724a0c24c803d088a1e542d3963f1ab64c5a032c00700c20e441c6804700a2069c014821f00de00d40b380210eea30c4465883d130640645b44061808e018436e87a313120b0401c4061806a0122028c59f08a216842748499088a3dcc48440478722087c0038035008e5152026c0490b3d00f666f8b4919c200f45ea870c808f0e4c1c696050866011c064404989ba000a023c0390f463eaa01cc05b000f00d400380028037000400b4007805200e400d800680731cec3d18037056618cc3c340378052006e000801a8067314c627925d18a1009612b81ee80331c640014017809200e4006400f800200360068a5300a200dca3b800f14d2005c52d860714da00945388037001a294c014801921f2006c7d78a4709aa19d400488e32a82283a00bc00f004a29b40068a7114d200a400c8017012a278c0f7804d064e017a00bc0370052006c00b402582b6011c0148019006e1cf428e89e30f4600340078a6914b60184077804d064e0094019852b0722019400d8a47141e04443aa814a80c300340de404784ea00da007c00f14b61a9402380671451011e0078a5b01be018402381bc80c3003c0ad8a5a801f003c4e983af00d229c42338009141e00140f6861f00520064192800f14da018404880f30222227403283b480c301a453886a905a20484007c029003201b4026832700d229c430f81ed14da01c404885291452003c00280f30b5a044451c801b1309003e036806914e21e8c30980610ebe1ee4484800f092e14f2038c06914e21e8c3549173147200a42d6815d145101b6034838d14e101a603689d300d228a43c485af0de628e2036c06914521e24023c6f30d4e07b400187af1e6e3dbc21d8bad10fe011c064406980d216c44e9406980ce1e0c3c48069001207e42d68a39018a3f52034c5a914a5019e2d485ad14a6027c51c4065803602aa02ec029000301741b5836f000201947a485d900ed019602e836b06de00043d3803e80bb05b4024404b8f461ee2010c55500961bc42aa80210ac201744c282b303ee0f6c0588065288e04c4568406586da0024563405d809600d402e812d0a45017601085610096029c02e8213001217d202ec55900ba15840258555097e01948dc8a33274e3652032c04b097e155436286090b7247246ca85b30caa10a4a19405d809615545e691c32a2100862aa805d0042029c42640218aaa0174025806500ce12fc35893a7004208fc0388b5480cf00a4632836d001238ca032c04b0aaa01741eb83cd00ca019c6f1804e80cf0f5c2758531020a491c0064065809e18cc03280ff020614c2032c04f236a4bfa02ec2b303ee0f6c05384c28097012c2aa8003056607dc1ed80b128a9012e001855500ba261422a812b009600fa02ec5550ad216a42ae81f70e32287a019c03314c2295c02cc6710009015e0048c1c802306cc008404d80ae013400d800280af3d2402b404d8f4e015a00bc3e123b224e4026801680af286c0148019001215c200bc0170a15001e49c800680170f6c005404b8012522a023c4c7031901163d183c2807f01145de803f00b22eea022c01d007e471c5dd403f8012007401f8bb5008a018c5de4045803a00fc5da830f0bbe08f44b3403f843e2ef4022803f1ec22efa01fc7a90eee00fc0d18bb6808b01145c4847f003901162d68044803b007403c8bbc803b007402394490162056c5da401d808e2c4c00480b116ce2ed41b787a302b6023c4f787b9000e00f4160801d241a0d3c4884047808e00240588b67176a0dbc09189ef293e000a023c0b1176a016402b94490102011c02540598f5a02c43db8bb480af01640048057177e01945dd8b13010a03ac02e803d17aa017a02ec085008e015e02e838d00ad0176004805d00063834a24405d962607bc02e40658246517a02ec03d003b087c5da8b6701d60dbc4f794f3177600745db81570005012e025805981622ed2025c03d1626000c26e9449177e01bc075827f024647649a38d9f0aaa10a493488cb114e46b49958bbb28be2eda023c00301d6048c1b98bbf0e8607bca2486b10566123c2aa8bbb028e38345db403f87821614159403d80522de401f8c4d136200f201fc00917c200a4248403d943200241b58be0806b0e7c2e38391071a031c06080352bfa1234249803f2c0900d60ff800c8057174c38540278f46489a00dc57f0b0e161400d81bd0056200c2c3801b0b0a00ac0138a5b005215fc39e81e900ca011c534402b8afe161c2c2801b14a60144025801b0b0e16141ea802b03ba296a015c5870b0a15b42bf804b07aa00a4015801b148e294c39e803514d200f428e81ef008f006450d83270c0e137430f89e3014a))) (q (ReplayFast.packedGroup 5 0x540068b03007a16c4646400d8002003400a8dfd19e6003c04b91dd026a169c660400f801a0054007801129720a3c4a8400f802a00340d9838b0046302c0a8400d800200345fe800d002a37f4001400d8002005400c8dfd19e601ac00a8dfd001a02b404a9631001d00660008b0301fa0d9200ac009002a00a40078019008200041b34019803600a400a8019001d006e01480eb0086005600a800d0036007400480ae803b000467980030b5200dc646401b80022ff40038001160616c41b38c8d0b06007a00ac02900020054679801b16060074269802500250076000801519e6006c581804b0f5e007435b88c50366499c7d58a510ef1007600082bb2156004a00dc001002a33cc0dc85b117fa012c64687d50d62003a00ac0010bb207bc1b3400d800200341b3800100660e4402a400d800200d401480eb00ba00343d181f1074253cc013802105e634345ac86db000a00540ad80130072088c0228049042d0056000803501c5001e01980018052000400d836d002a001c01789a1007d001e00381b9005a006c1b680b1288e006c1b6802d000e06e40278001002a0024017801d0b1a07fc03e82430bea593c015402f8b56001a016c01b06da000400a85b90075006e004801b000e06e40588f15001202c400d805b000e16e42d88bea80371db400d807d0062090c1188007037200b2003c009000e013401780b1154600c4118824300fa00b602881ff0b1a00b401540518d96000a026c76d009a006a003c00700020db400a804d9a6e0062003c00106da00540588a91000e2a24512803b806e000a003c36d01622a4401882430462000400a805100de013436580b1152200c41218001002a01f40318a8b000e15542b1802b03fe0072003c0b1152200240038a9b00764dc4576405186da02c4548844706323192026c02901d5010e19f80608027014c009833f00120104007401380261b52020ca450be9004e01480410086339400780131a0a02fcaad401380ae010402c8043016a31545e3832716a601343d68d0300be004c680404d8082016402180b518aa2f1c1938b5300a201343568d0100be340a020c7af00520194026804080cb010c030cd37001d016602c8061001e0024059406185ee08ca02ccdfd0085010601487af00b20104054899280832f1c52d8009008101660148dfd00961adca42800e80a700a45e3403d8d6a012a012c03d0049014601e8786809b00f4857404b807a3cea007c053001d00de01b81f68093000c04393d6808f3d242c2858b000501163358058807b011439e803d1326000a022c2e3008e00f402287810b1a0eea023c03d0e7a07fc00140458e7a) (q (ReplayFast.packedGroup 3 0x9c26e80150016001498a8aeb23ca0f042d98111001e16c40118029004203b44448f23233a0594006400f8002002c002801b001e00a4008400f844603b44498831068e0024192800e803300140008025002a009c009801909ba0072005c027006e004c1898019004e005400284dd003a002c000401d8656068a00cc01d0b62007a00ac013006a00542d88018804f009c012c0070b72004e0018037004900060008012800b0004002402780021f82012c00128b1008e0008b32804300045c9401f8002323a00ec0011609006e0008a8080330004648401580022c22008c0011531003e0008aaa801b000400683670002) (ReplayFast.packedGroup 1 0x47000e000c38c80008007000404d8002800300040138013001201740ec80168003000421580128003009c26e8013231600640008013004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41370 : (runProg 6 (evenMask 217) (s41370,get4 s41370 0) p41370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h94 h95 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z804 96),Z4803,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1799 100),Z5471,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2506 u110 110),(R Z7093 u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z5741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7287,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4022,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5051,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2177,Z5858,Z2177,Z2177⟩,⟨Z2897,(R Z7815 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u28 Z562 28),Z4594,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u95 Z1484 95),Z5338,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2280,(R Z6876 u116 116),Z2280,Z2280⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z4852,Z864,Z864⟩,⟨(R (R u100 Z1867 100) u116 116),Z5501,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2570,Z7181,Z2570,Z2570⟩⟩,⟨⟨(R Z295 u69 69),Z3799,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),Z4959,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2024,Z5768,Z2024,Z2024⟩,⟨(R Z2771 u125 125),Z7433,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z472,Z4106,Z472,Z472⟩,⟨(R u96 Z1228 96),Z5215,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,(R Z6694 u116 116),Z2210,Z2210⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z596 u92 92),Z4682,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5379,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6896,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z4871,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u109 Z1911 109),Z5548,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2616,(R Z7213 u116 116),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨(R u100 Z2068 100),Z5784,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2831,(R Z7520 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z490,Z4302,Z490,Z490⟩,⟨(R u28 Z1290 28),Z5275,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2232,Z6758,Z2232,Z2232⟩,Z3018⟩,⟨⟨Z663,Z4736,Z663,Z663⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨(R Z2425 u45 45),(R Z6944 u116 116),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z4895,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨(R Z2661 u116 116),Z7247,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5026,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5839,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2863,Z7640,Z2863,Z2863⟩⟩,⟨⟨Z535,Z4386,Z535,Z535⟩,⟨(R u95 Z1384 95),Z5316,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2252,Z6811,Z2252,Z2252⟩,(R u121 Z3056 121)⟩,⟨⟨Z758,Z4777,Z758,Z758⟩,⟨Z1755,Z5424,Z1755,Z1755⟩,⟨Z2461,Z7017,Z2461,Z2461⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4808,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),Z5479,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2518 57),(R Z7116 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z264,Z3775,Z264,Z264⟩,⟨Z1050,Z4941,Z1050,Z1050⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2749,Z7291,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z428 65),Z4034,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5056,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2187 u110 110),Z5866,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7829,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),Z4614,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5366,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2284,(R Z6881 u116 116),Z2284,Z2284⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z4857,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z5507,Z1871,Z1871⟩,⟨(R Z2584 u58 58),Z7194,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,Z4963,Z1077,Z1077⟩,⟨Z2050,Z5772,Z2050,Z2050⟩,⟨(R u126 Z2807 126),(R Z7477 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z478,Z4214,Z478,Z478⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6727,Z2216,Z2216⟩,(R u121 Z2953 121)⟩,⟨⟨Z620,Z4695,Z620,Z620⟩,⟨(R u1 Z1669 1),Z5384,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6900,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,Z4875,Z910,Z910⟩,⟨Z1925,Z5567,Z1925,Z1925⟩,⟨Z2632,Z7221,Z2632,Z2632⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3858,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1126 u94 94),Z5010,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z5788,Z2072,Z2072⟩,⟨Z2850,Z7609,Z2850,Z2850⟩⟩,⟨⟨Z499,Z4310,Z499,Z499⟩,⟨Z1322,Z5292,Z1322,Z1322⟩,⟨Z2236,(R Z6762 u116 116),Z2236,Z2236⟩,(R u57 Z3022 57)⟩,⟨⟨Z683,Z4744,Z683,Z683⟩,⟨(R u100 Z1739 100),Z5407,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2432,(R Z6957 u116 116),Z2432,Z2432⟩,Z3372⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3691,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),Z4899,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1963,Z5716,Z1963,Z1963⟩,⟨Z2665,Z7271,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z3886,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5037,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5843,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2868,(R Z7671 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z544 u79 79),Z4418,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1391 u92 92),Z5321,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2261,(R Z6827 u116 116),Z2261,Z2261⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z781 u32 32),Z4788,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1763,Z5457,Z1763,Z1763⟩,⟨Z2472,Z7030,Z2472,Z2472⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4812,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1851 100),Z5490,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2542 121),(R Z7150 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z3782,Z287,Z287⟩,⟨Z1056,Z4946,Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z5752,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2757,(R Z7305 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,⟨(R u84 Z1220 84),Z5199,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2194,Z5872,Z2194,Z2194⟩,⟨(R Z2925 u116 116),Z7839,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z579,Z4655,Z579,Z579⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5370,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u100 Z2288 100),Z6886,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z4862,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1898,Z5536,Z1898,Z1898⟩,⟨Z2596,Z7198,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z310 7),Z3823,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4969,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2056 u36 36),Z5776,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2815 126),Z7483,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z482,Z4270,Z482,Z482⟩,⟨(R u121 Z1271 121),Z5261,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6744,Z2221,Z2221⟩,(R u121 Z2961 121)⟩,⟨⟨(R u109 Z632 109),Z4703,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1694 65),Z5388,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6913,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z4886,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z5573,Z1931,Z1931⟩,⟨Z2651,(R Z7225 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z5799,Z2076,Z2076⟩,⟨Z2854,Z7617,Z2854,Z2854⟩⟩,⟨⟨Z514,Z4342,Z514,Z514⟩,⟨(R (R Z1340 u92 92) u94 94),Z5297,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2240,Z6780,Z2240,Z2240⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4748,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1744,Z5411,Z1744,Z1744⟩,⟨(R u109 Z2439 109),Z6978,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3708,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4903,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1974 u110 110),Z5732,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2677,Z7275,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z369 71),Z3974,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5041,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u46 Z2141 46),Z5847,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2874,(R Z7687 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z551,Z4562,Z551,Z551⟩,⟨(R u28 Z1410 28),Z5325,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2272,Z6865,Z2272,Z2272⟩,(R u28 Z3081 28)⟩,⟨⟨(R u96 Z796 96),Z4793,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R Z1789 u36 36),Z5462,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2487,Z7038,Z2487,Z2487⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4819,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),Z5494,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2550 121),Z7167,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,Z3787,Z291,Z291⟩,⟨Z1064,Z4950,Z1064,Z1064⟩,⟨(R u71 Z2019 71),Z5757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2766 u125 125),Z7339,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,⟨Z1224,Z5206,Z1224,Z1224⟩,⟨Z2202,Z6030,Z2202,Z2202⟩,⟨(R Z2929 u116 116),(R Z7851 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z590,Z4667,Z590,Z590⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5375,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u109 Z2336 109),Z6890,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u95 Z3257 95)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z4866,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1903,Z5544,Z1903,Z1903⟩,⟨(R Z2610 u116 116),Z7204,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3827,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z4976,Z1103,Z1103⟩,⟨(R u100 Z2061 100),Z5780,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2825,Z7509,Z2825,Z2825⟩⟩,⟨⟨Z486,Z4290,Z486,Z486⟩,⟨(R u121 Z1279 121),Z5271,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6749,Z2225,Z2225⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z652,Z4722,Z652,Z652⟩,⟨(R u65 Z1701 65),Z5399,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2411,Z6928,Z2411,Z2411⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),Z4891,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u46 Z1942 46),Z5586,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2657,Z7240,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5019,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z5810,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2858,Z7629,Z2858,Z2858⟩⟩,⟨⟨Z519,Z4358,Z519,Z519⟩,⟨(R u28 Z1349 28),Z5308,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2245,Z6788,Z2245,Z2245⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z714 7),Z4769,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1751 100),Z5415,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2454,Z6989,Z2454,Z2454⟩,Z3422⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3718,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4927,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z5736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7281 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3994,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5045,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u46 Z2149 46),Z5851,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2878,(R Z7725 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z555,Z4574,Z555,Z555⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5333,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u100 Z2276 100),Z6869,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u96 Z800 96),Z4797,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1793 100),Z5467,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2501 u110 110),Z7050,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u79 79),Z4804,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1805,Z5472,Z1805,Z1805⟩,⟨Z2507,(R Z7105 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z4936,Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z5742,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7288 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4026,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5052,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2183 u110 110),Z5860,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7824,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z4602,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u95 Z1485 95),Z5339,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2281,Z6877,Z2281,Z2281⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4853,Z882,Z882⟩,⟨(R (R u100 Z1868 100) u116 116),Z5502,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2576,Z7183,Z2576,Z2576⟩⟩,⟨⟨(R Z296 u69 69),Z3800,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),Z4960,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨(R u126 Z2800 126),Z7468,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z473,Z4110,Z473,Z473⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z597 u92 92),Z4686,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1659,Z5380,Z1659,Z1659⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6897,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z4872,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u109 Z1914 109),Z5549,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2619,Z7214,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z3835,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,Z5007,Z1121,Z1121⟩,⟨(R u100 Z2069 100),Z5785,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2832,(R Z7562 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z491,Z4305,Z491,Z491⟩,⟨(R u28 Z1291 28),Z5276,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2233,Z6759,Z2233,Z2233⟩,(R u57 Z3019 57)⟩,⟨⟨(R u46 Z667 46),Z4740,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1729,Z5404,Z1729,Z1729⟩,⟨(R u109 Z2428 109),Z6945,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4896,Z958,Z958⟩,⟨Z1957,Z5713,Z1957,Z1957⟩,⟨(R Z2662 u116 116),Z7268,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5027,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5840,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2864,(R Z7641 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z540 u79 79),Z4394,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u95 Z1385 95),Z5317,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2254,Z6815,Z2254,Z2254⟩,(R u121 Z3057 121)⟩,⟨⟨Z765,Z4782,Z765,Z765⟩,⟨Z1756,Z5428,Z1756,Z1756⟩,⟨Z2463,(R Z7020 u116 116),Z2463,Z2463⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4809,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1846 100),Z5480,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2535 121),Z7124,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3776,Z267,Z267⟩,⟨Z1051,Z4942,Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z5747,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2751,(R Z7292 u116 116),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z430 65),Z4038,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),Z5193,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2188 u110 110),Z5868,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2907,(R Z7830 u116 116),Z2907,Z2907⟩⟩,⟨⟨Z568,Z4618,Z568,Z568⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5367,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u100 Z2285 100),(R Z6883 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z888 u20 20),Z4858,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1893 u45 45),Z5508,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7195,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨(R Z2052 u36 36),Z5773,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2809 126),Z7478,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z479,Z4235,Z479,Z479⟩,⟨(R u121 Z1265 121),Z5225,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,(R Z6729 u116 116),Z2217,Z2217⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z621 u45 45),Z4698,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1672 1),Z5385,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6901,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z4883,Z915,Z915⟩,⟨(R u46 Z1926 46),Z5569,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2634,Z7222,Z2634,Z2634⟩⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨(R Z1127 u94 94),Z5011,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2073 100),Z5796,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2851,Z7614,Z2851,Z2851⟩⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨(R (R Z1336 u92 92) u94 94),Z5294,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,Z6763,Z2237,Z2237⟩,(R u57 Z3029 57)⟩,⟨⟨Z689,Z4745,Z689,Z689⟩,⟨(R u100 Z1740 100),Z5408,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2433,Z6964,Z2433,Z2433⟩,Z3373⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3692,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z999 84),Z4900,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,Z5718,Z1969,Z1969⟩,⟨Z2667,Z7272,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),Z3895,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5038,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5844,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2869,(R Z7680 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R Z545 u79 79),Z4535,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1397 28),Z5322,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2269,(R Z6861 u116 116),Z2269,Z2269⟩,Z3069⟩,⟨⟨(R Z783 u32 32),Z4789,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨(R Z2479 u64 64),Z7031,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4815,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),Z5491,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2544 121),Z7155,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z288,Z3783,Z288,Z288⟩,⟨Z1058,Z4947,Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z5754,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2758,Z7306,Z2758,Z2758⟩⟩,⟨⟨Z452,Z4062,Z452,Z452⟩,⟨(R u84 Z1221 84),Z5201,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2196,Z5962,Z2196,Z2196⟩,⟨(R Z2926 u116 116),(R Z7844 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z581,Z4658,Z581,Z581⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5371,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2291,Z6887,Z2291,Z2291⟩,Z3254⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z4863,Z895,Z895⟩,⟨(R u109 Z1899 109),Z5539,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2605,Z7199,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z312 7),Z3824,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4972,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z2057 100),Z5777,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2816 126),(R Z7484 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z483,Z4274,Z483,Z483⟩,⟨(R u121 Z1274 121),Z5266,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,(R Z6746 u116 116),Z2222,Z2222⟩,(R u121 Z2962 121)⟩,⟨⟨(R u109 Z635 109),Z4706,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1695 65),Z5389,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z6915 u116 116),Z2401,Z2401⟩,Z3321⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,⟨(R Z941 u20 20),Z4887,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u46 Z1933 46),Z5574,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2652,Z7226,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,⟨Z2855,Z7624,Z2855,Z2855⟩⟩,⟨⟨Z515,Z4346,Z515,Z515⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨Z2241,Z6785,Z2241,Z2241⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4749,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1746,Z5412,Z1746,Z1746⟩,⟨(R u109 Z2441 109),Z6979,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3386⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3712,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4921,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z1975 u110 110),Z5733,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7276 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z370 71),Z3982,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨(R u46 Z2143 46),Z5848,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2875,(R Z7710 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u28 Z552 28),Z4566,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5326,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2273 100),Z6866,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u28 Z3091 28)⟩,⟨⟨Z797,Z4794,Z797,Z797⟩,⟨(R Z1790 u36 36),Z5463,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2488,Z7040,Z2488,Z2488⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4824,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1862 100),Z5496,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2551 121),(R Z7168 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,Z3789,Z292,Z292⟩,⟨Z1067,Z4951,Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z5758,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2767 u125 125),Z7349,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z467,Z4098,Z467,Z467⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5207,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2204,(R Z6162 u116 116),Z2204,Z2204⟩,⟨(R Z2930 u116 116),(R Z7852 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z593 u92 92),Z4670,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R u95 Z1641 95) 96),Z5376,(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨(R u109 Z2339 109),Z6893,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z4867,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u109 Z1905 109),Z5545,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2611,Z7208,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z317 7),Z3828,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨(R u100 Z2062 100),Z5781,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2826,(R Z7510 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z487,Z4294,Z487,Z487⟩,⟨(R u121 Z1280 121),Z5272,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6751,Z2226,Z2226⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z654,Z4730,Z654,Z654⟩,⟨(R u65 Z1703 65),Z5400,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z6929,Z2418,Z2418⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),Z4892,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,Z5708,Z1951,Z1951⟩,⟨Z2658,Z7241,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5020,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5814,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2859,(R Z7630 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z522,Z4362,Z522,Z522⟩,⟨(R Z1367 u31 31),Z5310,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2246,Z6789,Z2246,Z2246⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z716 7),Z4773,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1752 100),Z5416,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u46 Z2455 46),(R Z6990 u116 116),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3424⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3719,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4930,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z5737,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2719,Z7282,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),Z4006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5046,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2154 46),Z5852,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2884,(R Z7728 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u28 Z556 28),Z4578,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5335,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u100 Z2277 100),Z6870,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u96 Z801 96),Z4798,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1794 100),Z5468,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2502 u110 110),(R Z7051 u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z4806,Z811,Z811⟩,⟨Z1808,Z5474,Z1808,Z1808⟩,⟨(R u57 Z2509 57),Z7114,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3758,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4937,Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5743,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7289,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4030,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),Z5054,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2185 u110 110),Z5862,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7827,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z564,Z4603,Z564,Z564⟩,⟨(R u95 Z1487 95),Z5363,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u100 Z2282 100),Z6878,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z4854,Z883,Z883⟩,⟨(R (R u100 Z1869 100) u116 116),Z5504,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7187,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z297 u69 69),Z3801,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1075 u69 69),Z4961,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2038,Z5770,Z2038,Z2038⟩,⟨(R u126 Z2803 126),Z7469,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,⟨(R u57 Z1239 57),Z5218,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z6714,Z2213,Z2213⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z598 u92 92),Z4690,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1663 1),Z5381,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6898,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z4873,Z907,Z907⟩,⟨(R Z1920 u69 69),Z5552,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2620,Z7219,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z3837,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),Z5008,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,Z5786,Z2070,Z2070⟩,⟨Z2836,(R Z7566 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z492,Z4306,Z492,Z492⟩,⟨(R u28 Z1302 28),Z5278,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2234,Z6760,Z2234,Z2234⟩,(R u57 Z3020 57)⟩,⟨⟨Z679,Z4741,Z679,Z679⟩,⟨(R Z1734 u36 36),Z5405,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u109 Z2429 109),Z6955,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z4897,Z961,Z961⟩,⟨Z1960,Z5714,Z1960,Z1960⟩,⟨(R Z2663 u116 116),Z7269,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3884,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5028,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2865,(R Z7665 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R Z541 u79 79),Z4403,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u95 Z1386 95),Z5318,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2255,(R Z6816 u116 116),Z2255,Z2255⟩,(R u121 Z3058 121)⟩,⟨⟨Z771,Z4783,Z771,Z771⟩,⟨Z1757,Z5429,Z1757,Z1757⟩,⟨(R u46 Z2465 46),Z7027,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4810,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1848 100),Z5488,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2538 121),Z7125,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z269,Z3778,Z269,Z269⟩,⟨Z1053,Z4943,Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z5748,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2752,Z7301,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z431 65),Z4042,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1217 96),Z5197,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨Z2908,Z7831,Z2908,Z2908⟩⟩,⟨⟨Z573,Z4650,Z573,Z573⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5368,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u100 Z2286 100),Z6884,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u84 Z891 84),Z4859,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z5532,Z1894,Z1894⟩,⟨(R (R Z2586 u54 54) u58 58),Z7196,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3809,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,Z4965,Z1082,Z1082⟩,⟨(R Z2053 u36 36),Z5774,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2812 126),(R Z7481 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z480,Z4246,Z480,Z480⟩,⟨(R u121 Z1268 121),Z5228,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6731,Z2219,Z2219⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z625 u45 45),Z4699,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1689 65),Z5386,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6902,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z4884,Z917,Z917⟩,⟨Z1928,Z5570,Z1928,Z1928⟩,⟨Z2635,Z7223,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z335 7),Z3860,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),Z5012,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2074 100),Z5797,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2852,Z7615,Z2852,Z2852⟩⟩,⟨⟨Z503,Z4330,Z503,Z503⟩,⟨(R (R Z1337 u92 92) u94 94),Z5295,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2238,Z6764,Z2238,Z2238⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4746,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u100 Z1741 100),Z5409,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2435,(R Z6969 u116 116),Z2435,Z2435⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3694,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),Z4901,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1971 u110 110),Z5719,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2668,Z7273,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),Z3947,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5039,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨Z2872,(R Z7683 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z546,Z4546,Z546,Z546⟩,⟨(R u28 Z1398 28),Z5323,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2270 100),Z6863,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3071⟩,⟨⟨(R Z784 u32 32),Z4790,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1787 u36 36),Z5459,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2485,(R Z7032 u116 116),Z2485,Z2485⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4816,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1855 100),Z5492,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2547 121),Z7158,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z3784,Z289,Z289⟩,⟨Z1060,Z4948,Z1060,Z1060⟩,⟨(R u71 Z2016 71),Z5755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2761,Z7328,Z2761,Z2761⟩⟩,⟨⟨Z453,Z4082,Z453,Z453⟩,⟨(R u96 Z1222 96),Z5203,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,Z5970,Z2198,Z2198⟩,⟨(R Z2927 u116 116),Z7845,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z583,Z4662,Z583,Z583⟩,⟨(R u95 Z1592 95),Z5372,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u109 Z2332 109),Z6888,(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u95 Z3255 95)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3583,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z4864,Z897,Z897⟩,⟨Z1900,Z5540,Z1900,Z1900⟩,⟨(R Z2607 u116 116),(R Z7200 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4973,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2058,Z5778,Z2058,Z2058⟩,⟨(R u126 Z2818 126),(R Z7488 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z484,Z4278,Z484,Z484⟩,⟨(R u121 Z1276 121),Z5268,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z6747,Z2223,Z2223⟩,(R u121 Z2963 121)⟩,⟨⟨(R u109 Z644 109),Z4707,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),Z5397,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2406,Z6916,Z2406,Z2406⟩,Z3322⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R Z942 u20 20),Z4888,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u46 Z1935 46),Z5575,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2655,Z7231,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z3864,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5017,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z5801,Z2083,Z2083⟩,⟨Z2856,Z7627,Z2856,Z2856⟩⟩,⟨⟨Z517,Z4350,Z517,Z517⟩,⟨(R u28 Z1343 28),Z5304,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2242,Z6786,Z2242,Z2242⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z707 7),Z4750,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),Z5413,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2444,(R Z6980 u116 116),Z2444,Z2444⟩,Z3388⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3713,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4922,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1976 u110 110),Z5734,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7277,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,⟨Z1186,Z5043,Z1186,Z1186⟩,⟨Z2145,Z5849,Z2145,Z2145⟩,⟨Z2876,Z7717,Z2876,Z2876⟩⟩,⟨⟨Z553,Z4570,Z553,Z553⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5329,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2274,(R Z6867 u116 116),Z2274,Z2274⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u96 Z798 96),Z4795,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1791,Z5464,Z1791,Z1791⟩,⟨Z2489,Z7046,Z2489,Z2489⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4849,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5497,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2556,(R Z7172 u116 116),Z2556,Z2556⟩⟩,⟨⟨Z293,Z3793,Z293,Z293⟩,⟨(R Z1070 u69 69),Z4955,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),Z5759,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2769 u125 125),Z7387,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5211,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2207,Z6174,Z2207,Z2207⟩,(R u57 Z2939 57)⟩,⟨⟨Z594,Z4674,Z594,Z594⟩,⟨(R u96 (R u95 Z1642 95) 96),Z5377,(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6894,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z4869,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u109 Z1908 109),Z5546,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2612 u116 116),Z7209,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3829,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5002,Z1108,Z1108⟩,⟨Z2064,Z5782,Z2064,Z2064⟩,⟨Z2827,Z7518,Z2827,Z2827⟩⟩,⟨⟨Z488,Z4295,Z488,Z488⟩,⟨Z1282,Z5273,Z1282,Z1282⟩,⟨Z2228,Z6756,Z2228,Z2228⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z657,Z4734,Z657,Z657⟩,⟨(R u65 Z1704 65),Z5401,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2420,Z6939,Z2420,Z2420⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z4893,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1953,Z5710,Z1953,Z1953⟩,⟨Z2659,Z7244,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1151 u31 31),Z5022,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5815,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2860,Z7631,Z2860,Z2860⟩⟩,⟨⟨Z523,Z4366,Z523,Z523⟩,⟨(R u95 Z1378 95),Z5312,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2248,(R Z6791 u116 116),Z2248,Z2248⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z720 7),Z4774,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1753 100),Z5417,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u46 Z2456 46),Z6991,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3425⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3722,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z4931,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5738,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,(R Z7285 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z4010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u32 32),Z5048,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2160 u58 58),Z5855,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2885,Z7729,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z558 28),Z4582,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5336,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2278,(R Z6872 u116 116),Z2278,Z2278⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z802,Z4799,Z802,Z802⟩,⟨(R u100 Z1796 100),Z5469,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2503 u110 110),(R Z7080 u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4807,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z5476,Z1817,Z1817⟩,⟨(R u57 Z2512 57),Z7115,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1049,Z4938,Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z5744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2748,(R Z7290 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z427 65),Z4031,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5055,Z1212,Z1212⟩,⟨Z2186,Z5864,Z2186,Z2186⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7828 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),Z4610,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5364,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2283 100),(R Z6879 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z4856,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5506,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7189,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z3803,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,Z4962,Z1076,Z1076⟩,⟨Z2044,Z5771,Z2044,Z2044⟩,⟨(R u126 Z2806 126),Z7474,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z477,Z4194,Z477,Z477⟩,⟨(R u57 Z1242 57),Z5219,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,Z6726,Z2214,Z2214⟩,(R u121 Z2952 121)⟩,⟨⟨Z599,Z4694,Z599,Z599⟩,⟨(R u1 Z1666 1),Z5383,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6899 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z4874,Z909,Z909⟩,⟨Z1924,Z5566,Z1924,Z1924⟩,⟨Z2623,Z7220,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),Z5009,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,Z5787,Z2071,Z2071⟩,⟨Z2848,(R Z7576 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z493,Z4307,Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),Z5283,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2235,Z6761,Z2235,Z2235⟩,(R u57 Z3021 57)⟩,⟨⟨Z680,Z4742,Z680,Z680⟩,⟨(R Z1735 u36 36),Z5406,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u109 Z2430 109),Z6956,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z969,Z4898,Z969,Z969⟩,⟨Z1962,Z5715,Z1962,Z1962⟩,⟨(R Z2664 u116 116),(R Z7270 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3885,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2866,Z7670,Z2866,Z2866⟩⟩,⟨⟨Z543,Z4414,Z543,Z543⟩,⟨Z1387,Z5320,Z1387,Z1387⟩,⟨Z2258,Z6817,Z2258,Z2258⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z779 u32 32),Z4785,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1758,Z5454,Z1758,Z1758⟩,⟨(R u46 Z2469 46),(R Z7029 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4811,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1849 100),Z5489,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2541 121),(R Z7126 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z3780,Z270,Z270⟩,⟨Z1054,Z4945,Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z5750,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2755,Z7302,Z2755,Z2755⟩⟩,⟨⟨Z436,Z4046,Z436,Z436⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5198,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2191,Z5871,Z2191,Z2191⟩,⟨Z2914,(R Z7832 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z577,Z4654,Z577,Z577⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5369,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2287,Z6885,Z2287,Z2287⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z4861,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1897 u45 45),Z5535,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2593,Z7197,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z309 7),Z3818,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z4968,Z1088,Z1088⟩,⟨(R Z2055 u36 36),Z5775,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2813 126),Z7482,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z481,Z4254,Z481,Z481⟩,⟨(R u121 Z1270 121),Z5258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6733,Z2220,Z2220⟩,(R u121 Z2957 121)⟩,⟨⟨Z631,Z4702,Z631,Z631⟩,⟨(R u65 Z1692 65),Z5387,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6910,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z4885,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z1929 46),Z5572,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2637,Z7224,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R u100 Z2075 100),Z5798,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2853,(R Z7616 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨(R Z1339 u94 94),Z5296,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z6772,Z2239,Z2239⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4747,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1743,Z5410,Z1743,Z1743⟩,⟨(R u109 Z2438 109),Z6976,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3696,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z4902,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1972 u110 110),Z5723,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2671,Z7274,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z368 71),Z3955,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2138,Z5846,Z2138,Z2138⟩,⟨Z2873,Z7684,Z2873,Z2873⟩⟩,⟨⟨(R u28 Z549 28),Z4554,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1404 28),Z5324,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2271,Z6864,Z2271,Z2271⟩,(R u28 Z3080 28)⟩,⟨⟨Z795,Z4792,Z795,Z795⟩,⟨(R Z1788 u36 36),Z5461,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2486,(R Z7036 u116 116),Z2486,Z2486⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4817,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1857 100),Z5493,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2548 121),(R Z7165 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,Z3786,Z290,Z290⟩,⟨Z1062,Z4949,Z1062,Z1062⟩,⟨(R u71 Z2018 71),Z5756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2764,Z7337,Z2764,Z2764⟩⟩,⟨⟨Z456,Z4086,Z456,Z456⟩,⟨(R u96 Z1223 96),Z5205,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2200,Z6010,Z2200,Z2200⟩,⟨Z2928,(R Z7846 u116 116),Z2928,Z2928⟩⟩,⟨⟨Z585,Z4666,Z585,Z585⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5373,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u109 Z2334 109),Z6889,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u95 Z3256 95)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z4865,Z899,Z899⟩,⟨(R u109 Z1902 109),Z5542,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2608 u116 116),Z7201,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4975,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2059,Z5779,Z2059,Z2059⟩,⟨Z2821,Z7508,Z2821,Z2821⟩⟩,⟨⟨Z485,Z4286,Z485,Z485⟩,⟨(R u121 Z1277 121),Z5270,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z6748,Z2224,Z2224⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4714,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),Z5398,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2407,Z6925,Z2407,Z2407⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3647,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4889,Z943,Z943⟩,⟨Z1937,Z5579,Z1937,Z1937⟩,⟨Z2656,(R Z7236 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5018,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,(R Z7628 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z518,Z4351,Z518,Z518⟩,⟨(R u28 Z1344 28),Z5305,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2243,Z6787,Z2243,Z2243⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z710 7),Z4768,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),Z5414,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2452 u79 79),Z6988,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3390⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3716,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4926,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1977,Z5735,Z1977,Z1977⟩,⟨(R (R Z2691 u20 20) u36 36),Z7278,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,⟨Z1198,Z5044,Z1198,Z1198⟩,⟨(R u46 Z2147 46),Z5850,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2877,Z7723,Z2877,Z2877⟩⟩,⟨⟨(R u28 Z554 28),Z4571,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1447,Z5330,Z1447,Z1447⟩,⟨Z2275,Z6868,Z2275,Z2275⟩,(R Z3118 u116 116)⟩,⟨⟨Z799,Z4796,Z799,Z799⟩,⟨(R u100 Z1792 100),Z5466,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2498,Z7049,Z2498,Z2498⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z4850,Z859,Z859⟩,⟨(R u100 Z1866 100),Z5500,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2560,Z7173,Z2560,Z2560⟩⟩,⟨⟨(R Z294 u69 69),Z3795,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),Z4956,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2023 71),Z5760,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2770 u125 125),Z7429,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z470,Z4103,Z470,Z470⟩,⟨(R u84 Z1227 84),Z5212,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2209,Z6322,Z2209,Z2209⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z595 u92 92),Z4675,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1652 96),Z5378,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6895,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z4870,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1909,Z5547,Z1909,Z1909⟩,⟨Z2613,Z7211,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨(R u100 Z2067 100),Z5783,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2830,Z7519,Z2830,Z2830⟩⟩,⟨⟨Z489,Z4298,Z489,Z489⟩,⟨Z1288,Z5274,Z1288,Z1288⟩,⟨Z2230,Z6757,Z2230,Z2230⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u46 Z659 46),Z4735,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1706,Z5402,Z1706,Z1706⟩,⟨(R Z2423 u45 45),Z6941,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z4894,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1954,Z5711,Z1954,Z1954⟩,⟨(R Z2660 u116 116),(R Z7246 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5023,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2862,Z7639,Z2862,Z2862⟩⟩,⟨⟨Z529,Z4382,Z529,Z529⟩,⟨(R u95 Z1379 95),Z5313,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2249,Z6792,Z2249,Z2249⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z723 7),Z4775,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),Z5421,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2459,Z7015,Z2459,Z2459⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z4934,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z5740,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7286,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4014,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5049,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2166,Z5856,Z2166,Z2166⟩,⟨Z2888,(R Z7732 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u28 Z560 28),Z4586,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5337,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u100 Z2279 100),Z6873,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u96 Z803 96),Z4802,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1797 100),Z5470,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2504 u110 110),Z7092,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41370 ok41370)
