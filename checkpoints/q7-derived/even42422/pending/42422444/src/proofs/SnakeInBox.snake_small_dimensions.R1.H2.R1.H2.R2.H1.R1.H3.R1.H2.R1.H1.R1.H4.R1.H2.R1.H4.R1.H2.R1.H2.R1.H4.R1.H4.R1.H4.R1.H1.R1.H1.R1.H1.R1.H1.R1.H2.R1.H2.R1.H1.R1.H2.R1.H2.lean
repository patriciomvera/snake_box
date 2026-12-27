import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s37717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7305586274501646270484) (lf 90117)) (node (lf 1335331) (lf 1035913683047514136) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 126458870415456) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643239) (lf 9372063010803357253738) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 900799099506311300) (lf 3391859) (lf 7969732112650693017622) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 136347495596056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595147913) (lf 1008906378532012084) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485287) (lf 1103490771497566246) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879456909) (lf 1053928084040663068) (lf 127556100014112) (lf 11879456909)) (node (lf 105564995944592) (lf 9371783744745506291740) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008919579920498832) (lf 1144014369366655030) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 9187586568371679461560) (lf 6051207670890045292552) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 32437673631771) (lf 864793387331960843) (lf 891817192172601406) (lf 32437673631771)) (node (lf 855787295844155546) (lf 16643981364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 794701) (lf 8412634141893413404744) (lf 794701) (lf 794701)) (node (lf 3195157) (lf 7231790286609372577804) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3457353) (lf 8191093040436098662420) (lf 1597573)) (node (lf 1351717) (lf 15704342552) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 900814488306352172) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266164902) (lf 1103512759717183496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 891813891356016662) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 102265050841116) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328513094792527882) (lf 1116998268757737524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3014704) (lf 1103500667773452336) (lf 3014704) (lf 3014704))) (node (node (lf 10403111059) (lf 13690830859) (lf 855785095276511268) (lf 10403111059)) (node (lf 169328347742228) (lf 918820091528314908) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973385237) (lf 900822185693216826) (lf 5973385237) (lf 5973385237)) (node (lf 141304358887647) (lf 891787497707929608) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18143888236557) (lf 1116998268757737483) (lf 1071975470918910040) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 12482936890) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 1008918473160163404) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 1044917586317459468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 1071957876316946452) (lf 4630585349)) (node (lf 56628540203047) (lf 125351036878872) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 8264979109117012951084) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 1103472078725873686) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 105557411430411) (lf 1044953870872805398) (lf 253969)) (node (lf 3288719399) (lf 7379472334386467536924) (lf 3288719399) (lf 3288719399)) (node (lf 15906480331) (lf 139646433148980) (lf 15906480331) (lf 15906480331)) (node (lf 2040053) (lf 134705745264708) (lf 2040053) (lf 2040053))) (node (node (lf 85771907383428) (lf 17046790270) (lf 7305793449980110340134) (lf 85771907383428)) (node (lf 105015642742935) (lf 9150593952646429409308) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 9371954898024021098554) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018049) (lf 7231916385199915925512) (lf 17249018049) (lf 17249018049))) (node (node (lf 846763051944411276) (lf 5772050443) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200551866527) (lf 136352327729216) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806339) (lf 128649974693972) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 828753600296828940) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 828747003898052630) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1116998268757737496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035941177416278150) (lf 9371864818334892130348) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726061) (lf 16443572256) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695883) (lf 85771235524636) (lf 972867685371379744) (lf 1695883)) (node (lf 12819226791) (lf 1035913683047710748) (lf 12819226791) (lf 12819226791)) (node (lf 1827023) (lf 9150449851752004452406) (lf 1827023) (lf 1827023)) (node (lf 17114783927) (lf 828739306377019400) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065692762246) (lf 112155286732811) (lf 7969885246033140170794) (lf 100065692762246)) (node (lf 1531963) (lf 125355869110316) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1008911876090396736) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 7969885227341442498568) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744825) (lf 136353133035596) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603336999258325028) (lf 1144042956669141076) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 7305766414088694906892) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 828747003763834900) (lf 155655)) (node (lf 3422904355) (lf 11543085080) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 128658162139236) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 134699301470216) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1138699) (lf 3408249) (lf 7231871356900223533078) (lf 1138699)) (node (lf 24741897609229) (lf 126450683002904) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 864793387331960884) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773485231) (lf 134705745018918) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1450129) (lf 11543863340) (lf 972886377069330464) (lf 1450129)) (node (lf 3557187603) (lf 8265006121918684200988) (lf 3557187603) (lf 3557187603)) (node (lf 123158994157712) (lf 9371954895824997842998) (lf 123158994157712) (lf 123158994157712)) (node (lf 2105533) (lf 7231799291609604079624) (lf 2105533) (lf 2105533))) (node (node (lf 87421711769747) (lf 102260219002891) (lf 972885284000301124) (lf 87421711769747)) (node (lf 12685107373) (lf 109963377180726) (lf 12685107373) (lf 12685107373)) (node (lf 630813) (lf 1053952271081701448) (lf 630813) (lf 630813)) (node (lf 3211543) (lf 8191020978444014092300) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3260747) (lf 7969741118750436147220) (lf 1597575)) (node (lf 55528894341157) (lf 900814488306286616) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1116987273641361452) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835915977) (lf 1103464382010146836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479126669) (lf 85771235328007) (lf 1071957876451164182) (lf 112710479126669)) (node (lf 103915728511117) (lf 10469670940) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206375243971) (lf 1026930672914726964) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 134703463465030) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 1138772) (lf 127555698196516) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 8633995046589074866204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 8633995063081749282874) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388927) (lf 7969732104954111623176) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888187405) (lf 1117002667811340360) (lf 7969885257028256448574) (lf 18143888187405)) (node (lf 106115691405487) (lf 126456320278586) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 1117004865827668044) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 828747003226963980) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3211615) (lf 7969876226739257507860) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 100061195714584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 7379562415175108132908) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900137643) (lf 1103489670912180246) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385031) (lf 5637341195) (lf 882790193923620890) (lf 385031)) (node (lf 4228243499) (lf 8486276978811053899804) (lf 4228243499) (lf 4228243499)) (node (lf 13758931085) (lf 1144037459110920244) (lf 13758931085) (lf 13758931085)) (node (lf 8121147495) (lf 134705745281094) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 918828887084204043) (lf 1044943976341749798) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 9371981903129110954012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 900825484228100160) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 855785093397463048) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 128652189450324) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751548590) (lf 13422477384) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15772459235) (lf 1035951066443415636) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 7453250294686092181516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3457387) (lf 738672804677025814) (lf 319495)) (node (lf 102816082665643) (lf 1117002666804314136) (lf 102816082665643) (lf 102816082665643)) (node (lf 40136939708425) (lf 1116987273641623596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1067481769849749676) (lf 1103486373316771876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433759) (lf 837755301926486044) (lf 909820588183601184) (lf 1433759)) (node (lf 35737416622125) (lf 7084369465202851627036) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 9150485880549023481910) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 5534689829625983565832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13745439023113) (lf 9060401204) (lf 972878686393663536) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 139649520484396) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644776136) (lf 1116998268757901376) (lf 16644776136) (lf 16644776136)) (node (lf 3326217) (lf 1044953869933281288) (lf 3326217) (lf 3326217))) (node (node (lf 35736342749213) (lf 1144039658134208523) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305118384) (lf 15301640276) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307766132933) (lf 1053967664244621398) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 7969885229540465754124) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 101165002129428) (lf 286739)) (node (lf 12013838499) (lf 12885426200) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 136354877866086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 134702523547656) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 3539321) (lf 7969759134248457289750) (lf 614411)) (node (lf 1351104630041640972) (lf 1035953265466703896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15638012041) (lf 1035930175722176564) (lf 15638012041) (lf 15638012041)) (node (lf 1144045712696983726) (lf 1103490771766001706) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5570207763) (lf 12482723851) (lf 828753601907441700) (lf 5570207763)) (node (lf 12282388627) (lf 7527172387765978988572) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 9371981917422762115126) (lf 5839151123) (lf 5839151123)) (node (lf 140753864851644) (lf 8191029983444245594120) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10537361555) (lf 1053944574500093963) (lf 909835988728627270) (lf 10537361555)) (node (lf 12684992669) (lf 123157516910646) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393488019486) (lf 1053952271081717832) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326231) (lf 6124994649384040972300) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7969786154746709934100) (lf 1335443)) (node (lf 125905692565667) (lf 1053936877918584856) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 7527091331768779194412) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 1103478675661520916) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 1105944) (lf 7305793441184017317910) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 126454307012636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246211) (lf 5772050484) (lf 15772246211) (lf 15772246211)) (node (lf 2007219) (lf 16443572408) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 15033491552) (lf 855785095410728998) (lf 29139004465171)) (node (lf 105015777091751) (lf 1026906483659014172) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470535) (lf 1026922976333430842) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708850118846) (lf 7305658325498614562824) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10477894764999764770828) (lf 112155958018059) (lf 1044943978355015748) (lf 10477894764999764770828)) (node (lf 106115691372703) (lf 109964048269376) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321433) (lf 9371954907919625748556) (lf 15101321433) (lf 15101321433)) (node (lf 3211559) (lf 8781343810401557757964) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 8191246162823429537812) (lf 10000343173)) (node (lf 127005875364007) (lf 102260219002904) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 9150449846254446313516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207851638955) (lf 134705744920602) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 126452897726488) (lf 7453250302382673575962) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 837755296490618908) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7527109351664846848054) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 1103512765085892696) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 1053936877918584843) (lf 7969786166841337839658) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 918839882737614912) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 999900281473581064) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 139646433132555) (lf 4228112411) (lf 4228112411)) (node (lf 9371806279240076607646) (lf 136352864600136) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007363) (lf 1035953265466703956) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 7231916387398939181068) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3309935) (lf 855766396733489174) (lf 1368199)) (node (lf 129205167038635) (lf 1026932871938015256) (lf 129205167038635) (lf 129205167038635)) (node (lf 1477229061188648968) (lf 9371954890327439704108) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7449960527) (lf 1103500666968145956) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 85770967351324) (lf 972874282441244704) (lf 1187857)) (node (lf 4362477585) (lf 8264961085922410414108) (lf 4362477585) (lf 4362477585)) (node (lf 13893214409) (lf 100061330178102) (lf 13893214409) (lf 13893214409)) (node (lf 136905775456473) (lf 828743704423596040) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48929945346057) (lf 136347495333899) (lf 7969876242132420296752) (lf 48929945346057)) (node (lf 105016045559979) (lf 13422362676) (lf 105016045559979) (lf 105016045559979)) (node (lf 14966939803) (lf 8412724209487914467392) (lf 14966939803) (lf 14966939803)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777233) (lf 774704900767711256) (lf 53328528777233) (lf 53328528777233)) (node (lf 1153027620231119024) (lf 17046683732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003074085041039229092) (lf 8634103170363527299168) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 5682272796012252938260) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 999880487445200916) (lf 1106053)) (node (lf 15235080355) (lf 704536) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 139654620758136) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394310) (lf 1103492968507588616) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1663115) (lf 3359103) (lf 7305703369191469744150) (lf 1663115)) (node (lf 130304007577771) (lf 1144040757645852696) (lf 130304007577771) (lf 130304007577771)) (node (lf 58829174317131) (lf 918839882200645684) (lf 58829174317131) (lf 58829174317131)) (node (lf 9372022478413690945710) (lf 1103512761998884906) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 13422878792) (lf 828759099465662500) (lf 10134659219)) (node (lf 29140480991253) (lf 8412616103305648078876) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 7527136375461634375738) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563640382) (lf 7305604282303086018568) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12550627475) (lf 918839882200645643) (lf 1071965575314260038) (lf 12550627475)) (node (lf 35738356244527) (lf 139650191573046) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 9150611991234194735176) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 7305586270103599759372) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3359063) (lf 891813891221798932) (lf 1089541)) (node (lf 1026915284114751620) (lf 109955995041816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 9371765739143089799212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 1103500665894404116) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 9060122648) (lf 7453376400973216923670) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 774704901304713244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 136347495596084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 134705745215550) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 15704342539) (lf 972878685722574886) (lf 46732801187861)) (node (lf 135802102669479) (lf 1144000075715477532) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1144016568389894202) (lf 1777753) (lf 1777753)) (node (lf 17249067257) (lf 7969759126551875895304) (lf 17249067257) (lf 17249067257))) (node (node (lf 103914386137229) (lf 1117004865827602443) (lf 1071984267951456326) (lf 103914386137229)) (node (lf 105015911309487) (lf 123158187999296) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589668568) (lf 9372062994310682837068) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326247) (lf 909804095509102604) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 8781623037976501747732) (lf 11074117765)) (node (lf 1035927981531652230) (lf 105558753935384) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 8412616112101741101100) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062978719843958954) (lf 16443179040) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 10469212171) (lf 891813891624452122) (lf 1433745)) (node (lf 16040468655) (lf 85767544537116) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 9150422830154240180278) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 5534653800828964536328) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279781031942) (lf 100059182432267) (lf 972878685991010346) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 112161729380396) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 8633995066380284166208) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 7969849198544423469064) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 136348502523990) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 123158993305676) (lf 175926223028256) (lf 175926223028256)) (node (lf 8634112179769926238370) (lf 1053968763756265556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 882806691430170636) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 999881586956828694) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 123151745450008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 864791188308672564) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 1103478676869480486) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731785) (lf 85771235803164) (lf 118759604551712) (lf 2214731785)) (node (lf 864788446912544912) (lf 7084387479601361141788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13758963857) (lf 1053942375477051446) (lf 13758963857) (lf 13758963857)) (node (lf 136904835801273) (lf 8191020976244990836744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48930482233353) (lf 100064886947894) (lf 1044943977012838448) (lf 48930482233353)) (node (lf 105015911276699) (lf 15033172020) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899822746) (lf 9372062987713613070400) (lf 14899822746) (lf 14899822746)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303))) (node (node (lf 87045020344130017658339344) (lf 900805692213133336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 15704342614) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 9371999954911015813216) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 6272568606372032331796) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7969669061156398088212) (lf 155653)) (node (lf 2617548835) (lf 1053928081825431576) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 128657893703776) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 1103458883646619656) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 900799099506311300) (lf 3424627) (lf 8191093041535610290198) (lf 900799099506311300)) (node (lf 1417261) (lf 139646433132568) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1026920777309929524) (lf 14564270277) (lf 14564270277)) (node (lf 131407411994831) (lf 1103492970520854566) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187981) (lf 1116978477548142603) (lf 891820483057057824) (lf 1187981)) (node (lf 1466419) (lf 7379562406379015110684) (lf 1466419) (lf 1466419)) (node (lf 113263389507728) (lf 8412724203990356328502) (lf 113263389507728) (lf 113263389507728)) (node (lf 9445854496202495295672) (lf 6124994647185017716744) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85231410240267290920763402) (lf 900822189115768890) (lf 972881985465417790) (lf 85231410240267290920763402)) (node (lf 846779546229620890) (lf 17046683700) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794653) (lf 9150503904843137646664) (lf 794653) (lf 794653)) (node (lf 3227925) (lf 7305577262904345001996) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3162443) (lf 1044925283435839508) (lf 1138823)) (node (lf 29140078338083) (lf 16643981336) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 918828887084269612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1103463281961631756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 972878684648833046) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 105563585773596) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 1144019866924613684) (lf 13893214411) (lf 13893214411)) (node (lf 974947) (lf 134705745100848) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 688135) (lf 882806693040783396) (lf 12013723795)) (node (lf 1499191) (lf 8265060165114212745244) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 900822185827434554) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358887615) (lf 972852292208558088) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214830107) (lf 918844280247222283) (lf 130857454469230) (lf 2214830107)) (node (lf 96114251527134608588390430) (lf 12482953274) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114587343) (lf 1026932871938080844) (lf 17114587343) (lf 17114587343)) (node (lf 3178785) (lf 8781325796003048243212) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 7305766418486741418004) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 126450682724376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56629748359235) (lf 8633913990591875072044) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630361895557480490) (lf 1103473178237517846) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385041) (lf 109960223064088) (lf 8781623039076013375510) (lf 385041)) (node (lf 4228259887) (lf 7527046286976412385308) (lf 4228259887) (lf 4228259887)) (node (lf 13758980237) (lf 1026943867054456884) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 1103512763743715396) (lf 2007269) (lf 2007269))) (node (node (lf 85771907383428) (lf 94561490010123) (lf 7969876236634862157862) (lf 85771907383428)) (node (lf 135802505322663) (lf 8486529180390187106332) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 9371972912422530613306) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 7305703361494888349704) (lf 17248821441) (lf 17248821441))) (node (node (lf 103364630315148) (lf 9328836692) (lf 103364630315148) (lf 103364630315148)) (node (lf 140200551833775) (lf 139650862661696) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181492323) (lf 136347495612500) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 8191102043237306908684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3359083) (lf 7231817313704694988822) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 109956800512024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035941177349128326) (lf 94563772039212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 1103473179177041956) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 819740897712504839) (lf 127554354970656) (lf 1302663)) (node (lf 16040452263) (lf 1116978477548339228) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 9371810780636921724982) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 7305541231908302716936) (lf 16577781943) (lf 16577781943))) (node (node (lf 100066162565254) (lf 9060384820) (lf 7969903260431649685546) (lf 100066162565254)) (node (lf 34638576115755) (lf 126455380754476) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354476007624) (lf 1026926274868314176) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 8191246156226359771144) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 1144037459110920203) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 139651667968076) (lf 141300197744817) (lf 141300197744817)) (node (lf 1603336999258325028) (lf 1144050653250650196) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 7453340366678639755276) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 7231817312605183361044) (lf 155659)) (node (lf 6644129827) (lf 426008) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 136354743648356) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 1103472077786349576) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 106507) (lf 3424633) (lf 7305658333195195957270) (lf 106507)) (node (lf 26941055082509) (lf 136347495612440) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 918836583665713204) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452495) (lf 1103512761730449446) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 425995) (lf 127556636950560) (lf 1204243)) (node (lf 3959873587) (lf 8412580074508629049372) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8486529194683838267446) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 7305586267904576503816) (lf 2007277) (lf 2007277))) (node (node (lf 102815008792731) (lf 102263910203450) (lf 999906881764573252) (lf 102815008792731)) (node (lf 12685107357) (lf 112162400469046) (lf 12685107357) (lf 12685107357)) (node (lf 1567305452520833052) (lf 1117002666804412488) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 3227927) (lf 1044916486805815308) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3293515) (lf 7453250299084138692628) (lf 1204363)) (node (lf 55528894275589) (lf 94563637493784) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 1144008871808237612) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 134700106776596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552868493) (lf 85770966892568) (lf 7305766419586253045782) (lf 112711552868493)) (node (lf 130304007577741) (lf 10469687324) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 112155823800372) (lf 15772262603) (lf 15772262603)) (node (lf 2023669) (lf 134703731900490) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 1106006) (lf 1044942876695887908) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 9150503880653881835548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 9371864826031473524794) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310257855) (lf 1044925282630533128) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214830101) (lf 1144024265575612488) (lf 1044943977952362558) (lf 2214830101)) (node (lf 106115691405471) (lf 128655343566906) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338081) (lf 1144026463994544204) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 7231817308207136849932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 8191237155624174780436) (lf 4630683653)) (node (lf 100617059360931) (lf 100061329932312) (lf 100617059360931) (lf 100617059360931)) (node (lf 98530627489893313900199942) (lf 864785692092792876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962059) (lf 1103490770423824406) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 9328820248) (lf 891797393312579610) (lf 385055)) (node (lf 7449468971) (lf 8633850931400998748188) (lf 7449468971) (lf 7449468971)) (node (lf 15906480269) (lf 1144039658134208564) (lf 15906480269) (lf 15906480269)) (node (lf 8121147479) (lf 134705745313866) (lf 8121147479) (lf 8121147479))) (node (node (lf 10470203524) (lf 94563637493771) (lf 1044953871946547238) (lf 10470203524)) (node (lf 9076653869361651925142) (lf 9150638988642703196188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 900825484362317888) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 882806691161735176) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 136347495596043) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751548574) (lf 123158724870216) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369789635) (lf 1053965465221333076) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 7969759128750899150860) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3539307) (lf 747680004065984534) (lf 581639)) (node (lf 129204361732267) (lf 1144024264971190296) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964745) (lf 1144008871808499756) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1103489671851704356) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 864776894657298443) (lf 1071950177184858144) (lf 1695903)) (node (lf 4362477615) (lf 7379517370382741323804) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 918834385179476022) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 5682263782215928414216) (lf 25233924214) (lf 25233924214))) (node (node (lf 48929945346069) (lf 5771788299) (lf 127555698294832) (lf 48929945346069)) (node (lf 1414164371814563866) (lf 12214255668) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136354476007624) (lf 1144019866924777536) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 8781623031379431981064) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749209) (lf 1117021358502264843) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595545776) (lf 15435874388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307766132901) (lf 1117019159478976598) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 8191246158425383026700) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 882786895388737556) (lf 548883)) (node (lf 15235063971) (lf 13422362648) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 139653412798566) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 1103486371437723656) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155211) (lf 3187075) (lf 8781415873493153955862) (lf 1155211)) (node (lf 1351106279510409228) (lf 1053967664244621336) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128107668906121) (lf 1053944574500094004) (lf 128107668906121) (lf 128107668906121)) (node (lf 1076488969238724782) (lf 1103492970789290026) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812127763) (lf 12483387450) (lf 828755800930730020) (lf 1812127763)) (node (lf 12550824099) (lf 900805693018800156) (lf 12550824099) (lf 12550824099)) (node (lf 12470386349580669698066) (lf 9150639002936354357302) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2089087) (lf 1044917586049024008) (lf 2089087) (lf 2089087))) (node (node (lf 12550643867) (lf 1116994970222805003) (lf 972886383511928902) (lf 12550643867)) (node (lf 864795044787617948) (lf 125356540198966) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913288357932668928030) (lf 1117002666804428872) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408153) (lf 6272568601973985820684) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3473749) (lf 1044931880505704468) (lf 1597587)) (node (lf 125905692565637) (lf 1116987273641295896) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 819749695819005996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 134702523645972) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552966797) (lf 196619) (lf 7969876227838769135638) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 128653330300956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634004080183119200394) (lf 123151745450036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023651) (lf 134706147819630) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 15033171979) (lf 882806693175001126) (lf 29139004497941)) (node (lf 105015777091735) (lf 1035913683047972892) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 1035930175722389562) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708849987774) (lf 7969741112153366380552) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86322065875085) (lf 1008918473160097803) (lf 1044953873959813188) (lf 86322065875085)) (node (lf 140200686117047) (lf 112163071557696) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345490649) (lf 9150611993433217990732) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 101164465258508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 1044943975133790228) (lf 11074084997)) (node (lf 819750800901554310) (lf 102260353220632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 9371810775139363586092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690250) (lf 134701180551200) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 128649974185995) (lf 7969759136447480545306) (lf 1187979)) (node (lf 11879702699) (lf 864776894657495068) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 837769591886659638) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 134705745477726) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 1044931881982099498) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 102266124582956) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 918839882871832640) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 127555697967112) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 125353386082390) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1053967664244621396) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 7453277316283856453644) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3375473) (lf 882787994900365334) (lf 1630343)) (node (lf 102816082649251) (lf 1117004865827602456) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512069) (lf 9150638997438796218412) (lf 13490512069) (lf 13490512069)) (node (lf 7449960495) (lf 1103503965503078436) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957193) (lf 85767544340491) (lf 104465953177632) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8412535038512355262492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101190349) (lf 1008906378532257846) (lf 15101190349) (lf 15101190349)) (node (lf 136905775456441) (lf 7231790284410349322248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143619751945) (lf 139646432870411) (lf 8191237171017337569328) (lf 18143619751945)) (node (lf 105016045559963) (lf 13690830900) (lf 105016045559963) (lf 105016045559963)) (node (lf 14161633435) (lf 9150593972437638709312) (lf 14161633435) (lf 14161633435)) (node (lf 3326221) (lf 666609712812425228) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 819740897712504856) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620096901296) (lf 15033172054) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003056068993060733092) (lf 9150612004428334268512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 675621310113693716) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 127553281196052) (lf 1138821)) (node (lf 12013887651) (lf 15033171992) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 819749693805723692) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 1103500665089097736) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 3383707) (lf 7969786155846221561878) (lf 1155085)) (node (lf 103915460059301) (lf 94568469331996) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175202411205714526218) (lf 105558753935412) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3014766) (lf 134702523875376) (lf 3014766) (lf 3014766))) (node (node (lf 10403094675) (lf 13422911560) (lf 7231916400593078714404) (lf 10403094675)) (node (lf 169328347856932) (lf 8486403079600620503068) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933445) (lf 864793388674187322) (lf 5704933445) (lf 5704933445)) (node (lf 1720444884563509310) (lf 7453178234893030866952) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6862900449933387776138) (lf 105558753935371) (lf 127556906319946) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 105565599039546) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603743) (lf 8634112164368642523208) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3408215) (lf 972878684514615316) (lf 872488965)) (node (lf 125355399856260) (lf 5637570584) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026930679425286276) (lf 7084387488397454164012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 1103503964429336596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 9328558104) (lf 7969885235038023893014) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 6715389547731715719196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996941) (lf 139646433132596) (lf 5167996941) (lf 5167996941)) (node (lf 1859763) (lf 1103512763341062206) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 15704612970) (lf 999900283486847014) (lf 46732801122309)) (node (lf 135802102669463) (lf 1035913683047989276) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 8412724206189379584058) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 1044928581165465608) (lf 17249067233) (lf 17249067233))) (node (node (lf 86321998758028) (lf 1144026463994478599) (lf 1071984269159415896) (lf 86321998758028)) (node (lf 105015911309471) (lf 125357211287616) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 123151745466452) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 972854491231813644) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 1044957169273520148) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 105558888153112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927851487757353094) (lf 918828887621337132) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071985919098699946) (lf 134703328296992) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 774704900767711243) (lf 999900282681540634) (lf 1695889)) (node (lf 11745452199) (lf 85767678754844) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 7527136373262611120182) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 5682227753418909384712) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985488019) (lf 102258474123275) (lf 127555698245674) (lf 100615985488019)) (node (lf 16644513974) (lf 11543412780) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769369) (lf 9150503900445091135552) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 1044939576281907208) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 136348770959446) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 125358016593996) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 1117019159478976596) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 891813890684928012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 127553415413782) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 125351037141016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 918834384642424884) (lf 15638012103) (lf 15638012103)) (node (lf 69826438324327) (lf 134702523793446) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 122058139484192) (lf 3288473609)) (node (lf 105564995961004) (lf 7527109337371195686940) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101173905) (lf 1116992771199762486) (lf 15101173905) (lf 15101173905)) (node (lf 9445854497302812360920) (lf 1044916486537379848) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573015638421454868) (lf 100061329932299) (lf 1044953872617635888) (lf 10330573015638421454868)) (node (lf 105015911211163) (lf 15301640244) (lf 105015911211163) (lf 105015911211163)) (node (lf 14094516378) (lf 918844280784126024) (lf 14094516378) (lf 14094516378)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687))) (node (node (lf 87046200935750735069642768) (lf 918820090991050776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570601027) (lf 16643981398) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 9372063005305799114848) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 6493929535256949604372) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 8191029990041315360788) (lf 286725)) (node (lf 2885984291) (lf 1116978477548142616) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 136354475212896) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 1103463281693196296) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 109960357789828) (lf 3252619) (lf 1044925283570057238) (lf 109960357789828)) (node (lf 26941055131685) (lf 123151745466392) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 1035927976698888244) (lf 15638012101) (lf 15638012101)) (node (lf 131407411994799) (lf 1103500667102363686) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 1144000075715018763) (lf 999906875724562464) (lf 11879456905)) (node (lf 3691421747) (lf 7527136358968959959068) (lf 3691421747) (lf 3691421747)) (node (lf 123159128408208) (lf 8634085132875273601078) (lf 123159128408208) (lf 123159128408208)) (node (lf 2105589) (lf 6493929528659879837704) (lf 2105589) (lf 2105589))) (node (node (lf 10404098780955983101962) (lf 918836583665713163) (lf 1071961177267748926) (lf 10404098780955983101962)) (node (lf 855786745484361882) (lf 102266795671606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 696397) (lf 109956934828104) (lf 696397) (lf 696397)) (node (lf 3277077) (lf 7453151215494289850380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3195211) (lf 828753600833699860) (lf 1204359)) (node (lf 55528894275619) (lf 17046683672) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 94563637559340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 1103490769752735756) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 86321394720901) (lf 3539327) (lf 999900282413105174) (lf 86321394720901)) (node (lf 97318390243469) (lf 109961632350236) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509478091) (lf 109956800512052) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 1103512762401538096) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1106004) (lf 891813892295540772) (lf 14161207443)) (node (lf 34638307581975) (lf 8412634117704157593628) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 918836584202731578) (lf 5704818709) (lf 5704818709)) (node (lf 141304358756543) (lf 127552475889672) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15944730714125) (lf 109956800512007) (lf 8191237178713918963774) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 123157785346106) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587295) (lf 1035940071327039564) (lf 17114587295) (lf 17114587295)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3342685) (lf 7969849205141493235732) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 136347495333912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 9150422824656682041388) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407546245323) (lf 1103478675795738646) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647185) (lf 112155286503435) (lf 1044957169407737878) (lf 647185)) (node (lf 7449485359) (lf 774704903452196892) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1035951066443415604) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 1103500669249847366) (lf 2023543) (lf 2023543))) (node (node (lf 10470203538) (lf 819749693805658123) (lf 8191237165519779430438) (lf 10470203538)) (node (lf 135802505322647) (lf 9371972895929856196636) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348761) (lf 9372062984415078187066) (lf 53332287348761) (lf 53332287348761)) (node (lf 1157564758855778496) (lf 7969786148149640167432) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1302559) (lf 125351037141003) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 112163608428616) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181459523) (lf 139646433149012) (lf 7181459523) (lf 7181459523)) (node (lf 3326251) (lf 828755799320117260) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3391851) (lf 7305604289999667413014) (lf 73735)) (node (lf 90068884532267570048622602) (lf 109956934729752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1646665) (lf 1035922479140995116) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1103475378200330276) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 819740903416971292) (lf 101166210138144) (lf 1433735)) (node (lf 16040583343) (lf 1144000075715215388) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 900819986669961270) (lf 13893198023) (lf 13893198023)) (node (lf 1144050661371723958) (lf 7969624018563054534664) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003734659206) (lf 5637570571) (lf 882806693846089776) (lf 819742003734659206)) (node (lf 34638576050203) (lf 128654404042796) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034163400) (lf 1035933474257272896) (lf 15034163400) (lf 15034163400)) (node (lf 3260681) (lf 1044943974328483848) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 1053967664244621323) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 704596) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848296484) (lf 1035951066443415638) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522869) (lf 7305793435686459179020) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 7305604288900155785236) (lf 286731)) (node (lf 11208532131) (lf 12214255640) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 139653278580836) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 1103473177297993736) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 3449251) (lf 7969741119849947774998) (lf 221195)) (node (lf 1351106279510458404) (lf 139646433148952) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15638143177) (lf 102260219002932) (lf 15638143177) (lf 15638143177)) (node (lf 140203773452463) (lf 134702523826218) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 1138740) (lf 127557845057568) (lf 1543675923)) (node (lf 12550856883) (lf 8486367050803601473564) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 8634103147273783115830) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 7453160220494521352200) (lf 2007229) (lf 2007229))) (node (node (lf 10671595675) (lf 102260353220619) (lf 127556503666756) (lf 10671595675)) (node (lf 12953559213) (lf 12214501430) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1144024264971288648) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 8781316788803793485836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3342667) (lf 828759098391920660) (lf 1335435)) (node (lf 10773132750418740527108) (lf 94563771711512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 6863008545114027376684) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129425608) (lf 1103472078591655956) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293049477) (lf 85763786211339) (lf 7969849206241004863510) (lf 95118293049477)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 1035940071326974004) (lf 13893198019) (lf 13893198019)) (node (lf 2007267) (lf 134704671424600) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 704523) (lf 828755801064947750) (lf 1220629)) (node (lf 105015777091763) (lf 85767679016988) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426915254343) (lf 102260353433658) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203773386943) (lf 828753600028393480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214830093) (lf 112155823800331) (lf 8781623061066245931070) (lf 2214830093)) (node (lf 140200686117051) (lf 136351925076026) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018337) (lf 8634085144969901506636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 7305604284502109274124) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1044942875622146068) (lf 4630814725)) (node (lf 127005338427555) (lf 1026920777309929496) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 8265006130714777223212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 1103500666028621846) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 9060401176) (lf 828753601236353050) (lf 647199)) (node (lf 4228243495) (lf 9371720694350722990108) (lf 4228243495) (lf 4228243495)) (node (lf 1062962225558880396) (lf 1144050653250650164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 1103503968992739416) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 94567060389932) (lf 8781623047872106397734) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9372062967922403770396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 8412616123096857378880) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 891813890416492552) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 136348770959444) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751483038) (lf 125357748158536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789603) (lf 1117015860944044116) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 8191120057635816423436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3260783) (lf 792716001010778134) (lf 1122439)) (node (lf 102815948431523) (lf 112155823800344) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166948361) (lf 1116987273641639980) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 1103490771363348516) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695919) (lf 918820090991050763) (lf 101166881308704) (lf 1695919)) (node (lf 35737416605713) (lf 7527091322972686172188) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 8412634131997808754742) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 666607513789169672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 125351036878859) (lf 1071957878195994672) (lf 18143619768329)) (node (lf 1414162721943142426) (lf 12482723892) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967005387) (lf 1026926274868330560) (lf 14967005387) (lf 14967005387)) (node (lf 3195149) (lf 1044957168468213768) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 1144050653250650123) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151800) (lf 15704342612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474179749) (lf 1144040757645852758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 8781541968785162420236) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 891794094777696276) (lf 548899)) (node (lf 11476983971) (lf 13690830872) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 136355146301546) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941351) (lf 1103489669972656136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269899) (lf 3219847) (lf 828759098526138390) (lf 1269899)) (node (lf 97318390292645) (lf 1144039658134208536) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 1144016568389681204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696787118) (lf 1103503965905731626) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5570224147) (lf 12885426187) (lf 7969759141945038684196) (lf 5570224147)) (node (lf 12550824083) (lf 900805693153017884) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 9371999931821271629878) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 693629111553441800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579283) (lf 1144016568389681163) (lf 999907981276201030) (lf 10671579283)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 1144024264971305032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162395) (lf 6493929530858903093260) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3490133) (lf 855785094202769428) (lf 1597603)) (node (lf 94569074278532) (lf 100059182432280) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026932878649893058) (lf 8264961094718503436332) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136355080093896) (lf 1103489670777962516) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 6346382602072256233604) (lf 94567060045848) (lf 8191237156723686408214) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 136349911810076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 125351037141044) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 1103489673596534846) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 15301640203) (lf 891813892429758502) (lf 46731190542357)) (node (lf 135802505339063) (lf 1053928081825890332) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1053944574500307002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061708313116862) (lf 828755799051681800) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 103914386186389) (lf 1026932871938015243) (lf 1044953874094030918) (lf 103914386186389)) (node (lf 140200686117039) (lf 12885590080) (lf 140200686117039) (lf 140200686117039)) (node (lf 17248821471) (lf 9371981929517390020684) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 882782497342226444) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 8191264177221939052564) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1026922976333217816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113812943986883) (lf 900814489111822380) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071986469458690218) (lf 134701314785312) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187975) (lf 136348502523928) (lf 8781415875692177211418) (lf 1187975)) (node (lf 11879702695) (lf 900805692213329948) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8264979114614571089974) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 134706148212846) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 1116987274916986924) (lf 882806693443436586) (lf 84023517438318590189256710)) (node (lf 12886417590) (lf 105564659515436) (lf 12886417590) (lf 12886417590)) (node (lf 48933972287513) (lf 8412634137495366893632) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326211) (lf 1071957875511640072) (lf 3326211) (lf 3326211))) (node (node (lf 4228112407) (lf 125351037157387) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 13690896460) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 1117018059967332436) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 7969786150348663422988) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3408241) (lf 891795194289324054) (lf 1122313)) (node (lf 129205167055019) (lf 1144026463994478616) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502125765) (lf 9372062976718496792620) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523735143) (lf 134705745002532) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 85771235786780) (lf 107764488110112) (lf 2214731789)) (node (lf 106114751783085) (lf 8486322014807327686684) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101190345) (lf 1026920777310175286) (lf 15101190345) (lf 15101190345)) (node (lf 136905775325369) (lf 7305577260705321746440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233365) (lf 900819990092513334) (lf 1044942877501194288) (lf 48930482233365)) (node (lf 103916399583387) (lf 688180) (lf 103916399583387) (lf 103916399583387)) (node (lf 14899888330) (lf 9371954901322555981888) (lf 14899888330) (lf 14899888330)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))) (node (node (lf 35736342700049) (lf 837755296490422296) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 15301640278) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 9371972933313251541088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 6051207677487115059220) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 828752501322055700) (lf 1204357)) (node (lf 15235113123) (lf 15301640216) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 837764092583641132) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 1103503963624030216) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 42334217805837) (lf 3408255) (lf 855785094336987158) (lf 42334217805837)) (node (lf 95119232770189) (lf 10469408796) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 1008911876090232884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 24696963120) (lf 1103489672657010736) (lf 24696963120) (lf 24696963120))) (node (node (lf 12013707411) (lf 13690830855) (lf 7969786163542802956324) (lf 12013707411)) (node (lf 169328347856916) (lf 8633977032190565351452) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933397) (lf 8265006138411358617658) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884026638398) (lf 792708304429383688) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 105562176667712) (lf 999917876880851032) (lf 1286173)) (node (lf 69823350956087) (lf 109963645616186) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 9371981927318366765128) (lf 15101321375) (lf 15101321375)) (node (lf 3293467) (lf 7969669056758351577100) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 999900282278887444) (lf 1409359877)) (node (lf 1026915284114751620) (lf 5771788312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 7527109346167288709164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098570) (lf 134705744871444) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980775231620) (lf 102263641554968) (lf 8191246163922941165590) (lf 7527046286980775231620)) (node (lf 1433647) (lf 6862963500321660567580) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 123151745466420) (lf 5167947789) (lf 5167947789)) (node (lf 1728691) (lf 1103490773510832196) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 16643981323) (lf 127555698212902) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 1144000075715493916) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 8634085135074296856634) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067201) (lf 8781415865796572561416) (lf 17249067201) (lf 17249067201))) (node (node (lf 103364630364308) (lf 1144026463994478603) (lf 103364630364308) (lf 103364630364308)) (node (lf 140200551866551) (lf 126456722931776) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913040483) (lf 125351037157460) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7969732107153134878732) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 693636808134836246) (lf 11074183301)) (node (lf 1400875) (lf 1008911876090232856) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 8486421102795223040044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726117) (lf 134703462531104) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302667) (lf 85770967089180) (lf 127555698114586) (lf 1302667)) (node (lf 12819226795) (lf 1008892084880834588) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 864791189650931766) (lf 1695947) (lf 1695947)) (node (lf 16712130743) (lf 630578716770140168) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 102263909990452) (lf 7453367404769078444074) (lf 819742003734659206)) (node (lf 136352328261814) (lf 11543429164) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 9371864829330008408128) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 7969876220142187741192) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 139647037456470) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 126457528238156) (lf 106115691421881) (lf 106115691421881)) (node (lf 195719848542276) (lf 1144040757645852756) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391797) (lf 972878683977744396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143287027277830) (lf 3539313) (lf 7231862349700968775702) (lf 9740205143287027277830)) (node (lf 8633913991695816810634) (lf 126450682986520) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512009) (lf 100061195714612) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833839) (lf 1103486373450989606) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 1026906483658555403) (lf 15570763808) (lf 3288604689)) (node (lf 97318457409680) (lf 837755298235498524) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101141137) (lf 1144014369366638646) (lf 15101141137) (lf 15101141137)) (node (lf 9445854497302812360888) (lf 5682272789415183171592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573011789929414664) (lf 1026920777309929483) (lf 8781623053369664536624) (lf 10330573011789929414664)) (node (lf 855787295844221098) (lf 15435874356) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122059885199514) (lf 918844280918343752) (lf 122059885199514) (lf 122059885199514)) (node (lf 3293455) (lf 828743704692031500) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 85767544340504) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 17046683734) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 9150639029324633423974) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277119) (lf 828744804740546580) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 1044917586854330388) (lf 548869)) (node (lf 2886000675) (lf 1144000075715018776) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 139653010145376) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1103464381204840456) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 109960827576454) (lf 3375481) (lf 828753600967917590) (lf 109960827576454)) (node (lf 26941055131661) (lf 125351037157400) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 1144014369366392884) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485263) (lf 1103503965637296166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187977) (lf 11543085063) (lf 127556502716448) (lf 1187977)) (node (lf 3959857203) (lf 864776895999770652) (lf 3959857203) (lf 3959857203)) (node (lf 123159128375440) (lf 9150593966940080570422) (lf 123159128375440) (lf 123159128375440)) (node (lf 2105581) (lf 828744803935240200) (lf 2105581) (lf 2105581))) (node (node (lf 10404224882845061103626) (lf 918836587893719098) (lf 891820490707484740) (lf 10404224882845061103626)) (node (lf 12953559227) (lf 105565330604086) (lf 12953559227) (lf 12953559227)) (node (lf 696349) (lf 1008916274136907848) (lf 696349) (lf 696349)) (node (lf 3162391) (lf 7969660049559096819724) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3244363) (lf 7305658332095684329492) (lf 1335431)) (node (lf 29140078338053) (lf 94561490010136) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943859833552900) (lf 1026915279751774252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608659657) (lf 134705744805900) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 95118293082253) (lf 9059893259) (lf 127555698081814) (lf 95118293082253)) (node (lf 130304007577765) (lf 112160655638556) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 109956934729780) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 134703329247300) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 688139) (lf 972878685588357156) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 8486421093999130017820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544182333624451366932) (lf 8486421110491804434490) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204310388959) (lf 828752500516749320) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1946378261) (lf 109956800512011) (lf 1044942878440718398) (lf 1946378261)) (node (lf 106115691405495) (lf 125356808634426) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144037465621381278) (lf 1053954470104957004) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 1044939577087213588) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 139646432870424) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630151028807) (lf 9371783753541599313964) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407546245291) (lf 134702523662358) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253963) (lf 9060384792) (lf 101165404782618) (lf 253963)) (node (lf 3154468903) (lf 8264916049926136627228) (lf 3154468903) (lf 3154468903)) (node (lf 15906480325) (lf 1117015860944044084) (lf 15906480325) (lf 15906480325)) (node (lf 8523817079) (lf 1103503967784779846) (lf 8523817079) (lf 8523817079))) (node (node (lf 10000416900) (lf 837764092583575563) (lf 7969885243834116915238) (lf 10000416900)) (node (lf 7010591510958326464662) (lf 8634112140179386712092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 7527172407557188288576) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 1044931879700398088) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 128649974677515) (lf 2214846491) (lf 2214846491)) (node (lf 7084410014100092207262) (lf 13422461000) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 1026943867054456916) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 7305676342096147333132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3441003) (lf 8191048005539336503318) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1026930672914726936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964805) (lf 1053936877918912556) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 1103478676735262756) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 837755296490422283) (lf 882796790993436704) (lf 1695879)) (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8265042165009354391606) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 1044912088490803208) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 9328820276) (lf 891813893100847152) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 136350985551916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16644833497) (lf 1053947873035190336) (lf 16644833497) (lf 16644833497)) (node (lf 3293449) (lf 8191327221019652587528) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459926) (lf 1117018059967332363) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197695665) (lf 15033172052) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474425541) (lf 1117015860944044118) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 1044942875085275148) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 792714901499150356) (lf 548875)) (node (lf 11476967587) (lf 12482723864) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 128658296356966) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1103478674856214536) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 3473785) (lf 8191102048734865047574) (lf 352267)) (node (lf 1351106279510458380) (lf 1117015860944044056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14564270217) (lf 1008908577555300404) (lf 14564270217) (lf 14564270217)) (node (lf 1144045712696983758) (lf 1103489672254357546) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1812111379) (lf 12214255627) (lf 1071975465952673824) (lf 1812111379)) (node (lf 12282388643) (lf 9371810766343270563868) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 9371972910223507357750) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 7969669054559328321544) (lf 1941693) (lf 1941693))) (node (node (lf 102814874558611) (lf 1026922976333217803) (lf 1071964475802632260) (lf 102814874558611)) (node (lf 12953559197) (lf 12214517814) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 1008916274136924232) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 675616912067182604) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3277139) (lf 7305703368091958116372) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1026915279751708696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 7084369473998944649260) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080093924) (lf 1103473178103300116) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112710479093893) (lf 85771235328024) (lf 8191210135125922136086) (lf 112710479093893)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 1144026463994478644) (lf 15772278987) (lf 15772278987)) (node (lf 2007251) (lf 134705074077790) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029715) (lf 15033171975) (lf 828759099599880230) (lf 29138736029715)) (node (lf 101717107957911) (lf 1008892084881096732) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1008908577555513402) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061708850118878) (lf 7231871349203642138632) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1946329101) (lf 112159246434380) (lf 7969885260326791331908) (lf 1946329101)) (node (lf 106115691372719) (lf 139650460008506) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288929) (lf 9150593979034708475980) (lf 6510288929) (lf 6510288929)) (node (lf 3162407) (lf 7453178237092054122508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 7969885233938512265236) (lf 9463472261)) (node (lf 127005875298467) (lf 1116992771199516696) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 8486367059599694495788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411765419) (lf 134705744887830) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 125351036649483) (lf 7305676349792728727578) (lf 647215)) (node (lf 7449468967) (lf 819740897712701468) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 7084387493895012302902) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 134705745428568) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830836387863) (lf 1026915279751708683) (lf 828759099868315690) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 11543150636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 8486403099391829803072) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 972878683709308936) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 139646433132551) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588483047582) (lf 128656283091016) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772475619) (lf 1144037459110920276) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 1044928581433901068) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3285391) (lf 101165136347158) (lf 1237127)) (node (lf 129204227498147) (lf 1008918473160097816) (lf 129204227498147) (lf 129204227498147)) (node (lf 1477229061188665352) (lf 8486511174787770613804) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 8523735147) (lf 1103492970386636836) (lf 8523735147) (lf 8523735147))) (node (node (lf 7600842271574581133446) (lf 85767544340487) (lf 882802288551657504) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 819740899725983772) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 9371864823832450269238) (lf 16040845519) (lf 16040845519)) (node (lf 25233924184) (lf 6124985639985762959368) (lf 25233924184) (lf 25233924184))) (node (node (lf 48930482233367) (lf 128652189450292) (lf 7305793455477668479024) (lf 48930482233367)) (node (lf 11584834533905444192282) (lf 12885426228) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967005339) (lf 1116998268757917760) (lf 14967005339) (lf 14967005339)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 10469212184) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151792) (lf 16643981396) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041039229124) (lf 8486529217773582450784) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 8781650055176219508748) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 972858889278324756) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 688152) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 139653681234026) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1103490769484300296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 3416479) (lf 7231916392896497319958) (lf 1400971)) (node (lf 97318390292621) (lf 1117019159478976536) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 900825483422728244) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 134705745051690) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3422773267) (lf 12886040640) (lf 1044928583044513828) (lf 3422773267)) (node (lf 837769598262853778) (lf 8265042150715703230492) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 9372062982216054931510) (lf 1728659) (lf 1728659)) (node (lf 1720444884563640414) (lf 828747002958528520) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12550660251) (lf 900825487650652224) (lf 127556637884486) (lf 12550660251)) (node (lf 35738356244535) (lf 128655075131446) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357382309134366) (lf 9150593976835685220424) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195163) (lf 7231799293808627335180) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 882806691967041556) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 102258474123288) (lf 125355869642914) (lf 125355869642914)) (node (lf 918844288368394372) (lf 8412535047308448284716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080077512) (lf 1103490770289606676) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7526974222789667537028) (lf 94560952975371) (lf 1044942875756363798) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 139648446742556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167996997) (lf 126450682986548) (lf 5167996997) (lf 5167996997)) (node (lf 2023603) (lf 1103490773108179006) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 15435874315) (lf 909828290939273254) (lf 46732801155093)) (node (lf 101717107859607) (lf 1116978477548601372) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1116994970223018042) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1148553160883421374) (lf 7453250292487068925960) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 103914386186381) (lf 1053954470104891403) (lf 8781623065464292442182) (lf 103914386186381)) (node (lf 140200686117023) (lf 12885606464) (lf 140200686117023) (lf 140200686117023)) (node (lf 17248821465) (lf 9371999943915899535436) (lf 17248821465) (lf 17248821465)) (node (lf 3309863) (lf 891789696731185164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 1044953870738587668) (lf 10000375941)) (node (lf 1035927981061849222) (lf 918839882200645656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520195) (lf 900814489246040108) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458493610) (lf 134701985955872) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302673) (lf 10469212167) (lf 828759098794573850) (lf 1302673)) (node (lf 12819243183) (lf 918820090991247388) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8412553067204515938358) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279848181766) (lf 1144008871808172043) (lf 891813892698193962) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 109962706092076) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 8486421113790339317824) (lf 66526426865689) (lf 66526426865689)) (node (lf 3449251) (lf 7305766411889671651336) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 128649974693899) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 13690912844) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 1144039658134208596) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 1044931879968833548) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 972859988789952534) (lf 9739988966106397196292)) (node (lf 129205167022243) (lf 5772050456) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595147973) (lf 837769590141796404) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735119) (lf 1103512761596231716) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 85767678558219) (lf 108863999754272) (lf 3288473613)) (node (lf 106114751766673) (lf 9371765730346996776988) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101173961) (lf 1035927976699134006) (lf 15101173961) (lf 15101173961)) (node (lf 141303956185273) (lf 7969660047360073564168) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48929945329673) (lf 100061195714571) (lf 7969885249331675054128) (lf 48929945329673)) (node (lf 105015911276715) (lf 704564) (lf 105015911276715) (lf 105015911276715)) (node (lf 14899888282) (lf 9371972915721065496640) (lf 14899888282) (lf 14899888282)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293657) (lf 864776894657298456) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 15435874390) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041038983332) (lf 9150639026026098540640) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 6124994653782087483412) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7969732111551181389844) (lf 1335429)) (node (lf 8338730055520019054755) (lf 15435874328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 864785690750517292) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 134705744773128) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 882806692101259286) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 100066027552796) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175328513094859710474) (lf 1026926274868150324) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 24696963120) (lf 1103490772168654896) (lf 24696963120) (lf 24696963120))) (node (node (lf 14161191059) (lf 13691314252) (lf 1044931881579446308) (lf 14161191059)) (node (lf 1387137825643986964) (lf 9150485866255372320796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385285) (lf 9150449853951027707962) (lf 5973385285) (lf 5973385285)) (node (lf 141304358953183) (lf 101164196823048) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 18143888236565) (lf 105558888153099) (lf 127557845844056) (lf 18143888236565)) (node (lf 69823216705591) (lf 112162668904506) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 9371999941716876279880) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326235) (lf 8191029985643268849676) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 127555698065428) (lf 2483101701)) (node (lf 125355869642884) (lf 123151745187864) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878649892996) (lf 837764094328520748) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1630363545429098538) (lf 134700240994326) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139275) (lf 102258473893899) (lf 1044943975268007958) (lf 139275)) (node (lf 3288719403) (lf 7084324429206577840156) (lf 3288719403) (lf 3288719403)) (node (lf 13758980293) (lf 136347495612468) (lf 13758980293) (lf 13758980293)) (node (lf 1108019663920054450) (lf 1103500669115629636) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83418980732527781374738436) (lf 17046683659) (lf 1071957877524906022) (lf 83418980732527781374738436)) (node (lf 105015642841239) (lf 8486511165991677591580) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 9150593969139103825978) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018081) (lf 828759097586614280) (lf 17249018081) (lf 17249018081))) (node (node (lf 103364630364300) (lf 9060401236) (lf 103364630364300) (lf 103364630364300)) (node (lf 140200551866543) (lf 128655746220096) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 126450683002964) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 1044925282898968588) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 6272586621870053474326) (lf 13221666949)) (node (lf 58827831877675) (lf 1026926274868150296) (lf 58827831877675) (lf 58827831877675)) (node (lf 1035937878814244998) (lf 8633995055385167888428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726093) (lf 134704670638112) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433739) (lf 85765396856843) (lf 1044953871141240858) (lf 1433739)) (node (lf 16040452267) (lf 1026906483658752028) (lf 16040452267) (lf 16040452267)) (node (lf 1695943) (lf 8265006136212335362102) (lf 1695943) (lf 1695943)) (node (lf 17114783975) (lf 6272523563778688778248) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871553228934) (lf 105557411659787) (lf 7969876238833885413418) (lf 86871553228934)) (node (lf 16644571321) (lf 123156845821996) (lf 16644571321) (lf 16644571321)) (node (lf 103971162662587912732344344) (lf 105558888316992) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178761) (lf 1044942874816839688) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 139646433148939) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 128656551526476) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542244) (lf 1117021358502264916) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424565) (lf 127555697999884) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79174032212100) (lf 3359091) (lf 7305649325995941199894) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 128649974677528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906183) (lf 100061329932340) (lf 128107668906183) (lf 128107668906183)) (node (lf 110621361574202983892762670) (lf 1103489671985922086) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9731940489) (lf 1053928081825431563) (lf 130854232637472) (lf 9731940489)) (node (lf 105564995960976) (lf 8264979100320919928860) (lf 105564995960976) (lf 105564995960976)) (node (lf 123159128408264) (lf 1116992771199778870) (lf 123159128408264) (lf 123159128408264)) (node (lf 9445854497302812229816) (lf 675614713043927048) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 1116992771199516683) (lf 882809992917844030) (lf 1269787)) (node (lf 855787295844221082) (lf 15704342580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 794709) (lf 8265060189303468556360) (lf 794709) (lf 794709)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919787536) (lf 1026906483658555416) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 125359358771296) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 9372063008604333998182) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 7231799298206673846292) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p37717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9495f53458076028a9a1c0db05fd4d063b187be8ef31de4068533f89d21a5299ec2e50d294cee16f86948ef31de43b1807a8eff1dfc068533980ca05b40aa533781ae03a417e53358c76128297bc16d25ed4cce3ba80d0a4d749ac122533181d21a52440c89711021aa2997c39b17094cb61ff8436a65701740a0532980ca4ca23eac7630fa901f6032807ca65300fc03b527d82da03e416087b780ca4a8c42687b704860044002927ca54701943b3878f25454a5694a8246a64f1c541d147fd90de1ff2992c78b0f311f0e42687c2a6470464990416180de0582990c06f03c6057a98fc13502663232408c88510214c7611d931b841e0ada98cc11902b94c5e1f7835e903f200440f531587be0bfa989c119028d4c4696e9257a4ae4b5a3d7c7af01a14c3e02c829d261b083c11a47778eee0342985d2c303f14c2619883eea60f083494652cb80ba4b2a982c7630edd4c0e089815284c30d94130530185ae0f3297fc0e925e54bf604782608fbb225c3ee52fb87360f5a97cc89d0fe3225c3f852f780ca03e40e481f902a64bd63c587a6a5e7035c17f52f1a5ba4bbe1839258a44701b40289222a5cb0404972445b80e6137c1ff845aa5db01740a352eb85aa0bfa974c88b100d29fe53f8133026e2cd253fca7f0272280a973c89125b94b9615282fca5c70b5412952e181ae038c03f52df80de04640b052dd8d8e1baa96dc47b0a05222e446888a9147228c510477d8efa0342451c55717d920f641e8851114520c644b8830a49f059c18e521f860e0c723ddc7bb243e0bca3f7c3d7249e1fba96cc6d10b1e1c6a96bc30706354b560ee83d0a5a70c2c1cf8368a5a3138c34a48999136226492d47818f0222543b052cf8fde226c44386eaa59b138c077475381fe1d4a965c20d04694b2606d869482bb01bc0f0815ca57b0c1c95e528784c6034494387bca58f224c3dd522180a64882962c2070bf609223d9c8850f654b0e3d38763910a1d8a0b1c06f02c54ad603492b4a58305b40fc52bf80ce034494b8158a57b0c6c10c8368a577226c3f752b981d60f4295bd2570dd54ad601e80768fbb1f7418d476d912a1db2959d1cb10a549ce354927310a54a9e0478069040e4a9c13187b1256322543de5295a52a1eca957c069254d4ab60e381a101a202843d7c77511261daa3a9c093009e02d23a4cac915c208a45a140078f5e1edc3a487530ebe207400352ab8ef20342003c00700f520664428818a5531edc426881ca54f081c12252a587fa14cc22952a380ee000c0a952a180a6480a94fc09f05e61db494ec8950fa501fe028807ea537026426e80eea5334a5c0685293a52603423c5c8850f154a5e3c59295910a1de2949c77b2426054a3ecc7530fb1001e003844c8f0f224c3c3529180ce00fc07c816d251f01dc932c0d124ca1d7a946c2e100e20cc4129479b90de1e6a93cd2790f5d4a2e0e78152a513224c3d74797912a1e5a40ac89310294a1e44a8776a50b1e6c4378828a5071e8c0fd528187a20b5c1f9527f81fe01fa3c6c78d10de1ed293ec15300ee49ee3c3927991261d7a93bc7a524eb22543c05273913621fa11fc097047d49c63a987b6a4df013c03f526d913a219644b886482bb0ccc0ae526b8f6e03443a9877c847f0b7413e4237846e007c11f5269840e090a933c2f301a21f44932c8930ee9498e06b80d907a1498603882e1041a094a042c06d010921e6450869d0eb31d6443c52498d8e1d7438c51cf80e60ffc22f47ed804200d411a408180aa02021e5c6c7239d0f261e580e907911d6e3ad87ec843349243f74217842e086435f525f871e48ea92ed24d0ebb1d7444c525b8d8e1c6a921d2430fdd496618e92579112495644b87dc8eaf222c3ab880707ad1d763ae88870dd9494e17383d6a4a31b74360874106a61bfa927c75d10054936369871a8fcf226c3f347df8fbe0f643ab8806a4972264924c89b0fb5491e0a883289107220c35452458db21cc2921c89b110d20e644d8838a4830dfc1c0831304f548fe44687dea47b00c401985d8a47702a40df52398d5a479a91bc2dd04f10bc617881f507b548d616d827aa4671c5c34d85099132226c43944ff89fe036c28452318e721bf2917c6d3073a0c9a916c01d006610da915c211041e0e0a914c37f0706025c10782dd04f5489e107829b04f148960369223820a01fa910c06d09260212381c73f0e05487e44987d0a43b0e241c147f991261fe290dc73d24330e34388521780e6116a90ac81b242721bc3c645ff88ba17fc30486bea42303840738036a41f084410986bea41b01cc272845aa41713bc07752098db61c02903c03302914816036807e908f224c423520380da124404152018d821c0a8ffc6c10db21bfa8fec4e10a0d47ee31b86310db61afa8fcc06d020a020a8fbc06d0916020a8fac2d90d2d47ce2da8710a3e3137c039847307fe1172040c06d020e121c04051ef89be11f422d51ed8cce1abc8f5c3910e2147a635791e7871e1c428f2c2df04f9478e10a8278a3c31bac2ef91df9112215644b8854a3bb1abc8edc6670e21476602f81c2a3af047c8eac1290379474e27a84fd01dd474636386230cd6473e3758719239b221c8e5c89b11314726365854b0dd9471e36686eca38b1a9418d51c385de1a828e0c30b072e0d9a8dfc21505b6096a8dec2ef0519) (ReplayFast.packedGroup 6 0x102435f540985ae0f7ca015407880a10da9ccc2ab27315016101932924f2090aa01c10905fd500623b845ca7ff06840fc53fd80de078407753fb85ae4dea9fcc03b00ed4fde1f28710a7eb0c8c0b153f380f24fc698280a0a7df197c32c53ed82ba007490252838f0e4a0a9f5c5c90bdd4f7e1e683cf07164f7a9f4c2d905f14f9e16c82fca7cb11f404153e38212140a9f0c2cb25554f7e186838287570eac07753dd85ae07949b853db83ca482a3d6c20504c61eb411753d98d2e1a542e78658a7af0fdc225487b80da21ea9eac66105714e360f0806f27194f4e0af8033242d4f460fd80a1279f1db43d253bf89de4efa9e6c4eb08c5482e172920aa79713ac23053c98b9219629e3c7830edd4f160f092a6a7874b0c0fd53c187fe13ac90b53bf8e5a4e9a9dec031028d4eee2c081faa7730c1c1b353b7a5ae08641b35203820e480a9dac03504754ece26f9216a7630c6c92a880507ad4ebe15782ad0e210f861f08710a75b0ffc90b52bd86460d5a09ed2bd02794eae2998158a753208c94153a785ca1a5a9d2c5b10a0d4e8e291813ea45748ac11a532582aa4c940c2539ba7360f1a3c2c7850e9d4e860138234a73f0d841e3539d80a648129cdc2e50e5d4e6626580b8856b198415942b1856a1c3c15853978cbe1c429cac72d05ca0f3a9c9c03104794e462f6843aa6ff07840b153738ec601da9acc5ed046d4d1608184c901714d063e18262a673198415b47bb811e0a1410287baa66b4d0403d4405880a100c35f528b80ee49ec945472385ca1c8c1e751ff8e7247fa3d6c7ad0f7d4cce0289204a5c30b0495652c582324b840af52ad81ee0114145926ea54f04640af52a588fe118294fc16d25154a56141929c869f1be431a4347868e1adc1a75291a552113293ec7c10ffa0e823ddc2bf0f75481e0109206a4df022c94f47af81161eba935c06924d5226e0349294912f03d495645ff80e617fa003c06b000d22560e4929084c3023c130489381224cd2446c09126b1221603592c49107134c952487f83924dfa43dc10524dd21c6039937290df072499c4869839249f2431c08b2689218616392a690bf017411a407b80ca01ea03bc06500ed01e60328078848701a412140a38116028a131c08f04c506160468184830f02340c3444f80d6113a226c06b0899027e045809e893b024424e444b80d6112a229c06b08a511460358450849301a4124424580d20912123c069048d0566033815882ab019c0aa415780ce055a0a9c06702a5126e048849a893f024424f40a181160282133c08f04cd128604884a084cb023c132407f80de01fa42bc88d11051fae44687ea90a3223442b47c9912e1f223a6c8850e99210644288408f5b22143d64783910a1e0a411c89326651d1e4498746901b224c411480b901a202a3fbc80d0fed1f9640687e48f9f20343e747a1901a1e8241ac8511069216643d8868909f21ec430482190f62082426c87b10b11aa644d86a89097226c43148019136217a2c5c8010b152116400884e902720044094843909a21c2289c86f0a2520be437884a901f21bc42147a990de1ea23a5c8950e951eae44a880e8eab22543d546a990fe1aa22c5c8450b15144e4178512802f1d5400b47518ea2005a3a7c74f002d1d363a680168e971d2c00b47478e8e005a985c0f900ca4c2a934c06924d14a2e08980672515060e0e38182a6bb137c9ae52e380e24b8a91ac097246948de04b9236a4631b0491847038d821c0a904c6c12411489e04b9226a3df01cc8f740bd812602f205cc093017117c636185f084a701c412944b3813212ca12dc07104b5095e038825684ab01c412a425980e20962140c097050109e604b827884f7025c13d427d812e09f28f1c09723c509fe04b827e8df71b0437d445d80e611720b2c06f02c9021e0368086816f024c05b40b5812602d205dc0930175057e037815e8bdf1b0c2f745f78d8617da2f9c6c30be517d636185f4810701b404146fd8d821bf2380c6c10e011bfe36086fe833702540cd445f80e6117a230c07308c14836203920ca3f3014c8fc52a1820e4a828dfc071237d4e3e39d8710a71b0b9496647bb8f76098a9c5c6630e214e260bc81faa6174c2c03b4183811a043c0cf8182a70f175401b53858992140a9c1c7450e214ad63f087cd90f61f32649c0fb256929fe53f8c92a53b0b0c07e83d505e51ef694e87bca3b71d0c1c691daa607074403483252605118e0398462a5471e2c3fd47ffa5460fc642687fe87d30fc438483e8905b2004416479591261e529c0c08b01ee0a2c022809ea6ff04340b38152a6fb0ae49bdc10105fd4de604a81df26e14dde01a843ca6eb083411d51e5812e4792998c06d00a6020a3bdc0eb266103463bd80d0a4ff013c036927ea6e7042426f80eea6e304249b7c4e101dd1ebe3d780a2a6db2b9c1ce8af8a6d70b6417f478590de1e129b4c3d503f14d9e5aa8b5307362da29b2c10303854d8e40a875ea6c321f4406880b07b54d7e3cb8816a6bb01c423d860b08c14d6e25a8502a5eb4bd40ff535987fa4cd29abc05f02854a5694a80d0a4d30b1c934535582124d429a9c817104b22544125351812e0b4c077477580ca03443ba88930ebe01ec002926aa52f034494b8154a69f34a4695867b1a4d4d3603882d501dd4d2e06d80ed05f94d2619287b6a68f)) (q (ReplayFast.packedGroup 6 0x568e093811d03795686186959f87120dfaacec1db02bd566e1fb8467089556661019597859e0912acac44d019e0912ac9c04f2af55646908845cab1f13b422e558d8b9e196aac5c60b2a051a6606d80d90e5a1a62ac4c6e10e61561e16280f72555561610b8252ab070e2c3885581881e1afaabfc2c7049155f602f843c829706cc0a5557b81fe020aabcc4e90c96103c25954a982fe125c2bc4adf90961f6a520c3872951258e4b18a4113fe04dc5984a41826604e453d496394822b7c09a8cb491e322ac4638139117123764b188dd026e23c24b1c1350266258aabbc07104aa00b40775575911221542ee5573870e1c42ab8c6df0e5d48663a19218aadf0144042556d883a55ae2df85dcaa471b841d99522aad31c3c38383eeaacf18f49368716aacb1c3c0df81bd00ae02e2913c5c92792489c329556389561332aa5c5c72a9552462f885ef00c25242ab0d23f10a2523ea47831ca92b16fca4a863caabf0e4433380b3056d55762148431006d556e1ce83d8817b016c05e555987d6555e173869caaab3cb489984692269554e89691370c7644faaa8c6db2a9f1d0437e554da2b63f7c143916aaa97189c2f75549872a1cc27e2c28b1f89551e04c80950af155168e58718aa8719ac39a55418cd61c62a9fd011201206847be553da4aa487aa9dc31d2a731f9444886ecaa6f1b0c3328710aa6b177ca99c84d0fc154c61828133063954be182831caa4b48fc96b4ff9873e0f2a7f8c5bf0bbd270e04c80950b3615e245dc8bb12f30e3c47a48f984be18fa47ac0930056006c04a8147038122ee45d88f911ca161c4bc48bb91ea270c45d81391195270e09a813312cd23d645788e1026e23d247cc099012a270c2c388e9115e2384185831d0af615e43ed850b11f2163441c86d702a2150429a49c38056006c0a09525012e0254465898b12ce0c2c18e87db0fce270c36b815106523fe41b28ff0aa5b1b5c923552b8fca20daa94c0930056006c04a81470375549e00d802d0469549606e802b02c9548e39e8732aa430e34049801b012e00b490d951fa87e0ae2a8ec8590fe9546e15b80df01a60bfaa8cc01b005a08eaa8ac3292a2a1baaa8bc3292a2b1d6c4485513807601e4982886292bb04e44ae485790ae227aa88c0df01a60bf2a87c2db042a0952a86d27b02a5542e16a9502aa13016c05c550797d22f5420d8bc68437086c10e86beaa0b023c15f877caa07083412a5501a9260e4405b54ff8b4e035c28254fd89a20ff42299353094153ee0848504a8030ffca0054f989aa0ff42fd8452a9ef044c94b54f58122134c41154f382e2055aa78c101052e02e2a77c1dd29db0dec0cd54eb8d9e1c62a74c4ed08c1539e16982fca9cb137c28154e385a60a54a70c20f04f1226644c8886a9bf477c37554dd8b7e178aa6dd4c901de02541c154d9a8b618faa6bc69d29ab1d6444754d39f0e05c47b74f998bf63e62a68c63b0939533e3cd87710141533616b83c6a9974c1404f53a380964e8aa64c09705ba03baa63c65f0ca953161708252a987148c2af478188da148c3c08078a98304340898f708f031e0409f529780ce4a5aa5fc0610bda08eaa5ec061006d52ee102828925f952e639d872ea96f1744a5ac6e30d7d1ef615f82f30f7a4bf2a59c2bf040a0a1413154b181da036c12a801f010552be0ed812102c9525e2729496a533072494c8156a95b07741bd82dd078d48de1bd923686f30e5412e837c86030f341bc93de85f70c0406c82faa95748fc40354a9874e0c341be525d873e4972a53c0b30385529616b83d0a9474f741f954a18b7a177aa4fc7410e21052e08d819a828b052c00e8144a93b19bc38c549b85ba0f3a913c2df244d52660818504a92f101c22e54958bba10fe4288866886b10d4010843ea927040c05c5491880210daa47c6a70bb952361cd836aa917022c047828ea9131b1c2e484ab0aea194c335858d0e2d521e182839d0651521635c85f10bde01842018436a907212c3e347f38fe648fc90f548184e24872a3fc66f0c8151f62e48652a8f712ac2ba5479832615daa3bc5cd006d51d636386eca8e70b741e654718d864e2aa37c5cd0b9600daa36c6b50ae951ae048808f0c8151a61c48710a8cf4ba41ec428f85de0a3aa32c2710ca9518e138837ca8c30c1c1b6545f841e09eaa2ec091011e515aa2dc88b10cd5166395837ea8af16fc321436f86160e7c1b752d585ba0dec96a545580d2207440c927128a74aac0068244a8a3024426a8822a89f007411a544d87fe11d490b53cf83f24f3c04f544b80b602da1d2c3650749512602e823aa88f11349b1807aa88b019c2998883242a0562a21c1a9013d510616183d5074150fe361823aa87b173c329543b85860f543be83f1074150e607b84b9008e028aa1bc0f70972011c3d75435808211a4226936300f150cea19917708da45baa19c46908d645c2a18c04f016d50be16c942d89c61a4aa15c1db0242066aa14c6670999509e06d80d9274e173c34a542585ae0bf2a11c09f279e07ea8fbc10500aa47daa10c3d503964c2aa0fc1d5064a054a9e4c65d279150760cd81290ae9506e17e941981da140aa0bc057028d50562478086a827035c17e541183c2057a1a7c48d069d503e08482fca81b00fc03d53878bae4e1aa05c033023a047c231860d8c1a184c35f440b8816) (q (ReplayFast.packedGroup 6 0x50403790b11ece440a7fbc5c70bdd3fd641088d5117b223c3774141828211a4223806f2b8e3ffc0b69012828324c4232892b088e11a4b058141117314cc46641418a72039c06a806f004a006484f8e491ffe42dc37c88d50a0e1bbc2d485b7111241cc92a80f9039a050445c819d243e07ec45e87a707161d8c38893292b7e41f2223c4650052006421b80250032051c22348d180de01b40e681d71dfd111e49588d11262432c77c95d3096a135c23291a501ca01bc8b984c90b6e3dbc7f98711039a111c1f28ffa888f01bc0368ee901e600ec80380711fee018c00c80270582111c3d790d91fe94426adb83e787ce4fda86cc2830bda08e2865c8d11256571c039905321731be484cc4650ad1422e1018242a0ff01c4039902705820b34817904320eb0f7cadb504984be4702779c6750bf9277633a839d29d5234623291a51256039c06a8073005200648b98437096a13244ee90391fb6141c03680731e9a03cc2db88d121ee1c44ad690cb21b127764ee8465125624c42c695ab0052006421b84bf22e646942db87112b5a15e24eec93100de3ff429995cd119926764ce8f4d08da461a4cec46b08ce3d2a495cef31262119407380d500de018c01389dd2c223be4495846908d626748249003213642cc86080fb2bda42042819077007e12d426481cd088e3e72824c9312ba624aa4cec58d01ce0354038806f205242348a1914b209214cc4ce492b92623bcc4ee96111df2163423280e701aa01cc038806f1256451c813908b08da14ac8249141133a4522495c9311de6277423280e701aa01cc0378063004e24ac85d9001213211b407d82c1216242fcaf6850320fe41d425f803f02f2073485c807729ea1d7a495c9311de62774b088ef90b1a119407380d500e624ac817943322ee41242959179133b2674281492b93ba01cc495817102da4422495c2c113ba03ec49881d71df216343db9349064624ac8d45615a4b21baa8d4c073235216e407280e30e861cec1e7561381f60b0441192970ebe000c03b561193ba01cc498806f2c22464cae990a2ac2301cc498806f08d624ac85049dd926201cc03689dd1ec201bcae98f0e93bb24c4039806f00da2764785892b8a5624aa4ecc5291255267601391a522e657b426482bb129a1c4437b87430e7627644ce89dd2bd7470ca6a92dca0931c242dc4ef388ca039c07280d500e601b4ae390491dea381477b84671de6500c8b991b5ac22141a824d5c708ca039406a91b508d211acaf590492b56500c8b99611a4320bf28dac93100e601bc80091b5209d574e299892aa36b14acae951b1a36211b48da51b388d211ac8d9560f840e49aa0a4c02500320522b06c229064254cc2f2560b88ca57fa957c2c7255d5826151885ea2e7039c06a9172ac0f226496e56059e3257161c4819a8fa71d543e94f3b9e760a1c4a644478582080c14587af0146111c3b787b304890f961f29402ab63009400c814082930e440a455398db21bea9c8d2b72a5d469601480190d8610ea8b9c4c70a0541560c9830d06fd414607380d50982140a498d5c71261412ea9c921ea0434694a049172a033140c3318636a00b222492a952e926301b403989311dea414403790011df216c48278171119a231e29e88c69df31194ad5493188ca039c06a8ef908d624c482b93a520b524c6ad8893108ca3be4234846b200a01bc2d890031ece405a802c06f200a412c80c95c501f257fc25a84bf20aa13441fe849b104e4e443b19329204157fe07380d50a05432e0d090ca9df301b477c95b300da01bc7748eed2bfe16c477b56038dd258063548886abff05bcafec52f119957ee2e385f0abf318dc31a85c70be957de07280d50c6e199417e4897811a225aafac38f06bd57ce41287b0abe316f42ee55ef859a4d22af6c5ed2891188692a83208c3b1884359861cabd700a400c86c3087638d2af4d09f02da43d29c8c02900324e42ad6c025003206d40a453c78bda56b2865c03b01424dcc3b74fb783524f1a7d6cfad219606947db4fad8352067c7d655e780e601bc83a8169202957963638716abc712ac32942f985520be294cc325059a4a62af0c39b24b5577e1c583cca9ef0ff424d52ef839e53da78ac7dd11113bae97786ee9dbb3b747768ed703423baa76ed5df1dba069478a55df8352067c76d53c781424f1c09f47df8fbe487aaeec015000a511a918c6d9246156f61c595bc884b10943d58760abb7112481c55cd80de01b4ae6554f8dba0d4caa753b1860a4ec2a1ac3f728695766a5095d7aa660c6aaeac0e701c6169a794d0811e5205b48704f6782da22c27b1c07300de01b47b38f110a5e3d8aae9c171119957467a7816f1e0d5736ae595cd1de201bc03695cf82ce3c1aae6c06f2b9601b478f55cbab9605b40b98ffcab9740440b4906eab9309243c68158ab8f009400c8146a1f705b487d55c582d205b480c55c38cea1c5aae0c3d710162292adfc019004e198c333823ca94f0e44a5355bd832606f2addd255063956e6ada843aab6f039406a82fe91e30e1c1f748dd91ba23c2468c07300de01b48508f4d02da43da461c8d11186112446655b580e601c4ad755b3926256c62bf8924ab5f171c30f55ad8032009c11d55ab81ce0354283551f8e1a547aad4c493010d569e00f8252a883072ca2055a5858249aa003c0070489) (ReplayFast.packedGroup 6 0x1bc03680d500323d5ca8088c71e1212d42618efd07ee3c34087819f09364a140c2444580de01b401481491ec216c478888d109ae3bfc0a08465008603d40d48f1300da01bc0388f0300c63d7478282c10eee1db477a809f1e020a0c46e42ad8e1e0ab2014d5b302821bd40b488a7029211a4014887f021a3d8423280e500e2018c2d485b70b62230c07c88b9228a11147ac886e9173050437a816911720522461c07100c64414873910703ae135c2998f5d2c2643ba37ac87f02823d8437a816721321be446146f5ab6621fc7b0814900da1bd446a86f9119a16c42998f6c8deb21fc23286e70ad100a643f8f612172050437a802902d2230e0368f248deb05040b3802990fe3d840a48465005200647fd86f52b72230a7fdc4650ad221fa3aec75d0e2d3fd6021846e9fa3080cad24fb78eae1bba78dd27104893b7e0e480fd252d3b6e4e9850686eb0234045808f01ca038c0368025004e3c6c76d8edf06ea09e41c8819a9e37023404880d500da0064463950109863c6a7b3c32329593d8e07a93ce9ebb039c07280d50df2500cafb85070c6e0bf4361921890df0724086886f0f161e9c0fd81ff03520f4ca018fd09eb316a40e480f901ca035400c8f5710de1e2c90987a70eca07ec0ff9329033a0f4c05a82ff1d3a4ebc88d486f9e32507c8104445839203e40868c9305821d7c3b18787251221bc224844528a521fe43f814102d222c243fc14110fe05240b595fc90ff05247b3887f088a233243fcf6700da05044538f2300e23ccc7b0814908ca21fc19183251eb20724038806d1e66043407380d500c650247a282c101fa034494b87a90a663d8c28380e501c616a40ff83d30b360f3a43fc8a7039201b40388f33021a119407280d500c621fc3c48fb7252603d407e8ee51e8a3d5c7ae83f700963bbc79c829705f93ede038806d1e660b041668f4520ea3d627b3c06d0282059c7914f658d6a1af41a84f61828204b4ae688b09eaf039c06a93849e7745cc8d280e701ca03548da94029e4312fc2814f1983ae14cc0aa4f17897e10da785c20305824ab477a83d30ede1ecc95e82429deb0a2c04f42f985de0f6a0a4c14102920be409695e711613b8e0e4930a929b324c16092649263072407c907c918f038c06a8025003206dcae280b485f3119407380e501c60354039806f118e07240e381cb039a428483290ab217a0be41ee8373079a166c28342f9918e07240378073039a42f47258149028205cc09684651df247cc17c894d038622aa463c46501ce03542838149028205cc07c803d118e4dcc3d348dd80324e82463c5a9029205040b980f903f60be60a0819d11b90526039806d0282119407280d500de385c7a68f0b021a05244988f611e42059c0e481550f161e9cad988c701ea03f47718f43137e25341f382f8918f16a4036807300de3c2c0e481671c2e07ec46381a9137e3b8a773c1a91dcd3bbe04782070e953b9e07a80a0926301cc036806f1e1605ac466492b8f061e62463c06d00e601bc78581c9021a01c479880e501c6018c46381fb0f4e1e943c5879710fe507c1918f5707ba0f1c1b0837303063c62463c07300da06a477180e301aa01cc0368025003206740cf9605016911be0d493d08293052403680731ec905260a0806d00e601bc7858f2102ce05244638f60888f010c07a8fb682930504036807300de3c2c0b38f4d0a721be47fa846e8283119407380d50a0e05040a4806d2b8e3bb20a4ceef0b520504223892b12621194039806d039a05247088ef11e9a3d2c26b83f71dce3bd477089bf037256c277ac77301ce03540368063004a022c07a80470efe0b3416385031e923cd425a80a1033a0684a778f169dcf01b40398f4d00de3c1c29984d701ce039440f884508a616542fc85fb0e261a5c7aa4149828201cc03681492b8e3bd24dfc5b70e22253607380d50996140a0a4c9311256111c0a089bf02921194037806d2b8e3ba42998efb129a40624dfc9311256111c0a08149137e274e2db8710937f01b40128019028e38124d7c6ef12d3535434d494d80da1b0437c873f1ebe26fc20e841913a64e2c4d742ad88ca01bc0368e071e2616dc37c8ffa829301bc03681491dd23c4cad886f92be9052629980e500da009c4a682ad12d23bec77395b12c1205241c58f4704f23cea4b4c70d0e1e006401386f9046a48641af42ad8032009c1568234929b14cc387846520a21c3c0368efb1e5617dc0a4894d12d208a44e94eef828201c403695c71ddd0506039807102823d9cae390269ff740643884f679ff601040a0892b126201cc7b38ef90b5242fc0e69001207256c40378073214203e40ce907ca00303e42db85a900e601bcae38e3720021c44865902f20fa067483f502f9c6e0f9c1ee902f2162410a83fc07301aa006405a8f8300de40040b6907f01f20e4c83e93490342410c1b9900ca19701cc037900102da41fc71b80f901ca038c90c8389280640bc434934906460f1c82150bf80e6571c80a50b1864a21a283ec16d278601da828c6f92bf13d9e7b38ffb00820504498846501ce039406a807300de018c01390a120a2075c281919121ee12d4333865f0996134c07c827b1fb6455c16387af050e0bf48b34f67828201cc037907d217e3d9c885507d9256119437c901981ce035480c4fff8516028a7fdc073088e)))) (q (q (ReplayFast.packedGroup 6 0x54cc1904d8f8a7e154c6c756018ae61afaaffc13713f13c5678a91c6ab9b0e2c0c995ccabfb22ac7b055f786f21c62afac39506f957b636c872eabcf0c1418d502187164082ac0c40d2b0157761148320aba7170c33d863cab9b15dc6d0c6af0e212cbe1c3830d074e0dfa591c6b50aed2c865918da1164216045974da18b0616246d04b238b0a15fc2c38b22ab8b016405b55c3966e16246d455bf9aa2162458355b985ce0aca2ecc40f0bb156de56f8642ab63145c0cc8576ab5b137425955ab877a1b8439955a5861a52daacbc40709ca12ca7cdcf9b0e653c561828f14ab0f151c374557f8db6188a310c6210dd955ee07583ceaaeb0e3495e553990ce2144ab551e3872e478aa95c739220926a600c89a8aa3f0e748f1550185a60a02a7fc17f28c1532e0198021028d527e182831ea91313e4077547d826e0c72a2dc6c10e7e1c42a29c84b10e55136369839d0e3151160c581bea8630ef4a1854438e7655c2a19c73d0e5d05062e186c9028150c63708736843308649dc542387364b7492193b8a83f20d442d540b881e10042f751b1a362227a6c8c53f0aa63642925d24b0e314fde216954aa28b0eb48a253cf91121baa9ccc6250b8e4e627fbc6251fed4f1e43293c390ea1a6a9d0c6cf2b854e6636d8618a72b19d46ec5389a47e0c82503c139026e281a310c621111110fe2df843f2ad94e16030823aa6e7008411d530b8d561c42013c02701ca0a0297cc2f70575451639e9144a57b1b04a4f5285a8c2086496b443f887e190a941c66d1bb9226644c86eca4df11242fe525d8c46186c3149216a4b3472c8d45245885a17d291ac66f2491489e29f9226a00b40148e35227860a04e492c91c6997f1b1c3688cbea41721644508718a3c7519c8e351b5886608cc2fa51b3a06a410438a903ca363222c96e51a98cea53aa8d2c7f123814646a2d947ea2e754ac1905149842a0b6c14051458e6a1ccc36f8efca23711ec311862ea20b1b6439951038a9a153c29d8d92a1df150c53b50e789b61eba86cc39f25a6432e97c8718a18b19d47fc50bf8d8e1b3464350bd8da6497285cc0f5284542d632f9488a15f03dc937487f81f221fa031c0fd00c53fd607a8ff4a1571c2ca8f4ef38d9e3bca84cc08b2b0d425e07c9388a11f1384a7f508983ae51121d2c2c90749420e276940a91bb024c46e46f58cc21bd27ffc0451ffd3bbe0348eeea0ff46cc8d8507d8e1e489a83cc1d3030d41d608494e4a0e7010ca21426185920982449c4d511252236268888c910b0b2c442488380d6220a773c0431dcd41c6090959ca0d70e74926506983ca4e52833c1032a014196081939890c703cc4314f598e7a3d62831c65d28f9417639c9538a0a31ce4922504385b6478a7fdcffb0172007c010827b01da12ca817c5fb000d409e0c98578a043064c80cc5770d7a0e0a800c08d011e51827fdc0d901b609ec01a84b29f4313bc16f80ee9f3f13aca264f9b8d6e0df27cbc22905213e567ca894f0cba25427cac6650cc227927c7c88b0dd53db610682529ec30c341a44f5d875a1cc27acc3b32b113d5e16a82589e7700c400e823a9e23083412b4f0d8b9219742f84f0b8d4253543774f0981f6001a783d27b00f13c0e1fb844e8177040c05d4f01850a4a7277ec4e905be193c3494007abba001a77cc2072afd3bd639d87329db3466c8d1863b22b5367e4fe89f90aa628126ced5cb1e9d366e36a86cb0da237fa649d5cb1e0e572c0b78f1e93b327646ce866d1b3d276633a866f1b3526fe37185c70c31253620f841d1789229e01d88a691bb01b407f920a91ab013c248957a91a3123cac948cd84060b3412148c781fe50c211cc20f0471230e2e980368ebb1b1c3ae48b987a20f3c1c38382916b1814ac748ab842a48d2453c0f3299601da43fc1cf02da4a0c94f486f824205723aac65f0baa12a4329469195362abc1148a9c8d1f1a3c07686908deb09c415945b785aa0952237c7550f61111602d80b486eb15042a2854b1b990ab608295a882931b242de95750dd50506b0086ea805317ecacb401980de0064014814902820ab4235907702e622c2156c06f00da119478784671e123c4c8b98f571e763b647828ef9055a276478842ad80de01b47878e0723e63bfc9e3817503523c04455828b072222d200cc0191df1038e3b5880d0935018e0d48ef4803300a47b081490282119400c846900c6038c01e85b10b6e16a403780e701aa1c444df917320e642d47cb80f902e607349ad846e81c701bc8d28e4880c711a401e85b108ca0394071807100de018c06580c1055a05cc0e381cb039a431485a9067215e423c9e3837307ba0f1c841832328090ab6060806f01c601c4012907320d641ec83c8f570df23d749e381d303b23e3c836906920ba41c41b9819b033a3c2a031c469007a16c4037846500e2018c156907320d641ec83c8f571eba135c7c7906d011603cc160877710461db43aa875f00ee4f1c834820305163bd4099822c855b11a42d8846500e201bc03180f902e60ab4aff8375216a422485b8f9709ae3d74463909720c60b04649808d24c90dd6037807100c63d5c25f8fa11f223e7c7cd8f5d09ae02444a68f94855b05cc07c803d0b5211bc25a960a803316c4037806d00523d840a4814108ca381c77f8f1111a20ab44e9801906ea111476c401989ae) (q (ReplayFast.packedGroup 6 0x196411882330c0617bc20089750dc95c2e1cb93b0ae132dcc2c28b7492eb13a404c86b50a2e00dc07295b50d2d1b961c886610b921964aea945b0d8608c411986030bde100431c86e50bf21a141298974ae0f2fbc2c28be0abcb2e348adc585171525d61ab8283227a21848ad460389d202642e484b10c061ad428b803700e201cc07280190d2e189c4d489ab12ea260c1cf91d08c0712c42e486c30dca180c35f95a3062d1b9627480990d2e039401b86e52b461afaaeac3910b92198413886552baa064c80c838105ca1cb40f293dea36346c4af25705a58e1e8aaeac5c90cc209c432a865901321b0cb8095d487570ea41d555d5adfe0e440c990190702486caea93daae07062c1c057018cc24862b7fc391014e0bdc15b56fdadfe5bf42aa853d15195bfe6e28a830a923632530ca611ad1296652c8a5b8a7e29642ab8a5aadfb36542a08a6aadf351e481395d38a2a12ca6e0c66f2465364e16c87309adf0e54a4e4d5f8452574a52ccd5f0a962962534d6f914d215542a08d9294c335bc2a08a609b230e741e54a778aa6157453b4a2d9b2214fc2ab8a2c9b23318c2a58a2a98af36442a9853f18ad3646631854718a936266c88d890a8e37026a4cd490a8e357ab7dc4c10e215be66e18a810a92362a534ca690a7a2a2ab7bcc6918da150451956f384ba5bcab7ac1930af55bce24b8642ade3036406b83ceaddf18dc30c56ed8b7e18f2b75c35b07d95ba616b83ceadcf1b8c30d56e58d8e3572b71c39d07ad5b8633794d728e9360e20f8d82adbf08a45ad56dd8b3651e2937c66d24dd5b6e42a93c2a4830e2c0c592408e2f19bc0a88716907b13dc2b447178da220f438b56d98da21b4c67f56d78db61cfc2b086290df55b560c99698ada749cca5056d187160f040c5837e9b0710746c1509fa13e1be485b564d877e59341be56cf89f613cc0774dd38afe374ab66c37907ad58c6b1885de9187174446156cb83260dfa41ec83d0a69591e8d8964691331b1c44c48bd917a177ab64c58d0af15b1e0c98b2e9be737cc2bf8dd4ad5f5abc8de56c5901a1daa45ec84d11795b0ea9c96b2ad7f5afc37756118d9a5842a6ec30529b95b0637496bfa3be3fc2542c5570a7e2a12aa2d54510e558ae186962b1ec15a3e42e8855101621d41eb968f0d3953762df850d0d52214c3ed94dd0a4a0c7ab5ec0af038551f6182947cad7708a45b456b98afe3782b5bc17f03795ad62bf8cbaa72701749c94c7f8da21b4c63f520ba4165ace2df863ead6319bc31f538984524e2414856af9fe21f3c42e56ad8afe2d6ab55c57f19695aa611495d7abae3fc29b0d3610d415a9e17791c32d4b5a541eb565d83265972b51d4ab06395a8692a8792ad3b064cb4e569f8b46128c2bc569d87165976b2e969b862a5a62b2ec38b2cb952262789488aa6b54d418d5699837a505c0df56978cde468282ec62b20b95a563ac8808ad2704940b056918dbe1cc2b47c66b072a4142b46c2ef17695a2e3379644ad1349d440b565dacba58a29dec01f2779373e1c58dcead0f16042bf8bd4ad0b016c0e05683aaba17bab40c8ab2cff0cc41be549b8706526c1bf567d85de1a72b2ec01f00625972b3dc4310be5373e35e85172c52007cb2e4db197ce16145ec42ed9b9e16146d842e985da0ba406856778afe59dab3cc0db0b4d59de2c08caa9b9b37342bf85811b5137366e685851b5d59d627384b2ace719bc1779644ace30b8c129566f840a1d343df92fcacdb171c2f9566b839a3d8ab34c66f0d3552d600f8035086d361e36185c7296935ee6bd85811b0d5366a6c86eaaccf1b4c38c454d9a0e15346745665860a1b34193565d828e5972b2accf30aa6339a920c0dd2481440e06980e10a0d008e04a80232cb1365eb29837c9b1f363c881965515020dd46e14d8facca363c6cb56659b7637342a38d869b2f365c29e8de69a231b1c36686c91a21598e27384e9228959862e1866d0c7d597e36686cb18fd32f627385a6947b28f451f854b197928f62ad8543147959761c581bcacb719bc3ae565986fe0e0404b9652acaf025404b8380acab156c2a1855914c9594e1898315006d594626681030a0d593e17783d6ac9b0b7c3985277827e49dc0fd564b8e7a0eb43995649880212cab23c66f2bc95706ae08718ac8b535c96e56438cea1a6ab20c61f0c3658fe2769216a48303a40f29240a7ef198c9fb563d8d86198cac15389a7121f2ab1dd1bd0f9a20241eb5639825a06f2b1bc30d077a0dfab1ac30d077a0df2afeca41074e57f2af6c2290d8e58d28a2c7392bd93e6e1c391450e7a3e6a68ac6c70d9a3452b1ad2dd2c67478444486a70fb958c635295d6ac5f08a45af562d84522d9ab15c8ab06f9589e35c86b52c4d58a61c1837f05ba09eab13c24f0c45589635d837cac47477c37445fd8b8617f2ae9d535064153ae18683b906f92d06a758b2b0b022d02a75c5890b0636ba936c0fd1fa119ee33d95d324da53aab10c22917d11d5e3ab86eaac3f0c341c254dfa9be55aab0bd5d324da585ab0ec22916a9586e35b82530c45586609b8620ac2f19ec3678716ac230c14b014a47826a291ab05c6ab0d5a18627cdc3ad1f3517f622485470bf92bc60cb83c10aee1ad439946ed8afe2bc22fec6ed111e213c2fe5609845216f436491e0a8ef17dc2f8843328ed494e1ca9252ac0b) (ReplayFast.packedGroup 6 0x15ec207967490af215c38d56f7945a5bdabdcc591030a1e5c42455598cbe4af293ec675294249f442a839510ea5562bdbc66b24915ed61d883e8af6712c42ba57b18fca4b5a93ed1a925665282104c363041249f497e57818b7e213442c97810bbd5cd6337973507de0b9cb2253c7a78e18f2a4cc4c329315ebe39f85610df55eb62fd91969e130b0478457ab8cce0beabd4c3f9009a1d3a3bcc0650ef1242604b809305622422bd3c03d021e067c07c81852e9a01e2acdc4d72b3501b6083806d03ca4dbabd2c09705b603babd1c4d107fa112abd0c47327815e7e08781c703094fce23684b927e5087613e8279043a194abcec5ad039a425a3c0c03d0f014eae0eb93aaae2b123c08385b12e295e6e327933aaf33172432a579787660d6abcac0fb00f50e661cc83d6a8b3173ca3250fb8d6e1ad40c99479071651627a8d0a521f63d42bc9c1932f230e2c1bf578f89b2080c948578d8c9e12cabc5c1392a5d3e6e35a8f9b0ae95e261838368a9ab5354375578782d2059c7925785860e1aa2bc1c30b072e0c9abc0d6b30442097415954638712518abbfc66124355df6a3282712c4951963309464aef7185c8d840638086018a1d2c1d107495de60b39778ae9702cca1451b58cce46d246ec1e511b91bd61c486f49fff03dc7ff55638cbe558a83ac47b20e941ce07a9072a20b1ce488254f98cca5d2a94cc06925314a4e0339292a877072ca1d52a98bf653e49548246a52317ec9488028aef30724b9657778f6a1d9403b800504895dd617b82f501dd5dce02f94068287017c9168142a20b1b6439782e522095dc69169382aedf1b7c3468730aedb1cec2dc576ba85e1cd2bb4c139243d5d9e335869aaecb017c21b576384d20e02a33d4670dd55d862518574aebf0edc1da80eeaad31cec1da873105b255a2b51d6a323415d7615d82b905ea0a0297cc0a725f15d6e02a8084a593036496457598caa410c3115757812602642665755812a02642bd507fa0fe3da2ba9c3350d7d008e1c58095012e037406f93df004503fe07f80b8aea317dc2f885cb086d5d3e35d86b306955d363cb87608c2b185435f4d7f871e070a6bdcd7b0afe16146bf45598dc6187a2a6c5590a995d2e2e682310be15d260e181bf02364bb26a2cd451af137b601b818f2cb1366e6cd8dec91f3170c47c524b8736492c96b4d4b84be5232146c25f051935266a4853f0aa6352aae7d5cb1e3e573c7784adf95be18faba1c3072e855d1e2c28b72ae630a149dc514f84ba4ee2889c095012e0e0a7e2c709038529868a78fc522250bb653082eca2a30264b984fd583ca0dfa7e5c57f17e13ef67de91511faa0a2488e4fbd9f7a0a141458fca9f7b3ef41439114ae8b0e741cd8c2cae870e6c1b45741973e5cfe2c28ba0989b312c2bf8c4cae270644b89573d85a609f2b9dc5a70af15ce616982d90ca95cde12f8366ae6b0e541e5571d8b9217c4b8e973380c217baa27c031289d5cc62008036ae5f595480b8ef702da400ab96c10d02a959567918f0f02e641da791c16702d23c8aa08c2dd0501455e31d8262a2ab0d34a0883488b6b17242da4ce5a2aa3cd423491568ab359542ac8ce4a2f70b8412a514ba21a3da48bd90c110d2452ab95c1890379521e3699486a5df14cc9774d459a8a0e5c68b572985961eb28d0c39b07b146768c1919d0e2a4682908c51703224844b3a857aa42315d42bb84b303224842674c18d0aed339e8518f4f22d244e443490f899cb3394673854f19d1545e363951728e95c9e35a964099c31b8cb8d86be935726ac6704997932e2dbab92c84b0c7d5c8e5cc8baf072e2f0a997d613265e2e1ab90c34d2e3f049435f5159a2d2449c1429158ae3b172432c930d0be15c6e187971aa68b016c9a245b58b6a1952b8dc311006d5c562708500ac270e741cf8b9aa3630b8c12a4d1f80d2584a670cd1f073e3382530c57f0b0236aa52cca5914c13f762c691b0914f3d3c4538fdcae1f1af41a456d98736432c1b5454d8a9a33ea691c5531a4556d61cd8366ab4705cc79f538380be051a92ccb750a7e2dda66ccd1b073e33724d5c39d073633624d4c18d0af5265e96b8b9a823b047408f86be92eb1b1cb6c46e5a5ae0e6c10c45b58cc2172437285f1046217bc0308659080216d404c83910d8625d43888745132e172436186db2b6a1afcad18036932f16d433085c90cb21b942f785f100c208c4200897509d2026434b80e501d200dc0c889968dcb198437285b50cc20e4436185ed13523fdc9c149a98b92198432c84e90d2e08cc11885b50b92198432c84e90132039407484b1006e064428b89978b4e15da4c1d2590fb5180e1cd91a88b6b1724330865909d202641c886c30e221b9411882330c06260c2f784010b6a1b8c34295b52e2916d62f7840109d225d404c869701ca00dc0c885b4930719842e4865909d21b94aea8233046219ac2f6970f0d2e552c330839128b602644c189a909625c524c1c09909625c5400c89ab132e5c344c15715872200dcb8a81912e33029c0df491980322462b8ad71501dd5c5e3658bfcae2b06342ce80372e27145c2bb570f8cc2172432c86c307221c44372823304620394b87571187362db26f6c6c91bd95c3e04c84b1006e064428b85b58b6a15dab86c39b07951b961c882b90566029c9b54603abaa19841c8945b0b92))) (q (ReplayFast.packedGroup 6 0x5fbe25f97eeb17b13447c2809900d962ee25f8f80b17307640e88f890ae23dc2c5bd20d1f094d267b794d3269162d61c581c2b167101401b47d7a53a0f540e587d6b1630a949a2574588ee22d2a9fc391014e070a6e3c5570ab6371a6f5cdeb2a7d41be5f8839b1741311e6238c2f18760e7c6294c47ae8a30e41cb8c469a8b43e478f817120dd26ae4d58d44b15f471c6874cdf99be0e7c68e4ff382e205dc0bc8ff2a58303e496058ad9c1e0f547094a2b940e2a0a513ca2714562b1409b8ab8945704cc09a8c24944f28ac4f88139144d2726af48f4a92df05b40ab49019202272409c896eaef713b4bbd53758d864dd2bbdd77b0c2e00d423158ab9daa3b242fd8e88b15314bcc29551381e6544a262c05b0d86100426253778d86007c9bb58a78d820d7c71958a59416285c09c89ee9d8f614c725c6c11c962f9c29f8c049c971b0429d854317dd38de7258ec51c6e3b1cc2958a389da118ac50c6c106be3842c4dc4c32b2d004e009844a948f2804599813715c1281e5038a4715c930d66408c350452340a0f7c1ef3135627e1cd839d19a962762bf8583155107bec4e81f703de2a8ac4ecbb903da2ab2c4dca1b142207cc4f75899ae7603bac4bccfd1a720e5c6b5561d96de58745dd4c55860e56ea560cc550b0e2b02c4ac38f0289624e0828086b123524421a588f803e00d421d531380be4c4ac46c5870b123692c45c4730bdd262e1ca9664930f262c2c28986b113026404b8095070a1af42bd5243a38e490c8e0573b81c2037404c80952e75621e1c39112a3d7199c8f5558d8132025cac65725851a097cb9287c6b10b4f6432b509da1e605b484e5883807642bab51c3072d4562063618665243161fe3319103085a5d5a806c097012a0c3490e4fad9f5a4032c3ec0df01ba22ec1e3587b834207eac3cc0e101ba169ac3bc097012a0e241c05875870e0e029afc88326be41e2c39c2ff056151de3319476b0e300d40198316b063198c2f74d2f8b8e60c2013c2b90576009c9a84aff9a5e2bfc2bf8afc9a5f160c2c38d2eb0df00cc28a986d8af65fa6bf48574961b2c3c8d48b0c9ac335842c18b06ac47588cab5586b87120a5c16b838303ba03bac24c391309161a61c4986904da365ac34c03703325962c33c4a30b3215d2c32c271062a066490e5863812e02649e4586184e20e2437a985f8572040405b585d861204c418e58518d866142c2dc41f2ad528d614b875290c74c1443149f3946a292409c89f28fbb21543ee86a70bc161662fc862eb0af4d3430d585589ce13bc32952b78d9a4adcaf353b580c24ed421d562fac5e2ffac29c52117c961461528236b09f1a9c18d562196b61b0cb10584d8d861b0431b584b902a20fac24d77507dd4d8e9b197a2aff7130c08197faa4e709c45204f1ba4e6177240ec81d04060b0478d5847840661161608244b0871db477344c5898a10f2c20c4c9289560fe239847b1d812cde366946695c72cdc09b8ae2b07b155c543583b82722ab2763c52f0a563b1ac1cc307306f097c1b658358cc260ce2e78654a9b3170c33694d8ab730e5c8e083d704ba56e2bc0c2e72f015a3e177968ead5f097cb575831afaa188ac17c349069a0784b90815eaa930f5c3359548b05b08a4b18582b84da4872c14c6811eb1609e33285f0b04b12ac813582389de139ca1e4fd583be3f52627c6df0d02186a3e9cc532352313a116c0fb057e081401f828505e61f4c116582180ca03ec15f80d0b03f0f5416192acb03b1c3c0df5449841a51223eac7d5265149de08681c924ed03fe02780feac030164a49533d873e0c2c1b350c7ac020e0a7d4c4ef267937ae6f590c71f51606e2c48ffeb033198c2fb411f8236047c2bb4fa58cea1b3c9194deb83523ea26edc1a9033e3e9254bcdeb152e15046ed570f8d6a5c3a817c4d9205d109602083f909721094c0bc0f300f56056347869309de1ccac09c2df0501604626f8460b01f47041cb87eea1931cf4baf87329f6b106c2ee4fab9f5606940cf8fb49f573eac0d490c8a01b40347c1495d92ba262ac06d3b30042020a806d015034240327d4cfb3033e3ea2c05c1e3096600cc0b250c7834a431ab16cc0b2c5a2e02a6ad4d50d41574601f80788faf07f43d487d6a14757440bc816d21453c16782817902da426a782cf0502de3d1219cc25904aa0ce410b58098076027ac03c11302a960161c781beb007086c13c580183ba0deca0e57ff88d6415a82dd40f07d1414e82d853320a55ff614382bf05e508f62f6823c8fab1f5417957fb89ba140abfcc47308b55fde1fe84d108995fd601d8078afe7035c0758502afe314bc53257ef89ba5922bf6c30b06d15fae9a88a4106b55fa60ef819aafcf078c0b157e5811e02347d347bd840a0a143de57e39ef63dd43dd8f78a5eb072497a8152afc3059c7be57df840609123b9c8130ee550560839414afbb014c11d82352fb719942f757d987221984a2d57d78b8e18942f857d5842a0b6c12957d39eda014c06c9204afa3041497557cf80a2051a272c4e5080e118abe6c00f2f97005493557c9880259d2bccc65d2f315f1e26d867eaf8b019c034832a8e9b1e2c3a6850f2e595f0e255857aaf83166c2bb57bf85c60962addc1372b7558ce2cc84dd0ae958c6b1986a32c6158ceb1986ea847b018411e57bd849e08d2bddc6b90aee) (q (ReplayFast.packedGroup 6 0x637e0af8f6eb12711ec9d9577b8c5e3e2aa69c2d901de0bfc27795228fff1c4c7b981c90646034c7bd815502da3df41988f7f32021ffaa60d8c71efd4bf60aa815e84c31d7c40a876108ca502423d8485091a3dfc7c18f811f0e0b341fb82951ef2081c777810b04c20b647c684d90bf61132130c2951ef250247bf87650f521d7c96381552806503c1e982831ee64bf4130817903960d847b898df03f10a561698294a62b0b940829314a7ab1244c49530385b24b32977c0f902f201e2952cf790402455e16591569e0f041c043449389263e2a0aac1551f150f9624880eb01ae03a417e94030a0e476cbf9415789ae4a947c1415582aa63d476b415582aa3ddc03481c51f16055c7bf81e103ba0794bbd8f731ede3dc4a608f8901f202341f28f071f064a947be940908b63dec7c082c100824a3a952c4db09a63e34a698f849e0f055c7bf81dd1ee202347b980f903ca3e240f08f6f29825dec0aa8f77038a03a426b85331e32347c97792131ef60b1c3b28f7926520a547ba43e588ca121423d8f811f0601047838f1882af3e2c0aa8f77038a03ac06b80e9059a055c7b781db03c63dc47c48f73011a03e41f292a51ef64f54c7f87a3260563fe0aa8f7700d20714a7a88231f0a136c26b8f8d1f0611eca69c40711694f561e99402a54b0f940ab8f6f1ee603e40f18f891f16071407580d707aa4a94981c1ff0b5216b4283848d1f0d4a961f281571ede3dcc07c81db1ee202340f18f8902aa3ddc1668069038a1e8c3d488232eee135c2fc93d51f050f960ab8f6f1ee603e40ed8f71011a078c7c481551eee0b347c58069038a03ac06b8e23254a534c7c6848d1efa141c37c85a9322e3e0c26b80d10f520f947bd83d5034607f21f2c48d2fe603ac06b850701d20f949f3866713a5055ec8881551eee0c9416681c501d6035c0748e2331fe4c0c0ab8f711ee6077c07c90b11f1250147bd852b0a663df47ba940f07ca3e1c7c182a708f23b6ac7fc78f24e205547bb8325038a03a4af788cd24d203ec7ba8f791ef60a5614a940eb19303e47b9577b83c23dcc0b68f6eab17086c140550d850253ce1b08186a7ab134c2728f84a51711e4c08527b81fa3dca44ac0fb265105560aa80e931fe3df20aacf6f24f63e349458155112a3dca945d8f51f15055693d8f8d1ede07140748ed7254a3dcc07c81551f0e5deca7992130eca01f403b846b007e3e2c7c1958b1ee949eec6480d7003e48147b98ed71ede05b40aa927b1f0d055676b80f902da4a2c7c698c9041a08547ba8f79007e01dc3af87670f0e1f640aa93d51efd05560e281dd320a53040aa528b9dae05b4c8a928b007e64347ba528b82da225407c81c5251601dc005950ca5174a9403281c501f22254945928f1ee20b440ee8f7eaef73b5c0748f8729a614ac2978f891f06077cbbd8f711ee63e2c7c680f92b162254945803f1ee963d606b98cab19303a4c7a8254a42b48540ab527b9dae07141068f75007e63247bf81e103ba07947b98f6f29823e2407c852b00ee49ec0aa58c99ee608547bc8ed7041a3dd401f80f900ee1d9c3ec93d59e023e2c9ea8f7a8b2b14a4acd8595105e206a952d2a529a73e1c0bc8f72a54b3dcc074816d1ede3df495298ff1eed4a9607594d31f1605b47b78f7d0df2645c7c180f9038a01940f08f7f05a2076c7b8808d25562064952856908ca1224c64844cb22f11fc2b452a58bf217ec9528f82a9a7136cc8a8f8903c6534ac7fc33731fd645626c84d51f063e14c89c479241964460b68f7288a314cc228489586465f547bc82cb011e03a4129820d1eea007c12c80d7240a3b5c44a8f8b09b2182c7c153d581d6035c074860727ce0bfc349950f071a4f52c87c00f1ef2114c2fc950eb21b3e2c76b80f901d20834ac595031f0617e43038f8d09b250d4a5f8f80b2175f540478f788fff03e41ea87ff074564261918252b20f0d040b25905b1ea00d4c518f830a6614bc7c48f8731b30794c6c590382123dea0b2c1e102c9640616182d11ef63e3408484e3269963fe129803102c162ee1fc849c89db0b8c2768692aa0b17e416d8f79011e0b547bd82e31f1a019c15e80ed01b25414c6d8823108620643d198fd0cfe18ec7c58f850c163e0c228845308ca0fdcc5d8502b1fb03b407487130e2a3e242d385a90b623dcc7c383d502de07faae4c365030d09260ea8067064a003495592bf0f660044124400d80160034ae458fb85620a145ab58f9b1da07fac7bcf6f06823dfac7ac6071f155c7e091971eb1e708141638244b1e34efc7c658ef9f0a13947c158ed82da6332c75c533319963a623280f1020e11e47b98ed71f0e05e403e58e78c9e15eac72c5f90d2d638e23585b11f0d63861b098df833a066ac6ec1cb0586208ac6dc08f05924aaa93cd279048d4d5616082c71ef64d547bc58d989c61cb4a5ec5b10b4d47be20391ee880b1014a5e58d783aa63567be98d3866e3dbac68d3211edd122e245975ab19f0a147bc58cd82ca3dbac5ec4d7317a3e22c65c491010d63261fb8f80b18f072c7b958b3866e3df2b07c3311ef91cae047960e80df018471181c5039a072c0e481c71f123dfc7b78f7109c216c403780950242169ca57872b0ade0cfc90798b2b18b0484a7758c3811e02447bc8f8509ba5322c60d2a11f1562fe2fd84d910321ecc22680150051) (ReplayFast.packedGroup 6 0x3dbc012802b02aa133c07781071dae42c47b94029802a3e340958f7701a23dbc0e7861502160b9416f8f7f1ef20d940e88186802b04ac7bb80d11ede073c6278f830c2a17ec26c801500523dec93d85b7064a4d347bf4029802a313c7c1812b1eee03447b781cf02160b4c16b8f791efe0d941928775110900566278f8302563ddc2fd80d11ede042c012802b02aa15f400a80f124f60e940778f7b064a138426e8f7f1efa3e247c283df273e4d7a00acc4f1f0613640958f770bf603447b781cf011a019c30a877d0efe49c440f85b70f6a3dec30680291dae0054002845302a24a3a3dac0d11ede04ac7bb85b71efa0c947bf8c4f1f0613640e78615011a019c3bb87970afa042c0aa83df29e60f1a2dbcc4f1f0613640688f6f039e1854046812b1eee17ec44d457d989e3e0c26c812b1eee17ec0688f6f039e023430a832311360e966278f8301a23dbc08580250056055407880ef09c213747c490891f0904ae01883a5025649ec2db8f7a825705fc1d2812b00621ed416d82e105aa3de47bf8f7b0afa54323dac3a5321904ae6278f8301a200c426c8f8d05c6096c188851702550e9601883a505c2583c12943a59f160e9493d8f7b27aa1ed21d2cf7f1f16181c9aa8c4f1f063e3426c80d11ede073c04680670c2a042c012802b02aa1df441192bf07e21e8c2998f89074a52f49b88f7aa97b03447b785f91efe3e2c3038f8d26aa019c6278f8309b2073c30a808d0efa0fc441187a302164afc1d2852f1f0e14cc7c48843006254347bc93f506c209e48a486610c72608c33f81550e2652f29fac0d11ede023403393f4aa1b03447b7808d00ce0d949fad43b1ee50e960e782db05aa3de47bd98fd07494d566278f831f1a13640688f6f039e0234033861502160c8c4148f7b24f65f543bb8f790f2e57229a6c2d705ba3dec7bc927b0e554b367bf94c91ef1480e0688f6f004a00ac0aa93dd02123dfc9a683251eed313e26f8c4e848701ec0028242a11f07247b94c4f8066485c417c47b1f151e363c68ef890530b5401899088afb0c8c12b41d18f321ecc103832504850346068857d1f1a0b8c7bb81d105be3de4934832326a90746068857d1f1a04847b882e51efe0b7c7bc836503a2042c3bac7750f6115f6068857d1ef60b4c16a8f791eee20a43d8882f0bf24aba417c8290f6203442be8f7b05aa3ddc1698f79040e20bc0148f82905f0344076803308c520a60908f7101a215f47bd82d71efe0b4c7bc836503a2042c3bac797030d15f62be8f771efa0cdc9aa460da4f617ec7e898c11ee915f6019857d09b2646a2bed27b003a15f476b92031f1515f60e881211ee2023430a80d101da00cc0aa857d1f0617ec9fa889a8afb118c90b85f908ca1dd20e8c121259a3dc2068cf73105e3e0c4148f850c1a3e34015802502aa62cc01980d109b663bcc828f890b9e624c9d991d3189e522484740d182423dc40e397c70c1a3e34015802502aa15f407780f131663ddc034808d0c2a042c01880d10efa1e6c42181d10e5619fc7bc86392a195f1e4178f8310525f1c7c241d182423dc40e3882f1f0620a47c2871303a25f1e2fc84e483a362cc7bb806902423dc40468615005600940aa857d01de03c4068879b03a23dfc085889b20f30c8ca7983d0905f18347c6802b004a05542be80ef01e207447bf98b31eee04847b886150bf6136483c4829892e0484092857a8c1b20bc2be86971c4605540908123024a07447bf98e710523e142fc860d2f8e3e0a414c64b0c9e20a435f58e7905e15f434a57c7805600940aa857d01de03c40e88f7f31663ddc0908f710c2a134483cd079259b071c7b95079811a226c191937e90db0f441b09078905f07447bf8121024a1cb42bb48298e520d1445c457d8242049427084dd0af91ed6c648ed683e350247be41d18f6a1e6c0f881211ee20e540928123006207444148f7883a3074408595c89053639c13d47b58066048c09281f10eca04847b881d1011a1854c598f7700d2164c068802b004a055426780ef105e3e243da83950062388c4148f8309a23e1443685f9255e3de4327827a90db1a4c34b864b0e4f1c9c35f48299c4620a2417ce2309ae3e0c414c60d31d2563a2c9c0250056055407892cc83e304847b881d1072a62cc7bb81230c2a042c012802b006205547c6990101e203bc26f84e109ba3e0c7c48f850bf61c540f8886d10525f1c446863904f63de20f8c4e11f1203143cd882f030a164c0f88f72b2033e34c8081211ee2023430a81d131663ddc03498ef0efa210c9388033322e3e24c8c85fb32373e0cc498f8ab2331c541ca98b31eee048c090861500620554be3863904f63de49fa8ef8b22f63bc01993cd1f065f9cc598f770bf604847b8808d0c2a0744191889ab1df136426a98eeb2030554c8086e302c564062fc8f8d02423dc40e8839531663ddc09281230c2a00c471186bf0b9e09ec7bc820706ca6404133863b1f0a1cacc82c033004a00ac0aa84cf09b212cc7c194892765640608587c10f36061a13dc2812b3e09eac59d8b332014d560aa81628c2b0af4018935504a664147c693551c460c44c8b85170c29645e9aa82bd321b00c412a5905a6aa0af4018825305a23dfcb079354b20300c412946158c1e1852c7fd59f11560e12c7ac51731cd4d560128f77059e3e340aa84e326a9))))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc0608f7f07aa034419187ff025616a42d892f503fe3e1c34b80030f4e185c30387631f065ffc977412b899e05542d340d19efe0f5476b800f02da03140678f6d1f163dd430387d5237e633a060cf731dae00947bb84cf02aa003c39685a71ee63b5c0b681550b62474c7c393bf0c2e181c7c197ff2fe100960b680c5019a033c006815510d242c41918f7f20d20f4c00a85a931f24efc3d485f92eed005639684cf0b4d003e17182e51eee42c47bf400d989e3e0c00a8f71001a135c268812b1f11003600a8f7101a23dbc30a810b004a00ac0aa800d1f120664060800f1f1a061c27780ef26f2041c7b98f7b1dae05b476f400f989e3e0c12d8f770bf600347c480c1001e06640688f6f0c2a423c01440c18332096c7bb800d1f1200547b880d11ede185408585711f0a024406081591f1a0b947bf81d5268d056606080151ee200347c485711f0a066412d8f77189e3e0c0688f6f0c2a17ec12494fd1efe18ec16e8f78818303b40cc800d1f1203447b7810b018249ec7bd920305b20b4c0ac8f8d1ef21e2441283428333096c7bb800d1f12313c7c1819924f6003c7bd80ed24060b641698f8d1ef217ec77c95f3068506660688f6f211e095c12d8f7703320c8c1218f7f189e3e0c0068f89074a096c7bb80151ee203447b780670c2a00c4395926b1ef2080c1bd9237295a3dd4a71828307a6499c7bd43a58bf217ecc78419984863dfc0068f8903320e947c6818709de1cb4c72857c8487313c7c180d11ede14bc7c3825b1eee019c30a832503320e947c6818725561d8c3d9857d08923e2c4668243079e3dd22bec61504b6226c7bb43cfa4423b5a1d2c25b1eee313c7c186150bf6095c44d4199801a3e2400a8f710332096c7bb80d11ede019c30a92ab0f660e947c682df24d23de21d2cc4f1f0618542fd824684b700347c4825b05b63de41718f8d011e185416a8f7b24f603447b7806705c23dfc0ea877f105a0d0e00a8f71189e3e0c2b8888d1f09096e00a8f71025200cc00e8025005600c4711825304aa33843008f8a84af00347c480151ee20666048812b8ae23e12007c02500560554078936e801b00c40068f7702560b84c84800d1eee04ac17080d11ede075c6278f830a6600547b88129024e185408580311c464eac3c8881f03324afc0478091001e3de47c2845306f617e48a4825b0ca20d0c35f41998062095a095c00d1eee00c47bf812b033249ec7bd82d504af0e942fc825483333dfc0cc8c4f1f06042c0688f6f02564eac3c8881f0f1600347bb81d70a6600547b8812700ce185401892bf31b6003c7bc845305b617e40c3825b1f1a0d2c370871513bd06666278f83021603447b7812b27561e4440f878b001a3ddc0eb853300ce18540cc92bf31b6643a0ccc0151ee204a4711927b1ef60b5419c85f9074904ae0068f7710523dec93d832301a23dbc0eb8c4f1f0614cc01882572a0a094a006c0d11ede003419283cf1efd00360958f7b189e3e0c0cc8f8d0bf615f40688f6f03ae14cc30a810b074a003495f43cf82563dec6278f8303323e342fd857d0b1a05541918f7d07be0f3c8a2835c8afb313c7c180d11ede042c16982d71ef23dfc192878d2755124e0f88f7e833304ac7bd82d9030e06647b94187802a3dc4018808f01223de40c38f84833304ac7bd82d90b2603447b781d7189e3e0c299861502164a5c95f816d2fc20c9476b93151efd04ae0688f6f03ae313c7c185330c2a042c00e927b02563b5c7b9857d1f1a066494b816f1f0e124c04241998062023c0488f791f0a066432798128afb49ec0688f6f03ae313c7c185330c2a0d962fd8028833300547b88c4f1f0603447b7810b06c20dec7bf832527564a8ca20412ba4f603447b781d7189e3e0c29980151ee2185401880290bf63e34095808f01223de47c282df030f193c0cc8280825703447b7861503ae313c7c185330216644494b4029a8aa5f342294015989e3e0c0688f6f00ce185404681cf02563ddc2db8f7b06ca49ec2fc80151f1214cc26b877f103e5f2c2294015830e3dfc01585b71ef600a401281550b2e00547c6812b1eee03440bf8c4f1f063dbc019801d0e5a183426898bd1f0a3b5c7b9886906465e6c2be460d802a3e340c38f7f0e5a16dc7bd802902aa49ec0688f6f039e0234033861502161ddc3cb9079011a04ac7bb80d11ede073c2db8f7b24f60d942fc86151135061e2db8f7b02563ddc0688f6f064a061a2dbc0151f1a0094015815505b2165c08480ee8b2f00542718f8c86cb00547c684e3189e3e0c0688f6f02aa05fc00a8f8d1ef600a41b2832302563ddc1928f7f1efa18347c4853324f6073c30a808d00ce16dc3bf88450eee1e5c08586990e26165a34cc15510d91836015802501de00cc00e872d0d3241a41e883dd2ca663d41c145b781a23dbc0958f7706ca0c947bf8323005200547c6817f189e3e0c019801d004a00ac0aa84cf09ae13440778f891f0a1cb434c864f0afb0f44b2988b886cb3dec014812b1eee313c7c180d11ede061c7bf8365317a3b5c4348f7286cb3dec0c38f7f24f600547c680d11ede073c0468c4f1f06185408592bf0a664efc7c44187805249ec00a8f8d02563ddc0688f6f039e02346278f8300ce185401881870eee54349fa88251ef20d8414086390c9e3e141fe84a083a30f547b9418781a2) (ReplayFast.packedGroup 6 0x12fc31c9799087262e4030877d1eea1f0ca59415981820b6c7bc82e31f1a18ec07382e11efe039493d82e702b20744bf14159841a52fa073c25b1dae3e0423480e701820b6c7bc80e505ce056478898fb1ee9056612d8ed71f0211a402080c105c63e3426c82db1ef2023c1708f7f057a039493d825b1dae635c3bc40e781820b8c7c684d905b603b4072927b04b63b5c2fc8601049a039c7c282cf1f0201041fb8469288d039e7c68f7905ce096c76b84970c76196c5e784691f0252fc7ba82b1050a2d92060c07102aa4a6c7c280e701823e0a073c07102aa137c077802f1f16182c23d845e818301c4072825b1dae05540738f8909c25e940778f7900523e3431d815908ca03047ba95032b1a24ea0acc4e104b63b5c28398e31235039e072800d02aa00a47c680e7058a0ff4268809124f6096c76b8065001a0554955881902b2220c1a1845282b30b1493d825b1dae0194a28875f001a05542fc95031eea4ca47b9818731d9039e12181d7319903967bd81551f16039426f81591eee039c03993511ef2081c23d850700523e3483a83a505f65eac14181f10f624ac48ab98b683e30becc798ef91eea0c8c1518f7d28b60d5a0acc2d50c1655da073cf8b01ca137c23d8e23052a00a47c6815500e64d447bc82cb20ea12d41d2820705fa0b5c0738f7f0982131c7c28f8109aa18ec1fc849d104e20ac3d987c310863be4133839f0cfd03961d28f8b1c463e0c07280291f1a07c41a78503079e056425a84d904b63b5c1698f7901ce13042638f851f0218ec234849d26a611321e7c3fd07ee3e141678f80869f12147c083f704b63b5c2428f81008212347c3846509b2113440f876909250a5628191db0a0d07c61a78f8b01ca3e0c12d8ed703e23e141678f8108d23e0c7c580e503e23e141678f8107ee00a414a8f8c859f121479041f184b63b5cc6481f0852b1364948978f040e3dd414a8f7883e302440148f8d059e3e0c26c825b1dae01940f882ff05f60b4c14194c11ef21df431d820726810d3e9758f76845f0c8c19298cc81cf388c07340e581ca3e0a073c3e71ef903961d284cf01da039c0708f8b04b63b5c0aa802928064dc426e8f8d05fa3e247c2838d01ca010401f8f811eea12142f682a7257a18da072c283280603947bb822f1eea0a547bc863b10c108beacc846f045d03961fe825b1dae0d3c229881710364ac490987fd079e0c8c12180e51ede25bc7b943cfa5c65f5495240e5848603941a082d11efd0d3e0068155069d08be1fe82832b32080cbc787b1045e119495885db0c6e455caba82991ef10e961d28f770bf23e2c1e7936b1f1a17ec7c1882f292e41d48f8942905f50f3e1d28f770bf23e2c1e793e705fa3e3407685fb1f0650044178631292e41d433184cc89274bbc7b943cf874a3ddc17a83ce890319b460b43cf8bf23e2c0aa80291f1a17ec7c184df10e211ec017845c874b17e47c582d52a16543c7ab940305fa0e3415c86650c625dec2469250869f3df429998d331d5085e10b825486876354c754261b1da3dca12dc2471f15095e16292aa833306640cd42498902182ca588460848f1244783424383ae0764c7b419986c251020c3c16d31a904ae7b781d52691033e2e485f4818300fc162927b205e01ec7bb875f00e24b1c0aa82c5296640bc7bc97a51eed00a601481071dae04ac7bd8f8b09c63df40678f7705823dcc93d800d02aa06642fc86051f06061c7c3848d0df218dc060800708d23e042f68f7504060914944875f265205b4c6f40c1801a03047c4801531a1061e7c586051f0617e401481071dae04ac7bd84e31efa033c7bb82c11ee649ec0bc818700fa5ddc784875f0f520334060928904863e2412383d307aa0c8c8348f7e833300a40838ed702563dec7c584e31efa03647b9927b0d2e1c4c0cc834f1f0e05e403e87650f52284c23d84851f063e041248f7f277e3e2406081cd0b5a16520ccc465030e18d437c8f86819f036430382590d2e0cdc3ff8f6e8053138c7c58155033204ac7bd82c11f163df47b9927b09c600340aa80cf1f0e123437c85070c6a16c42fc86051f123e0c06081cd005214ccc6f40cf9f1604ac7bd98cb1dae0b040348f7324f6138c0aa8179030e01f43b287a9019e12147c0804104ae09247bf88b101de096c04a81c71ee1096e271815501de630c00c928e849305e41244257a4f60b947bf824983960f54121c5af03fd033e93d84e302aa141c48d89190b5203bc1728f7f0396033a0cccf7705c6181cabb418788da11ac7c08f830c0a50020abc3ff2e8904ae7c584e31c46042416c812b02ae140c0accf7d0212500c1f3866705f9055e3038f7727aa3b5c2fc8465091a12147c38f8100823df4a048f731efe03e497782cd0ebe098494497df1ee904ae16c810909c6388ca1791f528065dfc17e40e586460d04a018f7f07a64c9a06ac00d25f903460e694f4819f0f540ff40c189ae3e0c23d8156804b042498140159ee63b5c0b68025002a3dec24980c5019e01c47bb8f7d01ca03547118325280a3dd417e82a72211009600c8155004a0b649b84019801a00b400d802f01323e147c584d11f06181423d9590802b05b406280cd001a05540388f7710d242c400c83231efe01f4834876507a61ea4c7c85a9002900967b98ed71ef6003c0b680c5019a133c0aa80ef004a)) (q (ReplayFast.packedGroup 6 0x1cb4446890f1236221417281e50e5a2234466838f02fe0e54277866b0b1a0e9c2b781550e864efc37194270d7e0c0c19683f305ce0da2439c8790e390da634e887510e61fc48e5871d06d22eba49dc48d09fd246e466838f2b8e070a487c19307a1233617281e50e5a22340c983cc916305b40b78ee4913707240fd488d837e6014aef48858e5a079417284ef27b6532404a980527bd220e0b68ee290db05d49d1486982e65e9a422c133026e2c1a421c5c90256198c067956300b20a7407348418c0e5efa2cfc6df0b3e1a2c397482f8e7a0fb2415d0452062400c77b9017216240a200ac4d500291f563ea87fd17b520a602f94cb0875209e04d828714c11ffe20592168ffb541c3ea841917991f564a695068f6f291c3db81350272290a3dbca7d026632da3dac7432ae51e3e33796b288a7135c2998452818b157c41f8841102a1e9c22580cd018a07ea3c6c4d70b5a14a4225984b0abd1e0636f87328efb4e6c399459189a616b42c8477588da5e7496192ee8ebb043c3c0475589a6126a395c1bf00ae06f234cc05d00b2070233fc25f2cc1185631f951d06cd05ee099817b2d4254ba306c40b08bd16de311866b0eb9165e2ce8ce88b2b197caf145938d56476a2bec03504f209fc16f87548ab7175c0954551808e03d40d0853ba99e061224fc0530109124e330827107120ae2237c5c70c4e59ea21cc39103790fc6b52869c86eb0dd41f885570ab636ea014c0291fae3efc1428fce87e30dd46f383750aa2370a1d2c3a5151e2a0429d8a8a879f324c6ce43a5874a2a1453c43a58a9e43ba1b2ca6d14de153c539434fa36219521a1c743071e0fb2192c6dd059f41c41a540718cce140a007c071001d0a8e163872a84cf428c6a24261860e08a4c1c825f1f2e069418f425ba56a0c6a12bc66d0d35094e33285f4849b19acbcc415987160562117c65d04ee55749f541f182264c920eac413092e5d2a0e8c25f267906663309835056619acaab41878cbe1b7c35a97c328f606340c34159a8f20564b7a4187b046169a0accfd5197905560f285a6829f19841388658825712ac9f740e7820602d2072c6bb0d660d2206ac66d0b865c92060c1452b9d01f607e825680e706a4c0f406f871e0fba014c02922a60a2488f402985160a1c88b401983ba06ea00ac3f929a1003602d9150800f040414b94e6800b1294001c65f2879000600080291ef60b140c340018002000c7c280050029000e06a8f6f04b613542698002800b03547b7825b09b2135c001c0e71f19000606a8f6f04b63b5cc8880d51ede423c00c80011eee001406a8f6f000e03c412d8ed700ca4a3c001803f25263dd4191806e800b001c006808f011a3de47b8821529de54fc91b400181aa3dbc12d8ed7322203547b7800701e2096c76b807307a600043b287a91ee60724960858303fd000600380f104b63b5c03b807d00020012039c01901aa3dbc039908f000901f606a908f1edd00160148f7b01aa3dbc00380f101b6096c76b806510464aac9478d1f0ebe1ecc002807d048a119422485f908c23e0a039c0d51ede001c078825b1dae023c04680c71ef23dc47b387b680530424003401981aa3dbc00380f104b63b5c7bf81d51ee605b400c95ef1eed006600c825b1dae00a401f8f7500df083400380d904a500a600c80d51ede3dfc0ea825b1dae019400380f1005200340aa8261251d00a600c80d51ede3dfc0148f77064a243a014d90b00333dfc0039903003202347b8800b064603547b781d504b63b5c00681551ee605b41ea815325ee1e3c0ce83f10331006619180d51ede075400380f104b63b5c032882325561e8c3c580d51ede075400380f104b63b5c032800d02aa04247b98f7b253e0f54a1d8f7131c24b02007c20d0809001e014806f000e3e0c0a780191f0a3e340038f8309be0554039806f01ca5304a648f790c7603047bb800f255e1ec44128503096a127a072c0191f0a02440038f8309be003c03980e501823ddc160927b02aa0564395812b259905660038f8300de053e2fc98108257003c07280c11eee0b0493d800d02aa08bc44d406f800e20bc7c14019800e005600a8f82801f001c7c1800f1f1a13547c28015905e4832007c0151f1203940608f77058249ec12d8ed701aa003c0958f7f000e3e0c039801927b5005607280c11eee0b0493d825b1dae0354007812b1efe001c7c1807302aa136c2698f8d1f0a0b9494d400f81aa3dbc0038f8300e6039412d8ed702aa64547c680151f12134c7c2929b001e3dca00ad9151f1a03547b7825b0029001e0068155000e03340ac4007801a05540038323319a423c0f8400783e2096c76b80e524f603047bb82c103a200a47c6800708d23e047c5806f029e4aa47c2824389ba0b3a0a7c00d02aa053cc6f406f81823ddc0e8825b1dae039416081f124f6001c2348f8108d63e1ca028f7500de3dca0f8c00d02aa05660af815883a317ec0c3415982b2061e0148f8c82b3096c76b80e501823ddc7b782c124f640bc26c836508ca11ac2998f871f1216c48fe40e7802a3e22060c0c101ca039c23282db1ef2023c1708f7f05c63e3415e927b04b63b5c7c5847b090a3e0c7c084d90082631c3bc40e79f16039c9ae8f8281cf030416d8f79011e0b847bf82e31f1a0af4072927b04b63b5c03284d901ce05647c297ef0802) (q (ReplayFast.packedGroup 6 0xbbc5ab54b98b3652e2a7bd67d05de5a92a7ac2f929e75a54b3e424d84ba09327cdcf9b2c95539e3409570a9c712ac32f947b0af247a428b819aa9b3166cbb654d78cc21c42a68c919204251e4136860e8c7f1b7c3c0872f072a19ac1b386a70c7d533e19897d4a4df093cb734f99ae3e057a7c8c5c324dd24967cc8f90923f0fdcbc74919ab66246427b891f124953063a1838f07e552fe09b904aa97b198432a50f182665852836c25f2d853c7678e906d02e243c2a58c66d2cf941561c59054a9470c0c1ca9792a93302e40dd546590aa55aaa2ac6e706bd511e0de906703753c46364866d1e214afe18292bea8830e440598667057550ee1c8866528b5247e2c2891ea85f1cecb4854298ad246221e7c569079d509e36d86fea8131434b0154018b2a1ae4a3d53f98826149a9fac6bd0c1e4fae13b8382a7d3017cb4247238cc209c4a4083810d621aec18681e50e221c8ca32426190a6217495d87cf0fca09828fec2dd23f94f7e2e6820d0be10dc68a488ab06e20aea9ecd62f16f14f56382870d07e5485621d84370cc657ea1e3c3c728660f426bec5851af90926124849e88a3075c299921508a13ebe04580911f5d34063658d009f93023c04580911f914eae1778a9aa73f2f8c2c28bf0874b0dd41d2539b8cea12023c6c5230f194dbe39d976e8c231afc307c5170a2a00da124c053240a0364a818081041a0924303860f2fb909269b782490c214dbebe98053240a0364a81820d265208ea308c053240a0364a818081041a1844bee536d8a7e153c5f9535f96ce0bbc5e053578b924a5e94b8cbca6574cac9ab85f4a6bb1bac44488651e220a1431f53558d9253629a9c14f09d251929a6c05904750b1e2248fac840f081c1638262a69340a4ba692fca68f19842eb826f0ca94d061c4827126714ca631389be9f4313a4bc64a81812e3e82120c52b048129165408a451601495e92b86e8a39b471c8e6944ca64f4c841a851a3ad762e0a536c58914d933fe8d197ad2279293eae185870b0a2caa524ca4919fe293c29f8a4a99ff15042ab8cfe94932924678854b19f518ce319919ea64b0f24b29949aa63f5c6cba9531581c212bc2bc857b27b61ae432d53038b3215e297ec03d01f205cc03b4dff811e0afc9554dfd9bfa37fa7e3c08f01163f1a97cc2712f314bd61c88ab4a5d71b842cd8ef4a5d312ac00152d98ffe188a966c26f0bae087a216cf0d085a18d21b5c25d06d54b06b9c9402a57f1b34b0a52b58d0250f2954c6272bf54a461cd9290a54b10b40674ee982de3ba2951c2e507994a461ec92e925b928ae1c4838d26024a42503ca0714562ce40998cbaa53f54f440252978d0a50f293dc47b31152b8e64a8b01027234e2540d36d148b49ec587839f15d128de07993f893eb4c7c4fa8a36940b28145718135026632e2502ca81140a04e4522529399124b4c63c5291a8e60ac2943c3972fd949ee1cd839715ed2b762bf8adca037406cbc3907a9ac31aec10b48738cde21ca584cd610b0e15fc584526983da5a8a92ec6bb06225a0a8d8d1b106a127d692e8afd026e27d292ec1390266294223bc5f508ee17c2926c2810561488616682c922594846abc8574a343067c8d052038b921c3c2f8949120f947f635b86b10d7a562a0b2c12302c947d61cf924c9a031b343638d0088a7071c2294f77948e3dda434c1c710d11dd6020877488a3135c2285153894e61ba88dc0f72ff9445e0479820a213074c0c24f8380623e0a87fc38f25f13c8e35c8f22a1df1344a7b460d8d5a18326e1c1091b8542a63a185b889db185c276509d82124fa27d4c72d1f51423e07997f4a11300ecc0b507989ba526283ac4e92f3540be294959aa053067cbcf4023805e008a6cdc6e71b35167e39d859ea02f123cab74fd78cba4faa7e7c08b2fc93e3608198409f17446c31b4ded871637b27c4c3112e413e1e1c6975c9f0b1b6c92e4f83803a4842791c5152e4d05ae0b58f228047006c0114d9b8d8e366a534ca6514d12bc62d28af088a703d4c3d4241839e601a034c0691f06114c120928e9f07207c3b480769f030a1cc044f2189ba3c827bfc1dd29913df616f864f28bd183635986bb0c19096617082589ef70b9c3504f779eee5a727bcc7eb064d3dde33395829eeb083cc094f738db64e64ad795fb05c63db27b8c6292aa13dbe127821e9ecf0c2ca964f578e860e3ca5183429e23535c3754ef9825a5ada77bc67507953b96ba482ba9dc7199ca344edf8b36451276bc6252a9d380611495d89bfb19bc33a8dfc9bff37fc3368e009c4742747a44de7a1fe42a40b68f549b87138c2834dbb8f621db4c0d93809b3b16942bc857503ba1ad439b4d859b0a03bc2d290c89b0b168c34394329a8b37142ab8a8c9a3f19bcb6d956a997b19643298c9385be1a5a532ca6514ef151c53b4a6594ca152c2ab8d8494cb298c29f8a64989f023c9434b0780be10ea547c277043d2a2e36087412ae52a161c581932c5129ceb0294a0842f0d2c1a682e1042d29be872908702da3cb2530c5e90c61291e32f9582819f197406747738ee60282521c22910aa49544b7d84f0bbd246e2dd86a32a821952466c12b111b1ae4be14885a4ae51d243cc39b25b10da61b4870b1236221417281e50e5a2234466838f0386046c277857127b2051c976801f25f248da1b4c2e503ca) (ReplayFast.packedGroup 6 0x1902bbec30d15095dee3a191e6aeef183c2ba57758b0a2f72bafca170b0e27babaeca170b0a2852bacc58715555a1e21591d30c22171c3719686aea716145eb5721ae422f542c48aa8ae43161c2c28aa6842f1acc35d86b90d86085c08c815f01d20784b90574d81b2512aba2c25505aa0acab98c2d5281d3006600857f17d55be606c80ed0a094db69b696f887c3093c30843dd87ba0f8234ac2510d29497692e8610ae4f2f8c2c48ab6ae4b161c55b5687a7be59021a7d50f069d36c6b438db0ae43173412a80e4a5470774951571f954a161c5e3434d8d760d32b5fd44f02bd0d36359834d2d7e0d2a19cc2d506715afe9ef917a878b1b841e285a10e6536f6a3a8891101622243f8839b110a5cc497d4a89ad7e60f46de4a7d951236fc2a58a7c9513155c29f8a88964f16145934da38b12368a6e3cdc71439087610e8656ae3760ec5f3567981ae59e2b7ccbe50a862f9a1dcc3b9077603bab73c30d1ec20b3cc7f534d85664d3415b4d459a8a2a0e29f854b15055b7626f87fe95bb161c56e56db83ca03bab69d7132d315b3ea9184ef1eb15b0e2dc859d15815afe2a5853f14f552ae96b94ab25f55aeea5f96c7174d5a96b298bfead4341c41a8569f877a4152b4ac24f0ab1598e277946cacb31a3434580eeaca715fc5f45651876203bab26cbe90b0e2abab17c3892ef949de0b39276ac1f12c432955ff87222c72a5fc557297d478e12f878ea17b1d0c037432782725852151c39f06161b1c8e691c723c622244438891217a07343f887e71016136c99e832725f603f415155ef8cde570aaecc89d29393d5e4bc8f572151574e17796e2a87b1a0c34280ee926300fc4984ca9995250f210dc21b04fd5726c0a8730ab8f0b9c37a541981b25062ad5c18b26f15576a1283ecaa1b0eccc3e9370aa1716843498734aa0b0d6ca6054f7aa5e514e09694a68cdb097c336966128a659f2a6dc4ab2b91534eb1896bf16fd53261c895c6a6fb4df41595489b0e21ffa96cc6b90d7a4b629b2d36501dd2c660ee97f30996607258bc1dd037927e65e389f916322c5a533ca392bfd27e64fc8a671f37166c7cd53f58442528248cc91927e92a0648c8a808c232464308460f9232183a98ac91926294c7e48c931ea64b2464992525d923249727bfc9191efd3d5e48c8f569b0b24646c2422f923208ba461c91911854a6e48c929a801b2464006440592321012012c919004951de48c94d2a8df2464c35546d923261229eec91930d1338648c8ce0a7b72464a3753c3923262629d8c9192fd5432648c90c89b2f24646cb537992325dd29b8c9192ebd37b648c8deca2a324648a843ab92320eaa9a8c9192d9d474e48c971aa2272464a4450fb9232594a829c9192cb13b7e48c94769b032464aae4d7b92324d4264bc9192991315648c94da963f24649ed4b1192324f72581c91926f12bae48c937081df24640774ac19232474a01bc919006d299e5e38ac1160627e453387390d823ddc64b4ac196322c5c58c8b030e721b044fc8b111dc6161c5608ad50b36542c177952b2b560e549d88aea947304e409a8a3896332c0c58c86c113f21ce47bb8d7a96332c0c4fc87391632166ca864b198d821ce47bb859b204e598cb7c4b0396062c5c5818d7b13f20e2c0c9969f16325a7458ec0b3037d2c6662a97c327d2145421d4b0393f22c646c08edf160643ec829873b0a1a161c58f8b1d0b3614fc2df95ab15d6584456a50fb8712161c5608b1f305a2b52829c65f0e761c4435790198b3651ea76fcb111b03246439d89f9071636047bb86b10d56444cb68964d2d9d36064fc838b0b3643ec0c996dd204e541480c4b199b02161c58c4d818e7627e42c28d810b365b74c1291ed2d39353ebd8885c9a9b166cbe095d30af132a69068622992f16146a34b118b0e2c4262cd46d29711f7e0f681330fbd27e64fc8bc698ab197c255965093f35a14b1789f92c1e270caf74b178b0e15fc58b4c498b7a1b54b6949f993f2583a58aca4310e928a6255857893f358bc5ce8a2913f12c0e2c38b1493f33b7c33589f894cf161c58149f994ce161c4fc4a678b0e315456a4a29973a58bcb428a2914cd3086829900694531b642cd8ef5072a3b7c33587390d8247ac62494f7184228a2624cc49192e0c1c1148a432bb221d4ac88d4e984353dc6108c55860e56ec9e14a678db2166c77a83950e721b046a68a670b0e2c648f58c5905de0f5c4028c5519515a46a0e8578ad0b2f1c2c28bc4ad07199c90d567b87ae0974173955eac5f57ccb12cbc72c1f15fc5e556058ad242a2b01c9190dbe167c86455f38ad25362af7c9190b364414a9583b72d9d578e140981305ba1cc2aefc5cf2eb155661c79558ab9b097432a55758cce55d2ae4c65f2569571e33380b30571570e3ac97810d3956ce3528366ab37048c0ae5591aece510aac6c6312461560e081850296231614588472387121c8aabcc2712c4a053aabbc651070555ce35e96f4aaaf553c1bd97c2aa9f197c255812b0cae173c9df4d95a8f6609435c8d989b1b365429f8d8caa8313bc2d3553d90ea59f26ccc4ab025660042bc4d8b8c6a17c26c1cd8b1b063662a8ec9190c1e5ecc01b464b8b361ae435985750c9652e2a86d0272b9a1924810550b95aa08a458c55078d7e4e1e48c9386aa0b14547d094b8994f329c29f8ca4a9fb)))) (q (q (ReplayFast.packedGroup 6 0x4e8a1b2c3651476153c51f43658d9a1bac44492550dce54bca7b83650a42160453c48bda71e472cb5c41f7825e155c2a58be4825f04bc5cb812f03ee2882111c05d047107de0978b7f0d9a1ba4444925528fa2fb4097c12f141a088c0978b870dde2244405888f0eb22d44177967d05f252c4b7083d70cd607dc5ca8b99072a50bc5c84223844604bc339cb8d0ce3161c54f4223844619943618391025e0bc49c78b6b0dde222492a8b8d1732471c09b9235170a528c18e42f1972215fc5c64223825e1bbc4478759172616fc45e82212d825792097c223025e1b3437488893036282a122c58316bd088e09786cd0dd2222492a980b214504be0978223048a0bc4b4e97a485e319941c897f10d861b34374888924aa28949c78a1b0b022854a7b8a0a848b2844111d6d52092091409786cd0dd2224440588870fce223c3ac88890fe2495411197f116ea2e0cc04873b2c7a5faa111c3052bce51f417889271b922d6c0f5924f2cfa088ca58832b0ce619c493556d5a0925fc4122812f0d861b34374888924aa0e44332938f17e251f45c150498d9a1ba44449255300d09161228bb996f215fc5ba4a5d977215fc5da42458d9a1ba444487f124aa091482494f71b61091636686e91112495452e8bb4825f04bcb6a82452fe95b5609786cd0dd2222492a97ff21472a742c38b74825f04bc8518a1cac47123431b50a3825e091636686e9111249541224ad59f065b52122cbe928fa2dea097c2450d9a1ba444487f124aa5f340979623209104be36686e911122194a2e88552ad63fc444387e724aa5c24851812f15a956462cd9590aa030ae4a8082bab03f564cab781c2af9b287450590a3142d4126b4e9048ac471b34374888910ca4954a7b962316f504bebe6812e848b1b34374888910aa223c3ac8887142224545dd8b6f1fe208ac12b8244b0374954c0589ef302f5e2c50b580baa6251f45545049af4a6024a3e8b5b20922e82c04cb4f20922db2bd2ca0f2f4a2822c03cbb5142251f45b758018d6a3bd2645cc8d0b0a322abffd0a3142e54c45544845908a2842bfecad30b0e326ab08cc990b0a326a122c5bf0fce1b3418296112f8a09145db56c19ef651028e3c1371dd5372e6d385811b9535966258d650cfe346a52ec57f193a51f452e50a3a38e221c36683051bf12b56026945d0b7e1b34182952f044a5844be283fb0222144c3a74a67b05a30ca453d0a3114d28e651c8a6715a9588eb6085bf2c46088420985c093f7161c4fd57cda38e223c3ac8256a933058ca5792df01ae5262097c88924aa221caf3812f2a5d5cae0b0972b02c55e360d582f8ae3311248cb53f381e64fca679d88919e554361d6950ca9a3551ca685579871a5c627c0c0f31f013b7e7d78edea4df174c93751fd871255e27c1c0331f050f1639d83c49f5f172cbc6474d811a3eba19fc37723f9059619f816480d3135c0344115822a1d32192c35306494a3e032928ea8df024ca3753f3808e4fcabdcc1d32f713dce3128f72845f025c11747fd896a1ff2413c2e7104d16460e685908ebb05dc3ae57a981fa63723ebc0fd0fad2a5e330986094fb29f454b571d89ce602ab79c0912f5108261648208acaf1974b8e45b58cc216d29eed87727b9365eb2b8d969f231b547c8412f80921f9c18297c5025d1706a6496f32e95105620a85c10bb9294e33185f094a3294429f855714a52946528854b1a5946ae35a92d8a34f46ac7ad8469234d5ae668086e71a8a292445197cd14b11876c09861c9bf316fca6f851b0d5136366c685470aa637126fad6b91bf114466eb857f1be909162888244aa932244405888f0eb20bbcaa4967c9a0733d42bf8d02a3ab0bbc97d4c55873648d2579c58715e50f061cf8f66877f0f041df8c548f6330cc2c38aba8b8b35fc08d98048a1f1afc08e91d4825f04bc122c7e702a254b41958203059a09143d8874b0b8a143c35457f594f6161c4ff57f18cde4732bf6ccc50afe32dabf5c585142a54ec5b957e58326526abf1c11b028d5f869bf83ecad1b5a345ad421f84da087a6e4cb5b05f22ed24fdc58513f52cfe6e4857f0b0e2cfa6e4cdc90b062cca593d7e1311a2c9a56bd7e315b2161456b57e38b0e16246554b35afc62cd42c28b28afc7161c2c48da6aed75dac1f7536f89ea13f49b896030b424dbc5604d7189c2138c1e34d0b8d9a1b246854d63832e358c2bc86bd1fa9358e0cb857a966335c42bf8d62964b2c945984dddab2e5fbc24a4da39bba155c54c4b319b462cc2bf0d88d16652d265a485871bb93416682857f19f156fe2c0857f19d533ce1c590fb2d952c16adf85870b0a2c12376c6ed19e6160c5774b258b0e161459257df883e3572576caed19d616245774aed8b0e161457657b1af6262745f352118d664842beec6c70e315f4e0c6859b0ef95f361ce949caf97016c6bf57c78d865efe331977aaf671f6c3f3922eaf63161c2bf8aacaf5b4cbc38c46ed8b0e1bb2bd5c60f032a15eabd3c58517b55e9612f9242aa771b3418281370aae54eaa8fd52f290e059ca8f579f8aba154c53d52118d72166c90894b8af370e44a9b578fb1464f34397578d885660c2ba2d50f2e895e0637093272a455dfe9bc838d07dd59de092834aab5f59dc5bc54a980b201740e14cb38b8e56bc1ff964095bb2b7456c85831965190612f98392952) (q (ReplayFast.packedGroup 6 0x24642cb9324a6df0e3ca82859b26dd61061c78ad4aa0b506ca82583dae6a32ea193c6cd064d316e62d8ac38b0e2b0a393c6272cd9049e2558595025609bc01b860f0af651ec093872690c7218c51b4a97952e016c249583b9e1a1214067583783be03bac10c4ab0b2a606e2718cbc8497543c125937cae9b09bc2da4a7d814e02b4a1e8a7c9f0f3e1cba68280b033224440588890fe22e645d795b917855ae6b348c669b6b35ac8e18c6a9acf12348544bdd96b22f746b38bb29abb31846ae8db5296236da61ecd19187a4d3cb3e4d658dde221c8e5888f0eb2222443296b91ac9605e5c68bf116b62e840e88becacff543cb3f57b7af6e5e62c05ca211412287c33f8a0eb01341bc5da58078c6a17cac00c7430e215ffe2c48afcafeb3e64838932101d612cc2bc57f1a7b61842bf5c0970126034c06f9872a35b46b4ab757d38d025e62be6d7bb30da066c07584b2af4b138c27087349953173c6544ac3958a1614561578784ea03babb7c42b0281497e92f80ee8d0f1a2434380eeaed70c2cc1b560fafaa42329b7c9790e7a4dbc27e84f52bde543485e87350d120bf2a8ac73d076a5dbaa85c6cd06165452a7bc6272a35438e25597c30af21ae43908594a10b1ae4329442d885a033a795d0e3210a05b479551ad89fa48128bec2ef16a52a461db819a915f37ac4574a878e7a03a407583b72a150b1e4ff8a91058e2a1a8a6c4f9160d36a688286929b0736a46c14411882200da887c6590ca61a24a7050b18b4a33a27b5d10f229a3dac861917d216246b2a13d42706fd1046307841094fb53dc04b93872c1e00da284c6e71a8a294452c96f714fa180c33a8508adab13bc65e4d678cea59f26b2cd651acd5ae66ba967d187e31943018c6aa50f4a1cb5591c0919b09744664d998b36192c80c8d99300135062bf8d3a9a3b34742bf8d1a99bf3504c4f8cdead5b044cbdc56ab84ba05fc46645098a1259f2b37c58d0cd6500230ed1490c39563e2cb80eeab17173ca6390430c3544061be81dd0705411e20d8fba9f57274c2d884c10ae93bee7d5966f1df53d6e7ad910102e6411aabdc1771e91336e66d839f073a346266dccd10736336a78fd5470c1e15da22ecf1f08ba43d2aa8c193272b1454258857a9bab03b4abd4c699bbe31a469b4d759baa19bc9ca457d8baa15f42544d419a8235d41cb8d08a507036406d86969ef31b4c38c8f79113d37569418de0882312c42084455880e115465e4db3b0be0aca6d4cda91b663752809c03320254fbec4b8cd999b20e6c1ce8cd285bf197c9f782df0ca536ce20c841d1b6536a620d841d1b5143deb7b82ef14b1436e39f86fe88bb11a487b421d88ba563ca4b80ed0439406e3038654a02b214435385dea02712c4c36500b83ae436a254c4a927dd401e7a990fd02da429a5fdc2b105761984ac5456b8c6e15ac5fd4fad8b72042427085029f57406c0b9816d200d3b767d68edd08d23eac00090130342402a809d01308d2405285bd551144528ce62b8a329f77441c7af816d216d22c67ce88b11f75085e2e38216acdf5e1c789507fa76641faaf7d3712ed5554651092351449509e8388346a49f4834a74906297f7363c8cf4a7794ee2fea798c741284d26764ce924e9e5f3cc42338f2eaa374834302906285bf0b7c13c54f78caa195c04c9386a98b44347b4816d21814b8e97194c507dd52de2c38b5a9f6703cc07c8fb2a28744447e0828922593cce8a18f32a28f459c8b284691e7d450e8a18469228d529601e803b0001528e07c81fe946728cc2a48c6c97f7288c2a48bfaa88713842dc541b8212506aa17d3cb29d24512927d24f2311504e5c6815117c94ae6312955098d3097c634526b81da4ae2927cf4f08d2464a8fbc3f307da529416b94129afb14fc2a98d7c98b72b142c48c5aa38f064c1c596f50e56183a8d0c3c50dc2372c2cd94b92d2213a42598d4d21e300cc0cd504995ca161c65d4dcb877a4baa6e4c6e1297136b6186915323a5230ea5b88c319c1367ea2094c905a6562a2fec6cb0bf934b6ba191a1243d34860e58ff4996333f42c38af6994f60b455d4c638cce57ba62fcd010dd52d7e62f858518cd2cb6565813918cd29266e58585149129e604b80932a3529262bf8dac947f025c04982b89477564c7964a1b84424ada193c305064d280639d97d2917b5174b769457059659ba2a3cca70aa6151c65848139a42151c69647858b0e2b823a7c6e70c69155eb568b5e8a97564c8fb82ba8a335aac6614513991a15fc6474365872e4a1c0cf8b3683ef166ca2141418cc657e4c0c412f873e48d2088c111114604ba088c12f0dce292436686eb1112495409781110a4254bc92c4111942e044409781f70aae152c63186cd0dd62244405888924aa050492c41f7825e155c5da4141aa5e05d417c411183ee04bc1b292590d9a1bac4449255060a4adca9782210222258c33298170dce367c4fe92a90a32050450041118d9a1bac44492552a5e4adc02488870fce0c14be288650b7e5174a6f82250222161c440985d0b120fec3a780170a26204c2a3842286cb07dc097854b0aae1b346588b2d060a43c20fbc12f24b204bc0fb86cd0dd6222492a952f033a0c14af388870fce5f1408887850d860d941c8866511791e162908a7a82230124375888910ca16fca2e94df044a220408883fb0f0a) (ReplayFast.packedGroup 6 0xe44187818d03790c3e1c88a7d03850bb6692858715f509e605e85c70496094c33292a9001a1b8c361830d0712501cbb9805b09260aec17382792d3e0c3a13cc6e3061a501c176805b03862cd2125c0bd04f2299405e824b077636c2125c0bd049609e6954846f0c4e1c9c03686e7001a0bec1af916b21ee1b9c1af870f0c4e1b8c2e3919f08ea1564127850f2e41092e03680bd0dce09e47d686ef111e1d6400686c30b8e0d7c12583b1069a1422125cfad0dc60c34c17824b049e5df213cc0bd00da1974954827918ae3524af58d8c86331b1ca6a427980da02f432e92a9019e1b9c3778889001a3c3436186e32ee20d7cb9088911016122428487f105f652d42b4951b224e40ecaef89312e820c643428f8704f245645b44509976a1614b72858514ae3264a5f8d1889131b8c186838b280e1c4402d8fc48787036c96492d887771bbc44787592b210ec65f18db4869b0d34b708c5522f90d368e18b5e84971bbc4478b052e4e2cd43ac82ef15865ae210bd1512eed02f66d880bd001a349c10b421f8e7650b439742179b924bac1e1942c81cb0c34b50837e817b349c03686e7017a03944518a5114b23514337970c81cb5c84072839111ea349c006830d0bed039669380bd00da1b9c4518a592dee59cc6a240bd9a4e5c84036800d0d861b9c05e82170cca0e4412582530d761acc2e6821f06be2c84072915502b6368a125d721042e0e4405e806d0dce0ec4693800d086223d4242982727b6609c35986650d860d7c590821f069a03940ad854a843f092cba2421780da349c05e8d650b0a1bbc447875917ba357205ecd272e4201b400686e7004617f405e825306be085c89040bdae42349c006830d00da008c1d885fd0716087c0188509031e48741dd86e7037e10e40538297254e10c4332832306be4814ba280bd0912339a10fc665061a10c46c093db0496087a2fec30d1f062a1400f81472b790ec60368d271b361bac44391cb076217f46c48d491b1a52746be839b10250ec6b9083b100da349c006830d004617da2fec06d0dce15a465645f78722064cbdd921d04a609b42fb93e90c1d0ec60368d9b0dd6221c8e5888f0eb2349c1d8914b1aca16146ae8c3d18ba180c33a8d531ab217f46a3514b9a4e1b9cb90914b00190ec66a483b12cfa315a8a5c30d03262a14bdd94b5300d44861c584390386063c05693da9f5b36246a48d8d2ce6315a693c6e71e1a60ec31a4cad8c6a0d7c8cf4b2186be2c8262ecc5d1a4e32b46de8d569f0f56d41cd825d2f6d3c4628697849b4750442a5d30105650ec66ba855313b101b6006854b00da5c841c783b10b8e1c9c313846f0dc6609cb4e8da3047e09f4287c8f508521b0c8e9850f1b01368e21486e30b8e0e3c36188f523a6143c6c097f51493093c1a8474f96fe48d45c143b187625c843328f871b610ec63a78db1001a0ec41d7972100da25e4560474f8a9600346d1874f1b465c842a5800d1b620b9c3a196c71e2229244514f119b360e3c3748889111e21943ac869d307a35d42c2934f297e602a6d1d721217a36c26b0c67f182d2c8635c8d6094935a2c7888da285db3624b458d8c80db1b9c534800d05da01b47ac86e71b861cf459042edae4201b4173854b14920bb43328f878d865dea524d41b00d90bb652496e105d93dbe08e932a966b2cd4b709726964315a47d6474f8e7a0ecc3708f5905b260522fbc57b2f9215da201c6e3296a10dc20183ff2b4a4524c09862280db5c84373800d00da36c41c794c1217a0cb46c391d72d3215bcb02430fa3422c8213ec30f1edd086e37188ab04fa479410d80ed25b10d368a4982729f25044072406d80da13fa0a1c3a7282102f61a685f080db003419186e7017a53044bc90bd075e0ccc19886350ad242a4036914a817b1b9c00680bd0286051492186650a961b0c31a98070d721acc10d856920ae02ec7de8a26828702f43a785f6817b0034361922d017a530485e832d066a4e0cbe59406817b52d42a586c3017a19941c682b30f6a3e1a05ec143296a152c00686e7017a44842f4924304fe00a48ec52438e1e1d0c1d383eea3b315a45139056a243152c91686c30dce60041c386352ea217c4a4280212f99152e2a58db0a1e71d0c1d996cf078a5dfa417c3b3105d152e32e86c32ef65c82284c431085237b2006d5e51b621b0c2848665001a4864088400d8a125c8433286c307224e3c90c974d2baa172406798630d9a1bac44391cb07226064b0997ad2c0e19ac2c686532e26547400691d88a13152cb9085090222610429c811129b21d0c1c786cd0dd6222492a87f1307a605c290952e8a13152c29c94d92e421b0c32e977b30c6033ca82854b0dce14249548a6892632dbc5a78b6d23aa2e0a2a5d5f30cca1b0cb908391271e1b34374819d30020444c1d85b51e1a033caea825d24860c141e485a90dce0d5cc0c854b2c2644847a49517126243ca921cb6f24862db2af9d84b2e4257cc08886e726dd613e185836cb0971b3437495f32e4204441c7874330822224c1e87f124aa54bc09681bd02fe5d049698be3302d60f65bf983d2e6a61262c28caeabe73c340679849090a1b9caf958498cba5c8436186cd0dd22224c3180cf2a0a1fc4ba09849273d2f8e2c28be2b0933fe4126933c9923325464889dd19115416bbd838b032655449c793e920a6))) (q (ReplayFast.packedGroup 6 0x4446518c89252631740bf888c8bfb04c485f86eb110e472c088972118f2321c63b839b2bc259bc1e5414982620444b9081490dd62224443889124aa1fc48e587e7101617f4c168c470c7a4afc3e983d90356262e56688db03af27740eb47d398a630ec3e987518b9e317231ecc39157630bc6968c2c8bfb04c40a486eb1122202c44481112e4217f43f897fd250e3074ae98c948bfb31e46438c7723aa306a1fdc49317ba02c487d4257a89a59bc83541498d8e1b3456590be82635ec40988f9b02922af45f8414982623e6c12b8149157a2a1c658425782622af412b8f9b1975095e55e81310b0e3e6c57242458c7a2b3a098c1490262091412b83fb0b062a1c5f343fb950e2aa212bc1310dd9091656e8131ae42091433381490b2617f45638ad915b60c14aeb822504561b343a1838d0b7e4afc37594df02622224447888710ca22043ac87e728ba0fecbe2875124e2570c12b866b2b32262c3984adb957a2fc40a485fd158e2a1c56cc58717192b1eb9082450b260e343338149157a2a7c3668ab70dd6223cae1866b29712a1e36693910a4a537a2fec5fd048a0e34b90874323ba164c333863d150e54842cd986709f64322543c6cd029216fc55e8b2d197518f62c38c7c8bfb05242df85fc848b052431e8a87158e60b41224ac7994e0c14b548ac70afe2b12543cadd0c7b2cfc3a19721117605242df86390bb628b437788890b36219427d9603150e5a4424b84a30c7a4dc4aa145fdacbe2b445678ad915b60c2c2fe4b3f82922af459f982d18d6161c5664b3f8b7e32ec85f8c87165b325418585fd198105265968c630292143e5f68587156505266a3850f2e42199c2558d23256a104c0a48b3e9a8f5c846cc850f957a143a631cb7f18c62b72691c73d071a199c25593972ac6548435586ad015619641358d8498c75c8455e8c62995b05fc12e836c965b2cb4c1685db2c6252dc3484b2d95ba2af4b9085db195a60b41938a2d1b322e5c5969004864f30e46358327159932b655e972116fe318e6cc9048959760b461c4abda5ba2af4565838d111e318cb904abd957a32b42c38bec995b2af45594acb95962af42c38cad18ce339e96e888f0eb259a2656d2dd11122154af68b7f0b7e3fc4630c6c70cde4d72565cabd25ba222442a85db0d223fc45bf982d1595315e3358002987b12ac0a791fd0d722cd255ed7b12e42197c55e92190d5a1d0c1c691dd18e12af6b908c3d0b9e32b455e858718c23174646982d187d2af6b908c5718ba2af2656c65f0f6a1abc638c59528f619ac7ee4abd957a57b45684c5da5ba22243f88ff9267a19ac12e94c6987b4b7444497210fe2495462e8c3d0b0e3184638952f305a069c9698c3e98e332dc8628c8c98c331f4c1687b098bb197c38987b50d5a608261ecc570bb63174c168c3c98bb2b848628ad098af2aecaf68ace987b2aec55c8691256d09861308ff0951f0c4c5474c239112224492a87f1101634b245ec49711792f76a3192530de92f662e78ce096430974ada41d7a56e0c146c894872dc60e74835922f0cee075c9368b36951303f493b4a6db05a31c24fdc9fb14da27f204ec229013a3efa516ca2d151260b492c4a8f8bae2a3a2eac01d17b112a632e8b2084fb174c13e41158baa12a2034c1d700d1019e033811497b30374bd54b5faa8e547259ad5571b292c8607693569587036c98a49f5833a27d22a8c1c70aa1295e080946e90f743c4ad6406d80da295c590800d2e4221ec56182f71eb20e3ca9185a511ea51da561cf590d021b9c3348f590d021cf41d992eb23ce2b0c2b383a50c0e3b3a43dc06d14ae2c8400697210dce18bc59a873d07665b3ca918323033a0f4ca94946d21e6077c0f18567074a430486f910d02264bdc7b4887b244606ea19cc33906a12cd60368a5716423d64591c2d9281d2c86036873d14ae0ecc037972095870ecc39e8f8323ce1ac4bc04a5780da2b0c5908a570e5a0edcaa38024964301b4b908afb8dce0e3c39e8b2094af01b4561972114ae0edc1da83ad15f636c2590c35b07e52bee57d89792972166c35a8ac10aea152cb1984b32ff60bdc01a924c95f7198487f921b2a421aac6c24ac380da1b9cb90838f14fb1cf4b754a5780da5c84373936f1b61204e59194328d0b0c141838b848bfb14fca04406d80da4e7a2fbc58717e1143e5cc8ab7064e2fc2036c06d1b6111d62bf8bd880db1d0c036838d08ea17dc2c2850e8bef5cd45f64475ae1211d4b9086c700da17dc5ea8b9f297e28522fbd7010d5e198487f85850bee198496e88890fe20e3485e82b3072a09749dc8ba08bef0bd42a5c9792c66563a23ac06d2e4211d41c68ad488eb25e4b8086b10d5a11d2287d2dd111e1d64b348bde8a134b54c0e44898d9a33f223ac66121fe1bd4249935328de100a21bcfd50b4d100e13891fd30ea58bc27495aa87ff612465d430f89b65ab2036c00d061e01b21ddcc610b0a31aa187c30f076257b4b8443b196b216145ad430f97b616145f44279b05a32ea125cf2708d2449205ecc250b0a308a036cb69181a60b45c1405b8e5643ea006c279017a171c12582530cca4aa4036800d0d860c3c02d83912e41016ea5a86e32a02016c20184371b660acc1ff80a705fe4dac1288622869b204c29f8d22861f02f42e3824b04a61994954922d270652d403697eb2e42) (q (ReplayFast.packedGroup 6 0x5d22543d4c9288209aca014a7d890612148cf4899a60a422213cca671131081e9b683bf0222197c2558207256a09e2103c3bf0dce1bbc44487f10bb608dc1ab811100ce18bc89493d904f215fc533820714fa309213cc3bf00ce044444c8279029233642bf8cde91330e2c47186b9113129f644787592386326a533c65f071629f46d088e2840f60b41df8c4d022218e4033819d0bb6299c2bf8c35040e3102533c3bf022230fc9438a6694fb064c8714a6dae262d7a52bcc131ac22eba23fc62308fe186a522c6b52c65229e2d197608f634a041f645e1898e5dea22ac45708a90efe03385e1071e0efc39e88a70cce5a0ca90930b0d6228c43d8856b8cce54841c7873d247247b40599805148a15ac1f74a458b2a1cb4a3d4a318e7a0eb4b68964b2cc61cc24c5d55f048a51023d8c38f0cce02cca53980502361ec24b7c96f201641824b7c1cf03a64292453c067077e229c57d468b8b461a2cab8491982364e0a453c8a711cb0424a1248a780ce0e3c3738a7d077d15ae98587330e62077c16c8aea877f019c2f083bf016660140c9856a8807100c9a0456b80ce17841df80b30cce529cc02811b071e15ac3d847c18ef600923d8d749028e007ca80456b80ce17841df86e70f62176c9b694a70166601408d866705060e3c1e9819d2e924e0c0a394af2f9e0d6c2b594c921fe5d2c01c826b253607143e0848d114e43e23e0d0fd200e3d8c7ef43bf8f821ec41df8ce704f10efe033969d16fe3454c168a3118ce52fc6214279877e15fc13c8c6a90df07940ee96d28f831f042f0806710de1ae4471486f8f821ec42f08067071e22623e0c8bb0bc2197c033886f0f8122360548d7f229a558a3e0c8bb0bc2019c1c786e706b622348fb83e90256001c3e048e389565bd244cc4ab0b2a60946b19540911b178432f8067111a21be4379238911b1bb4255812b25aa15e2440c65f095616543e9943d197921be03385e10d725f0c0c887c1015e4e1a3e9c4ab031a15e23e0cfc5300a046c9c195628f7f0464b4c47b18bc21ec403387bf09e7166c27947bf8e86197c8f4901889e725e43a1838f09f6580c27995ee8f63019c2f086e70bb61ec43a184f70c6e47ac1ad8eb08f63019c3a1838f0dce1ec4b4e87508f63019c3a185e1071e1b9c32f939723d21ec459a86b12f251ec63a1838f0ea30d6c8fb46ed83ca0f4416e82e5298d178603682210bc21bb4b188a3c8ddb1bbc444925500da0884376885512dd1bb6ad785e180ce176c0eb806d0dce178231ec03526e517f6b7f83aa8bc30e3c1ad9749054a5302252d21f1df25e221fdc19328f21cac48c43bf94da33221b2d3af2e910c9e98c886f0379091610795e283af08dc0364149a49259bc44c413188261782033d72102620444033814903ae09141b286cd0dd660b495b8221022a223c3ac888910aa197c6cc84ab064e4ad420995f10b0631ba1b2c6cd0dd660b495b8889111e088442a8759022a197c2558327256a104caf88ac8848b0524033813102220914b9042078d9a1bac44387e711121fc495f83972f064704a858b370eae081c0b380fd0f821ea444d42458d9a1bac44487f11b322c249438afe83af052436681310dd6019cb90811103ae091444787591112215432f8d9909564ad419384132be2160c66243278956197cab1975702061a6c33594011b3a195c2d19786848b075c0a486cd02621bac44787592e4204445698c3d23862ae20ebc1310292019c088972103ae1b3437588890fe236642c18c8f250e32720ebc1490d9a04c4088972115a62b440d5c6eb11121fc494341158cbe0e241388493016202ac08a809321f6365c88083bf0d0e129432b414980ce04c4b9081111b321bb2033c13102225c84033814903ae60b40d592b70442095c19341abae4204c408880670292075c36681310dd660b4448880b111249540889721256e4afc1108257048a5e2c0d5955b1895095e1c482710dea124c08a8093016243ec6cb8dd514ad0916c1686cd0dd6224440588870fce472c4c58abe83af1b3437588911016221c8e581d7048a328c12b8c3d1855095e375888f0eb2470a122c6cd0dd6221c8e5858704ae326a0ebcad315ca5b8ca2689dd05de19ac570945915710526033813102225c84122982d029230f461c4149ae4204c40338245305a05240eb811125ba2224448925510161ec41b2963103560884ae383da86cb0c74190830304422f720ebc111187a30ba0a4c131305a0444b908ae915762bdc472827125ba58c408a88910442202c1fd406782620444b908149050617f431e86cd257e1bac44488910fe2202c0eb806706ca2b8c0c0c1ab2ab5019e36686eb11124954bc588870fce4afc95b82250456346c6b587f120024954a9883050d9a18e41cf8c5d267a4b4cb3283290b76081c0c0888100ce1efa0ebc1310d9a1bac448880b110e1f9c8e588890fe25c840888a450ea24a1c58088e703ad1d4636686eb110e472c5878af90ea22c3231ec5fd02920a0c31e888918bd18f662f92550c7a224440587d3111a308cbb48cfc911b161c66947d38fe2495431e8131022218e45228ae715ee238c1ec83d72c0e0f2c9dc92d701fa0bac0e68677044a313a31ec13119c6333c57492f1027233722fec13102225c8485f86eb1112221c3f891cb0bfa18f42559287192a364462b8c908c7b) (ReplayFast.packedGroup 6 0x3d96a53812d243e1f6c92a92bb100a59ec9dc47378dc2562439b87070e12195c2b881be992b1b0c64a4eed81f24ea2772c365046d31362f684349597181c171950290571584bb647fb8b361cec35786ab0aee52e439981dd05ca4d423d9c3f909721d54b6280a08c671384b6d456388ca60421d0d4932fc6070a19dc08f27c109d69ed9830813b363c2b1863280a702741c38a4104ee0c3413a8c4d24e60e8436185c90cba1c4439e87b30d6a2c04036823500ba014c19d87b7958e15d219dd6c7070e290418683a71dfa509c1c387110e7a1ed41d3832507ce0cec1d285671ed61edc41547b3870e0c3462683a71dda2b2a1d0c09d070e09d493983a7064a18bc11b806d074239d489493970e7a3b9435a87fa87430274939823700da0c9413a862f070e290413b830d189a0e9c1d093970e7a1ecc1a88f650ff71acc58047b3a0e22cba1d0c387148209dc1868275189a0e9c1918eb91d120b341d087fb0f66422a1d0c3a71d720d841e983230742072c730409d84ea49cc192809d0d8618bc5a0c2372c5a39d204ec387148209dc1868275189a0e9c1928fbf1dda1acc370809d0f6a5b1cc108b40813b0e9c13a8387148249cc19287070cba197cb63862f07de001c11b8ab518162d9c5c0809d17c13efe1d38387061a509a575c007038509d6b63827509565c8213ac2752d8e1abc1c38aeb0e865ec2575d3972e4109d659781970dc60c342e78a4104ea621c1d383870aea1afc3828aeb07dd3eb699b83ee9f130c1c1858b6a9f0f0d9c3fa87f710b2229430a96b30d461c646064f698dce5dbc0064f61871e1b0c39e938a9e73079464b4f278cd60f2a10cc219243d337e36d8cde952f1724aea8271019e04ac54b4eff8b8e189436d96411eda03b4171921727313bb61c38ee49dd308840364adf84be2b7c90f4ee5861a59fc0724ee1948654f26fdc6650d86486a6fbc6e30b8e3ebcc1884332c825ef490a4a5394a6003222ac4551775292635e86b5149134b640587e50fee34b26efc233046200da6ddc3550dba0d7a19cc6b30d760ce4ba74c81990215fc63e4db99446283c92b8a0a9b6b01ac04884d1255536ce07e828b270207b41794da9840636ecc224da3838606fc08d97ce9b431d040374d9d8c4a609a6cdc3bf022132460b781711e49299e53384ab2e963242587cb0f2741341e32f98209643520435d814e92371a9c590891a90f3229443c48e38716197c47198250d5e47ca67dcd070afe33ea254d3c9095253826ccc5c927ee198c65e84e320c5365e33192449b2b1d0ca384d91a912485a6c4c7d329c535f602c90672c020abc8f94d738c0a53a25f3c0f71bfd004e3c388150a66135c0098f1882d75cbc7f98be702d605d477f4be79fe63ba4776440b88165e3a2a2c5410a8a2f9a343d4cd05ae4bca2d0d52b20a2168434342b984d60ae26b4d32f2e4535965ae82ef176d358679c916108d2457a6aed50127f60aca6acc0ed2685311e6238bba97e72e440a88bf29aa72824b538a109aa31b7486d4d499fb63b842348fd895331cfc36097d9272e02e2546d0391de211a481b4a6b94d62a642248a8c9a8f57a40b684692141092e12591229a3f138c34b4d15a26a135c89d47b7940e19d43db4ce38d96561a66fc6250df911561778b60882311542084cdd94120bbc5084cd984da09f2667c3911dc933266d49144998f19940679500989b543c8bd837c82870e34bda83e902860ebc62645cd8cca173411885f4998b16349194cb98d8232e2660d6770d7d32e639c91ea994f12acb2b4873983221cc60a4ca38dba1cfc37e4c958cba5dea648c6630b92033c255910e991f12acc364641a8ea222443287f12cb619bc2c68640991317242ca460d8c1a473c2f7434f8dba1b04018834f1f110b3e18682cf06fd31be2e7904320352d165a28c6f1995295e52b8b6898ef10ac21991d298df04e46eb4c67871258da631c4132ac5317e6ef857f1bed3016602857f17dd31761b28bfa98af1a04aef41d59a3e07549e34c53a99251041699402989b02ac0774c4b8d9e1b445fb4c47976a10745d84c438bb64f642bf855704522dd2620c66b25d130fe5bf822916c9107e50a841f142d2be657c8a08987709749054c399f3248f40af4325861a0e9c1928b2e82870adc15d820f028530d6383870f07e530be2d29522985b37ec2bf8de2885f10bc0579562957b15f41c780af157a558a59bc39b166d30ae36e86c10d721af4c174c25883a32aa42dc85b2be1307620e949497bb331c2bf8cb8967f35a42bf8d72965b137498142618452098242dcb2d10b52cdeaa2967c966b0c34a314b2d906a149a22dd20d08b61332587d2b32be12c3618683bd28c52c26a3d859502565f0cb3c81df15012c0632f947b15ff12ac5634afb9bf616046dc4af98452282a073c4ab2ac60b7c00f80e695ef3f2c6034ae9ad6a3322573c66f16fd2b96333972095c309bc5364add8d6247aa56dd41122920d2256cc41d0836354221dc01b005e10ecbab4acdaeaa619c0774acb874e3d8255ec43b160e5af2516d2550fe21292103c3bf0222019c55e82070bb628b248cc0b30722529c48c81be907b03d49e84207907a1b9c1df835d040e176c8cf84f70c6d20f6373883d040d063e0c78382959355442be4ac7adaa194a103c3bf0222019c1038abd950e2aee0598ab98722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c0e8809d190215343208fdc83a35ec4013828304220a3436686eb11121fc418b81d10bad050e2ec828d0766050c6fa8ff91a0917660ac83b32f62009c14182110cde3f7418b85d7851a0ecc57486cd144a52fc5f843e7851a0efc1d982e32f620e3ca388d030a2215ac33592e90cde10ba1d9c2e32f62009c1418211051a3d842ec83b311760efc6318d03085e1b34185825f279e1cf434595150fe2219431f836d0b4a05fc92f43b38e7a0e3c61783b31eb223d4012806e85c75ec4013828304220a341f38f610e7a17642eb86b50d7a145c2f283bf07663d64a91932705c657222f2c02718c610bc12f93550bc9175e14680270bae0efc6318d031a1610bc18586eb04be22243f8886506da05fc2bd84970c86170c2f2cdef0afe37422ebc28d1eb20c5c600866b0bad176639e8f611592197c255888d1b1248e48f486530cb226a454045d7804e1b24375888910ca23e4013842f2c122dfa1f3c28d0bae5cecbd880270506084418b8c010bb21b2432f84ab04260f9c9c3812b0dd62b1c12e88890af21fc40bf94611771175ebd880270506084414686e70bae1766013828318021b243758889111e21943ac964314ad175e25584a908590d9e12f83668ad75ec401382830422318c1cf828d2fba2d7c44e842f0fe20742146c28d1771155e01382832f6237341088d36851b0a3460297b10d860e3c3a0938b1b610a3614696a486cf19bc1b386150fee1a8c6a0442f9ba637c2146d7b1071e0a3495e8c0487cf10bc55e428d980a36c4013822905065ec4108865f062e0c1c0ac825f051a0e549db428daf620a341738da0862f2e942bf8ba0851b0c1c013822904b60a320c3c28d2a4a1f2a0accbed0afe300a0a1d7b1004e0a0cb4e8d350afe34f204eccd30afe3352013c1870aae36c40ac97b12d8e0c5c04e96831eb21abc0138f74813b0c5cbd8818702b25b1c6d885570166199c04e86af199e009e0598667071e0bdc17a8b1d2e92063455d84a3004d0276b9d83172f62061c0ac96c71b62155c059866712320e3c1f3809d0d721aec3598d9f241e2b6caaf82f5300a2aec0c894a91186176204ed7b102b2155c6d886670166061c1f3973b2d8e0c5c3e089190bca050c07680eb2226027422d86e32ddd050ebd881590aae36c433380b3030e0f9c18b814287cf0f9c6674143ae76199c1c78b1d028606349bc4317af62061c0ac96c71b62155c0598919071e084cab1856b2e762cfc27186ed0bae04ac18b864c8ddb1abc3568b08862f09bc9c241879b62155cbd88159071e262c25582790ad65cec59f84e3030e1abc38286ad28f626a4376946c830f12ac1c782790ad65cec59f84e30166558c10986670bae04ac65e826f030e193418b84048c9b199c25592970166510487f9805160622022ebc6bb0d66175c326840529912cfe0599563042612ac3338595268e195c35c86bb0d5a1acc13597c3157610145fd498b9b62155c33381592f622cfcb41873d2a421abc35886ab114e42c4518937913152cfe0ac97b11b62155c48c85e5167e14441df8c2c967f17940ac8b3f077e33ec3698c5f1a7e34dc1cf8cc302fe4b4c3fb8d41914a527269fd7b10326330ebd88db10aae05641c78b1c967f0564bd88db10aae24642f2838f1be6340c3638dc70dd222243f88b3f200e318e6a08d30967f0e3c7b292d28bcb155c6d8957502b305646d845af83820974a7f420d832609c47b54159841a30140ac820d0aae330cbd880b30b5e0884b188a3d0dde477c2f245af94ba5ec4a2082e70b5d056610685571986056410397b1167e33ec80c8d3e82b30834602820d0aae318cbd8830d1dd61d148f681589dd75a7cbd84c6398c62e9269dc2211f09318e106855719865ec463183a51dd5318ebd880b3147a1bbc444888f10aa1d642f282212d8117962f28c6329a50dae1c892dd0736222444887f110162c741b583d699875ec448c8df31e16406469d8ff319850dae173817f06d6557a80cd00b2f613fcebd889191b8e3baea298eea9e175ec448c96528b5f3c2c2d793609f0b514c90f87db25760c1c1c894c904ba0db47b2c17f163934fe69b8bdd072e3d9269bcd370afe34fa65cca2d11390836106855698731be48bb42138322145cbe1421184f25a72106d7b11b62402cbd88db119725cec48c8391203618f479d90192f6236c448c8cb92e76406c31e8ff30d82083c109820d0422557c2ad8d5925fe4c043e08f8505e21b7461c8350a03702cc333839120353fcebd88db1197202cc333839120163fcc80dca87294e4ef4a804ff3af625cec48c83910c7a3cec7f99019a95200da7f9d7b120163fcc1108ba5041e557c1738a5d2e162de2805c391200f064c58e4ff38afe2e8452e857f06464fbcbd88f6516e93f7667e857f1a11314e2ef822118a517362e694f90c5652d2570c66107220aec15a80ad15c13f6e2df920b0d4a18523e0c7c11eeb51047ba955e96bf1b4c1cf8719113a1fc499e96ab25a509dead888430b9204ac13b843316bd3f6642185c9025609bc85a84330c1d3f560b994049f9708dc17d911e993b198c36e86c11fee4fdc2e384332d0d326e64d857f1939329636d856896271b6c37d4a399472298c589813319493f165548fbf96ea04cc50b4cc783c228aa55dcb030ae9246655d8391163a02cc48c85cd0326331a7b5c7232041) (ReplayFast.packedGroup 6 0x439425a84ff0b5206b484b4345aa263ffc141828704eb44447be912c83df483420387670fb21d843b681d5227e041c79690e502063f04084912f09fa13e47d0912d1f02446c0ce83d303dd088e3b0876d020e3cb40818fc1021244bc89b8345226a09d42399133097250e42128fff05060a1c2ed9111044644b213ad137068a09d489a4345842244e43af881503aa44fc0838f2d00ca040c7e0808b21ca042489784d12f465fdcbd485290bf244c49df913a84eb44dc10887650f521d843b681e9020e3cb487281031f82042489782750b52528c17794392ff244ca13ad13903aa44fca748d731792184c3808bcb0a862f42108c1e903aa44fc87281031f8203c40698e7b05c60c5c812821108f20ddc89b8345227616c47cf91331ae658fc8419679097200844fc827517890dde07881031f8243940ea913f03d20b8c18b9025322608421a2d0e503aa44fc17180f1021244bc0818fc1020e3cb40f48317204a1d943d4875f00ca035c06882c3057e44c4896834503f206740d090cd023653b21a2c10905d644ba18bc7650f521d843b681a927763b9a171c1cd039644ecc6c9130842344d43b287a903d2075489f81071e5a019487281031f82042489780f101ae08442688d15226e63642b89131219a0f549ff42118ebe022cbd4913131b244ec00992a7210d07a60838f2d21ca035c10941d5820e3cb40818fc10076439407881d5042244ec0f4955505c601e4178ca6f02e64c8c81242e383d244d426c82112276042489782c5020e3cb403281031f82022c87280f10ebe0b8c41181c7219907a60f49139042244ec0ea9133021244bc16281071e5a01940818fc10076439423c8317241a44dc26a84b9112e43341718a36842343940e681031f82041c79684db01e2042489782c503d244e40ea913300ca42643b1913d091a035c17895550422624c9069137286e0a0c3f64317820e036c06b93d314dd0bc679690e5211e084e5378173042507a60ea9133021244bc16281071e5a01940818fc10076022c87280f108da4bbc3af81e92276136c0e6882283d303c4084810702063f0487281d522663cb401d846d25de07a43b287a90ec21db43b1817900ca44bc06d80d91cf60b8c86681a1038e4fcc7c0809f03f21d7484c9137225a0a0c1ea902509b215b4a70945f2262017489a83770ca2192411c840724f617fc2f742e38ec21db43af81d52266042489782c5020e3cb403281031f8200ec04590e501e20b8cbd4882322620724843812105d20a3625c828c85d3028c0508287033a53bc89642e389aa0a362b8913683d31d9c3ec87610eda1d8c89782c51e5a01948888fff27020a2c25c81a105e644dc86681e9213215c426d913a82cb048406b80d302c605941a284050ade483a0ead7f9226a1364084912f058a041c796806502063f0401d808b21ca03c406b81d521321d8c94792fd14de084e95390248423022c796806510461f443bb876d007644bc8888db3251d075687281c7039243340acd071210d045e9ef967081ab38f4388409d8b7e0752013c0272f620a0c08b969d062e027452e8027022e0354177980f04be056208bc027050636c4bd882110426035408b83168427027452e41d184423c3208bc2ef072e1fbc94340d585e2035457b82e304265ec46d880270506084404e831714ba045c146815905de0e6c312825f0cde07447c342e3af6236c401382830422027457b831714ba0bbc97d880910061d648e5967d0c0619ac9748c0084275ec46d880270506084410983168287050c7864213af6236c401382830422027457b8a5d07360bbc1eb88051012200c3f887592396180c60086e304260564337869e84270e6cac585cf0cd604acae0825d2b65074635295c0822f5ec46d880270506084404e819d15ee301418b8a5d07364b74948960707962224448858d0b56136c0e6866b0fe2202c499892f28024bec60182e904be352c3cd95b5022e061206ac2e301aa1b0c6d897b1180a1ce47bb83170d865ec46d887391eee1b8404e8027050661fc0e885c914ba0bbc5338c89042604ac63b866b208653cc1eb83952a560d442d2815e83a336c4c3f81d1051b02740138a5d180219b40ac41d18c4a327206ac027051a2ee406a8df30aae08a46a794a081ab1b04bd88db10e723ddc1f38c6303a2009c04e8b3105de5ec496b80d50fc2495421787cd0eb220148de82932cfa0f5c12e809b0cd60e5439b43e78d825ec46d887391eee02740138229294221743f292d72d1e3472146c3e72fda2f7428c8db1004e0a0cbd886c10e723ddc1468c430a26536cb578b7e87cf0f9cb524511a72e558c04d81b7119a3e5a1f3c027148621d404e802723862972171c2e326da1bba171c09d14ba223c3ac91c3004d0a3664d809d813a36c20e8c0270506310cb2993d8813b02741468027177260b4b52409d87662bdc146809d25ba22243f8925505c65ec41c785c70cc61b0c37183b32e76009c141821117720c5c90f9311025a08842fa843318ee184413e825d2d6e51820a1c4ab095102761d982e3051a1b9c1f38707013a12ac2e7865904ba34040a193f71b1e1ba444487f105e25ec4013828304220c5c99e8af682870b8c04e92e90cd60a341df83b30285027614683bf0766176404e81439a0615ac288409d851a0ecc17197b1004e0a0c10886e727ee)) (q (ReplayFast.packedGroup 6 0x130c18b91331f821dbc3b6808b01ea1e2c0d290cd23de05620d2c113204a043c2a841598ae244d40358113204a032c031913b1a2a07340ac87772e5a0af484381db253502ee26e806301763cb424785028177069489a84dd02264094065806300ea03e41a2875f0eca1ea41bb819d03523f0405b8f8d017600842b89555096644ec009908703b650aca57929b04e20e24a75437789ba018c2828369819616a42d881fb039a44ea1a2c0f90226409401e84dd0196018c03c84650a0506960899025219a043c0cf81c7050e069479680f90226409486681c7033e1374065806303f616a4280846510d1069686684dd0226018c24797150a0244ec0d28fc1009e511c05b42e9822640940cf810f019644e417493a31e5a015489943178226409425a84c31dce3f020c2c113204a043c0e3818485e3032c16c82e5225e0a348984055880201542438f1685d3044c81280f92f3a1d7489d91332f4244d42358868830b1e640c242e3a3de44d2146c0fd26d1069608990250b52032c08781d3034a439422982878f4a1e5c0c24275a05e5a249d141f1ab2e626c27b84c108b505662998158839301049774113828a01fe0f8913302263f0487281b3219a071c0dc8027033a16a406580631cf601fc796804101f207ec3d3876300f2119423695552272137c28184cb13a501fe0898fc100ae018c9f281131f8206cc0dc80271cf644d403f84c3099647cc2bc407f83e244cc1fb9017227201ac0898fc121ca06cc86681c7011a06e402b819d004e018c73d80b904ea419415294f123e64444896913b009a081481788170e9601fc0e442758b52032c031912f01fa07ec3d38819205e44ec2708503092244f20f8c1131f8243940d990cd038e06e402b819d004e5fe40f8821381023cb20f8d1350b52032c73d80f903f61e9c3d4876303e24444ae8889508d644bc89c906513a507c69a284c91cf662c414e8d7d225e44b468a91168227084c86681b521ca07c479681132266009c73d82752272120c4e984c7086a17a489e4275812a03cc0ce85a90196018cbfc913508d6423c3b087650eda1ea40fd979d039644ec89884e11efe2c448968f81225d084e87281f11e5a00ec07981132266009c0ce85a90196114c3d387a50ec61db484780a108ca12d4bb841f18226075604091328227044c07a90e48227009c089913903aa421c80b8047082606742d480cb00c63cb4872889b0f4e1e943b1876d211e0284aaa913d096a137c96d41d5804e06742d480cb00c60464990913b00fe3cb487281cd03f61e9c3b181d5211d044e0318113210e07c410990cd004e16a4065846d211e1d943d4845321c907c60899087033a018c87281f1226a119c13a84b9226e01fc79687750ae244ea13ac0470196018c11c821380fe3cb20f8d0e50226421c023819d004e16a406581f1096a02843b887a903f6072c9e2913083e3439404a8047033a009c2d480cb00c607c4050876b0ee220343d481fb019a07340e5913b226213ac2b88f7f163e44dcaa998ba83e312e410991368227011c0ce80270b52032c0f8852b2276044c872889b0f4a1db414680a08227433408981cf008e067425e853a83e3009c29c8f57008e0674065828710361dc413a80a1226a12d425c9137042643340e781f08427137c0ce80630ae244ec87287750426140a143c19d004e16a406587a91136439213ac3f708ce011c2d480cb089e112cbd185f9019a136489b913f21ca42e4141909d225e0a1c77e912c8473423c07993f084470c14bd9952e842711f479642118516218a065c0cb21c907a6bfc91348197018c0658f2d03d2421c0b39333204907a60658f2d03d240940ba81efa272123c031808683d3032c796806300fd032e03a80cb02e6409453781e9028a078408c81612e1e33a20f4c0750425075608c9383226600ec03a84652aaa48349d99137240e06743d941c98226421a065d0e505e23cb2051c5ed2769018e08181071f823cb40f48a3703d2075489f81071e5a43940818fc1021244bc07880db01b21d7c3b08763101a1db4031846501960c5c81281c92276028cbfc9133227a181445a94970d260fd489b86390972134c24e40a388ca3cb4032803b0116555468a805f2f522f9c89e9131225a028c8888fff270212d40ce81a1245a53bc86640a3989a17b425a82390506028a0e4cf2d02ae44e401d85b10306555402f913d127612d47ff80a322220a0c14385ed047244b20c1c46502cb35cc89e415788da11ac899913d02ae44d2065c1cd05c644ec89c846d08d6060c89940638ec21db43af92c703aa44fc0838f2d02063f0401d90e5021244bc0788e7b00c6032c0e681cb038e072489d9131219a421c1b4942b318a04842b88361225a0ba489b94bb097244440b2913283075e8489a40638eca1ea43b0876d0ebe1e540f481071e5a43940818fc1021244bc07880d903de40940d4806320e607e47c0911105060f5489694e1041e44c41b09237030643320f7c21122721d843b6875f102a07a40ea913f020e3cb40818fc100764394084912f01e2088c0f79135068a12d41bb8405090a44cc817913b07ce027c9c08f81050609d2202c7610eda1d8c79680651bba193c8968dff1f0234541f3c1a1072f15c48664377821244bc0818fc1020e3cb40ea913f03d21d843b68223068a084489c87650f52) (q (ReplayFast.packedGroup 6 0x16a4866819f2f7100f603182c3057e0b14898912d227e025c9c6401380aa44dc008913302264094004977900263cb40d28fc12b26044c812810d00aa44dc26980cb08ca11f403b91348027484c3b2811325fa4092008c00902264094008908700265de4909876501024bf479640138a6607a2008d7f9226a020401e90cd0086015489b801301023cb407c806508ca004400484d3039a02440658eed0eee16a441290ef096a13fa021c12103b602540898063057a03bc271913f058a0b44165912f226244b4a0194ef071e2baa01ecf2d02264d2481240138086433404a801303b6084c02a91370012134c08990250196018c032803d01f201e43af8815101a034415e80ef09c6137c89f913507fa5fdc33e84a08027002408990250196421c0408f2d007a03e403c875f002607a2021c113204a21a41094015807a4bbc96190968023044c812819d03523e347e0400980aa44dc89d800909a244d400897a12265004689d80c500aa44dc00484d1226a135489f81832272044c81280111e5a00f497787650f521d843d5875f258e033426780630a460fe421184b5097212647e08869012643340ef8a8101de009489682f1225e0674a5995c52221004602a91370012134489a84d5227e11f40b24009801244fc06291390022055c79681d5001244fc062913900221194233816522690046004913f002a44c40e580c5227244ec02a91370122044c812806300863cb401e80f925de05643b08765058648843b687a9225e2a0400881df1f82433414b819f0eba4d148994043801244fc00a91312276018c73d81c70136010c1619221225e2a041f2913c8137031489d806b226a44e408990252f4211f489985231349010e004913f002a44c40e58055226e02443bb876d10461e8c0c280118396044c81280cb035241cc14681f9050644bc1e9909c8013005489881cb018a44e402a91370122044c81282d1001244cc0088fc1008603d404d821302b30194100409b801244cc06291392276119404d8f2d08d6056204dc0111f82044c81280f5001244cc00a913105a2072c89d8055226e0244bd0913500d61ddc89e876d2542026c8394011801244cc89d80631cf6072423284e1268a3e3426480108393005489882d10396031489c8055226e0244089902503923cb4032803d01f2080693292ee83930024899913b00c639ec27093451f1a13242438011872201c48f985008013005489882d10396031489c8055226e024408990250196148c09e8f2d00220024035913504023f040e4847d1349080625c84468023015489b8091018a44e400a913103960b4409e8f2d0226409400881c91f8203d425c98430eed072623295928023015489b8091018a44e400a913103960b4409e8f2d0022071e07a81859f82235489e401180aa44dc04881cb05a204f479683f902264094291804b01964aac3bb94510f06204495887a3084612d425c8fc1009e231c07f819d05060a349d1912f002253c48ab912c827b019423680f924ca072200ac0c5227244ec02a91370226409403181e509c2325c896813d2266012c29183f9002a3cb423681c90ebe1d8440687ab084612e47e08093163e224c89f4015822640940629139027a44cc291913b00aa44dc0658063002a44fc46e8b1f1f82025425c8447021e433200ac113204a04f4899804b2276079403184e1192e44b402a9137059600545888095012643340dd8deb1f8222a425c8896802b015489b912d0c7644cc031912f227a1244950911129661f14416935b002904f610980c5227204f423581e8827b03e40899025007a44ec0f2806309c2325c89680c522724bbc3b0876d027a3f040d4809f1f020a0c472912e827b1d8493a875f258e1d8c07c8113204a00f403281e500c6138464b912d072a015489b80cb01264d147c68b1f0c662c44141819d227e554c15e912f22ae0cec13294b30022071c09e4159a78244d2062c0c5227503ce07a80f914763f02062c06309c24e9405dc48d2279015602a9913018a3f048728113204a06a412191330096015406580bb096a056479695550471031626190e500aa644c05d40779e3214cc3c8881f27ad015602a8fc10986044c81280c5226601dc86680551f8244e4079804f1e5a11b443490e481e7031489980551f82018c05b819d21ca044c812913900ee433408780cb27461e0c0c240c580ee01547e0811300c6542421c944a80ef01547e08497098615c489d80c5033a231c796807701f24392062c57300aa3f042b8913b098644e40628ce9118e3e348728f2d0eea44ca062c06300aa3f04261929b2e4201547e085712276130c26e91390132125cb8990e5039a031425980f31e5a03e403b40f38c720af402780ff006e0a0c1358201268e44b4131970505e103162d68113204a032c1fa8401080e44cc89a852308ce14a40624055a1ca015489d839721ca044c81281a9021e071c0c28783050e0ba202ac49701e6044c8129139019603d40e681a90b5a07ec02a87a72266206481782e281e73cb4079807780ee44da1bbc46d0a46298a03bd13902264094796803d019601dc3af8815048644cc8179135080e624c89e4369ad2615da121c063048644f21a2d36300f1026e1419111051644bc04d914305a6018c17e431786d243920d2c113204a5de43c4876d09763b9a0acc4b5097e) (ReplayFast.packedGroup 6 0x548c7cd89c3031a0a5c1da82d126f253040a586d906b50b8e885910708d23c920a5c59b05c6270c154818d052e0ed41c68f9b2a460b449b293792982052c1ad873b0d823172171d4d91386166c154818d052e0ed41c6873b1f36548c168936526f253040a58ac12e261abc35a97011b220d942b48147043e0ac437c801f0c390b465228d70856f1fecb4140338b361cec7cd82a9055a15d41c684b30066066c06b96032bdd0ab635a851715221cca154c38d0b361cecbe0857910261abc28a91dd09d20a3425942978e7642f4bd29378851b0e34a6b4287998a42a213ac62516250996337906c84c715840134245ae6a2dfa121c87b283908e61d583b90221084e4ae88e884035ccc2f841f98b9617d20f7cc4518ea0e6c62841e98772587a0eacb6b16a208a45c941c9a34630320e3caf9143906de38886b106f906a60c9866f0f1e5bb412e84972ae60e0a04ec66f013906962e795cc833f4b7cb954185a87a51620c1c38724c505be09a813318f901c60df872b020601c20b2c1e5121d05661e381578d6a152a0a7c0ff1b45043639e86c30d025454a7386df021904fe952800c827b17240a7823104666194258803682430e1c13483a90701044e48c969c821b171c32e97d32bbe608c821980329c211dc8d540f38dc65b9a071c88528ea088444487f101a30e4405985af2991033607d94b3007e4cd2064c6651fee5f5c7b980612659026e1cd866f0da2570203cd4af2fce0da2031c2fb046e01e404d80bb019260b403180cb85de2dba064c0bb013601e4b188b4e8177587405d82ef16ba587405d82ef0762026c03c86cb01864f64b0e80bb05de2d3c5ad85870d222be4a5f8b53018b238cb4e40c38b52009a05dc0bb013601e45bb982d16b902ee03c86cb29a9026e17d845501360d7c876409b8136115417d835f143a05d40bc816f205a3cfc96290948137115417d835f22d6588c8b44079a6be08dcb1682fb00c70d7c88c40558b3652e41728ef480971cf40319757009601548f488a723ce0e3c95e807927aa5e5c1f74079aeae0e3c39e930b02121cf417e93711b25018e32f84f30765015639e94c92882199cba590ff23da0b4c858929a80973d841c7873d046e02cc333974b1a4647b456e930b094642c45189379048a0ada021c73d1eb900f66709584805f024c04b951100522552009c70f0e0e557461a40118cea19bc607400981b20b64c2b4003a1ca00240e68055226e044c81280cb002244cc0258003005e004c232848f08f23cb489a80f900f21d8c6da40138086004c017800300aa44dc008913307f2044c812804b0012134c0e680cb01863f04031913501e636d404d88190ec6209424d841900f25e8c01e8f2c80c701540318e7b0175030e1fc84b901c63b9a05dd3b30812008401984df00e23b6c38481b72fd251a405a4071899601c4a49409b8006015489b800909a60734048806b01e61dda021c01300aa44dc008913307f200240899025219a40a43cf882d0eaa12e420c8fc110d228ea009c113204a0044899804b0196010c866810f033e004c09f4043805e00448998009039a015489b8113204a032c73d809b0b52030c7e080bb01f203f4796912f009e41944e982a9008502ee0658113204a015489b8009039a0044899809b0b52030c7e0802f11a202ea061c4b91fe902ee0018113204a0044899804b00aa44dc00484d3039a163404880cb1e5a0194955876300f215d4aaa85152765026e017800300aa44dc008913307f2044c812804b0012134c0e6809100c613fc28384b509be44d403580f325561ddc408876d08463b9caaa88d11f81010e0db8752805f015489b8091002244cc00484d3039a000c89c813d1e5a044c81285230b5a032c021883f01361194017855e813744e4021883f0226409402a91370012004489984d30a4616b41fc80cb00c6026c2c8855f1092119c41291350936137c9ad409b8b1a0154294913500ef4ecc20485748087015489b8091002244cc00484d3039a000c09e8f2d07f2018c40a880d108e40bc24d8591226a12d401794e4802724ac81440038012018c00980031e5a00bc01e980d226900f6004852903dd00be23e848f226a14a489c400380260024001802f226a14a405d9138805f11ec89e400380ea004402a80631cf600bcaaa913d09be118430292db0c1244fc00187ff05a20b2c898833f225900be008807500ee030c08990252266012c06580790eca1ea42b28317033a28e2009c0c30226409400891330096015489b80cb0026421c01e8f2d008600bc89a9555068900be15e806309be4ecc230802f27fa44f4898860505a244fa03bcf2d2266044c81280cb06ee44e2021c113204a0044899804b00aa44dc00484d30196119403c875f0eca205440793d7226a11e489c85ad298500f602a9137002244cc1fc800902264094065803d08ca11f424791350f1a44e201ec013210e044c812803d0216043cace90cc807b004c843803d225e47e488880c9018600448998009039a015489b8113204a032c0318043225a48841658205226244fcb79938d1b861ea404a80930b52376c0fd40438026421c01e912f057a00448998009022640940658097008644fc168913103c221c489a807704ea44e4156913c80ef044c812819d035228d47e0404380aa44dc00484d3022640940128dc303b6)))) (q (q (ReplayFast.packedGroup 6 0x161c5528317173a0e2c47181a9179d0c5e5d892dd1122202c1b582f183ce4bea064c6251dfe3ebc06487ec85d30e3c95e42d1a5ba223c163c7592c850adea2d8026855b19ac97c42978db6189465985f285271bac444888f0f921d64126d1bd049a59f2086c39f06cd010e34086df0086043212cc4292a95092e8a98126835b092c11482ef052606b40d78320835b495440281ad05f1092e11487cb0f9a48fc404978d06410396b4080e484870b9c478423d827a2a5a10fc5c90256083c653823d261e558a0fbc2ef178507c677d83331eb5079ea7e8bb08377004424041b59ab24f8a0cdcf3f0df23d1a0acceff2bf501fe33a964480ab260c90f4029803253642b484f70032166c39d80290f0253640fb868d29ce167c4e18d4d03ba0b42019d6a7178100664e180290b3e07dc346801901de53642b086c10dbe4d4408392111f32015437c86050c4a27e421a8033028a573cc528a8c806700a4a6c805503ee181c37c80190d82270c36f868d26a248447cc859f0b361ceca738d4d01de041c3c083950066064c5008c2b0aea56b4a65953f2b9e354a02ac0290b3e166c39d94e703ee1a3400c89c326a2353490894d90ac21b043c086df006648c402a819314020cb419896dd0c3d015601492310032270c0fb868d26a2166c39d94e7006646841aa40198052166c39d878100660f14578868729b2505401494d90ac2035c39d859b0f0207742bc8f212fe613047fb89f90d825becbfd84972f82145ca7381f115e20f140fb866b0066006402a92ed06aa17e4918860700fe451c6a48da904950156019802929b2166c39d878129ce07dc335856115e20774be0857903e25fcc26084972ff6035c79086c12df6051400ccff713f207740f080191dba015437c95cf13fe27f460e8a0280ab48c4791930706e2090a014c59b00aa54ac1ca910529b215844e186d90d82087c01480330e7633240da81e71f3203bc083815903761be412c83730efa0cb435f85171df6066a12cc05529b206ec2b0859b006600a44e1821f199254ac0f38259220a516c9b286452d22372c1aa41bb80aa53642b0859b220a270ca95821f1992079c9a88033005206d4077810702b2563436086d91f3254ac1ca85610e761974a2d83730efa480c37c834f2b9e066e0cd97d91aa5056612c80550b36087c66485790c8a00a44e1910529b21584a9581e701de040c0dd97c1020e4d440da86c10db23e64012942f0cd600cc14b9341055a1be40ac42ada90a62444fc8efb1dba06ec50589f1058e3b844fb429780aa09642cd821f199215e4322945b1dfa5f0428b86bd0052270c88294d90ac254ac0f380ef020606ec0839351036a1b0436c8f99004a50bc019873b0efa0a5ca42989113f23b7477d89ee83cf077451497f2836b087c359864b03690156a6c89c303ce0f14370805505a1079ea6c81e7091a18d20f3c03306b2096410f802929b2166c15b80e901ae15a4241869300f23f5c0f3872903ba40fc0ab84390559079e0f3818d02ae40fa15bd4d913860adc168cac10ad10ade019835904b200a4a6c8689022201e42b4848f2b9e288a12cc59b0e761cd46e4803329721ad4be094ad0d66451416883590aea139412c8cff18220444a5e82b700c50b4615b859b228a5364246862c856f166c8a28dc900660d6439d873529721ad4be094ad03ba15d427294d913865e64088856918222b0424682e119fd087e2cd84dd09c63162014c029028906d602a8693297100a6a6c859b0e7600a435a86ab0db215d4be084dd036a3eac985821f299612ca10fc0330e761974a6b80628053536480b859b13860154a5c80290aea5f042cb81b515824d4410f9497096219149c7945b0d8618b4bb289f90373387c08fcec908d23b02014d4b909c601542cd873b0e660674a6c9017023e04b429c89c30a161abc35e840b037206d40ee81b30e222b049a8802501de087cbb980f10c721974323933913f215a41d092ed007200a48a38d490496209c04f876b258e52cc67241b98d7a1cec357840b0d72142ca5c80550b36067408f94d9006616a42bc821f1dfa12ac322938f072206e484e82b701ae13f4bb98639202e04b429c8f99028e4bb42b48039019e27e416880298df200a45b08b5b0faa216c5b142d192de11748a38d490496209c9c090b90ed6351c96394b31e690ade02a859b0af24a6c35c873b0e66047c9c192ed282e21bcc0e83910bea0ab6a5c803309c601542cd821f0fa6140c4158062855345cc29342978df24554a81824385620e4a0abca0500ce258a0a5c84515a500ce0a5859b0e76536401991450e6a543427e85688067055c0a58f9b0b361cec01980d709f60a5ca7382431a990a5e2cd81571f3600cc06b969101b2052c349864509fa13ec08394d92a4601e40a285690d8254ac1ee8159ab9e27ea019c59b02965434a95803307d2548c1ad403380662c8a0abc59b0e76056485e8ef50e6a0b64084815682b3052ca8684fd29b2270c1da838f0b360edc9b284fb02125304bb893192422041cb89819d07a615a40a392ed0df200e42f987d5213e441c4418f5e8297166ca918f9b0e7603b406d80eb09ba5e9427181592d2100ce2cd8f9b0e760aa40a582ad0aea13742cd873b1f360aa40a582ad0aea270c15b838d0066535c35580552972361432782f702064ce20a5c2a90b36) (q (ReplayFast.packedGroup 6 0x51c21d9c74107fa0ecc1c7840528e22fd2202c3fd076655645fc8b7724a22e3c18285bf2aea2d74114953487fb5d4c5f2416f93e605bc5778137159d0fae1c383832b360e021f3c2bb0a120ac21f2d27f273a0aea130c38f24a206f412394af02d50146028925116d6014450592511e620f94130805107ce01445ba85850afe2de427b8b7287cf00645bb8151058f11242a4856321764b7c82741839e764bb2028c051030609841f2952f058e1f82028c741240249441f3862b172649443a0826103062e3c028867508261bfc36285bd2be22c3c42988552396200443a91a91de61a741ca853105ce3c6c1f583870d090f9e92883e504c2014479891cf004e2e247ab81452bb62e3a0c1c2610e8248041f3862b23fe0f940c18c0d00a2104c36083fd2c1a2da48f5939e87fb03cc55b8c0d2a620fe6a9995f087cf009c1f28f5707ce051481d43e7a3fe5bf20c1d1ff24a22e62028d1ff24a2060c02880c31a123d5c65840518e8248041f3862b00a10f9e0c192511726060c13083e50e8249441fc927d07ce07521fcc38d03aa29ca1f3d2512aea009c7ab8aec830709843a092010dfe060c31580271eae593418283e71c022d6c2c9972087cf161c555850d0b0a312455385930d210f167998f2f08da11ac8a041838e821bfc35986b70d6a480436091fb00a309841f287410dfe1acc79891ff07ce060c8fc810504a6033c04193e70376014482041838e8247fc79883e70dfe1acc92883c526620fa40c183f287cf0064c08899c878b30d42fa4261804e3d5c3a092010dfe1acc79891ff04c218ac5f58b49078a161c59d43c58b0e0fe458d868f168e14f4b4b42619eae0f143a086ff0d8a1acc79891ff24a209841f38b270b0e0fe42c98af516762d1c3a494dc84c33d5c1e287410dfe1acc35a8f3123fe374413083c51e62494467b83051eae0e1c3a086ff0d822c9c9cb85931bb25aa463243e79e620f9a1fccd07164d0f9e2c38b4284c32ccc6e88d3307ce37641308c652aea2c9a1f3cb01164d0f161e28f31196d0f1679883c50f090f961f383e51f7d0f9e1e28aa907cb009c1e38f5707bb161c54e43c7826e03ca09ac13514150f167ab8026876f1b8c6544287804e00a429c83b70dce228c6a286c725ba221c8e5866f293a0a1c1ca811114b24154b868a50876f0ecc29f802700522fc41d9853f19ce2fb21dacb3d0b0e37121d9caab0b0e2f921d8c31d16fd0ea62c38a9a87433bec079439796b20bbc5d943939fe22dfa1bbcfaf0c79050e2e481430c4a341a1b9c39129ad0d6648c8fd886971a9437542cf8d9a3e3a064c0c906b10a5e2e38296855b0e7cb3342679f8a04d409b8a9c82b3099c079c15901e6038c013873f2ebe285c2c28a150d8247ac0e38a09141628747bb8a0f060e0c6c3f087db109a1f348e592bb055a288432f95590a222844209839b1236178a156ca0b142e161450a80f3143a5d7c07186c1004e1cfc7bb8a0f060e47ac0e395d681c7288c50580f3143a038c51085bf2c6208840e3813b144a1b1c96e94df1112104c432975f0b82107a071c0e302b3289409dc029004d038e50b8a23141603cc50e85852ebe285413c8a0f2bda28649788a090a7e038a079d75d004e13dc013802914320564511801919c6223c3ac8a2501e604ecb348a208277009c64a975e81e728940ac801914320d7c079813b143e18d49279718827728640ac8a230032338c448880b14ee0ab450686e302750ab62fc8a11239a0a8cb71866b141e516466e413b8c7205641af8a111446006453b813b059e0e547db83cb055a337209dca0b02b2288c00c8a7714321b2c2ed8a0f1b72412c6de94232e1a285c09d9728859f284450c8ce31122202c167830d166a0e2c1a58a0919ba0bec4f7907105f2068c86b40f39422289450c8a2319c6223c4278a77144242dc0888f9118aa0e5450f80f3141d05660138159005228920acc373142a198c01384f700322864368873f0d86285c29e81590c4a287cc0884490cea0e4c504858713de58f48f383768727009ca1d8145314a413c37c903886ef284459b8a0e82b3009c27b83770cc6009c27b8faf02b237dc2c3943b13dd0dde50c80190cc61c4c50f860d089219d48dc868f0b92341a1b9c585142d0dc6558858717d508f6c31823c822709e408941179082045a15cc66105710dae28a901286d3014cafe43658ba65a521acc5c71b3909e64718278869f00c42ea40058d0600121a2c05123590cfebab911286771b0cbf842f185ca4b4210bd547042d06a62328a328033009c1788bd3003206a2178c2f116e2284cb8f81a90e7e0cec5ce86c1178e04dc90f85850fc22f1442c939728e247ac5e78bcd23c62d5a178cb7114265c7c19d8b9d060e0e3c1c88bb1178e56ec40282f0867706a4360971f2c4a1cfc7bb9684863304dcb5141a983525a120f3c39b123506a601381e70351038e09680e283cf079c48c971e83cf2d5c01381e716e22f44c168bcd0d86198c3a18bc70b0e479c55241e7ae3e030c5e58bd11762284c18c8bd313f21cec48c835f03ce0bec5ab916b0c6a1b7caa491c917910c660618bcb063224640d4431997a2079c18c43178d9a0e743ab41a9979a176c4fc8bd317a24b74447875903521d0c5b895ed16ae0e34b3491dd179e535c3568c7083532f442ed89f917a64b744448865178e) (ReplayFast.packedGroup 6 0x23c09b93890562263a178d45b0e7e1b04485836112960bc40c983eb2d32271432e8f8286c30d84485808b011e16141fe8949118a0e8c09b865d271226d21fed3972cb90ece0138743127a1b04023856107660ff4217894b128622dc09b82b1128e16147bb8948885f5f64360943b23d610bc4d389c7138a26b4a2e841b2a7110be048808f0b0a268c4da843f136d0ff6013893d07fa0ecc20f957508131614204441f8b0e236a204c58711d90ff6013893d0766252c47985892aea26b21d9c3b3124d0fae046808b011e08a49c49285025a56f44c442f18cbe51c44e382f113890ece48585870e860ecc456838f28b61614462865f28e20f1646982f1119d0ece2c382830116023c09b9389026e0ac42c283b311ce23f447683871b290ece1c7945b0766263c4da865f2cb90ece1c78743192a51c41d1d65d13090d169a9832b8cc209c42fe42f18116023ca2e94831f2d0ba6b8086b128c50b268008970858f159402342b18fe64002157c5830b0223b2153c9030b0e272a152c5db0dce018a146d1c110c25e0a144c66b0b1a0b9c9a3827f87222b84a548a6c84c352bc1f5425f875e594211fc0970132037c070988483e72cac6ad81f31b5d08b698d82ba82fb00dc87d982a80975314648804a8237099c0e34109a6120fca07ace330e2102be023835a80bf0eac1bf4051880a0512023c02724a21d041d9804700a2017c0a280f304ce19c4079815100f2400a02fc0f304ce0514a09900300af5f9c2dc405181e6011c1d98549003213dcb90404780a203cc1d986c1071e011c2a485410032151449484f721525dec27e96d70b1a2fac02f94cb068a4f3402b81bf0b8a077c9c18ac1092a1bcc7d2956917e1015e02b941715323e0a02fd251071e067c6bf927f02d5012e789817920f5011e3a0804704ea012c07983b324a2017c0578b6b16fa2dd40a880f50c5643041c79251033d03d600c84190ac611248d790bb245a0582057c741008e09d41d99251015e03d45d0810917d62e340799413058e487c00c87db20ba1f9c1e08bf0821349441c78741008e012c079979b00f2053cb2a40f581ea04b4ade40f5a4a21d040238275015e2fac1d980f328260b1c00c862b21824b7c82b40af8b0a017e02580f3076649445b98b8b17aa0c1436b81510a1a56ec41d85350b1a42a423a4047871e49440cf80f50096011c1d9805f07a641dc057828316e60c145ed891d12421b5c0798bd50a1a04dcadd90030f261fa441d8875299605f4a96832b0a6a14dcabe80f903960b3426b90b324ce4aac20e98bf0d3902be5ed8b73046e2d641149080808f0e3c928819f01ea017c1c7819d00a203cc1d9925107a641dc084839507be426c07e811b008e420411f927f1e1e0ba415090910f7a08b47b38a2d0fd1011e1e9925100a2017c1ef909b008e0a0c0ce9261273a423478782e905820abc05740478506426c0ce80d9014e3e7411f90811eda423416090af008e00ec8598f0f0916430211fcf9d21360884970960f0561046e02f805102120f7c84d819d24a20f4c11b90810236040c7ce92ad25c20afc84697d52121046e02f82372102042408d858127b1046e02f8051046e420483b83df213603f402587410d820f4c85494432ef6079464b8669212218e43dd4109871e3684084811b24fe4ccc0e1411b80be368408d93372a520094861804b28364d2ca7d96d7021208dc84080f302d60ba4334823f0b422d8c33a8b68847f35ecab2909103660a247ce411b9b420bdc08d927f266635fa08dc05f1b420bdc08d828320ee42b40e5819d07a63c3c07c82e905563e7404f87710f5216040fe411b80724814787803f007642041528f9c81eb017c025838f24a22dac5c9811b033e08fc6d080f50456420415392bc847f017c928838f033e012c08d8b8b0b022e44bec94d905e22e5c5cc866f218503d602f925107660e3c0cf90770096046c141819d0e821b041e98da1215a072c14692bd172e0aac14c8f9d212203d404f82c90ed61dc43fc87a9074607f4368858f1b81046e11b81d52102058400e949880bf54a402580f307661d0492881511716017c11b811b01b2035c06d946d0b022e4485494d902ca55e208dc05f1e7603cc0a6939d25da05aa02fc3b301e654a4025874124a2017ca21823f02365f64a6c825f1b420bd4b61850284bf014492880f3029a0e3c1ef83e724fe02b47c1814702d508fe3a090a9071e494406c810902060fbc0df94d902c9017e1d980f302a24944025805e823705440a681d51e5243849998167023502bec418f9c80bf56fc5f9404b8d821d041fe91eb009608dc1c792bd24a20ecc0cf955901e6017c057823f02a242048488b5b0512132c7ce423f846e2e5c5c28b5103aa097c88a40af847e5cf46d0404b804e014492883b301e60e3c0cf83fd0e821b048f580af0236532c02586f309ee13ec2f0933320fe0062057c12d2caa49fc0e1404b80be012c057411b846e400c80f815103a902be9288409071e4af40cf80f302d6051c08d84cb3009017e3a086c11eed012e3a086fb01e609843a083fd0df6102c31885f9015e008400f840900be012caac87410d8247ac13f8019076614341fe823724a20e3c0cf80f3004e42a49d992e31e5222c42c68d61078a07540e482890e2e2182205c4f7004d10261c78405a4fe368a1fec38f0e82))) (q (ReplayFast.packedGroup 6 0x249c05f82ae853f249c14f87c90116023c1578f9712150abe4a482a792861fc40a190010b0e251c13c88da817f022c05f8004853f1f24002808b011e0a3c4a742918b0a249a13bc143000a0f4c1064143927204ec0a1893e802b0c34b1a83850e1215bc3c040058016005400286cd0d9625ea002c00b000a1baa00ac2770016001448a801530521bac364893684ef002c00281fba5ba24fa0bad00112c902463f8900104ed010e4b69001131d001644487f1122a002c0ba83bf000a010c0488dfb03f506ce3f8808d011e06cc4ac984f12b507ee39e82831f2a0e344f2896d2002263c1d68271036d024644480050086002c1df888723961fc4044809112fa27944f486cd053e263c138829103f60e5420182e9016627842c089b483f71c648d481fa853f0234047836e852323f42c389c483f719acc1a893683671fc480081b281230014c40802680870e3400583bf10ca0244047947f027627a4a9b874313c616044de89190b062412002c00b077e222443287f1011a0244047800528fe5984a3589370cd6010c4be894f13d25dac39e86df1eba263a021c86528d619ac0479661126e024432186a728fe010c0fd893f0fe21cf47b086df0e620e541d69737036509de2c388e683f7255c4a58f61083d010e005800d04422194a35866b011e598449b809128fe1fc4021895712861cf436f90010e620eb44a340438f92022c0478290800b002c1df88890f92022c047800513ca25441488221001a271c3f881fb0b0e044c47f400580160efc44487f1000a253c4a28043001a250c4a590010b0e251c08988da8087222492a82212bce250a002c90b00160efc44487f10f92022c04790010522088414f865f095624d44888d270d860e1c0898d63000a010c3da85a704ed0a7e3e4808f01160a4411087f12002002c1df92552e4200341c7897d131e54bc0c9963885333654013417582ea24520fdcb7f200226420bac88902ea242c44487f120022444029893882eb21943f8814328d619ac7ac8973200226541d389d10b0e4154482414380160244047919125b9005614386ee8017050c0ba800b002a161c4a541758016022c04782ef051e1f3440483db03da22ca005c00b11b1031e09d8972802b005400580c702762412063c13b002a161c4e84015802a0ecc063800b02e900560638583002906c64c2823d136900560638015001606c461e82ae8363002c06388e7036223dc3fb88788287002c1d98142818f002c1d980c7028723ac2c3899a818f005433080c70016050c1c48c3d28b626cc2c488fa8287002c0a181b391ce161c4c441438286002c46c839b0fbe161c4644143811a023ca4687f7114a180c49b8015001625ac46f86d10b125b646208960802b050c00a81b28363002c1d9808d011e239ca4688ea802b0244047947f10d61fdc005808d002a52340d888e6802b0ecc00a41b18122023ca3f886b0fee1e84046808b291a256c07981ed036106ce00588ff0b0e271a0a1c00b028606cc0fd88ff0b1226da0fdc00b0122023ca3f886b0f4207ec2c488d883f7002c046808b11da23140f6890b036304cc0d841b382860ecc4cc83b30016162447541758b0623aa0a1c0c70712199c15b40c7854e002e0a187c710964aec1d9800b1342009c0468091011e00a44f6948d132651fc4f588e3018e26e20a1c00b0286254c1d9948b1341050e013800b07660234045808f028600a40c9820d13da27ac0ba8fa70e9a41d43378fb082eb002c0a183b3041a27ac0ba88591142009c01489ed033a4bd44d08089015a029ca68858d0b32167483580ef12fe09a4a7541758016067497a80270122023ca2e89e70d861994a3f938f13d9050e005819d25ea009c1d989a101120244045899305921fd442c802913da0e6c0a189b9016624644f3945d13d612ac59f8fe325461d320a1c00b018f16144e5400b8016009a05fc08f0f920a3a00ac9812002257a005c6c1033a0ecc05f800b018e0234048808f0b521cfc0a1839123d6516c14c82a1053e43440d9902b21d20e8c158916308ca05d400a81fb1e6e1e9c243878310da457214fd7d90d821cfc8f595970722516c150808d011e3e0c14f85710b3a057c82f90cf011e023401497fb2dae158434790d321aa14bc6ba858513610a7e39f85b90ac25fea14cc6c10e7e5f648f5943b0116023c14c8fcf1f92565c7e38029032615c47e690711f2614cc4cf89d5131a277c4eb839b0cde3f6a14cc73f06c21cfc2dc808b01220bc43a6839128b60a7c14c8fd3050616a40ce82dd1fc61f5c7dc42dd8d8215bc16e94ad06f61b745fd42f187220bc40df43a38e7e0d82178c193005206342b9857128e641c4bec86c10e7e47ac0149075229250ecb1982f086c3158421742f1ab2e022cb2484b3081e55fc49b82f106c20e8c4928fa28747022c29585331fd23f947f68fe10ac235d44ec8715083a27a21b0c9b10b0a2702178cfc31fde17ec7f541438766050a158c73f2886560a0a1c2f10716249c0a1895f1286256c046808b011e0a3c3e392bb291a00a44b941438122022c04783a3026e0ac44a3898100520d844ca828f0b0a1f1c4c2884b028651fc4c843a38116023c46088b7117e40043fa87cd051d0bc639f86c112160bc44938585078a22dc4629471272e0e8a1e2c1370562251c4c2947106c10e8e1e283618116) (q (ReplayFast.packedGroup 6 0x1b8c9fb802f0662186c33583cb07fd02f601481fb07fe07ec11a800d00521b9c2e38ad720aa02f432e84a9192a07dc7eb989106be00ba0fbc1fb039e08d456b80bd192a197482a819d0b8e1b8c44787590c4e31bca7b8c8b076e47441cd866b03ee307a05ec1fb039e08d456b819d111e1d645bf866f03ee02f211ac5c7035e07ec36186e3046a2434143d881001a08c42e381af0cca00a436186e3039e22243f886110c1e0c0c8e982590a8e322c56b828716fe0ffc62a9610850f12c42da8cad0af507ee0fd89190b8e06bc36186e3053e36b41438610853f259c2c388e0850f620437186e7049e0d7c1a44235861a40349ee80350c2107ee5a78029039e223c3ac8b750b0e07dc33592e916fe19bc5c141f78d3a0b9c06590bd1539073e0e780290dd61bbc36486cb03ee37942a78dbe83ef07dc3778dc70dde0a1c0e786810dce19746c793292ff2552a0fbc1f70dde073c0148a3c83ef1bbc37586cb0d4a1a8c0fb9853063907de3f0884d0bba147c5f241cfa5ba5c5c37541af846646d4006412b878e0c82048c13b044202443e58877049a088432e86c30122227c01381cf2f3219ac095977b178606bcbee830d071657d2095c5c902565c820e7c2830442009c32e86c3261a4c3c02e8061039e558cb9041cfaef662d40d7cbc326222e6a048d23f111602420aac6c31edd00160028eec80d300140344153800a5ea203ec00500f90506002928e825300143bc4125800a3f4204ac0052531005e0028016811300143a3403d800a1dfa019c4ef0e5a0552017c6270b8e1b0c019808906ca00f40fd872708de609c214802f1b02145c670403d812a189c2e380890ab2465c01e803327ee11942fc82491ea6138c094848314fa5924904919b2fee207c3b481250126276c4e68fdf0a82423a092c6270112465c23285f9007a138c04a93f7006604a4b24919b2fee206c90984310852171c2ac82491ea60d9436186e31b02049467041298b8e1564bed85ef053e5cc4387923122d620bc9af4095828202262e380890cba49ea044c62727ee565c8cd862727ee11942e385db08fa11cc7a9966d2fb64634b0084251fbd00f6019862727ee171c371861b137e49bc128803d2b2e11e423992092cda5f6cb9896011156553476c8c72807b115c2e386270c361b0c32e98630402183c01e4033812a00cc3358089135d0496191810b024a04a408e90a721ba40fc0e7816902a5050631385c706ca1b0c371865d30c6080492e40898c4e171c2ac80bf04920d9436186e30a720a1c04484948067189c01940958c4e00cc4df40898cba618c218925c806711e4239919f1fae0a1a00ac6e30b8e0052015c1f716d1005618686c3305d003e3718369061a6134305863705f6006400a800f0111005631b8607002a0064371836900661804186800d0cc6050420981af012a025c0158023070a4cac1a082350aba154c465423581260254377888f104211c4ae588ae835f18dc019800d028210cc300830d0dc661341f0400f8bb6182c127984d0dc60da4186944f2a4e4b2c124800f046a2a3401c80591a9206bc1538cdc835f03dc7a58f4d07ee149425e81af0ee6109a153c17308b90226a9382a6802b0c346c383bd002900ce00c86e306d24d7c17d8b6701120e5437183690065022631b830d1b0e181c37180151d36171c660916d0c16093c157830d0c6e3a6cc7f962b012a1c3c1c582a7011257e419d858908662f82157c6e31d36171c1868cc1049e618c83182a72b02033c01b84332f26293a00ac30d28620054ac488ab0e12418c2b8837e854f513c124800f228d0a7e37185590d2a1862148d2830d1e347c2718f21252d09de7828f1c84c760cc608425b9aee5f7c6b5424b883630920fdccdf0e0e5f5a0d9cc3922f106c612d91bc8337098c0234185af5e009a0bac19b1e89050e1c5945a82635a640a24127880e103c31140d1a7264bb2063c62f1b2e18d205fcd970019023e2709836811b1b4c86c408b9c7238140b88e2881132d2c3378b4c808709c42e78185068a5c0a005c12d01a10016005800511121bac365892c800b022c0448143001602340028b0d03f5001602182210116023400282772e4100160a1800507a6045412b408d81121fc400586eb0d9625ac800898c80870224005808d0086495404789652bce25da047c08b011249540a1800b161a4b7437591c512e5023604686ea8087023c0458143000a0f4c02180bf041a102205fc08f00861fc42c281b28087022c0938042811f022c0d8808b0fe2050c00283d32e421614125408b8f920014045808f018e249c110800b0262003405f82a68263161414f40c7851e022492a800b128602461a5831a811b1fc492a808d011e1a941b6831b12b502263f8814305220abc04489ad02ea30f44c44089910e472c14882af01120ac415b80438442050c61e80c7028630f425587f124aa215418d809100861a9c098974a856f1fc40a1800507a625848008587130a083447642b18fe2050c00283d303625c84125c20d0367261480089608363050c00283d3187a031c5438090818f1fc4002808d011e256ca4680c681130abc3f881430016022436185c9036224648da8127152e0244125835912e506c62ed814312c240040d84127923208c411981430b921b0c0448c3d0366454c093860f108631dc6c38b00855f) (ReplayFast.packedGroup 6 0x5d240af8e4f140a092206dc6c10d86036406b80db020a0a7c17b8259055e03ccb168e531c160ac61278173254e38b2157c6c30e1601b419f8e75038e0a9e38687050e16387c730817302da03549898e4e853f041406b80f30d820d7c72c98a102e6086c95398a6850f1c3438286af07da07940ee857684fb1ab4385985484e71abc2578574807b207c01e42598d8654649bc8236849f1b0c0b9816d1c52060c720421b8436391a0b3c70d0e0a1c2c0b681671c3e488c06a42499c0a05b471542358d5a1aac358870d0e0a1b0438582d705a65ce416c834906fa1cc44d58dfd1d7508be36186c11681087e360868f1bfa3b5210dce1102da396210bc7150391084e19b8e3e841f09acb9c933884031b441cf924683f7161c5da41f7873632e430141e98cde05520d7c39b0949069e0078d26802b277400a415590ce227cafb878e82931b4c1cf8a2d2bb104ae07b828b05e5049618993ea81cf088457040b59e7601b2041d51915ca28fa02cc6d51e2100be5be92d717510056a26906b09b60e74182880b0fca1d6c1eb83d92bce48bc07e81cd0249003e0e7888924aa020c073800f001a0884190812d2b7a5c82007c13b0dc6039c00a828302aa00bc17d866302561b0c2e3830d0d7e003c2fa843300b209f428b86112206085c04985b11f79016604b800f01ce0054141802f022606bc013400f805e039c00a82831bee003c33186c30b8e1b8c18686bf2a4e17b410f8113016a184402c845b099a128c2b9814911563df431141498dc607a4b0f8331078500560a481a7002902d6371801f049e083c1e180b5099a13742b981e8835f1b0c2e386e3061a1afc28b80290cc617d4219833b049e09f41398a8f0786111422d96270ef64d420d3c02f1bee1b8c07381550dce0d7c00740158292020c07381cf111249540068221064204b4ade8c5a801f1b9c007801482ab07ec1b441498dc6171c0d780e7201a1b0c186861104623362095c02f14c9039e0178a6501ce00bc04185c70d861b8c0e7888f0eb222243f89255034e198c48c8df702564b5c11085f50866009cbe381492386245c0148c7717861844320824f04fa2efc12e81548293039c0d389190106073c444812b24aa4b5c11080272f8e0bec48480e7034e009cbe381a70cc6171c04181cf1112495409592d7044217d463b87f101ce00bc48c84331bee1b0c37181490c22093c13e825d04360556a3094f7095605fcb6485b68293069c33185c70106073c444925502564b5c11085f518ee039c0178919086637dc36186e3111e1d640a494f718de32a462b866b00561a720a4c6e304360552095c1a701ce24640138b530b52069c33185c7025608842fa8433082600bc04180e7123212d436186e3039e2244405888910621f245d08913174631dc28680290c22149cbbd8baf04fa04dc5cd825d04360be41478d21029104ae0418ba1039e222492a812a834f020c0e7888924aa00340a7c22125ae5d02073c083039e222492a80e7001a088496b82ed0b0a5ffa073c08301ce053c49486630b8e08842fa8c7708661b0c5d08aa90dc6073c44487f124aa487c0d3946104ba055613e8610829f053c01380292e49053e04181cf111249540a7921f111e1d640aa98632cd224020aac0e70442053c0aa86630b8e039c11085f518ee009c0418433005e3da436181cf11121fc467098810dc6184428b824f04fa097410d93b928c212ac1ca817f264e15e20aac6630b8e17d421986c318ee020c0e7888924aa487c371861104fa0974a118844829f161c55040e78106073c444925525ae1b8c2e380e7035e0c6c18186c3029e08c419082130c21053e07385c7035e020c36181cf1112495496b86e310ca0c6c19086a70606084c308824f259a09f453f825d2d62009c0148ae281cf020c0e7888924aa4b5c18d83210606039c10986630b8e17d4219802f1bee0d3436186e30c221afc127827d043653dc25594db15c616dc8e8858d072a15e4a158a4881cf020c0e7888924aa4b5c01783211bee171c44787590bda039c53f813b2cd22b8a017c1f702aa171c05f802f0c4e4fdc04186e3029e0c340fd944f040208bc9148193160908be3619657045e431a100c08303ee171c05f802f0dc64fdc3138155029e07ec1c58b0483f70c3402983a7070e03920a7c1cf1112495411092d703f629440a741fba5ae346c2c28d18829f073c44492550442513c18d92ed01e61a94b0c822125ae03cc19089f515fa0e3c0a781bd20e23bea0fbc083039e222492a85c7017e088496b93f703ee40344c341f78cca171c12c80bf046206bc361860f19c1055601783d328a904f636382ef05265a2c5bf40bd893e5d6c2fa4083804e171c37186e7005202f41ca81f70c4e151c041800d0bd60804a7b813d02aa0cc40078c6e827b00a405e839503ee189c2a38083001a0804c31813d050d020e01480bd072a07dc31385470106171c371874f29ee05568e88b82810702f41988663005207dc31385470dce0e542e386e30106003c637874e81070cc41a086630d861b9c0d78919243205540fd82492b26020cbe882bb01ae28aa0fdc3cf141507de05e85c70dc61b9c52981f70a8e07ec1bb9641066215a48cf41fb805202f40fb8547072a07ec100cb7f246a0ffa0fdc5c70d861b8c32e8fd7040232cc19e940683ef00a405e83950b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c75c870d0e0a0fbc0498e6080e7137c00c93ad016900b6016809f1d7201cc27b98111cc2387c0208e75007e0342039c0410e0a027c70f8e75007e3ae40048ea30e1a01cc1f78e6107aa022c068cec900c20342045cbb50d8647c423c8ec10032106456c8d5480e701cc38285b9005900ee74b8639019900b638286ab00e61ccc020802d09fe5be42328d1f013e0412016c7050d5601cc399804100121b0c38686c10e1600b415d8103099241e4045803b0032141c31684df037100ee38286ab00e61ccc34780410d861b04084402d896a1c1435580730e660104361870d0d821c2c016803b036e324c078810988ca18bc082c0091c3e3a8c73a8eb91da63b5407d803f0586076426d812881e301cc02080090d861b04283862d01e2040c70f8ea31cea3ae47698e271daa019401f82c303b20a2c873403b805a1c1435580730e661b0c35686c10e1600ec65e857d097e041400c862d043a06e2082c6ad0e0a1aac0398733005a1c2c01d8cbd20f212d4020800908ca027c70f8ea31cea389c44c8ffe81eb385470b8e0b123e383201dc7050d5601cc39980410d861b04347862f0e0a1aac39986c31cea3ae476a82171da500b625a80730082002436186c1099e137c27880190c5a00b470f8ea31cea3ae4769803b01ee0a2c03282c303b21eba039c009013e3a8c70f80411cea03ec75c8073009a1b0c38687050d8239841f780d101ea1d9c3ec929d0506018a07ac07b08ca4f2a047c0091d463ae41ea82c30d621c34780929d02563a5c1418e2705b6410c081808f06fd03460e580091d460b0c07d8ec9023e01ec094876709b213443ec8ed51d963c0477e8e96813f1b0c360862e812705e407d86c103960f54a1081ff176a06742d4854f0b0a07ca026c0931c2a013470540738d861b048f88073090a18b2039c0411cea3ae476480619c3e00fc0048ea305861b0c38687050e1639840e5806109a23b2c2628401097e389cabe807301a9018670f80091d4603ec153814080830184020408b8d5a1c2cc0d865280eb1c14172814c808303d438687050e16010423d84791c3e3b3c03a80d525da0464727817101e501d607a804108f611e47678e1f02ee03ca020c0f508ca1c34382870b020a01d47608ec900820fdc04580d51cc205cc079408b80123a8c07d86c3289203440a28e8925da0a0c0ce979502161d84777876d1d2e027c14e8e2680eb03d4232807500121b0c35686ab0e1a1c14360848d2a323cec31785f902620d6c1af92ed0646022c08483ef0c460ebc0a6d6c30065022e0a68e3702ae022c2288e3a82af05a422898a91d9904c636181830d821b0c03a862f0bf203d423281311c6a38a4020835b001238c4191833701b638ba098c6c10d8601d479d80f5091a0024386870506be04c40ae83ee82633934724852302ee285a082c0f50d86385c70f848d1e76386c0828e0702623814c29852926423872098c6c303050416361852f30a6060c70240f5803261340dc86c309be18f490b407580ea3a9c030c06100121b0c386870b046e18f4a1f843d099208b203ac0090d861ab435586c10c7a3a6c70880411d6218dc317847b091a11942fc8ea91d5a01d400186232f2a3c243af84d125123aac9578e8d074a13dc7d0407580123a6c07d870d0e0a1c2c56580751d6603d426c81772869036e16092792f29006e0eb962c8013006c00440b588da3b02004c0090d8229a42b48ece8127010401f8e6a805b389c9a281b880376134004c0090036025c01680932156544203ac05d26e9009636083a480131c340128405004a02d403a80091c1603cc72980db05610026004802501e604c4082815b02ad041600480250d821b0c098962d01e604140abc6c12e0d04c605a86c100ea0d7c07983df06b61b0c09d806d02b6041409881570391056e36084f706e9055e36386c316f65aec5f441318d8604ec0e486c702625884af694bf2d8e2d4a098c1cf110e20e435586b10d5e2ddc5ba850d004e359c27d858d0a6a05341a882d50a95041624694a71cbe386c098816d1c9901d603a80f2816b1c34c28974880eb041405a4025801200940a280f304ce091c7024025804a03cc0a2870d0e0a1b0438580751c5603d40b6835b066e38a203ac6c30d82055c0b4817304263962012c0f300ea051436080250ace0e9472f81731c7100960a280090d861ab435587050d8212342dc816b03c600947c541318e1a41c43df41059c22396438687050e16086c0b981db01ea046409840b59cb21c34382870b1c22086c0b992a701e9002675880091cc20414360835f07be3ae41ad83230d861c34382870b066e057c9538e89003a3cec06a82cd244a39d470f80f91fa90026004813b0d820b9c38687050e164bfc143835b07be073c75c8e61111e1d6405a814501aa281c08281e31da61c5434e40b59cc21c3405a969903b60416727816701e502d6360835b1cc24bfc36180b51e7606240ad95ff1cea393c0b381c681b7394c360835b0e1a05cc1278e2d03b6056c098400980121b04079870d0e0a1c2c7308eb102ce0d6c72781db02b65a640a28a0501a9002636080db0d860414b16800901de0bfc758835b2d9e08bc10f827d04e508be22c84e32c150416117810500131ab435586c101da0b5417a800906be08d2082c6c101e6036c361870d1cea4b9479d939d25da) (ReplayFast.packedGroup 6 0x1060048ee2807f003c216403d8cd6069201dc66f1fe221440aa40338646019c0168d6d1616327c9138bb4805b00cc09d8323257e019c0168b4480670c8c0338b7a805b0e74191806702220f2cb038aaf0b1a19ac2c4940117b500960888257041a5c82010c6c707964bc498887570cf2012414287ac80375f54c19400980361c3402880090042009400d870d0e0a1c2c248847d1d92393cc5480d48013006c0108491004a006c00486c30e1a1c14360870b00a2041c9ce83e500c63ac406a8e7527da046c85e8ec6804b006ca0a8ecf0036041c248808700350086783801b807a119400d848d1c3e0104241804d00123a8cbca875f102a00b436080210b62159a010c479091a3b242418ec107ee119476984d7089a112c2fc85331c9e0084271813b274d00860f085f90d561ac438298ab0e5e0b841a094af237e22e200dc01b007a13d4013401b807a010436186c100363b3c738847b01e218ba00dc01b007a00b40208021004a00ec242804d0066119401f875f102a4a2402284650012012c74f8e791d3a0fdc049404b88ca611c0308e7f07ee5fdc817844d1d063a1c26c809900ea3a2a019c041007a00b400d8021004a00ec242804d08ca00cc04b8215251a00fc3af88151cb203e40bc8ea91d4e50d481784d91d5e01d4759403380661d7c232803fa5de0024bca8e5680670024386870b05660b842428465102a011401f8e8f1d2240bc1fb97f71d2a113474981e509b2026456080331d3101162328e6d1cd60fdcbfb902f089a39bc73984d9013201d473b403f902a01942328009040a00fc74f8e9d07ee3c0c044852f0216641c722403f88ca1b0c36080fb057e0a1403d87670fb20bcc1e980ba807711940048ea31cea125476480fb007e01ec3af8761102a1e1c944876d2fee611c7658e892fde011401d40258042006c01e8465005a0104004847b08e63a8c73a804d01f601ec3af87610f0e4a243b698471d12011474b80cd0c7213b40128ed50c763b2a022c2e11cea0024751870d0e16085402281031cc20aec7139237270206847284045812e18cc9fe8f7f1da6393c02582411ca10096004847b1d463774c4d84b51ffe389a010c01b007a1194016804100121c34382870b0bf2009423d8473307e3a8c02680fb00f61d843d584e508c63b2c01083f5299603542918423096a12e47138103016e524c58b8c970565009601e8045092a17e4016802509ee4ddc8bd98ab274e4efcbb640458bf2027a00dc6c10d86387cc2c803d1c3e11ec70b84851c2a01047058e1b0012383c01686c30d5a1aac360801b1c1a3e2c172881d08ca3c0cbfb902f1c96386470e84fd03ca4a6a00dc03d0082382c01680090d861c34360870b008a13dc70894cf06620acc00d8356808b009470d403d80821b0c360803d0c6e387c73a8ecf00e602d201ec019005a010400486c30e1a1c14360870b007a019431b8ea31cea398407d8045023e3b043ea87fd251610ec035889525fa05b406a8eb12632393a035c5f909be0024751875f0ec24a243b698471ffe3a2471382e10c2e040cbfd8ed501de3b2c16281c528a101160048ea30d8610d426482a7096a0844713403d8d861b0431b8e1e805b00f40168e1f091a6132016c03d005a17e400486ad0d560114035846508f2120c246861f1d923b0475183f701f650343af8767102a1f6422697f709ae3b2c7698099011e3982035d84d1d62002438687050d824c5a030c0091d3e611c7404045807a010436186c12c4639d201ec02d0bf2010400486c10116011423280611cce382c73a8e6d1cd239c407d8065090a0b0c0268e6b07ee00f4739806b0ebe205494497f71e061134737852f09b2390473b86071cc6036c95783a50646399427b864f2e3901ae00497951ccd00f60ec84d7007a40ba030c061008a387c2428e15005a022c70b80091c1e03c423285f900821b0c35686ab0e1a1c1403586231c1a03d4c2387b9103e40bcbfb8f031c3a3864297852d1c96026470384f709fa078c1f78e092cb248ccc56825a80d7385c2428e1507ee01ac70984650bf2181c71084d9089a20640048e0f01a201f47044061808a119404580090d861c3438286c1007e018474f8eb701f601ec3b387d907de397494a80ba80c3011407b848500c23ae207bc03f00ca00b4045804501e211942fc8009092a03dc75a8e9d01f601ec3af9289308e39fc3038ec309b2054c72d40f787ee03dc01f84650bf20024082875f102a4a24226809309b239e43038ea4820b119400492ef1cad03de1fb803f08ca17e435587050d8203ec03d875f102a4a2481797f7089a113c26c852f0a5a392c27e9233012603dc30387311506306207bc0090d5a1aac38687050c4639f47418e871c8602640f1965907de39541ea8bc281e311942fc80091d9e386c7508ec5090a00fc07d8ebf00f60fdc3af88152512113426c8ed10c0e3a14049c2032b29011604580410d861b0400c8093008a18dc76740458032010400486c3016a383c7098e17058601ac2338e15086a12fc26484b51c32380c268804501ee0a2c3d780d18396382205ac01900121b0c38686c10e1611b42358ebd1d3e10d426482bb1c4a0a2c0d440939c1639b42358e708117010404586c30d8211ec31b408b9c3e3b3c03980251cea00fc0048ea301f6119403d87650f5213dc73a803f0012)) (q (ReplayFast.packedGroup 6 0xe7477b805b034a05fc0d5925b0b1a15dc35c8639035219ac0dc839d1dee06ac92d858d004e0a8c29c81b683731b3496791c0836f097432a87070b7106ae366889d113e22943f887eb1016593c14641a986160e7477b86cd0e322cdc7bc889d10c2469202dc323022204ec013817900b60e741e5839d0cd6581c2c694012e81069636692cf25a5016e191838b0046064caa881a50b3a016cbf241a587160fea0bcc02702760c8c08886cd034a238c1069551077605e47c78806834b0c8c08881a5035204ec9cf41a98d9a06aa0d2c13b1a72161469582070956350c48c8d99095200920d0c6c72c29065e96e888723960054448418da60251cc15a8d5c82bb089403a414792f20d0ca608b1905ae4d4208ec419003104160138039b10200e2068c979020900e601c80d1016a42f4a60897909fa13d4082c25f06b5034601c82f5071e041c15581bf12f2063456040b58ac2011a01cc38f0072041405a82ab257902d685e8105071e034401c814706a600a405380b5023a2b549354105871e607c01c8147003203443a1815d217a0c9c082863700da0e840798c0b17c220a4823415d80720aac0984147a9820aac083403981a21f540688743071e5fcc2e28197008e057c6bf94cb2766607c00c84350b6200a40a3803902ba0a0c0ce83d303420d4c37c81a507ce42f20d2c2e307a60f7c8d381cb1fce3eec7b141a1a1ea35248c589c92cd5065e068838f0e86057403684352fe61714c0f80f30c6e360c0af8fba8313064c138820d30ea55e456183aa830719bc1f8417985de064c1c583d7072a1cac6794177871253ac9be4173816e009a0b8c02917c505b658393830b920452038c70f00e105a613398a482cf0304079400ba5ae487c110800a801300241b9415d80123b920adc0090671055e0048d9082ab00245ec41538012535a0a6c0092a0d0506004939682630024bbd412f80124c7a095c009148d04a60048f76823f00243da411d80120a5208dc009271d045e00491ea822b002408e410b801251a2084c00913a5041e0049218820b00249d740fd80121c4207dc0090d7d03de4fa8afd026e2b4207ac19704f503c61ad87b081ab3cf4875816d2125033618396a8812f5b7c5f4406ba5f22db2012c097004a01ac013800902225efc006409f82764b7424486ea812f04ec68086eb004a172409d800d00d6246413c8d010b2a19ac0138c950276221c8e5888f0eb21a74bd6802a80d700940358a650b9200342ca866b135d01ae0358671004a0064035850f004e0024006813b0aa6044433187b50b0e2adc0978aa080d70024012813b001a198c2878111171a2fc43668f8f0cde009c44f82ad0f6a2e82030cb8705262d42019c29316d10096019801900c21b9c1038435004a154c20e806a804b006401980cd25ba221c8e588890fe2215410380610276025c08880d5013e31f467586611f6a58c40f38221004a334a06ac6e7003200cc06692dd110e1f9c4449255040e10d4030835d0276025c01385a900ce06741ce80d5049645fc6ea96f10a0503561ce86c72bce54bc11594870eae2a24a3340cd8066081c030813b012e019c0888d8d0dde222444887f11016033467e8cbb305a58c463582210cc20e4410695b91a71033692a858519de29d4a3e8cae813f04ec63e8cfd2bda30ca04bc019006601845da841d0aa61b9c103843500d70d74a1440338276018400c979f00d6332c03080192f3e01ac641806100325e7c035813b01e222444058033012e5b8c1778c26812f018400c979f00d6327a019c06100325e7c0358c9f00c200cc00c979f027603c4448880b110e472c08896e3289a0a24835406b827603c444387e711124954088809700d61b1c066809f19ea547c5da40cd81e2224444391cb149a005452f409f827603c44449255297e51f466b858504f233b2035c13b00d5018600c809f019a0efc09d806100d7343c54a953b1bad018600483bf2f3e04ec078888924aa025c1c78061149a29ec51790050b0a04b453880270e864e5cade8a9300d62952030c3bf2f3e0efc09d80f11112495404b819d110e1f9c8e587f1004e16a406a8cf5060a4014030812d2b7a34c206ac6c702760efc078888924aa52fc09b947d0b0a335c67688e301a9025e4b180972a5e2bca078d475315d036e00485e081ab0efc80296150c4230dc68686a718c1033601380bb01a21d0c1c6809f019a4b74444925501b65cd4004812d2e020efc06a8d0c81b700240688743071a070c9d7806c81ab3ba4a4f40d180121d0c8f540cd8176027c004813b077e343c36697010dd622244bc838d29aa0b9c85e8395145a350c0c99579165a08e205dd721016f00248ed40b580125c0204fc3bf16f5025e65a952f19e9024e2ce81951e3d023e3a1802681171c2498781bf0289006e32e8117003502260798d691c4501f632e85c9290a52443db407b872a3c9a03ad2dd1122202c44391cb11121fc4ba194232522578497d970d03a60b2c07e84db189d00861cd8021284500fe03181cf111e1d6444487c9049a088401f4073877e073c44488551fe20274774403da5ba22243f88ff9007a4cf2035d2dd11121fc49788ef930710186369839f23ea08049698719061e0ca2028c38b28890136335867504c5012e20e8018809318ac36e97ae808b1bd41c4811504e2124c12b94eb26f5) (q (ReplayFast.packedGroup 6 0x18e4005800316d608f40108b8480070a0c31c839d1dee014c5be801b0006218402d92592399016e33581b900d5014e18282cf0342201c0c0403380a600cc33990a30276016cb46831717e1016e182805b16d22a6c09c81a080b70bbc18b972480a700cc0fd8aa2806700b4019804596de2e1c5da804514360092022c111027e088452d8f14806700b4088805b16a20bbc09d8b8d17321b1c03f8b9500660094110806080674fdc8ad402d8222002c3738b7b17fe2e4c031800b177600b4004873b032e3032018c1cf110e472c44787590062180c33a967d16a500c636481cf111e1d645b480332962305a005c045001600c41df8bb3008a00c403380531b3604ec330823f072218e4005828300e633bc36686eb1112221c44888550fe21f9c40581891a560a349fa95b880e700c46cd806700a604ec330823f03124b74448880b110e1f9c8e588890fe20114018806700a6366c1df800b19b65f74b03866b0b1a4d1c0398cd125f60b9c13f407380620efc022800b19b63bdc36380531b3618e4141828d173d0116018806700a6366c09d8661047e06242c2973f00620efc09d93ef00620efc5da80670276027c444888711221fc48e5880b07ae0b9c022805b19f9011603380531b36198436381e72bc247842c680e6806300c42c28073027601140298661047e01d40058b9e80eb014c00581892e4101ce01881cf11122154005813b008a01cc2ee852500a6177cb908391082e10842c2888f0eb2219492a88f500ea01ecb348d2880f7014c1c8819320aa0e54049407587220a0c6958db7137632bc1868193063a0e0c184826d117a471a039c5850016073c44492550d4e16fc6948587165256f409683b0808b014c022866100e6041c0134073806204ec0058be3006216140228053039e223c3ac88890fe249540058073160a0e441688d5700ea066412e8c99243e3be4a30407584424b5c64c407380a6073c448880b110e472c00595e125f65c342c682e70cd64d1c13f9720808b00c400580450b0a2f7c0e788890d8e221c8e588651bf252741b1878e808b002c09d8031008a16146db4045801604ec0e7888910aa00c492a956b30b6149490f8cae806304ec0058053006236ac0228d2500ea369c337970d2e4201cc5da407580ea19ac0d440758062002c09d8dab05a2369402980451a4a073c44487f1306a097403a93b9195501d6029803100160114692813b1b560e6c5da81052e41011609d8dab05a2369436381cf1116014c1c4830d03d2369c59a807b28b100c6018804500ea014c1c8813b032641541ca80831bc2024eb03858d0e565342041c30d00a60e440c9838304ba073c444886510aa55ac25b945680eb014c8068188808b002cba081cf111249543f8803100a604ec0138039176a01141c881af17e101160298031039e04ec0138039176a224440588872396223c3ac8cbb191a59a497d970d2bc20a245bf4031ae42002e029800b004e00c4103963104420c341c4900d008a073c44787590cce01d413682691ef60aec05880ab0c1e619c566823901e901d63338017804e047c0bb400b802e002c10381cf1112215420580192ada223c3ac813b2cd234e200bc00b040e073c44488650b7e014c018963104422154ab584130b82102c00c956d044a08ac20a87f124aa224425a813b004e02dc5da8075002e487cc2e810f2e862ce203ac083139d005e01385a9002e162c6118bf0801700c410381cf111201143f8925500a6143c0058baa808b00c410381cf1112014c2ed804504421f74209815b2ac602c411d404583b6014c543805303b601140ed8639006204ec2058019040e073c4448053050601d420e85870fba2adc55188d702ba2a8203acbb5174204ec0188207039e222492a805305064b5c1128bf1124601d2041cd2d11dd017690f8aa08063009c02e81d9040e014c2ed80310712024ca8c829b0ab6020a049c1db00a600c41c4805d03b2081cbf5815b0107454c0298667038e00741888517012612acbe1947b02aa09aca15954f03a646c432b403180ba076c0ec8207039e223c3ac80530bb6071401880b102b608ec041415b84de156a041c053039e223c3ac85db0106071401880b109560dac333811b038e183c1a780932f86619c0aa818d04d64a5ca15815b269900c62ed80530106070c0188f3b0572024a02ec1db03b2081c0e7888910aa014c33385db072202cc5438c530b76083ca53940300ba4c720edc17300a5076610381cf111221545bf956b08260e4c110886500a616fc2e0888f0eb204ecb34904883a71acc3708d06838f073c44787590387323c35c81c2812700740499350838b30f402941b7871e0502029c2a5077e073c44391cb1112219442a832302760f4c0db80530b7e3fc48d186c70cde591c3c7949d2dda16340ec8209092e1aa4285857480a706dc5b282a5077e073c444885500a6177c2dd85db03ae223c3ac81c3aece1652029cc3f036e0a941df813b23461b1c57c805316a62d3ca5f8b5a836f06dc33582a5077e073c4448a4310aa176c0eb81c30726177c2dd85948387176c15283bf03ae19ac0e78889148604ec8d182d10cde2df49748b7e836f0a941df81a992d2073a0d2c2eb073105e60ce839b25e2508cbc481af2bc24bec08791090e1216343ce85b90f8614e462a94b280b70c8c088863902f2) (ReplayFast.packedGroup 6 0x61e41c580ef00be0eac02886bd0d760c5418983810e560a742bd915104a502be08d8026815300ccaea802d12320e2c0c98c672a6e02942d185a50e4a1c8438f987707020dfc12e82690d7a0c0c35d80ef0af6029c24b95972f9207046978253025a022c110831f0b8656da052c1930716409cb89857701321ae4206866502fa377c9f485f480fb14542bd406f9eaa463c0889198809f16f46af402f9de2044481c401381ee03ca003c169025a001c01c8743071e06f40638d7f020642a40988013099649fc05c801d005e1be40af83a0805f03cc01781370065001e096838f037a35fc3a1800701b2040403783f3009e00a41a98164809f0e3c3a1812d1afe001c08083f306b600e4096838f037a1d0c6bf8007020201bc1f98131015202944bc8335065a15bc07d8191029a4f6c33440078b3204b41c781bd1afe001c027907124fe03cc06895ce809f0e3c6bf8743002602d41c7804f303e06f4838807c800f04b4027838f037a35fc1a1907124fe001c03ec6f90741001e01c8743071e0fbc17e812d037a077c9a5813b05b20b546bf8007009e0d0c83880f3276215a42b880af0d66196c06a86e300f903561c781bd03be03c2057c12d071e06f40ef83ef0ae2001c07880f306a21aec23f865b00fb01d401980d5026e01f2029c0530b0a00ba027c38f0e8602bc1f78d7f071e06f40989065009e03cc838816a815f35fc0818743288625e412f80af1ead004e1f980fd02020aac00941138ad2329437e400f80b619ac007867525d2022a00cc443003104462348018821f11ac00c410d88da0062083c555003103d6233801881db152400c40e78892006202fc38700bd038e520826081270e2c04940c783ba3eb2061c0ed252d02fe0398131004d02ee59b839b0d4a0d9a058d6b106f25272055c2291dc219acc19825d237a06c480a87ca80e701cc2c3802e813f1b74a0a86fa81270c540c740038006302a026c0030099024600181ee8117000c6084083800621ca03fc00315f501f60018c6880f7000c9af4075800637f2039c003156901b60018ca080d7000c60c406780063142032c00318e901860018d7880bb000c6f1405b8006333202cc0031759014e0018be0808b000c636403f800630a201ec00316cd00ce0018b808063000c5e0402f80062fba016c00318290086bb180ee802b000c689866f1a2d003e0018ae719990036331842b03f1002e32f83b6800b0194002400381860034851800b0006073c4449255001a008400788870dce00b45508aa9002a2aac55892d700b208842dd80c714a500b6016813b0016000c0e7800f111e1d6409c8bf12c862faa016c003039e222492a800d0042009490f85871741009602e8a9c8043003400181cf111e1d6409d8021156e0094b348ab2804b002c010800d153a00540018c3d034e024454d4021801a5c8401085870276000c0e7888f0eb22fc4b348bec8043002c09d8025000630f40d382210042002c00181cf111249541108091064204e45ad402580160e1c14c8015801a5c82005c00b2c9a003600181cf110e472c44487f124aa002c3738027001a2dec00a8bbb00c60e440148c0d0d8e06bc5d3820d20aa35bc604401580160034013813b071e1d0c01c8c0d03ae06dcb9a8c08801b009c00181cf11124954006838f0e8600e464a969d004a36540a7806c801b000c00a839112320034016830d03260e0c98781be805b00541c880270cca046c48c800d046608c41108a790006073c4449255001e00bc01680311bbe4f6c6c0841103765d0496b8b6f2e1a2e0a018d79b0722199408d89191f0606442da808b037900b648c800d046208cc307979b0722199408d86e70c6a00b46ef807d1f0500b637386352816299403e85750d1e06ec2d991ba802b000c007801480432dbc5c1813d169d00560138015001a008400682210006073c4449255005e00a401889968043064c00dc38b0d3248aa00ac13b0226000c0e78891101624c40138003039e222492a801b002a088404892d717562e6c5d7917d2d1500560018027039e006c4478759002a470c5e140158cc6000c0e788870dce1b1c00a8b9b25e22ed428e97850b76003c05f8d8a802b009c00181cf1122202c44391cb11121fc492a86e7002a0bbcb45803f1755006e0e788911016221c8e588890fe249545aa8b6916a600560bc92d68007000c00a801b0042009c1c7813b0dce1d0c3a84025827609145c14021803604ec00a8021004a2dac5c18b4f16da3e24862810d16fa2dfc32e803c804b008409d8685004a00b4b904025804a088418d92b70fca4b9c5cc402d82764fdc68881692c29008600586e70059006e001801b004e620405b80208037041400140158006002c00d8033033a00e400a8bfe8067006c00180bb004d00860058b248037000c00586e70036009c010802d805a2dea010c3871b2a5c8200dc003004e002c373801b004200b65c98be92a76038a010c743070e04ecb1e8c9500da088495b8b992e6a2e5a00dc00b16f63254b4e4015800604ec00a80392baa301c6738c02802b000cc408aac800700b40228033022200b432e800307222464aea800d0442009c08d85b51ad209749cf801516d61b945c240159dee18e495b8b6d00b606ac156400380062a7454f82cf113e04ec55b801525cd000e019802d02221b9c1ab813b0bee)))) (q (q (ReplayFast.packedGroup 6 0x5040008237016a011c37c8353007a017434881d5303e067c06d947d1f761f8402587592cd2302202ec003016a011c00086f906a6408c96f956f1e55016e0018001046e011c37c803d17b610d43ea8b59045244aa02cc003004e00042c385850afe04ec1a9803d0e82011438786630cba05c4079972117ae2e2c5ef86d7060a052433795bb2e8221d444e807c808b000ca2d8a8b026262540798033800600041a9803d15422a7c55b8033073e01fa002c66f00f900060118045028a40fc0018001091a011a000c003000a01140a28001008e4a2c81c80e706e100165f280452eb10006022989d000600147b88000800b000c002805925723dc4022803d028a016c0258587206e583454d81730869016e00180f3008a05141928387000a1d04bf094131ff9016600192b9008a5932002c007008a5c6c01e4001800601140238027000e16c40a29415000a0c8c02c802f000250ac0b34001800601140a28007008e50547788f8d294a000480880f90b6240f40e685a907a640246f5887f03fa3ff43d2876d014212d491697f302bd01669068076800b000c0238027282a01140a28007000a00bc94584df0db6055a002c02702760014a0c84352fe60f44c40905a800b000c0138045008e505405b8005266e0fa40f08166800b000c0228145000e22ec25f80470b6240f4bfc903909ae3e3480881cd282a3bc42d4935102c6507415e80c11bd60012026c229174d01160828003071e1d041f9804d008a506a026c0030336000c02682c6807b00f4b84405381ce40e201ec003008e428c1c7804514161594c0f804d0df20d4c0cf80db007a3eea026c003071e051ca2d40458336000a01fc03f0006198c76b97d700a23bfa01fc0031dae032201ec00316ea0e3c3a0804b023a2deca388b728067000c02386f90a720d4c5548a9f155a2a741828029156e2aac36981510a1a56ec3f4883b078214dc29a8aa1088216340718c20806304549c1402d80224e6c60940159e92460c087810d2302473c8bf400f9e9e46240889192800700cc0398003020a003a001c07b002a00b4007803d00b2014c05f80cd0cc6000a011c007004d00560078053011e06da007c07300a604ec011808b002a01b402d803f001e32fc59b4015811601ac011813b002a0c1c031805d0062019c04884ab2792418c022825d0cd61b4486595b480630174035865f004600c41cd82ef23aa0fc4402804d0fe2453a02ec0270b5201ac0318023060e022c09d84b5033a018402e806505de12ac9e4906304ba19aca7981b105f20f5c113869d039621d43e495bb107a0a3a031c0630117008c01980b315723e12035c023005a01ac0198919060e000c69d95d680d700b4011813b006201ac01e866f0175008e02c8015802a008a01bc5c9236a12ac061865904de022c04c97e90a2a00da04cc19526a1024e2e491b52ed21f6c25592bb0cb20974137946102fe022e9ca857b0a2e00da041c5bf0d364f1c43a84b728c901fe12e8218805f00bc81b407d8e321a7c1ca824280f7008c00a805280bf0bbc40587cf00bd01d606b818b2ac9017eb6691bc802b005432f969c80a31fb400640438716060c1ca96ca806b0bbc1c1837f04ba0e54b1d4023832600d402180d301ba037c070802302624f0a021c38b01fa00d4021813100a204949ca805f0a2e1cac01b405f8716017c9ca8125002a15dc2bd85b3095606fc0de872b01fe02e46f680372de20464097815880bf1ae435d95770af50146021838b00a2409c2bd86bd06fe0e542c68131006a005403d808280a3010c0288131071600d400a80750aee49040df872b00fa0e0c02f90fb01b2129c05c407d87163fec91d84a7192e414a03ac0151b9d01461c580150b3215dc81386bd095e128c1c18ffb037d010e01a80152d3a010c25790270af613bc8424043802a5a749ca838b024a1cac6f690fb006e0e0cb8996791e7100d61c580ae802b04ec00a40218716064c1c0401583260e2c0df80150072008c1c580ad014e010c2cc80350b3a008201ac0150072008c05680430b32029c1c581e5006a0ee403e932480875c4c2bb851502f900d624b80150072008c028900b00060e2c39185992cea3ea40f2802d2b2e0ee420780ef0b7e526c17086b70c4601d49e34015a01601440018043005a16fc0c9807f01262cbc4ba80a5072a00d4813857b0b1a142c35e8857243a09749058033060a005201ac0a5072a064c04981212af22cbc021802d00fe125c04c9597267e19ec1d5808b095a139c01a97130d6a1ae40be95a70c4502960498043005a064c03f838b30ee0dfc35e857b0aee00d424b858d2c2e022a049c19307161d140858093014a0e02049c043032601fc1c58093014b0a840df4093872a00b40c9838b07061af435b86bb061a15ec2bb84972b2e017c834867b05c2188c045404383260e2c1388b2100120e0404c84af06561d1201ac1212af20e2c0218b2f0af615dcacb933f2cea139c01a85d12c3610da03fc07f025205cc3a2405f87160e0c1c081e506010146054805100465754016838b03260294a9b858d0e8a16742cc872b037e029c077826901260e0c1c0817d0d7a1adc7d482e10af6125c093808b2c2e01aa028c0a9071600e40c980a5165e54dcc3c805109ce15ec35e85150a2e0dfc6ef817d07c602b41f34051814a00e40c981212af2) (q (ReplayFast.packedGroup 6 0x45945bf988f0b9e12ac16f4021801e02dc02580f30a7204dc2938833106e21343f2948e803f003c07980b701662f945fa8b77026e012c2c2960d17ae045c5ae4015807a5d64007800102d2051405b80fd002a407401e80b30a721434b26804b0b0a161c2938aa70d2220dc02087e50049007600080ad010e021406c80d7003e007412a815f22aa02341a3400180f2000200cccf7026e3212000c027000203ca00ac49f0c7a028c9d9802e8003003c00a8145000200847fe80b7016603dc014801900ae00e4032903700962e4a032c00f016e00a40598435276a40740ea80410201015e0a88037073a0ed200cc021001e000405b80b3022600540a28029206a006406495a8804300540b44019802a0302000c01502d2003ca0a800f002a051400090350052404405b80e308c240e47fe802f1de2573c07c8a0b14d616c47c6903d294a14cc01b8bf71496088c00c80688003003c9458029001e00540008145016e3ff40108ef1207200bc2d88f8d207a573c8088fb30a66135c5058a6b006e292c04a8222804350540074001940e05bc1ce80e1000204d40504015801e505400a800f01e600a401185b11c463d4404487150272379c813802109c6191499d40158052022c09c80e3001e02dc0c98070801f003c01380b3017203ec248805702b1003e013813f0172003c12397e702b1003e0078073021e0054032808101ce02f65b182ef00d90206007813080cb02048b44015801e01cc0879811002a04c48b34015821e60448ca91930166019435a813f0a560504850400f827e005400780eb02c5003e05e8015295e003c08780f501a25f9c0b0816325be048c074959f0d2e03cc8ce91b3020255ea05ed37f002b0564007c00f0922051a007c10f001e009c05980b900ca18c435986650179003e08781473022003c06880270c62298405985e70522005407f811f01be0474020810c802b043cc08800f004e02cc0a386312f363e342f68a6101a20aec1c4808b0029043607a80d1002204048c2400f821a003a087c0ab0266019207ac0d10045020607a810f22ca020479f41478172009a0a0d4af0aed0236186808c821b05047a6810d230d050607a810f1e9504fe07d8026826702cc013412f827e05040978132828702cc2dc412f822204ba0a0c0f5021a3d0a09fcf4122de043c8b840158202005209ecbdb04522d62018c8290bce00c2000c0010295027e000937c8007027c00140498092000a044c001011104e60a18002826705d4001413180023592097c1b30005049e000968c824b00041cb4121852e000a08fc0010369032e00080ca823b0004b74411b8b9a000a08cc0011b7504560008454820b00047e541038002311a080c0011ad103fe00092fe81fb328c00140fb9aa2000a07bccdf000503c60008a8681df0004bf540ed80026022071c0011ba90386000884481bf000496040dd80024d9a06dc0012c39035600093ee81a75f6400140d1a3fe000a066d7af0005032600096f0818f5b5c00140c38002526a05fcff7000502eea2d800281731c0c00140b78ac2000a05ac6f7000502ce39f8002815f1bcc00140ad8dba000a055c6db000502a60008b86814f00045dd40a58002245a050c001176902660008bb281230004551408f80022afa046c0010799022e00083c880ff00045df407d8c4a000a03dc629000501de0008c7880e7000417d406d80022ef2035c62b0005019e37c800280cb1bfc001406380022d52030c0011735017600186dd0309016ea1d800280b3000c39f8051807a011c43a8a4316b600245f6866f013a020c5ea4047800200f435096692d1a00245f640458002000c39f8bb5008a30cc58a91c2808b00e40048cf90cde00e404e808319d500fe0008354807b00145544039800a2bba01bc001176d00ce0008b6e80574e0c41480030de2179c08a402397e2001c2bf8c06800f4e7c00080030e7e2e0c019802301e62fc409b8007182e161c55b8129022e2ebc5b4802b030e487c11087e12fae216433f8c12800f00040018b8301e6001c5f88137004613dc39f8141006e00ac17d80510b0e2adc25581292cae41f437c86f1019e05b4816400780061cfc019802304ea001c2e48aff0b7100de00180230e7e00cc4a0943b008200da003c0030e7e008c13a8c1309ee03cc347939b18262ff4c0880ed000d008e5c18023181900ce0008b831786199c32f866316d2072460b8c0d035a5abc55b8129175d008e5f89725004e000c39f8129022e00045d783071786468c18d87e1109a2da4b5494a1182e304c32f80aa800f039c8db400596ea051407980272e4200040018133176a07b4014873f17e249a45d0804105f65a348074001804e000c00080470df2001c05a803f000a10d40118039028a1f548264023806600160798003007e008c003800100520d4c01e874117e22e345f286d32a5e1f843ed97210eb2472c3f38c9507822fb40029740807f000c05a8007008e000401485a900460d4c01e85390e820164a38803f0cc60e1c02280f328262fc45c68beb174205ec33a81a30119016605b8033846e001c011803d01e62d6c5f4822900b9008e0118003004e04ec2bf858701e60164a2d8a8b0262625401940598006009c02c957500725c8202cc059004e04ec11b805b0392017202dc0030b0a009c05a805900b61c3c2c380030e82) (ReplayFast.packedGroup 6 0x4ec0038585004e0014039800300a6013c0098033003e2dcc50584f70b72091c083859d04ee5afc88e4013800e16140138023000a000c00980a9013203cc09b8321002a002e3f087db0eb2472c0528053009e16e42c6859d2cd21a6c9d0935100fe19ac03682510015004e00385850b0e009c011800500e6000c029804f00260bbc9d5812500d203745a992d70fb616e48e5858d00331c6c3688b5c8027013c00983210a42149488e935922e1004e3f087590d41001e01180050006014c050803d171a049c5ad8b7529562e841c5830d00be21f40234005804e00a4003800300a6004c00d801900560e240208153000a009c01480070b0a2fa40448bec800b2e2c5ed8bdf17ae0c34002402bae822e842c3808080372dd42c3801a8033009c014800700a600dc96b87db23961f843ac884d00a6013c1cd86e504ba16e42c6871d0e3659a433586a30da2312cc1a85df1bd1004e0138029000e000c029807d0cca016c085803d0b0e2a740488aa11562312c33a924a8007000c07940058da200ea001c0050276000c09b80210026009c00c803f024e01140508b5b00560c3409c865d008500ae0508ba120de0c1c1b394ab03a22fb200cc0270166004c0028003026e00f4bcd80588027001400181370055004601197110065000e01380210166000c019808500220e6c1ca8005025a3bec8388057003200fcad0801280335e445b6401180e2009c09d800500222ddc01c8c1b190e01dc0b78c7d18fe0bbcae085850cd619d43378c7b00322dfc06280ab2b1500e6002803f0276008c3688038807f00745134039815a02cc5ba8033003e1614ae08b730cd619d43378b7d007e2dfa008cb75000a5d1c059811702d10016008800516ea16145b9802716ea02cc08b83dc80372a742c2811716e50046008801b004d0046008800500e62d3c5ba8b7b0196012c8ba88292065004601080050066017401380b3000a04ec00f8023169e2dd45bb801d0b0a2dcc008963d16fe026c5b6401b80ce0332002c0270166001400d80378142161401ac587005f026408b80908037009c01080ad019a001405080370a821434017801b003a161c047402f8142036c08182a8803700140508585004e008405680cd006e150428680b3010a004404c963d0cc601fc03180610cde487c56f87e30b7620d49fc85ee8023595c32e8ca70b925242002c027000a021401c802f00ea02b404580cd0b0a04945eb8b590da201bcba0813907160c340c980112f2600d400d8065072a08a4ae08bdb0cea19bc32e8121181d01d60178039000a0214038813b00ea01bc2c28c3080eb2bb42c28cd1032604e41c580752d36030a017c02f011700e4002801d075100be01c80b3000a02140178021015a0334083806900de04ec4898ba30da2022c18e83212bba1a9c1108ba71dbe198c78685172e260644afd8bab0b1a15ec01684972acd022e5d1850d019a0bbc09d87e10fc61d6441a85270826012c5d386631fae02fc016869e805f00e40598005010a04ec5ae89070a1a1b440348b5301ba00bc183921f043207ac0fa95bb0fb6201444e9785034a527438c820b0cee313a034c12b2d3900e60598039022e00e4002806900ce0334043c5410a1a034c2c2805b17b625345ef8527283e55aa034d753000900e60598005010a008405680cd2e42161c0a280411e0e2a841cd8068800b0214002803916b62e84037d29f23a900e6013808500de009c01e8391017500160138071010a00e4002806f027200f2037c66500b301645f4404380862fb2002c30d015a049c022800502720e2c32e806f072a0f5c402880324aa21948e5831d0d4e1a940588bec800b00740024045824e2fa4b6f8104807304ec67880390da2021c09c808b19f219740228cf48117022c61982ef00720e2c02181932d35022e01c80b30082016c0698ceb19ea33e4044c66f0105021e06a8cd30432487c12e87db24aa472c4028719293a46a48ea866b19f233dcc1a8c32810b04ec0114081822e2a8200bc66104e2005a03cc51d0a360fe418e407186460082000c12f000101be072800080d307c4000406782320002032d4cf0001015e197800080a702d40004051815e0002027c067000101261998000800b0014562402f80c6008c079802f169d00fe095958a805f2d4c18c8b5a805704ec5f84021807e000200fc2ef169d00760008145007e05a400e80f3004e00f42c38a9d003e031c0248ab1009e2aba00fc001050601cc177803d020e40c40339032803b02842c38090802b031c024806d01b629cc053401180020e0c1c0832d007d000609d8000801f0c340958a848003000401380fd001e02dc0798023002a0074318801102d2016c0398021026e2fac0508b5b024e19d400f402196fa00cc5a7867505de007ead194f480230004013800f016e008c00a801d01fa18c4079801f004200ac9de94cb10be033c22f868f002201ba010c073001e02dc816928b017a014c098401f8002009c07e800f016e02cc332979b028a4a2c01785ed0bce16c41488f8d021246cc66380c0802b03cc05980f7002a007c5f48b7b026e008408b97a68043000407e800f016e01cc08a902d2ade00aca658f3f22ca04449d99166803f02cc00f805116e9007e05980f7002a007c00780b70a1a012c01080330b0a2dcc08b812900e62d3c5b682ef04ca))) (q (ReplayFast.packedGroup 4 0x6200ac06b002e0054b6f401797d200562bf84f727b1004e00480050006004c0358097000a161409e4013801201cc010813b004603cc0028221000601440278013026e041c2c2972101322d64092822900de40c45ed974100624ef418681930716033cb14401380e604ec0798003009e028401e812716b64d84b5382471e0a0e5407680572f25002609d8023000a088400180530012004c00a803d072213fca0c805901a6199408d810b0502027a00ac0f3026e009c2c29721010e2f5a009c009000a088407780210276008c079800300a6013c25a8667002601f448c803d02d20514083801500da00bc33a90590d1e005c0498060802b00840048013123200f400f8002802712d40048021000a088400180530026007c01e8be901e2005200fc13b004603cc029804f026e041c0208f070056045c1cd8145208a01240b54013806a0282004c0210276000c03d806b001200b42058012802b04ec011803d013a2fb2009c13b0046004c02997750d9e161404c8bdb17be5c841c881f700560c340c9979307060e5461d401397aa2fa40418bec8013004c001805300125c82009c0050442008400b800300d601ec09d802301e603c401e81690026161c5588aa1004a1b3c2de83070fb601e43544013814e2e9c9348aae800f01345a9400580e2) (q (ReplayFast.packedGroup 3 0x4a400896a68003000c029813b00460024009800700fa0004050803d16b62facb1e86cf0cea2cdc5d0400181e6000c002813b0012004c00a8107026e0884003800d00fa01cc01180530b0e3c1c22f8001017a002c54d963d01ba01545a9400b804204ec0118003000e01f40048073000a004c00a80f3026e041c78380270442003422f800100a60074b1e82ef00c2002c90f400180a2013c81880310001001e0018005004204ec0048013002a01cc01180f300a6013c06d801717d204545b08137020e40c400e806f277a003c00340178046014c02782292dbe012c09b857f0b0e55849ec8691113e050c094858d01ba) (ReplayFast.packedGroup 1 0x6014c000800500362d3a002c001000604ec5ba803300a6161c2c28a9d16e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37717 : (runProg 6 (evenMask 217) (s37717,get4 s37717 0) p37717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h80 h84 h90 h104 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7046,(R u1 Z4 1)⟩,⟨Z811,(R Z4746 u76 76),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2643,Z5871,Z2643,Z2643⟩⟩,⟨⟨(R Z189 u76 76),Z3835,Z7211,(R Z189 u76 76)⟩,⟨Z1075,(R (R Z4866 u76 76) u106 106),Z1075,Z1075⟩,⟨Z1854,(R Z5320 u90 90),Z1854,Z1854⟩,⟨Z2862,Z6422,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z363 71),Z4108,(R (R Z7459 u52 52) u80 80),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4978,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u104 Z2078 104),(R Z5480 u107 107),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3121,Z6750,Z3121,Z3121⟩⟩,⟨⟨Z602,Z4371,(R Z7734 u28 28),Z602⟩,⟨(R Z1497 u125 125),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5657,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3413,Z6893,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3656,Z7092,(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z4764 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨Z1732,(R Z5196 u90 90),Z1732,Z1732⟩,⟨Z2664,Z6026,Z2664,Z2664⟩⟩,⟨⟨Z269,Z3884,(R Z7250 u28 28),Z269⟩,⟨Z1112,(R (R Z4907 u20 20) u84 84),Z1112,Z1112⟩,⟨(R Z1897 u45 45),(R Z5350 u90 90),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z6518,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4147 u20 20) u84 84),(R Z7522 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5002 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2149 46),(R Z5522 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3245,(R Z6786 u80 80),Z3245,Z3245⟩⟩,⟨⟨Z654,Z4463,(R Z7765 u28 28),Z654⟩,⟨Z1574,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1574,Z1574⟩,⟨Z2437,(R Z5710 u106 106),Z2437,Z2437⟩,⟨Z3458,(R Z6915 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R Z7136 u28 28),(R u1 Z39 1)⟩,⟨Z935,(R (R Z4793 u76 76) u90 90),Z935,Z935⟩,⟨Z1765,Z5228,Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),Z6178,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3999 u76 76),(R Z7288 u52 52),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4925,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1953 104),(R (R Z5389 u90 90) u107 107),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6622 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4188 u20 20) u84 84),Z7605,(R (R Z487 u76 76) u90 90)⟩,⟨Z1384,Z5040,Z1384,Z1384⟩,⟨Z2246,Z5571,Z2246,Z2246⟩,⟨(R u126 Z3303 126),Z6831,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4555 u106 106) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1595,(R (R Z5125 u20 20) u84 84),Z1595,Z1595⟩,⟨(R u57 Z2515 57),(R (R Z5757 u106 106) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,(R Z6961 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R Z7178 u28 28),(R u65 Z71 65)⟩,⟨Z1044,(R Z4836 u76 76),Z1044,Z1044⟩,⟨(R Z1816 u107 107),Z5267,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2807 126),(R (R Z6342 u52 52) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4060 u90 90),(R Z7407 u80 80),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z4947 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5441,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3057 121),(R Z6721 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4271 u90 90),Z7669,(R (R Z543 u76 76) u107 107)⟩,⟨Z1447,(R (R Z5067 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2285,(R Z5610 u106 106),Z2285,Z2285⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1639,(R (R Z5146 u20 20) u84 84),Z1639,Z1639⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5785 u106 106),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,Z7002,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7058 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z828 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R (R Z5179 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R Z5970 u80 80),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3859,Z7219,Z194⟩,⟨Z1082,(R (R Z4871 u76 76) u107 107),Z1082,Z1082⟩,⟨Z1858,(R Z5327 u90 90),Z1858,Z1858⟩,⟨Z2866,(R Z6442 u52 52),Z2866,Z2866⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4124 u20 20) u84 84),(R Z7470 u80 80),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1245 57),Z4984,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5493,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z3203 126),Z6756,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z626,(R Z4383 u106 106),(R Z7744 u28 28),Z626⟩,⟨(R u126 Z1535 126),(R (R Z5090 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5668 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3424,Z6898,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,Z7103,(R u65 Z27 65)⟩,⟨Z882,(R Z4772 u76 76),Z882,Z882⟩,⟨Z1741,(R Z5206 u90 90),Z1741,Z1741⟩,⟨Z2700,Z6102,Z2700,Z2700⟩⟩,⟨⟨Z288,Z3898,(R Z7256 u28 28),Z288⟩,⟨Z1116,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1116,Z1116⟩,⟨Z1903,(R Z5357 u90 90),Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6542 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R Z7529 u28 28) u52 52),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z5008,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,Z5538,Z2194,Z2194⟩,⟨Z3255,Z6802,Z3255,Z3255⟩⟩,⟨⟨Z663,Z4506,Z7778,Z663⟩,⟨Z1581,(R (R Z5110 u20 20) u84 84),Z1581,Z1581⟩,⟨Z2454,(R Z5715 u106 106),Z2454,Z2454⟩,⟨Z3472,(R Z6922 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,Z7148,(R u1 Z43 1)⟩,⟨Z943,(R (R Z4803 u76 76) u106 106),Z943,Z943⟩,⟨Z1773,Z5235,Z1773,Z1773⟩,⟨Z2755,Z6202,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4011 u76 76) u106 106),(R Z7299 u80 80),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z4932,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1963 104),(R Z5402 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3020 57),(R Z6646 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4211,(R Z7616 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨Z1389,Z5050,Z1389,Z1389⟩,⟨Z2251,(R Z5588 u106 106),Z2251,Z2251⟩,⟨Z3318,(R Z6839 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),(R Z4576 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1601,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1601,Z1601⟩,⟨(R u121 Z2538 121),(R Z5769 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,Z6976,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R Z7188 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z4847 u76 76),Z1051,Z1051⟩,⟨Z1822,(R Z5275 u106 106),Z1822,Z1822⟩,⟨(R Z2821 u120 120),Z6366,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4068,(R Z7428 u80 80),(R u71 Z330 71)⟩,⟨Z1184,Z4953,Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z5452,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6731,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4278 u90 90) u107 107),(R Z7693 u28 28),Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5072 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5615 u106 106),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3359,(R Z6879 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z761,Z4691,Z761,Z761⟩,⟨(R Z1653 u80 80),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2598,(R Z5803 u107 107),Z2598,Z2598⟩,⟨Z3574,Z7018,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R (R Z7072 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5185 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2655,(R Z5990 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,Z7234,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4889 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1863 104),(R Z5335 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2873 u120 120),Z6466,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4135 u20 20) u84 84),(R Z7491 u28 28),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),Z4991,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5502,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6761,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4407,(R Z7748 u28 28),(R u109 Z632 109)⟩,⟨(R u126 Z1546 126),(R (R Z5095 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u45 45),(R Z5676 u107 107),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3430,Z6904,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7124,(R u65 Z31 65)⟩,⟨Z897,(R Z4780 u76 76),Z897,Z897⟩,⟨Z1754,Z5211,Z1754,Z1754⟩,⟨(R (R Z2715 u84 84) u120 120),Z6126,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z292,(R (R (R Z3978 u20 20) u76 76) u84 84),Z7265,Z292⟩,⟨Z1123,(R (R Z4916 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u109 Z1914 109),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z2953 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z446,(R (R Z4162 u20 20) u84 84),(R Z7588 u28 28),Z446⟩,⟨Z1372,(R Z5015 u106 106),Z1372,Z1372⟩,⟨Z2200,(R Z5545 u106 106),Z2200,Z2200⟩,⟨(R Z3259 u125 125),Z6811,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4519 u107 107),(R Z7801 u52 52),(R Z673 u30 30)⟩,⟨Z1585,(R (R Z5115 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u104 Z2485 104),Z5737,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3500,Z6931,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7155,(R u65 Z63 65)⟩,⟨Z961,(R (R Z4816 u76 76) u106 106),Z961,Z961⟩,⟨Z1790,Z5245,Z1790,Z1790⟩,⟨Z2764,(R Z6286 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),(R Z4030 u76 76),Z7337,(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z4938 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5420,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z6698,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z503,Z4239,Z7639,Z503⟩,⟨Z1393,(R (R Z5058 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2255,(R Z5598 u106 106),Z2255,Z2255⟩,⟨Z3325,(R Z6845 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),(R Z4587 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1605,(R (R Z5136 u20 20) u84 84),Z1605,Z1605⟩,⟨(R u121 Z2547 121),(R Z5774 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z6984,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R Z7193 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R Z4853 u76 76),Z1058,Z1058⟩,⟨(R (R Z1844 u40 40) u52 52),Z5297,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u56 Z2828 56),Z6386,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z334,(R Z4082 u106 106),(R Z7440 u80 80),Z334⟩,⟨(R u56 Z1202 56),Z4959,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u104 Z2057 104),(R (R Z5464 u106 106) u107 107),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3105,(R Z6738 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z555,(R Z4307 u90 90),Z7708,Z555⟩,⟨Z1475,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1475,Z1475⟩,⟨(R u109 Z2336 109),Z5632,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨Z773,(R Z4734 u76 76),Z773,Z773⟩,⟨(R Z1657 u80 80),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2608,Z5839,Z2608,Z2608⟩,⟨Z3591,Z7037,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7079 u80 80),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R (R Z5192 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2660,Z6006,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,Z7241,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z4897 u76 76),Z1106,Z1106⟩,⟨Z1874,(R Z5341 u90 90),Z1874,Z1874⟩,⟨Z2877,Z6490,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4142 u20 20) u84 84),(R Z7512 u28 28),(R u65 Z415 65)⟩,⟨Z1296,Z4996,Z1296,Z1296⟩,⟨Z2140,Z5510,Z2140,Z2140⟩,⟨(R (R Z3233 u61 61) u64 64),Z6772,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4427,(R Z7753 u28 28),(R u109 Z644 109)⟩,⟨Z1555,(R (R Z5101 u20 20) u84 84),Z1555,Z1555⟩,⟨(R u109 Z2429 109),Z5696,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3445,Z6910,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7130 u28 28),Z35⟩,⟨(R Z913 u84 84),(R (R Z4787 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1761,Z5221,Z1761,Z1761⟩,⟨Z2719,Z6154,Z2719,Z2719⟩⟩,⟨⟨Z296,(R (R Z3986 u76 76) u90 90),Z7272,Z296⟩,⟨Z1127,(R Z4921 u90 90),Z1127,Z1127⟩,⟨Z1931,(R (R Z5380 u90 90) u106 106),Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z6594 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R (R Z4175 u20 20) u84 84),(R Z7593 u28 28),Z459⟩,⟨Z1376,(R Z5020 u106 106),Z1376,Z1376⟩,⟨Z2242,(R Z5550 u106 106),Z2242,Z2242⟩,⟨(R u126 Z3291 126),Z6825,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z695,Z4547,(R Z7832 u52 52),Z695⟩,⟨Z1590,(R (R Z5120 u20 20) u84 84),Z1590,Z1590⟩,⟨(R (R Z2503 u80 80) u110 110),Z5752,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3506,(R Z6940 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,Z7169,(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R Z4828 u76 76) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1797,Z5252,Z1797,Z1797⟩,⟨(R Z2770 u125 125),(R (R Z6310 u28 28) u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4051 u20 20) u84 84),(R Z7355 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z4942 u90 90) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z5429,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z6714,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z519,(R Z4255 u90 90),(R Z7648 u28 28),Z519⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5062 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2259,Z5604,Z2259,Z2259⟩,⟨Z3335,Z6852,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),(R Z4614 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5141 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z5779 u106 106),Z2556,Z2556⟩,⟨Z3550,(R Z6993 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3829,(R Z7199 u80 80),Z163⟩,⟨Z1070,(R (R Z4861 u76 76) u106 106),Z1070,Z1070⟩,⟨(R u104 Z1849 104),(R Z5314 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u56 Z2834 56),Z6406,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4088 u107 107),(R (R Z7449 u28 28) u80 80),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z4966,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2069 104),(R Z5469 u106 106),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3117,Z6745,Z3117,Z3117⟩⟩,⟨⟨Z564,(R Z4332 u106 106),(R Z7716 u52 52),Z564⟩,⟨Z1485,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1485,Z1485⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5652,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩,⟨⟨Z779,(R Z4739 u76 76),Z779,Z779⟩,⟨(R u1 Z1666 1),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z5849,Z2613,Z2613⟩,⟨Z3606,Z7041,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7049,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4747 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5174 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z5954,Z2644,Z2644⟩⟩,⟨⟨(R Z190 u84 84),Z3837,Z7212,(R Z190 u84 84)⟩,⟨Z1076,(R (R Z4867 u76 76) u106 106),Z1076,Z1076⟩,⟨(R u104 Z1855 104),(R Z5321 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2863,Z6426,Z2863,Z2863⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4115,(R Z7461 u80 80),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,Z4979,Z1235,Z1235⟩,⟨(R (R u104 Z2079 104) u120 120),Z5488,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3123,Z6751,Z3123,Z3123⟩⟩,⟨⟨Z620,Z4374,(R Z7737 u28 28),Z620⟩,⟨(R Z1498 u125 125),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5661,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3415,Z6894,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7093 u52 52),(R u65 Z24 65)⟩,⟨Z869,(R (R (R Z4766 u20 20) u76 76) u84 84),Z869,Z869⟩,⟨Z1734,(R Z5197 u90 90),Z1734,Z1734⟩,⟨Z2665,Z6030,Z2665,Z2665⟩⟩,⟨⟨Z270,Z3885,(R Z7253 u28 28),Z270⟩,⟨Z1113,(R (R Z4908 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u109 Z1899 109),(R Z5351 u90 90),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2939 57),(R Z6526 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4149 u20 20) u84 84) u106 106),(R Z7523 u28 28),(R u65 Z427 65)⟩,⟨Z1341,Z5005,Z1341,Z1341⟩,⟨Z2151,(R Z5523 u107 107),Z2151,Z2151⟩,⟨Z3246,(R Z6789 u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u46 Z656 46),Z4471,(R (R Z7768 u28 28) u52 52),(R u46 Z656 46)⟩,⟨Z1578,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1578,Z1578⟩,⟨(R u109 Z2441 109),(R Z5711 u106 106),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3469,Z6916,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7138,(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z4794 u76 76) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1768,Z5231,Z1768,Z1768⟩,⟨(R (R Z2744 u54 54) u61 61),Z6182,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4002 u76 76),Z7289,(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z4926,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1954 104),(R Z5397 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6626,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4191 u90 90),Z7608,(R (R Z488 u76 76) u106 106)⟩,⟨Z1385,Z5042,Z1385,Z1385⟩,⟨Z2248,Z5576,Z2248,Z2248⟩,⟨(R u126 Z3306 126),Z6832,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4556 u106 106) u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1597,(R (R Z5126 u20 20) u84 84),Z1597,Z1597⟩,⟨(R u57 Z2518 57),(R (R Z5759 u106 106) u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z6968,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3801,Z7180,Z88⟩,⟨Z1046,(R (R Z4839 u76 76) u106 106),Z1046,Z1046⟩,⟨(R Z1817 u107 107),(R (R Z5268 u106 106) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),Z6350,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4061,(R (R Z7409 u52 52) u80 80),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z4950 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5442,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3059 121),Z6724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4274 u90 90) u106 106),Z7674,(R (R Z544 u76 76) u107 107)⟩,⟨Z1458,(R (R Z5068 u20 20) u84 84),Z1458,Z1458⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5611 u106 106),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3353,Z6866,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),Z4671,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,(R (R Z5147 u20 20) u84 84),Z1641,Z1641⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5788 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3569,Z7003,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7060,(R u1 Z12 1)⟩,⟨(R u1 Z830 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z5974,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,Z7220,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R Z4874 u76 76) u107 107),Z1088,Z1088⟩,⟨Z1860,(R Z5329 u90 90),Z1860,Z1860⟩,⟨Z2868,Z6446,Z2868,Z2868⟩⟩,⟨⟨Z387,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7472 u52 52) u80 80),Z387⟩,⟨(R u57 Z1248 57),Z4985,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5494,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6757,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z628,(R Z4384 u106 106),(R Z7745 u28 28),Z628⟩,⟨(R u126 Z1536 126),(R (R Z5091 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 (R Z2370 u45 45) 46),(R Z5670 u106 106),(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3425,(R Z6899 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,Z7112,(R u65 Z28 65)⟩,⟨Z884,(R (R Z4774 u76 76) u106 106),Z884,Z884⟩,⟨Z1744,(R Z5207 u90 90),Z1744,Z1744⟩,⟨Z2706,(R Z6110 u80 80),Z2706,Z2706⟩⟩,⟨⟨Z289,(R Z3974 u76 76),Z7258,Z289⟩,⟨Z1118,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R (R Z5363 u90 90) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u121 Z2949 121),(R Z6546 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7544 u52 52),Z436⟩,⟨(R Z1365 u28 28),Z5010,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z5541,Z2196,Z2196⟩,⟨Z3256,(R Z6804 u52 52),Z3256,Z3256⟩⟩,⟨⟨(R u46 Z665 46),Z4510,(R Z7780 u52 52),(R u46 Z665 46)⟩,⟨Z1582,(R (R Z5111 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u46 Z2458 46),(R Z5716 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3489,Z6924,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,Z7149,(R u1 Z44 1)⟩,⟨Z954,(R (R Z4804 u76 76) u107 107),Z954,Z954⟩,⟨Z1787,(R Z5237 u106 106),Z1787,Z1787⟩,⟨Z2757,Z6206,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4012 u76 76) u106 106),(R Z7300 u80 80),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z4933,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1966 104),(R Z5407 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3021 57),(R Z6666 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4215 u106 106),(R Z7628 u52 52),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1390,Z5052,Z1390,Z1390⟩,⟨Z2252,(R Z5589 u107 107),Z2252,Z2252⟩,⟨Z3319,(R Z6840 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),(R Z4583 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1602,(R (R Z5131 u20 20) u84 84),Z1602,Z1602⟩,⟨(R u121 Z2541 121),(R Z5770 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z6978,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3809,(R Z7189 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z4848 u76 76),Z1053,Z1053⟩,⟨Z1827,(R Z5276 u106 106),Z1827,Z1827⟩,⟨Z2825,Z6370,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4071,(R Z7433 u80 80),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),Z4954,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2021 71),(R Z5454 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6732,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4279 u90 90) u107 107),(R (R Z7695 u28 28) u52 52),Z550⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5616 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3372,Z6880,Z3372,Z3372⟩⟩,⟨⟨Z764,Z4715,Z764,Z764⟩,⟨Z1654,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1654,Z1654⟩,⟨Z2599,(R Z5809 u107 107),Z2599,Z2599⟩,⟨Z3575,Z7019,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z7074 u80 80),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5186 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2656,Z5994,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,Z7237,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4890 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1864,(R Z5336 u90 90),Z1864,Z1864⟩,⟨(R Z2874 u120 120),Z6470,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4136 u20 20) u84 84),(R Z7502 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z4992 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2105 u45 45),Z5504,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z3211,(R Z6762 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z635 109),Z4415,(R Z7750 u28 28),(R u109 Z635 109)⟩,⟨(R Z1547 u90 90),(R (R Z5096 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2425 u45 45),(R Z5678 u107 107),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3433,Z6905,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7126 u52 52),(R u65 Z32 65)⟩,⟨Z909,(R Z4782 u76 76),Z909,Z909⟩,⟨Z1757,(R Z5212 u106 106),Z1757,Z1757⟩,⟨(R Z2716 u84 84),(R Z6130 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z293,(R (R (R Z3979 u20 20) u76 76) u84 84),Z7268,Z293⟩,⟨Z1124,(R (R Z4917 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1920,(R (R Z5375 u90 90) u106 106),Z1920,Z1920⟩,⟨(R u121 Z2955 121),(R Z6566 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,(R (R Z4163 u20 20) u84 84),(R Z7589 u28 28),Z452⟩,⟨Z1373,(R Z5016 u106 106),Z1373,Z1373⟩,⟨Z2207,(R Z5546 u106 106),Z2207,Z2207⟩,⟨(R Z3260 u125 125),Z6814,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z683,Z4527,(R Z7813 u52 52),Z683⟩,⟨Z1586,(R (R Z5116 u20 20) u84 84),Z1586,Z1586⟩,⟨Z2486,Z5741,Z2486,Z2486⟩,⟨Z3501,(R (R Z6936 u28 28) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R Z7156 u52 52),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z4817 u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,Z5246,Z1791,Z1791⟩,⟨(R Z2766 u125 125),(R Z6294 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4035 u76 76),Z7339,(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z4939 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z5421 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R Z6702 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,Z4247,(R Z7641 u52 52),Z514⟩,⟨Z1427,(R (R Z5059 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2256,(R Z5599 u107 107),Z2256,Z2256⟩,⟨Z3326,(R (R Z6846 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R Z4598 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5137 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z5775 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z6986,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R Z7194 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R Z4857 u76 76),Z1060,Z1060⟩,⟨(R u104 Z1845 104),Z5308,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u56 Z2829 56),Z6390,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4083 u106 106),(R (R Z7444 u28 28) u80 80),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z4960,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2058 104),(R Z5466 u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3106,Z6740,Z3106,Z3106⟩⟩,⟨⟨Z557,(R Z4311 u90 90),Z7709,Z557⟩,⟨Z1476,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1476,Z1476⟩,⟨(R u109 Z2339 109),Z5636,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3380,(R Z6886 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z774,(R Z4736 u76 76),Z774,Z774⟩,⟨(R Z1658 u80 80),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2610,Z5841,Z2610,Z2610⟩,⟨Z3593,(R Z7038 u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R (R Z7080 u52 52) u80 80),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5193 u90 90),Z1724,Z1724⟩,⟨Z2661,Z6014,Z2661,Z2661⟩⟩,⟨⟨Z247,Z3881,Z7244,Z247⟩,⟨Z1107,(R (R Z4904 u20 20) u84 84),Z1107,Z1107⟩,⟨(R Z1893 u45 45),(R (R Z5342 u90 90) u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z6494 u28 28),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4144 u20 20) u84 84),Z7514,(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4997,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),(R Z5511 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6773,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z646,(R Z4431 u106 106),(R (R Z7757 u28 28) u52 52),Z646⟩,⟨Z1557,(R (R Z5102 u20 20) u84 84),Z1557,Z1557⟩,⟨(R u109 Z2430 109),Z5698,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7133 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1762 u106 106),Z5222,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2735,Z6158,Z2735,Z2735⟩⟩,⟨⟨Z297,(R (R Z3988 u76 76) u90 90),Z7274,Z297⟩,⟨Z1128,Z4922,Z1128,Z1128⟩,⟨(R u46 Z1933 46),(R (R Z5381 u90 90) u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2962 121),Z6598,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R (R Z4176 u20 20) u84 84),(R Z7594 u28 28),Z460⟩,⟨Z1377,(R Z5024 u107 107),Z1377,Z1377⟩,⟨Z2243,Z5566,Z2243,Z2243⟩,⟨(R u126 Z3293 126),(R Z6827 u52 52),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4549,(R Z7851 u52 52),(R (R Z700 u80 80) u110 110)⟩,⟨Z1591,(R (R Z5121 u20 20) u84 84),Z1591,Z1591⟩,⟨Z2507,(R (R Z5754 u106 106) u107 107),Z2507,Z2507⟩,⟨Z3517,(R Z6942 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R Z7170 u52 52),(R u65 Z68 65)⟩,⟨Z969,(R (R Z4829 u76 76) u107 107),Z969,Z969⟩,⟨(R Z1813 u107 107),(R Z5258 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2771 u125 125),(R Z6318 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4055,(R Z7359 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z4943 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z5432,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6715,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z531,(R Z4259 u90 90),(R (R Z7650 u28 28) u52 52),Z531⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2261,Z5606,Z2261,Z2261⟩,⟨Z3339,(R Z6854 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R Z4616 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5142 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5781 u106 106),Z2560,Z2560⟩,⟨Z3563,(R Z6994 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R (R Z7200 u52 52) u80 80),(R Z164 u20 20)⟩,⟨Z1072,(R (R Z4862 u76 76) u106 106),Z1072,Z1072⟩,⟨(R u104 Z1850 104),(R Z5316 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2836,(R Z6410 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4095,(R (R Z7450 u28 28) u80 80),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4968,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u104 Z2071 104),(R Z5471 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3118,(R Z6746 u52 52),Z3118,Z3118⟩⟩,⟨⟨(R Z569 u28 28),(R Z4335 u107 107),(R Z7728 u52 52),(R Z569 u28 28)⟩,⟨Z1487,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1487,Z1487⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5653 u106 106),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩,⟨⟨Z780,(R Z4740 u76 76),Z780,Z780⟩,⟨(R u1 Z1668 1),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,Z5852,Z2632,Z2632⟩,⟨Z3609,Z7042,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7050,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4749 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z5958,Z2645,Z2645⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3854,(R Z7213 u52 52),(R (R Z191 u76 76) u84 84)⟩,⟨Z1077,(R (R Z4869 u76 76) u107 107),Z1077,Z1077⟩,⟨(R u104 Z1856 104),(R Z5322 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2864,Z6434,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4119,(R Z7465 u80 80),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z4980,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u104 Z2080 104) u120 120),Z5490,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u126 Z3200 126),Z6753,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z621 u45 45),Z4379,(R Z7740 u28 28),(R Z621 u45 45)⟩,⟨(R Z1499 u125 125),(R (R Z5088 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5663 u106 106) u107 107),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3417,Z6895,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7097 u28 28),(R u65 Z25 65)⟩,⟨Z873,(R (R (R Z4767 u20 20) u76 76) u84 84),Z873,Z873⟩,⟨Z1735,(R (R Z5198 u90 90) u106 106),Z1735,Z1735⟩,⟨Z2694,Z6074,Z2694,Z2694⟩⟩,⟨⟨Z284,Z3886,(R Z7254 u28 28),Z284⟩,⟨Z1114,(R (R Z4909 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1900,(R (R Z5353 u90 90) u106 106),Z1900,Z1900⟩,⟨(R u57 Z2941 57),Z6530,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7524 u28 28),(R u65 Z428 65)⟩,⟨Z1358,Z5006,Z1358,Z1358⟩,⟨(R u46 Z2154 46),(R Z5532 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3247,(R (R Z6791 u52 52) u80 80),Z3247,Z3247⟩⟩,⟨⟨Z657,(R Z4473 u106 106),Z7773,Z657⟩,⟨Z1579,(R (R Z5108 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u109 Z2443 109),(R Z5712 u106 106),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,Z7141,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z4797 u76 76) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1770,Z5233,Z1770,Z1770⟩,⟨Z2748,Z6190,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z306 7),(R Z4007 u76 76),(R Z7290 u52 52),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z4927 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z5398 u90 90),Z1957,Z1957⟩,⟨Z3018,Z6638,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4195,Z7609,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1386,Z5046,Z1386,Z1386⟩,⟨Z2249,Z5586,Z2249,Z2249⟩,⟨(R Z3315 u120 120),Z6835,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z705,(R Z4567 u106 106),Z705,Z705⟩,⟨Z1598,(R (R Z5127 u20 20) u84 84),Z1598,Z1598⟩,⟨(R u57 Z2524 57),(R (R Z5760 u106 106) u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3525,(R Z6972 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,Z7181,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z4840 u76 76) u107 107),Z1047,Z1047⟩,⟨Z1818,(R Z5272 u106 106),Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z6354,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4064,(R (R Z7413 u28 28) u80 80),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z4951 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z5444 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3069 u107 107),Z6727,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4275 u90 90) u106 106),(R Z7689 u28 28),(R Z545 u107 107)⟩,⟨Z1461,(R (R Z5069 u20 20) u84 84),Z1461,Z1461⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5612 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3355,(R Z6867 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),Z4679,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1643,Z1643⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5797 u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3570,Z7009,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7061,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5182 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z5978,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,Z7223,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4875 u76 76) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1861 104),(R (R Z5330 u90 90) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2869,(R Z6454 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z7484 u52 52) u80 80),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z4986,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),Z5495,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z6758,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4387 u107 107),(R (R Z7746 u28 28) u52 52),(R u109 Z629 109)⟩,⟨(R u126 Z1541 126),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z5671 u106 106),Z2401,Z2401⟩,⟨Z3427,Z6900,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R Z7118 u28 28),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R (R Z4775 u76 76) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1750,Z5208,Z1750,Z1750⟩,⟨(R Z2713 u120 120),Z6114,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z290,(R Z3975 u76 76),Z7261,Z290⟩,⟨Z1119,(R (R Z4914 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u109 Z1908 109),(R Z5368 u90 90),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2951 121),(R Z6554 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7568 u28 28),Z440⟩,⟨Z1368,(R (R Z5012 u106 106) u107 107),Z1368,Z1368⟩,⟨Z2197,(R (R Z5542 u106 106) u107 107),Z2197,Z2197⟩,⟨Z3257,(R Z6808 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u46 Z667 46),(R Z4515 u106 106),Z7793,(R u46 Z667 46)⟩,⟨Z1583,(R (R Z5113 u20 20) u84 84),Z1583,Z1583⟩,⟨Z2461,Z5734,Z2461,Z2461⟩,⟨Z3491,Z6925,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7150 u52 52),(R u1 Z45 1)⟩,⟨Z956,(R Z4807 u76 76),Z956,Z956⟩,⟨Z1788,Z5240,Z1788,Z1788⟩,⟨Z2758,Z6218,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4014 u76 76) u107 107),(R Z7322 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z4936,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1975 u110 110),(R Z5417 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),Z6690,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4218 u107 107),Z7629,Z493⟩,⟨Z1391,Z5056,Z1391,Z1391⟩,⟨Z2253,Z5592,Z2253,Z2253⟩,⟨Z3321,(R Z6841 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),(R Z4584 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1603,(R (R Z5132 u20 20) u84 84),Z1603,Z1603⟩,⟨(R u121 Z2542 121),(R Z5772 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z6979,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3822,(R Z7191 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z4849 u76 76) u106 106),Z1054,Z1054⟩,⟨Z1833,(R Z5283 u107 107),Z1833,Z1833⟩,⟨(R u56 Z2826 56),Z6374,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4079,(R (R Z7434 u28 28) u80 80),(R u71 Z332 71)⟩,⟨Z1196,Z4955,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z5458,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6733 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4291 u90 90),(R Z7696 u28 28),Z551⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2332 109),(R Z5619 u107 107),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3373,(R Z6881 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z770,Z4731,Z770,Z770⟩,⟨(R Z1655 u80 80),(R (R (R Z5153 u20 20) u84 84) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2602,(R Z5810 u107 107),Z2602,Z2602⟩,⟨Z3579,Z7021,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R Z7075 u80 80),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,(R (R Z5188 u20 20) u84 84),Z1715,Z1715⟩,⟨Z2657,Z5998,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R Z7238 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z4893 u76 76),Z1103,Z1103⟩,⟨Z1868,(R Z5339 u90 90),Z1868,Z1868⟩,⟨(R Z2875 u120 120),Z6482,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4139 u20 20) u84 84),Z7508,(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R Z4993 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5505,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3231,(R Z6764 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u109 Z638 109),Z4419,(R Z7751 u28 28),(R u109 Z638 109)⟩,⟨Z1553,(R (R Z5097 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2426,(R Z5679 u107 107),Z2426,Z2426⟩,⟨Z3441,Z6906,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R Z7128 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4784 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1759 u106 106),Z5215,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6138,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z294,(R Z3982 u76 76),Z7269,Z294⟩,⟨Z1125,(R (R Z4919 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1924,(R (R Z5376 u90 90) u106 106),Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6570,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,(R (R Z4167 u20 20) u84 84),(R Z7590 u28 28),Z453⟩,⟨Z1374,(R Z5017 u106 106),Z1374,Z1374⟩,⟨Z2212,(R Z5547 u106 106),Z2212,Z2212⟩,⟨(R Z3261 u125 125),(R Z6819 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z684,Z4531,(R Z7828 u52 52),Z684⟩,⟨Z1588,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1588,Z1588⟩,⟨(R u104 Z2488 104),Z5746,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3503,(R Z6938 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,Z7160,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z4820 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1792,(R Z5248 u106 106),Z1792,Z1792⟩,⟨(R Z2767 u125 125),(R Z6298 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4042 u76 76),Z7342,(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z4940 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R Z6710 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,Z4248,(R Z7644 u28 28),Z515⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5060 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2257,Z5602,Z2257,Z2257⟩,⟨Z3327,(R Z6847 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z722 7),(R Z4599 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1614,Z1614⟩,⟨(R u121 Z2550 121),(R Z5777 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z6988,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z7195 u80 80),Z141⟩,⟨Z1064,(R Z4858 u76 76),Z1064,Z1064⟩,⟨Z1846,Z5312,Z1846,Z1846⟩,⟨(R u56 Z2830 56),(R Z6394 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4084 u106 106),(R (R Z7445 u28 28) u80 80),(R u7 Z336 7)⟩,⟨Z1210,Z4961,Z1210,Z1210⟩,⟨(R u104 Z2061 104),(R Z5467 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3107,Z6741,Z3107,Z3107⟩⟩,⟨⟨Z559,Z4322,(R Z7710 u52 52),Z559⟩,⟨Z1481,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1481,Z1481⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z5637,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨Z775,(R Z4737 u76 76),Z775,Z775⟩,⟨Z1659,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1659,Z1659⟩,⟨Z2611,Z5842,Z2611,Z2611⟩,⟨Z3594,Z7039,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7085 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z5194 u90 90),Z1726,Z1726⟩,⟨Z2662,Z6018,Z2662,Z2662⟩⟩,⟨⟨Z267,Z3882,(R Z7248 u28 28),Z267⟩,⟨Z1108,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1108,Z1108⟩,⟨Z1894,(R Z5345 u90 90),Z1894,Z1894⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6502,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4145 u20 20) u84 84),Z7518,(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4998,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2143 46),Z5514,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6782 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z652,(R Z4434 u107 107),(R Z7763 u28 28),Z652⟩,⟨Z1560,(R (R Z5103 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u109 Z2431 109),Z5701,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3447,Z6913,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7134 u28 28),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1763 u106 106),Z5224,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6162 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R Z3994 u76 76),Z7275,Z298⟩,⟨Z1129,Z4923,Z1129,Z1129⟩,⟨(R u46 Z1942 46),(R (R Z5383 u90 90) u107 107),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2963 121),Z6602,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z461,(R (R Z4183 u20 20) u84 84),(R (R Z7595 u28 28) u52 52),Z461⟩,⟨Z1378,(R Z5028 u107 107),Z1378,Z1378⟩,⟨Z2244,Z5568,Z2244,Z2244⟩,⟨(R u126 Z3294 126),Z6828,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4551,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1592,(R (R Z5122 u20 20) u84 84),Z1592,Z1592⟩,⟨(R u57 Z2509 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z6955,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R Z7173 u80 80),(R u65 Z69 65)⟩,⟨Z1023,(R Z4831 u76 76),Z1023,Z1023⟩,⟨Z1814,Z5263,Z1814,Z1814⟩,⟨(R u126 Z2803 126),(R Z6322 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4058 u90 90),(R (R Z7360 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z4945 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5433 u106 106),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3048 121),(R Z6716 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4260 u90 90),Z7661,(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2262,Z5607,Z2262,Z2262⟩,⟨Z3341,Z6859,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R Z4618 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,(R (R Z5143 u20 20) u84 84),Z1633,Z1633⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5782 u106 106),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3564,(R Z6997 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3832,Z7207,(R Z166 u20 20)⟩,⟨Z1073,(R (R Z4863 u76 76) u106 106),Z1073,Z1073⟩,⟨(R u104 Z1851 104),(R (R Z5317 u90 90) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2838,Z6414,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),Z4099,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4969 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u104 Z2074 104),(R Z5472 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3119,Z6748,Z3119,Z3119⟩⟩,⟨⟨(R Z570 u28 28),Z4347,Z7729,(R Z570 u28 28)⟩,⟨(R Z1495 u125 125),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5654 u107 107),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3388,(R Z6891 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z782,(R (R Z4741 u76 76) u106 106),Z782,Z782⟩,⟨(R u1 Z1672 1),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z5864,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3610,(R Z7043 u28 28),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7051 u52 52),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4750 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z5962,Z2646,Z2646⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3858,(R Z7217 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1079,(R (R Z4870 u76 76) u107 107),Z1079,Z1079⟩,⟨(R u104 Z1857 104),(R Z5326 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2865,Z6438,Z2865,Z2865⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4121 u20 20) u84 84),(R (R Z7466 u52 52) u80 80),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),(R Z4981 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u104 Z2081 104) u120 120),Z5492,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u126 Z3201 126),(R Z6754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z625 u45 45),Z4380,(R Z7741 u28 28),(R Z625 u45 45)⟩,⟨(R u126 Z1530 126),(R (R Z5089 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5665 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3422,Z6897,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7100,(R u65 Z26 65)⟩,⟨Z881,(R (R Z4768 u76 76) u90 90),Z881,Z881⟩,⟨Z1737,(R Z5202 u90 90),Z1737,Z1737⟩,⟨Z2695,(R Z6094 u52 52),Z2695,Z2695⟩⟩,⟨⟨Z287,(R Z3895 u76 76),(R (R Z7255 u28 28) u52 52),Z287⟩,⟨Z1115,(R (R Z4910 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u109 Z1902 109),(R (R Z5354 u90 90) u107 107),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2946 57),(R Z6538 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7527 u28 28),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z5007,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2160 u58 58),Z5537,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3254,(R Z6796 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u46 Z659 46),(R Z4475 u106 106),(R Z7774 u52 52),(R u46 Z659 46)⟩,⟨Z1580,(R (R Z5109 u20 20) u84 84),Z1580,Z1580⟩,⟨(R Z2452 u107 107),(R Z5713 u106 106),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R Z7143 u52 52),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R Z4798 u76 76) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1771,Z5234,Z1771,Z1771⟩,⟨Z2749,(R Z6194 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4010 u76 76) u106 106),(R (R Z7297 u28 28) u80 80),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z4930,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1962 104),(R Z5401 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3019 57),Z6642,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4199,Z7614,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨Z2250,Z5587,Z2250,Z2250⟩,⟨Z3317,(R Z6837 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R Z4575 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1600,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1600,Z1600⟩,⟨(R u121 Z2535 121),(R Z5768 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z6975,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,Z7185,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z4843 u76 76),Z1049,Z1049⟩,⟨Z1820,(R Z5273 u106 106),Z1820,Z1820⟩,⟨(R u126 Z2818 126),Z6358,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4067,(R Z7415 u80 80),(R u71 Z329 71)⟩,⟨Z1182,Z4952,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5447,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z6729 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z547,(R (R Z4276 u90 90) u106 106),(R Z7690 u28 28),Z547⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5071 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5613 u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3357,Z6878,Z3357,Z3357⟩⟩,⟨⟨(R Z754 u80 80),Z4687,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1650,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1650,Z1650⟩,⟨Z2589,(R Z5800 u107 107),Z2589,Z2589⟩,⟨Z3572,(R Z7014 u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7071 u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5183 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z5986,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,Z7224,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4887 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z1862 104),(R Z5333 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2872 u120 120),Z6462,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4131 u20 20) u84 84),(R Z7485 u80 80),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z4990,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z5498,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z6760,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z631,Z4399,(R Z7747 u28 28),Z631⟩,⟨(R u126 Z1542 126),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,(R Z5673 u107 107),Z2407,Z2407⟩,⟨Z3428,(R Z6902 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7121,(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z4778 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1751,Z5209,Z1751,Z1751⟩,⟨(R (R Z2714 u84 84) u120 120),Z6118,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z291,(R Z3976 u76 76),Z7262,Z291⟩,⟨Z1121,(R (R Z4915 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u109 Z1911 109),(R Z5372 u90 90),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 Z2952 121),(R Z6558 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z443,(R (R Z4161 u20 20) u84 84),(R Z7578 u28 28),Z443⟩,⟨Z1370,(R Z5014 u106 106),Z1370,Z1370⟩,⟨Z2198,(R Z5544 u106 106),Z2198,Z2198⟩,⟨(R Z3258 u125 125),Z6810,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4518 u107 107),Z7799,(R u46 Z670 46)⟩,⟨Z1584,(R (R Z5114 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u46 Z2467 46),Z5736,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3498,Z6926,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,Z7154,(R u65 Z62 65)⟩,⟨Z958,(R Z4811 u76 76),Z958,Z958⟩,⟨Z1789,Z5242,Z1789,Z1789⟩,⟨Z2761,(R Z6226 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),(R Z4027 u76 76),Z7336,(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z4937 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5418,Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R Z6694 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z500,Z4231,(R Z7633 u28 28),Z500⟩,⟨Z1392,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1392,Z1392⟩,⟨Z2254,Z5593,Z2254,Z2254⟩,⟨Z3323,(R Z6844 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R Z4585 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1604,(R (R Z5134 u20 20) u84 84),Z1604,Z1604⟩,⟨(R u121 Z2544 121),(R Z5773 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,(R Z6980 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R (R Z7192 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R Z4852 u76 76),Z1056,Z1056⟩,⟨(R (R Z1843 u40 40) u52 52),Z5293,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u56 Z2827 56),Z6378,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4081 u106 106),(R Z7436 u80 80),(R u71 Z333 71)⟩,⟨(R u56 Z1197 56),(R Z4956 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),Z5463,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6735,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z553,(R Z4300 u90 90),Z7705,Z553⟩,⟨(R Z1473 u61 61),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u109 Z2334 109),(R Z5623 u107 107),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R (R Z4733 u20 20) u76 76) u84 84),Z771,Z771⟩,⟨(R Z1656 u80 80),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2607,Z5838,Z2607,Z2607⟩,⟨Z3589,Z7035,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7078 u80 80),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R (R Z5189 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2658,Z6002,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,Z7240,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z4896 u76 76),Z1105,Z1105⟩,⟨Z1871,(R Z5340 u90 90),Z1871,Z1871⟩,⟨(R Z2876 u120 120),(R Z6486 u52 52),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4140 u20 20) u84 84),(R Z7510 u52 52),(R u1 Z404 1)⟩,⟨(R Z1282 u90 90),Z4995,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5508,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6769 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),Z4422,(R (R Z7752 u28 28) u52 52),(R u109 Z641 109)⟩,⟨Z1554,(R (R Z5098 u20 20) u84 84),Z1554,Z1554⟩,⟨(R Z2427 u45 45),Z5691,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3443,Z6909,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7129 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1760 u106 106),Z5216,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6142,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z295,(R Z3983 u76 76),(R Z7270 u52 52),Z295⟩,⟨Z1126,(R (R Z4920 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u46 Z1929 46),(R (R Z5377 u90 90) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2957 121),Z6574,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,(R (R Z4171 u20 20) u84 84),(R Z7591 u28 28),Z456⟩,⟨Z1375,(R Z5019 u106 106),Z1375,Z1375⟩,⟨Z2213,(R Z5549 u106 106),Z2213,Z2213⟩,⟨(R Z3263 u125 125),Z6823,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z686,Z4539,Z7829,Z686⟩,⟨Z1589,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1589,Z1589⟩,⟨(R u104 Z2497 104),Z5749,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3505,(R Z6939 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R Z7168 u52 52),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z4827 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1794,(R Z5249 u107 107),Z1794,Z1794⟩,⟨(R Z2769 u125 125),(R Z6306 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4049 u20 20) u84 84),(R Z7343 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z4941 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5425,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z6713,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z518,Z4251,(R Z7645 u28 28),Z518⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5061 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2258,Z5603,Z2258,Z2258⟩,⟨Z3333,Z6849,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),(R Z4607 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z5778 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,(R Z6990 u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,(R Z7198 u80 80),(R Z162 u20 20)⟩,⟨Z1067,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1067,Z1067⟩,⟨Z1847,(R Z5313 u90 90),Z1847,Z1847⟩,⟨(R u56 Z2833 56),Z6398,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4087 u107 107),(R (R Z7446 u28 28) u80 80),(R u7 Z337 7)⟩,⟨Z1222,Z4965,Z1222,Z1222⟩,⟨(R u104 Z2067 104),(R Z5468 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3115,Z6744,Z3115,Z3115⟩⟩,⟨⟨Z561,(R Z4331 u106 106),Z7714,Z561⟩,⟨Z1484,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1484,Z1484⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5642,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨Z777,(R Z4738 u76 76),Z777,Z777⟩,⟨(R u1 Z1663 1),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2612,Z5848,Z2612,Z2612⟩,⟨Z3596,Z7040,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7091,(R u65 Z22 65)⟩,⟨Z859,(R (R (R Z4763 u20 20) u76 76) u84 84),Z859,Z859⟩,⟨Z1729,(R Z5195 u90 90),Z1729,Z1729⟩,⟨Z2663,(R Z6022 u52 52),Z2663,Z2663⟩⟩,⟨⟨Z268,Z3883,(R Z7249 u28 28),Z268⟩,⟨Z1109,(R (R Z4906 u20 20) u84 84),Z1109,Z1109⟩,⟨(R Z1895 u45 45),(R Z5346 u90 90),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z6506,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4146 u20 20) u84 84),(R Z7520 u52 52),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5000,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2147 46),Z5519,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3243,(R (R Z6783 u28 28) u80 80),Z3243,Z3243⟩⟩,⟨⟨Z653,(R Z4435 u107 107),(R (R Z7764 u28 28) u52 52),Z653⟩,⟨Z1566,(R (R Z5104 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2435,Z5704,Z2435,Z2435⟩,⟨Z3449,Z6914,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R (R Z7135 u28 28) u52 52),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4792 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1764 u106 106),(R Z5225 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6174 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3995 u76 76),(R Z7276 u52 52),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z4924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1951 104),(R (R Z5388 u90 90) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6614,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z462,(R (R Z4187 u20 20) u84 84),(R Z7596 u28 28),Z462⟩,⟨Z1379,Z5037,Z1379,Z1379⟩,⟨Z2245,Z5570,Z2245,Z2245⟩,⟨(R u126 Z3302 126),(R Z6829 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4554 u106 106) u107 107),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1594,(R (R Z5123 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u57 Z2512 57),(R (R Z5756 u106 106) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z6957 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,Z7176,(R u65 Z70 65)⟩,⟨Z1032,(R Z4832 u76 76),Z1032,Z1032⟩,⟨(R Z1815 u107 107),Z5264,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2806 126),(R Z6334 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4059 u90 90),(R Z7393 u52 52),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z4946 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5436,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3055 121),Z6719,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4263 u90 90),Z7663,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5066 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2264,(R (R Z5608 u106 106) u107 107),Z2264,Z2264⟩,⟨Z3351,(R Z6861 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z4619 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R (R Z5144 u20 20) u84 84),Z1637,Z1637⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5784 u106 106),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3566,(R (R Z6999 u28 28) u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3833,Z7208,(R (R Z188 u76 76) u84 84)⟩,⟨Z1074,(R (R Z4864 u76 76) u106 106),Z1074,Z1074⟩,⟨Z1852,(R (R Z5318 u90 90) u107 107),Z1852,Z1852⟩,⟨Z2851,Z6418,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z361 71),Z4107,(R (R Z7452 u28 28) u80 80),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4972,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5479 u107 107),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3120,(R Z6749 u80 80),Z3120,Z3120⟩⟩,⟨⟨Z599,Z4363,(R Z7733 u28 28),Z599⟩,⟨(R Z1496 u125 125),(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5656,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨Z783,(R Z4745 u76 76),Z783,Z783⟩,⟨(R u65 Z1689 65),(R (R Z5172 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,Z5868,Z2642,Z2642⟩,⟨Z3611,Z7045,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37717 ok37717)
