import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39041 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 828759099868315690) (lf 90117)) (node (lf 1351717) (lf 918820090991247388) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1144016568389894202) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 7453250294686092181516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 1044953874765250640) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 94563637493800) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432077) (lf 9372062992111659581512) (lf 14027432077) (lf 14027432077)) (node (lf 140203773485263) (lf 6494001592850987663380) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161207443) (lf 102258474123275) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 94563637559340) (lf 12819308711) (lf 12819308711)) (node (lf 136354476007624) (lf 15435874390) (lf 136354476007624) (lf 136354476007624)) (node (lf 208915397509228) (lf 7674593214670058078230) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10805813397) (lf 119852807913483) (lf 10805813397) (lf 10805813397)) (node (lf 35738356162593) (lf 12885426228) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272273) (lf 118759067967536) (lf 15101272273) (lf 15101272273)) (node (lf 3522845) (lf 7305658338692754096160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3440987) (lf 1044936280431722544) (lf 1204359)) (node (lf 125355869642884) (lf 864776896133988380) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595147973) (lf 918839882737614912) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 7305766414088694906892) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 85765396856843) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 136347495333928) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 9371954907919625748556) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 999900282278887444) (lf 974899) (lf 974899))) (node (node (lf 10470203538) (lf 125351036878859) (lf 10470203538) (lf 10470203538)) (node (lf 1107986675349635222) (lf 918828887621337132) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066955) (lf 128657491050586) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 704523) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 126450682986548) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 828743704692031500) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 999917875270238240) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 1044943977549987910) (lf 2483134469)) (node (lf 3288670245) (lf 981870486714220572) (lf 3288670245) (lf 3288670245)) (node (lf 99739700883462732043010058) (lf 123158187999296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 828744804740546580) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 10469212171) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 112155823800360) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858317001) (lf 128649974693972) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 8191291198819703324692) (lf 958565) (lf 958565))) (node (node (lf 50031738740763) (lf 102260353220619) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454634) (lf 1116987273641639980) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701911) (lf 126459138850916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 7453205266386399789082) (lf 3326217) (lf 3326217))) (node (node (lf 6510092321) (lf 15301959780) (lf 6510092321) (lf 6510092321)) (node (lf 55531042021443) (lf 14630469684) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 7453160222693544607756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 972874287541518372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 3342703) (lf 8560181070686570725444) (lf 598033)) (node (lf 129205167022243) (lf 8634085118581622439964) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 1144024264971288648) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 6493974571253223391252) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456909) (lf 125351036780555) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1026943867054456872) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 15704342612) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 828750302432985110) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1008911876090232843) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 9150638997438796218412) (lf 106115691405471) (lf 106115691405471)) (node (lf 9371954918371161129118) (lf 747674512212148236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277079) (lf 909828290133966874) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 85767544438812) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 16643981364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214755541699262988326) (lf 972865489837752332) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342661) (lf 8191147093527231856678) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 936849888971980842) (lf 155659)) (node (lf 29139809902597) (lf 1026906483658752028) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453701) (lf 8412697184591615311930) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 8560054939110678544396) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634470564) (lf 11543085096) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465227) (lf 13690896460) (lf 5436465227) (lf 5436465227)) (node (lf 1144045712696983758) (lf 8191102047635353419796) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 105562444922932) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 1053936877918650412) (lf 16577405095) (lf 16577405095)) (node (lf 50033349713947) (lf 1144042956669141078) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 7305676347593705472022) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 1106004) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 13422362676) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 14497022075) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227941) (lf 972874287273082912) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3277151) (lf 882809992917844030) (lf 1335435)) (node (lf 1324114368224616482) (lf 9150449837458353291292) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 119311039013061) (lf 9371864829330008408128) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608659657) (lf 7453376395475658784780) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961593105864873607178) (lf 864776899422322716) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11879702699) (lf 102260353220648) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 9371972922318135263308) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7674728321559367811092) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1138740) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 112161729380396) (lf 16644571321) (lf 16644571321)) (node (lf 1843419) (lf 139652607492186) (lf 1843419) (lf 1843419)) (node (lf 3318163) (lf 972886381230080022) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 1008926169741606923) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 139646433132596) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 7305658340891777351716) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 1044946176573243466) (lf 10000375941)) (node (lf 1400875) (lf 10469670940) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 128655746220096) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176132714901618730) (lf 8191029990041315360788) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187857) (lf 9060122664) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 1117004865827602472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322191048) (lf 1053962166686400596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523817079) (lf 1044953870738718740) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590957989897410068490) (lf 1026922976333217803) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 9150566939844758159404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451415) (lf 136354743648356) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 828753601236353050) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454623) (lf 15704342539) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 1053965465221333044) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044961022799544484) (lf 6272586616372495335436) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211583) (lf 118759605174308) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 3506547) (lf 999917877686157380) (lf 106507)) (node (lf 8633913990596238000266) (lf 9371972895929856196636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 1144024264971305032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7453205263087864905748) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1105960) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 1117015860944044072) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 17046683732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307144808) (lf 7674566193072293806102) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 18143888187405) (lf 109960223178824) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114341567) (lf 9372062976718496792620) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 693635714730115092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522841) (lf 1044936278955327514) (lf 3522841) (lf 3522841))) (node (node (lf 3422871587) (lf 10469310492) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 105565599039546) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 972867688861040652) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 1044953872215113770) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1144000075715215388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 123157785346106) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 7674638245168773726220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768634421388) (lf 109955995041832) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302214727) (lf 1053954470104973388) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712428351662) (lf 972870987932844052) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3557007381) (lf 9060384820) (lf 3557007381) (lf 3557007381)) (node (lf 12013854871) (lf 837764094328520748) (lf 12013854871) (lf 12013854871)) (node (lf 12765696388194831515674) (lf 8412724223781565628506) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310388927) (lf 891813891356016662) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375612447) (lf 139647037456468) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272048) (lf 1026932871938015284) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 118761215451216) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 936849888300892192) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3440993) (lf 891820490707484740) (lf 1597603)) (node (lf 15503515811) (lf 9371846795140289593372) (lf 15503515811) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 1144019866924777536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080093924) (lf 972888579582279692) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433745) (lf 85767544340491) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1144016568389681192) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 128656551526476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 7674737328758622568468) (lf 2023651) (lf 2023651))) (node (node (lf 86871553228934) (lf 864793392096739386) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 1026915279752036396) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843357) (lf 9371972933313251541088) (lf 1843357) (lf 1843357)) (node (lf 3449251) (lf 972891878788300822) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 1144034160575987723) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 126450683002932) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 8559955859918876213260) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326257) (lf 6494019616045590200356) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 122060287705182) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1026906483659030556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 918844280784126024) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 6125012668180596998164) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 105557411561483) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 139646433132584) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322158224) (lf 1053967664244621396) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800663) (lf 6272586621870053474326) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073885339) (lf 900825487650652224) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 123156845821996) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 139653412798566) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 7010528444612839030810) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454609) (lf 16643981323) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 15301640244) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 972862191302819852) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 999917875538673700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155211) (lf 3424633) (lf 8191291226307494019142) (lf 1155211)) (node (lf 26941055131661) (lf 9371999917527620468764) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 123158724870216) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13503584176538450182190) (lf 8560009907512451268628) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1812111379) (lf 139647037456424) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1144040757645852712) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 1117012562409111638) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708339384) (lf 8781370837496880168982) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1279039888305586188) (lf 112155958018059) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325087) (lf 981886979388424244) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457250336) (lf 720658411603361814) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277083) (lf 972888580521803802) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 7084324429206577840156) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347394) (lf 112162668904506) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 135805324288167) (lf 7305658327697637818380) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 999900283486847014) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 909828291610361904) (lf 1138821)) (node (lf 125355869642914) (lf 8633913981795782049820) (lf 125355869642914) (lf 125355869642914)) (node (lf 7047028805) (lf 9371999934020294885434) (lf 7047028805) (lf 7047028805)) (node (lf 57731273269289) (lf 909828289194442764) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046286980775231620) (lf 9060024331) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 119852807651368) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 119860458373196) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 882806691967041556) (lf 958547) (lf 958547))) (node (node (lf 29139004465157) (lf 9328836660) (lf 29139004465157) (lf 29139004465157)) (node (lf 16577257623) (lf 8265006130714777223212) (lf 16577257623) (lf 16577257623)) (node (lf 14967070875) (lf 125358956118106) (lf 14967070875) (lf 14967070875)) (node (lf 140204243140798) (lf 1044936278686892054) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228112407) (lf 123154362794070) (lf 4228112407) (lf 4228112407)) (node (lf 106115221553312) (lf 1144026463994478644) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 6051198665889813790732) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 972886381901168672) (lf 3162411) (lf 3162411)))) (node (node (node (lf 172037) (lf 3342691) (lf 999906881764573252) (lf 172037)) (node (lf 2751782949) (lf 112160655638556) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874766045382) (lf 119859653066816) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1925227) (lf 1044953870201847820) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 981870486713761803) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 1053947873035026472) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 139651667968076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763))) (node (node (lf 270357) (lf 918836587893719098) (lf 270357) (lf 270357)) (node (lf 105015911276715) (lf 1144008871808499756) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 9371999954911015813216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 6051252716781923729434) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 15033171979) (lf 4362346525) (lf 4362346525)) (node (lf 15235375299) (lf 139646433148980) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 828744804203675660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 828759099465662500) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3244399) (lf 972886383914434622) (lf 1368199)) (node (lf 102815948431523) (lf 8265123215508996046876) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478226456714) (lf 1008916274136907848) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 8559982885914686996500) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288604689) (lf 9060401192) (lf 3288604689) (lf 3288604689)) (node (lf 105564995961004) (lf 128649974693928) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 1053968763756265556) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 7674539171474529533974) (lf 2040055) (lf 2040055))) (node (node (lf 8043492070650799079562) (lf 105558888153099) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719620923834398) (lf 9150611975841031946284) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202699612319) (lf 9372063010803357253738) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 7674611231267590848538) (lf 3326223) (lf 3326223))) (node (node (lf 8265006124671624773776) (lf 1144050653854679160) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 1117019159478976564) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 6125039685380314759180) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 3539321) (lf 1071975471858434118) (lf 1155085)) (node (lf 11068262641749675245580) (lf 94561490010152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 126457259802696) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361574202983892762670) (lf 828752501322055700) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013707411) (lf 981879282806915083) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 16643981352) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354476007624) (lf 1117015860944044118) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007723) (lf 7674584207470803320854) (lf 1007723) (lf 1007723))) (node (node (lf 86322065875085) (lf 13691347020) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 1144016568389681204) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 101166076616740) (lf 15101321377) (lf 15101321377)) (node (lf 3391773) (lf 972867690203217952) (lf 3391773) (lf 3391773))) (node (node (lf 15235080355) (lf 774704903586414620) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 1026922976333430842) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 8781397853597086302220) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 972886382303821862) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 972874287944171562) (lf 155653)) (node (lf 29139809902627) (lf 85767544537116) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177416278150) (lf 1026922976333447226) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266394310) (lf 7674611223571009454092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95117487743109) (lf 3416479) (lf 8560289163674697580624) (lf 95117487743109)) (node (lf 97318390292621) (lf 94563771711528) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758931085) (lf 1026932871938080844) (lf 13758931085) (lf 13758931085)) (node (lf 140203773485231) (lf 828753600833699860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013756563) (lf 102263909990452) (lf 12013756563) (lf 12013756563)) (node (lf 12819308695) (lf 94563771777068) (lf 12819308695) (lf 12819308695)) (node (lf 136354476007624) (lf 1144040757645852758) (lf 136354476007624) (lf 136354476007624)) (node (lf 2089087) (lf 972868789043773462) (lf 2089087) (lf 2089087))) (node (node (lf 10805813389) (lf 123154362794068) (lf 10805813389) (lf 10805813389)) (node (lf 175926223028272) (lf 1116998268757737524) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272225) (lf 107764488560708) (lf 15101272225) (lf 15101272225)) (node (lf 3178785) (lf 972868789714862112) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3473755) (lf 972885283463266352) (lf 1335431)) (node (lf 56627600613411) (lf 8412580074508629049372) (lf 56627600613411) (lf 56627600613411)) (node (lf 119311039013063) (lf 918839882871832640) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282128667113555558440) (lf 7453340366678639755276) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385035) (lf 85771235524636) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 139646432870440) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8634103159368411021388) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 1044936278552674324) (lf 1007715) (lf 1007715))) (node (node (lf 10000416900) (lf 128652189450292) (lf 10000416900) (lf 10000416900)) (node (lf 1107989974287171734) (lf 8265060173910305767468) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245066907) (lf 9150639022727563657306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 972885281718435862) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 136348502523990) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 128649974677556) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7010429357724455305228) (lf 15772442819) (lf 15772442819)) (node (lf 3440941) (lf 1044953871544025120) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 1071965575314260038) (lf 4630618117)) (node (lf 57727649128485) (lf 1026906483659014172) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 125357211287616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 7305586274501646270484) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695903) (lf 1144000075715018763) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 1026932871938015272) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 704596) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 8560226080294565445652) (lf 958549) (lf 958549))) (node (node (lf 85231410240267290920763402) (lf 102263910219834) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 1144008871808516140) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001951) (lf 128658162139236) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178765) (lf 972865490777276442) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 1144039658738401380) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 1117012562409111604) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 7674521151578461880332) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 8560081973902582349860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598057) (lf 3482023) (lf 972888583340376132) (lf 598057)) (node (lf 6862972516324592599178) (lf 123155772080156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162635) (lf 981894675970048072) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 828750302298767380) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 126452897726504) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1035951066443415592) (lf 3959857203) (lf 3959857203)) (node (lf 119860928987282) (lf 1117021358502264916) (lf 119860928987282) (lf 119860928987282)) (node (lf 1693419988264583272) (lf 7010483406417541988374) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236565) (lf 12885426187) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117051) (lf 9371999926323713490988) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621381278) (lf 792710508485935116) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293463) (lf 936849887898239002) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 85767678656540) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 17046683700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777123) (lf 6493992581253686394892) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162439) (lf 8560081975002093977638) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 999900283755282474) (lf 286731)) (node (lf 55528894308389) (lf 1035913683047710748) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 8634058113476532584506) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 8781415867995595816972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 792728653582860428) (lf 1116987273641295912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 1117004865827668044) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983726) (lf 8560036929110215540756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3556941843) (lf 109960223064116) (lf 3556941843) (lf 3556941843)) (node (lf 16577405079) (lf 11543150636) (lf 16577405079) (lf 16577405079)) (node (lf 12765696389844703002698) (lf 16643981398) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 7305703369191469744150) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214846491) (lf 688139) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1117002666804314164) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 122058139721822) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 8560081971703559094304) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3318163) (lf 936853188446388286) (lf 1597579)) (node (lf 1324114368627277863) (lf 8043681221830785957916) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 128107132035269) (lf 1026926274868314176) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 8560181039900245147660) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187979) (lf 864776894657298443) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 981886979388424232) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 8634112166567665778764) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 972885281584218132) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 136348502523956) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 9150503889449974857772) (lf 1531963) (lf 1531963)) (node (lf 1794253) (lf 9372063002007264231514) (lf 1794253) (lf 1794253)) (node (lf 3326211) (lf 8191246163922941165590) (lf 3326211) (lf 3326211))) (node (node (lf 14966579355) (lf 1026940568519524363) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 119852807929908) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971973) (lf 7674512144379207122956) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211569) (lf 972868789983297572) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 118761215950928) (lf 11074117765)) (node (lf 58827831877675) (lf 1144000075715477532) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 9371999937318829768768) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 8559964871516177481748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139277) (lf 3489988619) (lf 139277) (lf 139277)) (node (lf 11215841098488869093392) (lf 128649974677544) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8265082710607389065360) (lf 14630469716) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 1071975468502990868) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 1053944576715079738) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 9371927868729675431980) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 139653278580836) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293453) (lf 7453232287984164061210) (lf 3293453) (lf 3293453))) (node (node (lf 106113677893777) (lf 1144042957273284714) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021381) (lf 15033172020) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909249589412) (lf 828747003226963980) (lf 125909249589412) (lf 125909249589412)) (node (lf 3277119) (lf 972881984123027492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3252619) (lf 1044953873959944260) (lf 221195)) (node (lf 8633913991695749628042) (lf 126454307012636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162629) (lf 8265123239698251857992) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324327) (lf 7674566191972782178324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 936845490254913676) (lf 327691) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1466515) (lf 15301640232) (lf 1466515) (lf 1466515)) (node (lf 1531287650685190164) (lf 1144050653250650196) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905775456473) (lf 972865490508840982) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1279039888305635348) (lf 1008916276754251848) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200686117039) (lf 918836583665713204) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 720657312494387220) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162395) (lf 7453340374375221149722) (lf 3162395) (lf 3162395))) (node (node (lf 6644097059) (lf 1116978477548240924) (lf 6644097059) (lf 6644097059)) (node (lf 56630687883331) (lf 109963645616186) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 8560027917512914272268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 855785096081817648) (lf 548899)) (node (lf 125905692565667) (lf 7527109337371195686940) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 125356808634426) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 972874285930905612) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 112155286732840) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 13690912844) (lf 6375989323) (lf 6375989323)) (node (lf 9372022478413690945710) (lf 828759098391920660) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704491029) (lf 5637570571) (lf 5704491029) (lf 5704491029)) (node (lf 12819161239) (lf 8633913990591875072044) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825607806998102042) (lf 123159932829786) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 936849887629803542) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595991) (lf 139646433132555) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272032) (lf 1053954470104891444) (lf 106115624272032) (lf 106115624272032)) (node (lf 106993846205060452603936802) (lf 5534689831825006821388) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260711) (lf 118759605141536) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 909834889216999492) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 918820091528314908) (lf 15503581351) (lf 15503581351)) (node (lf 972891882211819716) (lf 1053947873035206720) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 128108541542600) (lf 8191264172823892541452) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695889) (lf 85771235786780) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 918839882200645672) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 9150639015030982262860) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 972886381095862292) (lf 2023635) (lf 2023635))) (node (node (lf 2214780949) (lf 864793387331960843) (lf 2214780949) (lf 2214780949)) (node (lf 11585104751532957909018) (lf 1035922479140995116) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1679517) (lf 126458870415456) (lf 1679517) (lf 1679517)) (node (lf 3514795) (lf 8560226081394077073430) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 1026943867054456843) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 128649974693940) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 8781316788803793485836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 828755800930730020) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 127557845844072) (lf 13221798021)) (node (lf 96218878664867) (lf 1035913683047989276) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314768067) (lf 112163608428616) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 6272586620770541846548) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 270353) (lf 109960491499560) (lf 270353) (lf 270353)) (node (lf 106114751783085) (lf 119852807929896) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 15301640276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 828747003898052630) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776339) (lf 105562176651328) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956063) (lf 9371954890327439704108) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862863) (lf 9372063008604333998182) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 7231889373497756303386) (lf 3244303) (lf 3244303))) (node (node (lf 864779649745649808) (lf 16644137080) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 1117018059967332404) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 8191048000041778364428) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 1044953871812460580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1269899) (lf 3449251) (lf 8560226107782356140102) (lf 1269899)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 9371954905720602493000) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13503516619794991923246) (lf 8781370836397368541204) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 94561490010123) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 15704342568) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104422856248672326) (lf 1144034160575987798) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905708208312) (lf 6493992586751244533782) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 88521223397525) (lf 981896874993221643) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325179) (lf 1026922976333217844) (lf 17114325179) (lf 17114325179)) (node (lf 193520556703776) (lf 720658412006014998) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293467) (lf 8560199061995336056858) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 7379472334386467536924) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854519879) (lf 9371864826031473524794) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 128108608413863) (lf 7453232280287582666764) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 1044936279760633894) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 936849889374634032) (lf 1204357)) (node (lf 1026915284114751620) (lf 102265050841116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094345) (lf 136351925076026) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 936849886958714892) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 139275) (lf 9060122635) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 123151745187880) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 9150566957436944203852) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 891813891221798932) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 119852807651339) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096216887446) (lf 8633941012189639344172) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14698569931) (lf 9371972930014716657754) (lf 14698569931) (lf 14698569931)) (node (lf 140203706269886) (lf 7305766419586253045782) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375596055) (lf 123151745466379) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 5772050484) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 6124985642184786214924) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 8560181050895361425440) (lf 3195179) (lf 3195179)))) (node (node (node (lf 303109) (lf 3375461) (lf 1044942878038360132) (lf 303109)) (node (lf 3288670247) (lf 9150503880653881835548) (lf 3288670247) (lf 3288670247)) (node (lf 1044953874766045380) (lf 9371927879724791709760) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61030211084363) (lf 8781695091172493295628) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302663) (lf 1008892084880637963) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 12885426216) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 9372062994310682837068) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 8560199058696801173524) (lf 1728691) (lf 1728691))) (node (node (lf 153933775552532) (lf 102263641767994) (lf 153933775552532) (lf 153933775552532)) (node (lf 105015911276699) (lf 1026915279752052780) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 136354475212896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 6125039693076896153626) (lf 3227913) (lf 3227913))) (node (node (lf 6509830173) (lf 1144037459715145824) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 1008926169741606964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304034852) (lf 7010438364923710062604) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506485) (lf 7010555471708161441828) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3260783) (lf 1044953873557291070) (lf 1630343)) (node (lf 129204227498147) (lf 119857237147676) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 1026930672914825288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071985919098699946) (lf 6051252713483388846100) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 5771689995) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 704552) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704933395) (lf 15435874388) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 6051252714582900473878) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618172539944263818) (lf 105562445103168) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732696719070832476190) (lf 9371972904725949218860) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621479630) (lf 139654620758136) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162391) (lf 828759098794573850) (lf 3162391) (lf 3162391))) (node (node (lf 1008911880453079184) (lf 864776894657396764) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026932878649893058) (lf 15704342580) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029808136231) (lf 6272613637970259607564) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 8560289158177139441734) (lf 42334217805837)) (node (lf 11068532859376786292772) (lf 837764092583575592) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980293) (lf 128656283091016) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485287) (lf 7674584206371291693076) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 14161191059) (lf 14161191059)) (node (lf 12819308723) (lf 17046683688) (lf 12819308723) (lf 12819308723)) (node (lf 15034163400) (lf 1053967664244621398) (lf 15034163400) (lf 15034163400)) (node (lf 1007707) (lf 972867689532129302) (lf 1007707) (lf 1007707))) (node (node (lf 10537361557) (lf 1144026463994478603) (lf 10537361557) (lf 10537361557)) (node (lf 17114325151) (lf 918839882200645684) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179345) (lf 101166210834470) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440925) (lf 8560027928508030550048) (lf 3440925) (lf 3440925))) (node (node (lf 12013887651) (lf 8264916049926136627228) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 1035930175722389562) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 828755799320117260) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 972891879862042662) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 8560081977201117233194) (lf 286725)) (node (lf 29140078370853) (lf 85767678754844) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 12482953274) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 972870987395973132) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 3441021) (lf 1071984269159415912) (lf 95118293082253)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 1035940071327039564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452495) (lf 7674593213570546450452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 105562176487476) (lf 14161240211) (lf 14161240211)) (node (lf 16577454265) (lf 981879282806980652) (lf 16577454265) (lf 16577454265)) (node (lf 1794139) (lf 15704342614) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 8191102048734865047574) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537312397) (lf 123154631229524) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028256) (lf 1144019866924613684) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101206689) (lf 111063023444042) (lf 15101206689) (lf 15101206689)) (node (lf 3277089) (lf 8560036935707285307424) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3490139) (lf 972891880533131312) (lf 1597575)) (node (lf 1324083581899038754) (lf 8633941003393546321948) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107132035271) (lf 8633995066380284166208) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757367775272) (lf 8191210129628363997196) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647199) (lf 837755301658050588) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 864793387331960872) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 125358016593996) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 1071957876316946452) (lf 1007699) (lf 1007699))) (node (node (lf 85771907383428) (lf 1105972) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989973884518550) (lf 8412634126500250615852) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245001371) (lf 9371999951612480929882) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 7453376400973216923670) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 139647037456470) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 688180) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 7231790286609372577804) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 6494001601647080685604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 936859785516154954) (lf 4630683653)) (node (lf 7046766629) (lf 1035913683047972892) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385855918090) (lf 9371972915721065496640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609002) (lf 7674521155976508391444) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695919) (lf 94560953106443) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 1053954470104891432) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 136347495612500) (lf 114912724066449) (lf 114912724066449)) (node (lf 958517) (lf 8781587009179482718228) (lf 958517) (lf 958517))) (node (node (lf 85232590831888008332066826) (lf 981886979388424203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 8634058105779951190060) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701855) (lf 9150639028225121796196) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 6493992588950267789338) (lf 3195149) (lf 3195149))) (node (node (lf 87046201075363972919820304) (lf 1144039658134208523) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 1144034160575987764) (lf 55530505183301) (lf 55530505183301)) (node (lf 127558718603460) (lf 6051225687487578062860) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506491) (lf 855785095276511268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188989886728896516) (lf 3359091) (lf 972891881875308612) (lf 1188989886728896516)) (node (lf 8633859947400709554314) (lf 9371954881531346681884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 1008916274136924232) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 7231844334202947633172) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 126453166161960) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 1053965465221333032) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685304900) (lf 1144042956669141076) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1693419988264583272) (lf 7231844335302459260950) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236557) (lf 1144019867529101376) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 136350985551916) (lf 12953575599) (lf 12953575599)) (node (lf 1144036915530023070) (lf 101164466003980) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326231) (lf 118759605092378) (lf 3326231) (lf 3326231))) (node (node (lf 6644080675) (lf 981870486713860124) (lf 6644080675) (lf 6644080675)) (node (lf 1026932878649892996) (lf 1144050653250650164) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608643271) (lf 828752500785184780) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 1044936280029069354) (lf 548875)) (node (lf 55528894341157) (lf 10469408796) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 119859250413626) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 828759097855049740) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470540) (lf 1144008871808172072) (lf 96768634470540) (lf 96768634470540)) (node (lf 6376005711) (lf 1144026463994544204) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 8781397857995132813332) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004465171) (lf 109955995041803) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819259559) (lf 1116987273641361452) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844703002650) (lf 17046683734) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 8560081966206000955414) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214846487) (lf 1138772) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 112155823800372) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 127555697860712) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 882806692772347936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3375457) (lf 118760007991358) (lf 1335443)) (node (lf 1324114368627269666) (lf 8265042150715703230492) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128107668906181) (lf 12885590080) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 8781541968785162420236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187975) (lf 918820090991050763) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1053944574500093992) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 126457528238156) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8560172037099036901396) (lf 679987) (lf 679987))) (node (node (lf 1252047977422446610) (lf 139647037456436) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 34638576050203) (lf 9371864818334892130348) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794205) (lf 8486529217773582450784) (lf 1794205) (lf 1794205)) (node (lf 3350935) (lf 8560181045397803286550) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 14630469643) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 123151745466420) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971941) (lf 972858892767887372) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244337) (lf 8560036937906308562980) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 999913478834339920) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 981870486714236956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 136352327729216) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 5903651739295679725588) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 102263641554984) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 688168) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 15033172052) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 8560289130689348747284) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 12482723851) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 8412724198492798189612) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664121374) (lf 128658296356966) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326221) (lf 6494019610548032061466) (lf 3326221) (lf 3326221))) (node (node (lf 123705863938193) (lf 1144042956669141003) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 1117015860944044084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127558718357668) (lf 7010456379322219577356) (lf 127558718357668) (lf 127558718357668)) (node (lf 3309887) (lf 972886382169604132) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3375481) (lf 1071975471724216388) (lf 352267)) (node (lf 1417261) (lf 128653330300956) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 119860189937736) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 972865490374623252) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 1138728) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1117018059967332392) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 1026940568519524438) (lf 52232641470535) (lf 52232641470535)) (node (lf 136904835801273) (lf 8191075027137100775446) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279039888305635340) (lf 13422878792) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200686117023) (lf 102260219002932) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457250336) (lf 792714906532446228) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 7453376403172240179226) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 1144000075715117084) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 918836584202731578) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 6272640659568023879692) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359063) (lf 882806693846089776) (lf 9518817198302440800260)) (node (lf 125905692565637) (lf 837755298369716252) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 9371972912422530613306) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 8560081960708442816524) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 5637570600) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1117004865827684428) (lf 7449731147) (lf 7449731147)) (node (lf 974965) (lf 972874286467776532) (lf 974965) (lf 974965))) (node (node (lf 3556941829) (lf 9328820276) (lf 3556941829) (lf 3556941829)) (node (lf 16577454247) (lf 102266124582956) (lf 16577454247) (lf 16577454247)) (node (lf 14967070931) (lf 9150593986731289870426) (lf 14967070931) (lf 14967070931)) (node (lf 140204243271902) (lf 118759605059606) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228112411) (lf 119855827861590) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 13690830900) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 999900283084193824) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3514795) (lf 936856486981271620) (lf 1089541)) (node (lf 1035923583015338118) (lf 918820091662532636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249747652) (lf 12885606464) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 8560199054298754662412) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 85770967367708) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 105558753935400) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 9371999943915899535436) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 8191246162823429537812) (lf 2023603) (lf 2023603))) (node (node (lf 188437) (lf 864793392365174842) (lf 188437) (lf 188437)) (node (lf 11585104751532957843482) (lf 1053936877918912556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123159933714588) (lf 9371981940512506298464) (lf 123159933714588) (lf 123159933714588)) (node (lf 3383707) (lf 999917874599149590) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 1053965465221333003) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 704564) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 5903633720499123699724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 972870989006585892) (lf 3391797) (lf 3391797)))) (node (node (node (lf 882795696851353733) (lf 3457387) (lf 130856380727406) (lf 882795696851353733)) (node (lf 102816082665643) (lf 10469687324) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 9150503904843137646664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139946) (lf 7453178241490100633620) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 401425) (lf 9060384808) (lf 401425) (lf 401425)) (node (lf 106114751766673) (lf 123151745466408) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1117018059967332436) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 7305604289999667413014) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868947) (lf 105562445086784) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705567) (lf 8634103141776224976940) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862815) (lf 136355146301546) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 7305676349792728727578) (lf 3260687) (lf 3260687))) (node (node (lf 1008894837821505680) (lf 17046757502) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 1144039658134208564) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 8781343810401557757964) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 1071975469576732708) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1400971) (lf 3473785) (lf 999917877820375110) (lf 1400971)) (node (lf 26941055082509) (lf 139648446742556) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 125357748158536) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538449985582) (lf 6125057704176870785044) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10134659219) (lf 918828891312324652) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1117021358502264872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12618104422856248672278) (lf 1026943867054456918) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136904768684216) (lf 828752501456273430) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 88521223397517) (lf 1008918473160097803) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866543) (lf 1053944574500094004) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321433) (lf 101165808181280) (lf 15101321433) (lf 15101321433)) (node (lf 3326235) (lf 6125057710773940551712) (lf 3326235) (lf 3326235))) (node (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511682) (lf 102260353433658) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407143526599) (lf 7674593209172499939340) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260747) (lf 1071957877524906022) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 118759605272624) (lf 1335429)) (node (lf 125355399856260) (lf 9371783744745506291740) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 139650460008506) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738601) (lf 118759604977676) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 253969) (lf 774704900767711243) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 126450682724392) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 8634085144969901506636) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 936849887495585812) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 123154362794036) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989974287270054) (lf 105564659515436) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14698569883) (lf 126458467762266) (lf 14698569883) (lf 14698569883)) (node (lf 1148553160883421374) (lf 7305793441184017317910) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375858207) (lf 123154631229526) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 119852807913524) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 6272559594774731063308) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 972891879459389472) (lf 3260715) (lf 3260715)))) (node (node (node (lf 565253) (lf 3391845) (lf 936857586492899398) (lf 565253)) (node (lf 57727649128487) (lf 9371864809538799108124) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 8412724209487914467392) (lf 1663051) (lf 1663051)) (node (lf 61030211084331) (lf 6124994653782087483412) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1433735) (lf 1026906483658555403) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 1053952271081603112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 125351037157460) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 135255098540210) (lf 8781559987581718446100) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269787) (lf 102260219002891) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1053936877918928940) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 139653010145376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 6272613645666841002010) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777233) (lf 1144037459110920203) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 1026940568519524404) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 7231799293808627335180) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522869) (lf 7305703376888051138596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335877) (lf 3285391) (lf 7674737355146901635140) (lf 335877)) (node (lf 129205167038635) (lf 9371927859933582409756) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 13422461000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742821) (lf 6125039689778361270292) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436219409) (lf 123154362794024) (lf 5436219409) (lf 5436219409)) (node (lf 105564995960976) (lf 14630469672) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107619411) (lf 1117019159478976596) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 6125039690877872898070) (lf 2089207) (lf 2089207))) (node (node (lf 8043618171440365453450) (lf 981890280943468608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 126455380754476) (lf 12953575611) (lf 12953575611)) (node (lf 1008928926708908190) (lf 666609718516678668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 7453277323980437848090) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880453062800) (lf 900805692213231644) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 918844288368394372) (lf 1117021358502264884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 828750301761896460) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 7305703377987562766374) (lf 3195205) (lf 3195205)))) (node (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 1044953874362597450) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 900814488306286632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 136352864600136) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 972867689397911572) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 11543085067) (lf 10403111059) (lf 10403111059)) (node (lf 12416606375) (lf 1144050653250650152) (lf 12416606375) (lf 12416606375)) (node (lf 16644833497) (lf 15301640278) (lf 16644833497) (lf 16644833497)) (node (lf 1007675) (lf 828753600967917590) (lf 1007675) (lf 1007675))) (node (node (lf 10537361549) (lf 9060401236) (lf 10537361549) (lf 10537361549)) (node (lf 9371810785588751483038) (lf 105558888153140) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179297) (lf 118758396878886) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473693) (lf 6494001599448057430048) (lf 3473693) (lf 3473693))) (node (node (lf 15235113123) (lf 8633850931400998748188) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 1053944574500307002) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941351) (lf 7010528436916257636364) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 1044953871946678310) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 909828291207708714) (lf 548869)) (node (lf 55528357437477) (lf 981870486713958428) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1144016568389910586) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 8191120057635816423436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1026915279751708712) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1053954470104957004) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 972868788909555732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 1008900880973856812) (lf 12416508055) (lf 12416508055)) (node (lf 52232909840411) (lf 1117021358502264918) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 8560036930209727168534) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 720662262378037388) (lf 125351037141003) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 981894675969933364) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709622460577) (lf 114361558327376) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326241) (lf 828755800662294560) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1044953872617766960) (lf 1204363)) (node (lf 10847144907794660253730) (lf 105563585773596) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 128107668906183) (lf 112163071557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 7453367388276404027404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647215) (lf 837755301926486044) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 102260219002920) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 7453367392674450538516) (lf 1007667) (lf 1007667))) (node (node (lf 10470203524) (lf 425995) (lf 10470203524) (lf 10470203524)) (node (lf 16711688377) (lf 8633995055385167888428) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 136354072559706) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 7674737329858134196246) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 139646433148939) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 136347495596084) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 7305577262904345001996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 828753601907441700) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 118760813297738) (lf 4630814725)) (node (lf 7046832169) (lf 1053928081825890332) (lf 7046832169) (lf 7046832169)) (node (lf 99740291233317385788735498) (lf 126456722931776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 972859992816402452) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7600842271574581133446) (lf 94567328481320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416572945) (lf 13690830888) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 139646433149012) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 999917874464931860) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897477251082) (lf 1008908580441292858) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816283967642) (lf 119858310889516) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909938767) (lf 9371999957110039068772) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 7453223280784909303834) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910173) (lf 15435874315) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 1026943867054456884) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718603428) (lf 6125012663782550487052) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522875) (lf 936849888569327652) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3391859) (lf 8560226106682844512324) (lf 1138699)) (node (lf 8633913991695816810634) (lf 125354795368476) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 59928551710789) (lf 13422477384) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 7305631310497920057364) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 128652189450280) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 15033172008) (lf 1532083) (lf 1532083)) (node (lf 1531287650685304852) (lf 16643981396) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 206716307161204) (lf 7305631311597431685142) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15944730714125) (lf 109960223162440) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 139649520484396) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1044912087619141644) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 999900282681540634) (lf 3424537) (lf 3424537))) (node (node (lf 2886000675) (lf 1053928081825529884) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 7453223273088327909388) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 972885283060613162) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1116978477548339228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874311) (lf 9371927876426256826426) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7453277316283856453644) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119165653132) (lf 105557411659816) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449747535) (lf 1026932871938097228) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696787118) (lf 828755799856988180) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46732801122323) (lf 112155286732811) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819259543) (lf 1144008871808237612) (lf 12819259543) (lf 12819259543)) (node (lf 12765696389844702937114) (lf 1144050653250650198) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140204310388959) (lf 882806692101259286) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128799) (lf 136348502523988) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 112155958018100) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 118760544362566) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 891813892027105312) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1044939579503476798) (lf 1597587)) (node (lf 11745419427) (lf 109961632350236) (lf 11745419427) (lf 11745419427)) (node (lf 128107668971721) (lf 1116998268757901376) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 7674755338759085572108) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302673) (lf 85770967351324) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 12482723880) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 8781532965983954173972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 139646432870411) (lf 10671546515) (lf 10671546515)) (node (lf 32439015923739) (lf 981879282807242796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843405) (lf 125359358771296) (lf 1843405) (lf 1843405)) (node (lf 3416479) (lf 7674755344256643710998) (lf 3416479) (lf 3416479))) (node (node (lf 14966579351) (lf 1144034161180262490) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 125351037157428) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 8781397866791225835556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 1044949475108126800) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1008892084881113116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 139650862661696) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 6051225691885624573972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 105562176487464) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 136347495596072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322190992) (lf 1117015860944044116) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 8781695095570539806740) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407060603027) (lf 1116994971229945914) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 8634085127377715462188) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 136354877866086) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 828755800259641370) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 16644104312) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 1144037459110920244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 972891879727824932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3408249) (lf 972891882009526342) (lf 614411)) (node (lf 26941055131685) (lf 9150638988642703196188) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 9371927884122838220872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826438291535) (lf 8191075026037589147668) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 136348502523944) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 15435874344) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907527) (lf 14630469718) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905708339416) (lf 8560009908611962896406) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1279038238836817932) (lf 112155823800331) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325103) (lf 102260353220660) (lf 12819325103) (lf 12819325103)) (node (lf 193520556818464) (lf 1044916485665652756) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244315) (lf 7674755346455666966554) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 774704901304713244) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512367419458) (lf 8633995063081749282874) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135805324288199) (lf 828753600296828940) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 118759605190694) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 891813893100847152) (lf 1106053)) (node (lf 94569074278532) (lf 8043618171436002656284) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416069) (lf 128655343566906) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 882806691430170636) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046286980976582794) (lf 3539327) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 5771788328) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1144026463994560588) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 8560081965106489327636) (lf 958563) (lf 958563))) (node (node (lf 5704687637) (lf 9060401204) (lf 5704687637) (lf 5704687637)) (node (lf 16577454231) (lf 7527136367765052981292) (lf 16577454231) (lf 16577454231)) (node (lf 14967070923) (lf 8634103167064992415834) (lf 14967070923) (lf 14967070923)) (node (lf 140204243271870) (lf 999900282413105174) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375596059) (lf 119852807929867) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 1117004865827602484) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772459235) (lf 5903624713299868942348) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 7305793446681575456800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106501) (lf 3539297) (lf 118760410644548) (lf 106501)) (node (lf 26940786663461) (lf 8633995046589074866204) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258756) (lf 1144019866924793920) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136355080077512) (lf 8781559983183671934988) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433739) (lf 85771235803164) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 981890277923356712) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 136353133035596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 8560181044298291658772) (lf 1859795) (lf 1859795))) (node (node (lf 270359) (lf 918836583665713163) (lf 270359) (lf 270359)) (node (lf 11585104749883086422042) (lf 11543412780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 128657893703776) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1044953870872936470) (lf 3178761) (lf 3178761))) (node (node (lf 4362346527) (lf 15033491552) (lf 4362346527) (lf 4362346527)) (node (lf 14161633475) (lf 136347495612468) (lf 14161633475) (lf 14161633475)) (node (lf 107598678058756990325784612) (lf 6272568601973985820684) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 8560054952304818077732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3162479) (lf 972885284402790462) (lf 1237127)) (node (lf 129204361732267) (lf 1144000075715493916) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 981894675970031688) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857655943338) (lf 972862191839690772) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 663569) (lf 5637472267) (lf 663569) (lf 663569)) (node (lf 864788446912544912) (lf 126450683002920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1144039658134208596) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 7453178242589612261398) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 105562176667712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 125355869110316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202699612367) (lf 139653681234026) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 7453250302382673575962) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453079196) (lf 17046683659) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907571875973) (lf 15435874356) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365639) (lf 6051252709085342334988) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506497) (lf 8781695104366632828964) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1663115) (lf 3506553) (lf 1044953874094161990) (lf 1663115)) (node (lf 59926672416805) (lf 9372062967922403770396) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027432139) (lf 9150611991234194735176) (lf 14027432139) (lf 14027432139)) (node (lf 13503584176538181550126) (lf 6493992585651732906004) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403094675) (lf 94563637493771) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1144042956669141032) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 15033172054) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 7305649325995941199894) (lf 1040507) (lf 1040507))) (node (node (lf 10805813403) (lf 13690830859) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866527) (lf 12482723892) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321425) (lf 792723702625468452) (lf 15101321425) (lf 15101321425)) (node (lf 3375389) (lf 828752502127362080) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 774704903452196892) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 981886979388637242) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 8560036924712169029644) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 972885282792177702) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 999900284157935664) (lf 1597573)) (node (lf 1026915284114751620) (lf 7527136358968959959068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 109964048269376) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731139051561) (lf 1044936278015803404) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385041) (lf 85770967089180) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 426024) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 123158993305676) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 118759605043220) (lf 974931) (lf 974931))) (node (node (lf 85771907383428) (lf 123154631229492) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989974287270038) (lf 109962706092076) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14698504347) (lf 9371981937213971415130) (lf 14698504347) (lf 14698504347)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371))) (node (node (lf 10805829787) (lf 1106006) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 125351037141044) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 6493920523659648335884) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 8560226086891635212320) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 118760544862278) (lf 1409392645)) (node (lf 7046766631) (lf 85767679016988) (lf 7046766631) (lf 7046766631)) (node (lf 58829979623499) (lf 8634085138372831739968) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 6493929535256949604372) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695879) (lf 10470088732) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 13422362664) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 126450683002964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 991349) (lf 972891878654083092) (lf 991349) (lf 991349))) (node (node (lf 50031738724379) (lf 102263910203450) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 11543429164) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001999) (lf 9372063005305799114848) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 828750302701420570) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293661) (lf 15301640203) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 1053962166686400564) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474425509) (lf 7305586270103599759372) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 7453277329477995986980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 3309935) (lf 972886384317087812) (lf 335889)) (node (lf 129205167055019) (lf 8412724189696705167388) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 1117002666804412488) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 6272613642368306118676) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715085) (lf 123151745089547) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 1144034160575987752) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 1144040757645852756) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 6493974572352735019030) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 981890277923356683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 128654404042796) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479582) (lf 666609718919331852) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227927) (lf 882806692369694746) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 918820090991149084) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1144042956669141044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 7453205258689818394636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 972874287675736102) (lf 3227973) (lf 3227973)))) (node (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 8781695125257353756746) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 918828887084204072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027432133) (lf 139651399532616) (lf 14027432133) (lf 14027432133)) (node (lf 131407411994799) (lf 8560027921910960783380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013723795) (lf 102263641554996) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 918828887084269612) (lf 12416606359) (lf 12416606359)) (node (lf 16644776136) (lf 1144039658134208598) (lf 16644776136) (lf 16644776136)) (node (lf 1007725) (lf 7305658333195195957270) (lf 1007725) (lf 1007725))) (node (node (lf 88521223348365) (lf 5772050443) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1053947873035026484) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 101166881923120) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490077) (lf 828753601639006240) (lf 3490077) (lf 3490077))) (node (node (lf 8338730055520019054755) (lf 94568469331996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 12482936890) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 7305676342096147333132) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 8781695105466144456742) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p39041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20290bc0b305b947f606a849123f943ae11d82cf21d6456a90ac4890746484e20883f0a423035424b85d523f91d4e3a980a8a41f0094063520d85761a3a905c2b50d1d1d4e3a992098e760192903c58709a11d663ac80a8a40b02bc901c0c105b548063208446a3ff1cec40151fd848e104c39351fb8e9e02a28fcd15d044d47ae8f580a8a3ef030434748679106219c35751f58b0e108c26851f38e761eb28f8c381059d47be2b484bca3db062405780c10e0a0d641bf82dca2e345c411551eb8eaa1f2e42e87caa3d3030416e51e784da0b5a8b2c01501524594391479f90561e7a8f2c0f523c1478e06284d0a16b15a424690b4a3c3015c0d78130a3bb015c07a91dc8fbf21ac3ef51df80ae47760d081308fdb1f3c3f651db87120b728ecc82b0ee545be8b780a8a3af012c14291d583de085a3a8c7510151459e19680a922ce050a85ac0a9097a42d43a751d3a35e0e1a8e8c0e105ad473e1c48324a39b0c041ca519f809e467a8e5c6e10651472639d8746849b0cb412651c789ba14e428651c58a7234c28e1c1a9055a0df28ddc0c1237546a635f91a8a3830b141c351bf86a20e0a8dec8910f83220c3e051bb815e0b728dcc6ed065146de07282dca36b201c3e7874c87fb016c24f83a907f91d2e3cf882b0e9546ce070828705ad46c615582dca31701c40708287231546be43887d48e531ca44034a478222045c52346e58dca46b6380886f11062202373c6bf09b21b9a399c733102146ae269856ea3531b24372481f9106207a438c87310e11d5e3ab80a8a34f206c41a88949017220c40551a58d8a0b8c17a470b8da2150438551a385c60bca397c72f0e012236447888d227d468625180c6a33f07b410b519d81661a3a8cdc24f0f3702a48b2879a8f3321ec3cc519983ce176c116479190d61e4239dc86b0e75465e1bf82cea2e702a48b9812c8f7f223c3df519581ce161c0ed51938d8a0bcc89e86e48f571e6c3d582ca8e8b21f43a25191a2ae0b2a852c6af0e024294432518f8e6a1c2a8c6c6bf0e6a44fa8c5c04b012146263c7918790fa1e6a8b8d1710f2146160c58165015201fc8b7c74f10f61d0a3c6c0cf04ea0b2a396c7ed0e5302a439687588e431e343ca87210e521cdc3f5916e8fcf1d4c054472781521d3c3a987210e4e1cdc3f3916fa2de01928c1c39d230302a41f8875322ff21ac3f3517d8f2a20ac3f5517b83ce089a8bcc3a309e20fd2164c07d059245de3a287ab90fa1eaa8bac077093a031a3afc86b0ebd45ce3af917190d61d4a166c0a90eae0b343d7c7290f5d45be00383f08eb721ec3ad516d84162c2a3b8c85d0ee145ae1058cf4a2c345843c6516990f61e323b6c87d0ed91f8e43d87e2a2cf1db48b2c87d0ea1458e1c6837c82b701cc0ad47618ec221743c9516190f61cda110c0750441434603b90d0a2bf1ca43ca4851910621428aec79501521ca43ab42218566099a10cc219003a08820afc07302bd456e0f3822482bf03f40af51598592455e05487a910f61d3a8aac059056e07b411a51538d921c248a8d0950dc5453e02d83a90801453600f8031042d452e36791498e121cd6446873510ff21fc380514780e6057a894d1290f7d45160fb81f90d79450e31586ee8dcf139c40886e70e671ccc43b5141837615ba89fc6c92255445e88b87bea27b21bc3dac8830f691cc643887310faa0e0a89dc2bf070544e639091378ffe12e289ac6d9064e1bca899d0d5006544c60e08384a25f15ac896c80b110620ba895c6f70e151ede3db83850e621f52894c88f0f65449e17a90d78e02435c3db51258d7e1b9a891c77b101b21cc406481d903a223c3bb51218daa1c5a88fc0e70731447641288350f89446e4049119911e207288bc88f10d944562798809102b223c40a511386860d141768264a223442c35e510f8ef6443643987b6a21700b401785a6a21307f415a8264a20f0acc131510585620992881c56b09a721c443988308993132405984d2a2031b0c26b84e4a1ff006c01783dca1fb0d0c1a3807503de0acc13250fb8956077287cc363068543de29781d703aa068c1c850f581f20472858c3b1216143ce03b84a507621172878ccb70c2232b2877c11d005a0872876c2cb21d71e3443d87a8a1d302bc059855ca1cf02cc06181d4a1cb016c1fe50e38fd2438642e8760a1bf17942f786bca1bb02e405f8032a1b71b042dd90d98e0220fc86bc873110943560f881f30d79434e02d84a507f94346253845ca19f1b542ad50cd80b61bbc36b8404a1971bb428150c9895e031a863c0fb09c5431625081dd834a15720ebc1dd015e075a861c4f70de9430636a86f2a17f15fc85ec4a109a142ee06081d8a173039485bc38f05b942d643d87fea1670abc34850b180ee129422a50af834a15e40ea50ab80ee0eac855455f893e016c20e83a907fd156e2af80c30ab542b60d2857f09421582855c475093a1152845c7010706220444187d28e5f221439887b711021cbc437908aa1531bec21f865f0a16429e380881d214b223c43f50a3856a099a850c1f504c5427e35f86e50b6a4276437883d910620f284dc6fb0cce426613d87a58e021e944318886a12f1bec21f8510a12b21b4849c88f1119424635f86cd0dcd423e0828158a11b1afc845c6e70d420bca844c66115e5421e37d853909ba142a371c6bf0dc5) (ReplayFast.packedGroup 6 0x47a68f481d287670ed41d986bca2cf01b414f91668f3701b414f832d0f354bde8b08226a52f012494b5275871e49d297ac2ad07124bb2979d22307b94bc624f83fea5df458411252b5a56a08a2976c0e905b94bae21083fea5d3123441a52e780ae06b406352e5900e12f2971c6810e294b862cb85c4a5bf0a740f3806d25bb1f9c96dc79104494b6615782daa497015c92552d78182074a96ac38d25a70ab48db52d18afe0762967c32d053e1dac3cc92cd001e0942966c32d032a050a965c2e7068d4b261c482ad05b90d861b080c6a19306c486452c78d221a3c962c59d0cb14b0e1ce83eea58304c401790e4a55b12bc95652bf862e0c3c35e52bd8956101295dc2970ba619ca864c2bb21914ae62558402a56f165c32c52b5a2fa0fca959c1ad23f94ac61d492af89564392956c71325194aae1718330a55311b403f52a7a23220b42b552a59c52175471a52a38a5e0f72950c03104394a7e24f90e4a53b17ac202529b8b864a663768636a52f038c0c2848101254a561d490e4a527087c01883dea52320d43ac87370fda489c032528f89e204b2946c2bb0d214a2e2bd84d0a5131c4c2b292878a52158a942c16102494a0e4158674a5030ea4202527f8b9e101293ec7130ac949ee25683a907fd49e61bf81daa4ef0e741f852758b0a076a939c49f080949c63ec8700a4df0aec936c4ad018d49ae1d4842107c149a63ff84b6a4cf43642dc52478b860f82920c79f049d48f607381d48f570a543d552378e0248ce3ec8384a4470ebc1d686bca43b065c41a5219891e12e2909c29504de1eae0f187ab049d1cd639a8706a4232204419856a8593033c0208275059148063fe8880a3fb03d409851fb884e100a8f8c6ed0c690c8e04a853301210c6e18d86b5064547be115917d07e10b2603482c8a31f01a4920518d8dee463a8c2c0cd230945e606e923ca2a701bc8fe50f7852e4842877c491246d43ae14b90ea849b01b4126488f81ae488a445c48d23dd222614c91f0910f01bc900488580de48ca441c2a3243921f6249917890f71bdc8c648738a6643da435c04f21dd21a602d924690c7122c909486180d2486242fc04f042d215e37b91528c931be432446478df2191a322c6f90c89190e37c86428a271bec289450f8df6143a285c6fb0a1516de36085b68b731b042dc414380d6050a040c0690101093e036824e828b01ac0a2414980d6052203ec06900f9110e0378442828f01ac0a3444180de1102222c06f088901fe034807e85ef1b1417b42f58d8a0bd217cc6c505f113ae36184ea89d31b0c27444e78d86139a179c6c505e509460368250888f01bc22347078dee1c1a198c6fd0661144637d85108a1b1bec28643378dfa0cda19ac6fd06690cce37e83328dd31afc37444e58d861392384c6f70e111c3637b870c8b771b042dd45b38d8216ca2dac6c10b69206643988188ecf21cc3b3483f90e620fa42ac88310d11fe644187f88f43220c3d0477991061de2392c86b0e491e264358788906b21ec8fd471f90f61c7a3f7c87b10ad1f6e43d87ee8fb31f6c3ec47c78fb61f1a3dec7db0f791e9e3ed87a68f031f6c3c047698fb61da2419c8351065209641a8824903720d440d4811906a20423fec8350ff91dfe41a877e909f218c42a484990c621223fdc8630ff5210643188408e57223c39547cf911e213a2c9c7cf0b2521763e78860909b1f3c42648078f9e201a3f0c7cf0fc120ae415885e909720ac425478b90561e2a414c85d10511e1642e87848e4721f439147dd90fa1f72380c88b0e012206444870090d322043804865910e1c0241cc8850e011abe43486ae8e57219435745939072164a00ac72b00291c9639280148e471c8c00a471f8e3e0052932c32d032a0a7c1ab51a38d8a468a8e3c6fb238d1c2e37b870aa21301d4884510580ea4412883c075220d43ee2be90faa1eb013c87a50bf81ce42fa22ac07708a902660388098812b01c404a445780ee115a22dc07708b508d602c823484d701d4135426380ea098a132c07504c9099e03a8266a14301d4850426980ea09a21ffc05b07fd024e0388092812301c4048409780e2025a098c0570261423e039908e82b301cc0ac415780e6055a0aec07302b9100602d84008807016c20150d38762434a931c5a30065291e5238b74a18b15fc86251eb8b0e075a2a3c5490a8e47ac1ad5261834a15f40ea525f8afa075a202c05b080949762be81a50ac5496e8738562a3b3039c26647cd90561f323cad1d90f29496635987188fef1f3c3fb52578e861dae43d876aa4ab01a40678275008201f2929c28f24a3038416e524f805e0f8a926c07303564912925c1a1018d492605780b30ac91e6e3cd8250a14701d485151f7856a1a4a284c50921491d5606191f681531d54054524781d2127c063524581d2490e25080c6a48345bc040523f855e0b7291ec411097148ee13682caa27301b48b9474f815244e43a752398fc61cda91bc06f0e5a485291ac76d0fc948ce1d19200a2e345c4054515b853a456a918c0e9245948be3f287f190fa1fc2916c0750552031a22cc07708b148ae054874f10f61cdc032800523f148a607281d4a44f001c1f7445d80ee1172912c0590556031a911c417096d48760ca806b24394886059921f818a0b6a90ec0f322e5483e907845ca43716a410d5219806e)) (q (ReplayFast.packedGroup 6 0x196aa50c5f327f93e2e7c5823b1f09527e06180b303b5527633e859d0c05526e23e949987561152a4bc0f102ce0512a4ac6dd0e2d524e2919146a923141c0a4548f832603cc096548d83361d5aa45c0df02ea0242a44c3b90d79521e14e822ca90b06640965483844e1e5c42e8672a9034d4c374547d8952192c1dc8456973f1b345cf852919dd2e7e36586cd1a021a7c35f948106960dcc6028b9f0a6e1c4ca3e859d0d421a7c98b8655087a0924285911d06612e7e36387150cd219ec6828b9f0d361a7421f865f10ca213c32154818d9a1a7c36386cb1a021afc38c87170a6e19eca3e547f909e208aa3ecd0521522e7e2978c92941304c419248af915e044408b8a42915f28240898b9e913f51f444f8117115d51f608981111221207602c82350052031a0b6c81d02d951ee36d87148c37198c30d5273886e49cc21d54798d560bdaa3bc58f0b6551d634f86a1285951ce36e83690e31186e1e2861b0b65516e2ca945aa707171c2e28053270551c62cb82570ca951be29e850aa8db023c146546b87a20f5c019524f8036493aa34c665040e0b1413f5467809a0262962c07700ea4b1286bc6c521ad51967f3840d1fd1518e36b86f0a8c3215435284e6a5ef4bdc032545f9012205427a545d82264e52a2dc6290b89516613a8dfa9b7b51646e184611b79516623284691e41515e14e8834a7834f042b746af8d5e515640884e4a8a710fc84354518aba1c6aa27c6690e11513643787b52349512e17a94498f7a21e4892544780e201d414654458b6a510e42087b8a883396c0b28d98a87f14a40ea50d7a1ae468aa1ec86f28771ed48d14e5f8b1e16d2729c0751ca650ec0b281671cbd50ee729807100ea36740b18ddaa87310fc3215437822e0bd4a149432a86b045ca19c4d909cd50c6a18811302222452a18c8a3022e22caa17c43f0c8d50b6273942b85ea50a63de8812a84f01c4013801900e6048c0c35425803200a410b54238bc61af2a10c865108216ca729c07100ea01cc6e48f3d02d2394aa0fc28d283b02dc05582dca63b124498e541b803200a410e534fa69e1912a0cc6fd10a9505e1719126a82b14f428654138e66139aa08c0b701560b6a9add35b1071503e9c084e49bc3059c6f0540d9d3e3d940b38e1ca8170ac40fa8234a8130aac9fe514b8dee1984335914aa80f07ec0fe86bca80b14e4a01c81f280320bc2b753ff80da0a543ab53fd83da08d29fdc0af099d4fe624883a307ea48bc22353f781d2133a38fc1e10e3d4bae1d492eaa7eb03941c782d6a7e712541d185db07e94fc6037849310694fbe1238ff2a7db0a8c0ce87e6841f08e40f0820ea7d706a419e8156a7d31b3c38453e781ca068c06353e581ca4f8e0d280c6a7c340dc20b904aa7bf12b420153dd85520b6a9edc2a927b5403e80782a92045486e136921aa7b70a049ecc1ef04c54f5e1c287d30faa1ed4438908c911b223443653d5a13a1b8a9e9c58f0b714f4623284611b494f3e3fb8014a79b039c06f8daaa797190490953c9806e119403f53c78a0e11029e2c04f02454f0e0c980f3028547fe8ff84b8a78320cc44053bf8c8219d29dec0750566031a077c0ef01e636529ddc103228d4ee63918738a76f1f4c1c253b580a64ece2e1821ca763014c019459f8b3e4ebe36f86bca75b02cc05887130d1d4eae14a81e304de093a9d4c4990ba20fc29c4c4a527114e9e32293a5869609241a053a38d3a1c1a16fc0e101290b6616f80b105b14e8688687d4a73f06041c9539d86ba0b9c1a0539b97c22a7c30e8bd0a733424c38353978b1a16d29cac4d709cd4e3e26b938ea727150438593918ade20cc44a538f8e16139c40688928243049c00d8120a71b1b0c432538b81c6133a9c4c3b107fd0f96362886487b70f6c00f83e4a70f038c04a5385809a11f49c1c3ab07b94e064088880a6ff14f42b753338cba4cca9bec80b107a16cc35484e4a6f70f2423945138a92144a9bcc35106694dde432884f0c8d4dd635b85c70b8a014c1d683dc8f871f0c88691a4a6e709741a35365a6ca139a9b8c5970ca54dbe0e78392a6db0d2c1a1536b8efe22029b4c59b00654d9e29e850ea6cb20449b1c87722494d86035806f26624d7e26c935d90424d6e40684e6a6b31b24892535785660df23eec3cf0fba20029aac59b0b3200ca9a9d1af07094d4608d816ea69f213c432534d86960e129a5c7bf0eed4d2612e8654a68f1c0434d9124a68b21fc17187bf066d4d0e12e8340a6830b8c19b533f83de0992999c06f00da4cca99ed1ad22494cee0358069037e05b299cd1c7266f208499ac87122494cce2c78646a6631364288532f8fd645fc8af87e70016089a996c06f092a20d2995c07101be031a994c01b042d4c9e1d4841f21c94c960268092a6470cb41ad5321809e0872968c0e725a14c7e3a287e4a63b0e8c209923987e248e403241cd8956067c9868523039a1572921c1a501ce490a98dc4f110fa438c0965319807a0354123841900c94c5e2ce8652a62b0a641c087570f9a0d5a989ce370bb638a2988c5290a5e056400d8092a61f069c07e8156a61b148c847530b8ba219ca984c5c307c54c1e068804308da0202982c2db018a1332981c1a1071a076a980c1ad0261498e2d29262a5ff14142ae52fd8bea17ec35e52fb82fe012409352f98dba1c520e9c18103a5) (q (ReplayFast.packedGroup 6 0x106c83b41eb83d6182c46e41eb83d6016c7598eb500ae390c2be81371ccd39ee20394bc83d7101c05f80ad0822104c0f58ec91d864a2c76641eb8c16101c0f594bd081a104473d8ea891bb018c46e4e7b9d0a52ec73d4e8580b23a14722c23911b907ae208805703d615dc75f857d1c8a39aa760c53102b107ae76385811d8107a60f581e90e5517662ec86e30e5621b2305c5670c1553d63818562a9d7163c32e85b4a9d316542e351858042005c29981249f0718dc31a89518b2a172a46ac06b2309182e4a888d50c1e3e0ca74860a91df1fc43c7460ba9d6103446a860b1f06101c2b680bf015a016401184d11ff64194a798fcf047223baa79c5c3264153ae7c18407017e02b402d94f291ab3e0c20380bf015a016ca7588d529e7134483754eb88263e0c203856d017e02b428184d12101182e7c18407017e02b4a75860b082653c62688ec2a9df1ed417c460b9f06101c05f80ad00b653ba303c60b0d62181aa75cf83080e02fc056805b29d653be2688eb0a9d73e0c203840d297a3aa4a75856d0c6d53b605d80ad03b553ae02c8e850c1e15b42e18e7b047223bca74d1030dd1537678781371f1953162069034a48f009400b9246a977170ca604f839f061044203856d00b6015c2808f29026a3acaa26c73322013e0e05d80ad1f0650060c081d49f07101c2b685011f0548e609b8f969f37016c02b8ee7026a399a7c4c6c90e0d3bc622686529ddb0d4489f4ee387461102744c0bb004214cc0ac4e4990de38f63da82f29333082c8d14983a89a1ba24a8c40711ab15b42804873817602b40ed94e68adb25442b686ed10e602ec0568021002e076c09194e68e431edc8d2456d8e42260c09a8137017621cc05681db12a215b4259805b0042005c27d8435077a266471e812329ae235271ec4d709d2272e40594009333008400b812329ae23724c1c721026a04dc4c1856d0966016c4b48999086a25f41de856f225a13aa4e1c013000a48e2390c56d01ae260c05d8873015a076c05f805b00b2015c4e18eed1dde3b9c76e8563047e122c2ea872104560a941518ef10e263b8a4e1c05900ae008400b81390246392c71e823f29b9260e05d88730ada02fc02d805900ae3e2472485631306182430586b90e260c924c1c0bb015a076c02d806311b2238ca6e83e908363e6a48ec6d50de1233620b8f1c90e7008400b812300ae25447d486ed0dd6016419086b906360d74a5d80bf017602b427d85630c5a18ac744891d29ce07544cf8021002e048ca73838d036a02fc05e8691069602b401288cd0ade21cc296882d08aa424c329870b139619744e148cd8042005c09194e7071a233248ec021002e048c4c1891d022e3a82466c8cd122224b436186f72781233600b8023043a5314a6488cca98b1b1437e93c0a3e7104420b90309fbb4c7c03f4fa98db20c9c3784f8980b6104420d907a92a344d44a84f79822e13aa4a8cfa90db223a437780bb015a076c05e801700463c0c11c823b1ef20874316895105ba3e227d4c56d226a02ec05681db1f07016c02b84111e5204dc7cc48cf80b601647d482411fb92326a2182f28ae347cc165456d817653a405681db29d639242b6857100b63c0c4648f9d1f3253b47d194c50baa08fc47148c980ae04dca6e8f31047e53b479b4571a9d202ec05681db29d639242b68017004608747818f7900b2015c11c88dd119e2324a6e85711dd620bc41b81350f6a1f6417a838505c20d2c1924f7980ae3bee77d81371ef13c0e02c80571e0604dc7c154e9864e53a2a76c0bf015a53b2724c0bf01763922a76c62d09a153aea7483270ada015c79a80bb015a076c09b8fa0a9d315b405f80bb20a21bcc724c6d50ac515b605f80bb0ada158c72454e780ae538ea7194e5826e04e472054e39cc6538609a8ee0a97f08b43b0812c9e0b008400b81229c9302ec0568e491e0a52faa6fc1371f29537646e81c1119d3c1605d856d017e158ca6e94d50ada02ec05f8563015a392602b8021002e3c1419381db1dda04e40918e489e0b15b405d80bf0ac602ec0568021002e04d409b832703b6048c7374e8980b2015c01080171e0a04d40918e88a9bb1bb4217904ca7334e6441654d58db21bc2a63c7d9112d25ae3da82f492a325ac0e089509c8b04dc09c8e448adb531c376856d11b2237446a8327119e07042b8882f101652e446454cb817a02b416e4f7d847e091c7be456d8daa0c9c2b6493b8a5a075244fc363072915b60108017024602ec05681db299a532ca6b889f0ada53544a9489f9276045c47f456d8042005c09194d70ada24444c18571105e20dc3da87d9234609041c3456d817e02ec44f8117123a15b441b87d9070a0d2c38c94db8a5a1572a6bc0591ce208fc72e54cba996535c4db54d99d2e08fc74054d7838253564ab89051262534e08b94d1a972533ea1491a4a99b016402b837305ce0c92a65c9830382254aa63c6d50de213ec21794bb298d532611d82391f71531e05d80ad03b6015c78981371f21531602d80592987165430454c1802e008c10e54bfa09a52f605f80ad09a152ee02c805706d20c6aa5cc117272952de14b91f8a96b1c8411354b384d652c61738342a92f069c098525781a2065c0b385072552495ca4b54af83c252b61528226a95712dca54d2091005529e3ef87f2a94b12b41ff54a38b3a) (ReplayFast.packedGroup 6 0x541e32e8a66aa0b197469754ff8cba334aa7ec4e729f71ab417a53458dfa4d12a7cc6f729e71b2499e51ada35a1ba2a78c6cd26792dd637e86f916e953b637b86f917bd52ae5e8865d17b54c2606b94aaa2cf014c9844f8b832a459a3cdc1950f353df67be8f8aa9c30374167531b83364c6a991c29f26454c2e24c930aa2f3123c8bc50ef81ae43ba875c0d521d5533635c83429e5319747944f2589663c926e8c19f1ba14c0e07293029f2f01047cb54bd82725382a48c19729214aa606892a8a7cf0ab49f353118a624c42289c4dd0a25093614f824c9117036c445488981b22222443c495110d22162488884a3330a848cc4ef989123be2744c1ab1d1139ee0d58e7a8123038404840cd807e0332a5dc2af2171525e07e9496a5a3069496848618196218278ec1ab1e391e262f38788a61b06ac98651098c9a4422850c2b1214152d62ed8f30a95b1aa4288549380d601b49a05487816202cc132803108ad50fe2579401856a031a9e9c4ab264d4d8e19e8394a5b71bdc37d89b0a5471ad41a05257841a09f2399c7332121491e31386f10602181291cc2e7063946161b18716a2b30da4a4a51518c26081c3329396a20b00b400d821ca12b115495b49c3938608a2830c5970b8d40c617986ad09c93e6e06a8f309e8712a415a864f0d193cc64e194b49e5b079ca434f2b809e0492794c3c927a537866f08d430cc632c26f0c65f0cba3292467c8cf1bc23d0a793c6d30d9a1b446a94f2588224172791c6df0b2a180a790c347050243f2305d4f90c153c7608294929e1707bc10d4f018d9245443834ef9873e11842204ee98bd65292772c1f5220911fe23f84c89db3041429391469d13129c29285609ba305dca1f81588d1701dc02b83190622451435e83b900651a2634480c50d15370e12e82888f131ac435b91450e3f0aac11a4091850601340484481873a122c2368043260e463c3a3812b22fe0fba0f5c6630b6503c62ed94ac80c3015c20380611e1603c42088f31297a03c47858061080e015c20692a31e4503c678580611e4a03c420380bf015a009400b8f27080e103420880bb015a015c29981eb03aa3ba20f5c0571e3a11fc77240f19e4a3c2c03081eb007210442098f290902101c2958e891ba2117c203805900ae3c847808f331b863b6423d924700d203340788f2f0e3e3be2240cf29080e1e242408f209e53101c05f80ad004a005c793c4cb07ba3c82792c581080e018478592a31e43015c20684111e413c6e26c84e49e1704d40f54f098e0e42548924eff8f1e089238fc74307461c7a77bc7310dd13b562bd92fe9cf714940ac4dd1817e02b41074dbf89c61af2467c16902c63742466c6b30d760c923c4c025002e120c1ee420f8b02134204ac47509990186030805b03d6015c09a8f1080c301840f5813500b6015c7944061880e23340f58f9b230a016c02b8f1d1cf652ec467813500c23c9c7858ef720c23c6c1078dbf206202540ba80f11da9083e02b805b00b204d477f8039015a01a413a8f0902c20444930820f1e561e2424693ec9e13078414b8f2d25b61d1a04ac05700b6016477f8297080e3c7479380ad002e40c40ba8f091daa1dcc3b8806b032a1ebc054848905963c94136847d012940c605d80ad0b060752784c05700b6016477f8297017e02f4011816102ea3b540358195259a05140a18f090a0a0caca4d82631e4a09b4244915906fe40c2830c38b20613cb613a807c9cf704d402d80571e4e106c79648cd9f3607ac73d813500b6015c4668f269cf7161473d505da0ba105c20c9072a0bb417420d9060a30b0e3ca6550318b0653b27cdc1eb206204247cd5031827207aa40dc6cd09e6206c9b148cfa99a016c46782391f7903360b480cc91bb01b40f38722819b033403f4729808a495a0f5c8dd03d6160473d81eb8e52105c0f5805b1e0a3ac27cbc27501013c762c394bc8e5307ac39488dd00b640c48c292391e3a160c7cb4f1d80b6015c09b8f1ca473016c82e841b280241828c2c407017e02b4268805b0e5207ac46e80571e3a161c91c4e438b2a17120f5ce43082210340f58729080e53ec05f80ad00ae3c847ccc52f09a1390e2038729081a104405f80ad00ae390c2668f209c87018ca7e81ea8e53101c012801707ba008400b81230a5e1ca47cc8e43080e237420991852803101c8655185817e02b4a78472988223e6225dc72909753e6672188dd00b63e647828eb100b6106c75b86ed080e13fa7e7c7330dd13e6646e85811cf53aae3de82f89c87016c7218f051d35390e2038025002e0f74299847f004210440928e9c91bb101c0128021002e2374297853107ba049475548dd91ba101c05f80ad099611fc7218eab80b63acc2068eaa9c87101c46e80bf015a461426548dd83d6016c01194ff2a0a50047e788dd0c1641bc7cc84170ad2390c82f4fcfa9f2016402b8023081a10448328ffb1e6253cc2788fcf04722362a00c0bb015a5002a82c021002e14c408f55038dc644f417a5501871e4bb2a7fc05b1d66104475f54fd89e22362a7dc4f1133d53e62088413210153de0f391f8a2f70a748bd54cd857e08ec4675449911a46a2951c025002e4a8a945c27523213fe636a86ee9f9b0544a584eb58dba53320f5cf0503d53a16a2491a49c8b1a8417a4e43a9e639147e648dd80b601647fc460ba0de)))) (q (q (ReplayFast.packedGroup 6 0xad438b563f85ce0dcc36e963f06495a76062855cab070b9cac183730dba5a6e1a091090d7949661b99258ad330d8c38c56978756115ab4ac43f2c655a4e176859b0d795a466ab866116cd4a9e29c92a7210d598eb31865f0cc22ca2b47c4b5163d5a362c8866b274e4fa2595d68d0cbe1984595568d96c2199c65955f9849257e2b45d6630cbe3262b44c1cb07295a1e17082f294130d741738a08ad0b081417956838cc22d42b40c5491f1159fe30486052cfb12b4872567b818206c4889567986965912b19c6f910fe4464432884f0a7a4d9ca37813d0d521a7c323918d049258cab3bc5411e01558eab18d28aceb435410b559d89ba5672b22c6d905ce5912aabd5570f4559ce2a48cf69a4b1bdc37d8d24ace30b9c1b98342acdf0924b36c2e706e60d02b01c6fb2c0559ae42a87d3070d39ce0eb8e72acd3183c2e4564586860d040a5814d2c89599eb24816eabc74e741ae95e2accb15048a056639962199c5af56618a7a14e4684565f8756116ab2ec13d16a9596e6a1866516bd596636695b8aa5354a434d86a72895595e1898348acab46a471ed09f10de1aac71e48c98d422322b29c8252ca3198c440564faa9a1ba2b26c1bb02d5592e10582f8ac931b143bd8781221a1c0435382f4ab2b14f4aca4a85841a082c5425479a21a51e2b23c53d2c0959167728a08ac8708341058a8aac83152429e8cf8ac7f3b941a0563d868e0d0c1598264aa531afca94563b8d7e4cf2b1cc23b1fd933ce36486cd19e558de36586cd1a0558d612493768dcb1afc372563386960d12b18c0c302b1550e0df9542ac5f1ae41a05529ab7220e43509528ac5b4494100954c95c30814570562b840e2a6ab14c2e706de0d02ab0d561227d589e17396258db21af2b11c6c510a91cc639886e2998b421c662562185ce0d22b0fc881104a421c66353d58cba4f54a3b561d89ba3312b0dd087173558663328854a8ab515442156178a6205641a3561589b2135c67856138792446ab08d0d928ed583e08b84e6ac1b045cad0472f8d8634945ef8b631ab21bec332820d0e5d57fe3de95feac17198c1e4940e907f20fc3ea5609827a09241a356078d9656e2b02c66b0d9e1c1ab01c4d9281d33d62a48cf4ac03081c84f55ff8d420bcaafec1172add57ee124828eabf304f41a255a5841a5692a15d42b09d557de173939d06ba1b641938ee5063957d62a08706abe70fa430a912510ea21242ee53698b9a171c1ec9368abe30d2c89d55efa8860be2af6c6f70d9256e2af5c61d15a157a63ec91c0abcf149c35e540f8d86503aaeec6c32bba2202af2d3a105f1578e7729238abc355ac17b55df80f205c2aeec8112971576ea1594b8abb304f40b555d58daa1c52599c6f91642575459955d780960262aeac65f2ba552261db94889d573aac38055d390ca213cae94b258cba2c92ae9c5910cd6190a651c6610cbe2bfa5aac2e706ba0d0a593cb550cca198c5934b5596aa199c6514b258cc2197c59247fd91021ff423955d1823655baae7c04b012557360df9236ab97210c42287bd1022572c17b556fa8ea55baae5c6ad09d1572632f865d194d571e10082f2ab8b1ad487c55c380f20a42ae0c20b159556fe3dd87bd10221c0435284e8ab7b0dccaddc6dd0e3153eea7d84e8ab731b1499e49cb8a82272c9ca55b7a70213aaadac2e70b3d56ce2a093c0ab630ec42528456a46748cc44b52a3a5461c62ad7c65d10a956b617395ab86e20d02ad4c3472b4f0d040d48158ab4b1be42c7865d2b4743642da55a1aa9a4492acfd54d0dc556762a4850aab3706ec51155998d3e44aaacbc02f08b956562a08cecab271b2499a559193aa26dc2a0899e9f073e0c2e6558f855209aaac6c02d005e09ac062845caaf303040619578ab1706a41be5589805e007c09144c5898a031a8e9d1d322491b9e08b86e6ab0f1ab4179558386e6560aac2c11b2279560e36e871ca25344a495554178dfa1b14a0b511786a246a488b92aaab032044421513da34a44f48d454ad89520ad4abc4699a95a1a5c34c864728fe1442a56c87f26ee4464a56557f8db61832abec3b907561712abdc1fd03de171aabcc26b00621172abbc6c9266e552aabac3d528b555ce18f9571834e03f40ac556fa24a55b643794fd8f6a202ca7e556b8d5a139aab4c0e709a1392672486e8aacf0d2c384556590de1ba2722c855107221bc8868e450dc5558e8438d0caac30d2c09e8342aabf06fc0b8555d8c4e390aaadd38109d155661708342aaaf443417c55558cd631e2aa9c66b1a6555463358cdaaa9f19ac5eb554da9de21baaa5c4d928dd446e26c933122361392aa4c53d2891551e1058af4aa8b03743a75543870e46bc371536589ae4d92aa0d10d104154fe08986e6aa7b007c10e553b833e0e52a9cc2d5052154de06081da89a7134c374488d911a4492a9ac5910cd61922a99c351180954c605e8032a6cb046c9b2552f87aa172a9b2c6cd26c954b61ec82150b9554ae539811b19cd54a688682f4aa4f1afc3618ba6aa4b067c06355238baa3c029bbc6f926ed548637b885510de46a2485c0611215547e15482dcaa3b21bc371551b823654662759517a8520be24b3c06112cd54560df816aaa2310bca88551383ea0ac413555118846181aa87c6d50e3154360df8c4caa0f541c536550b833e0762a84c1ef0439) (q (ReplayFast.packedGroup 6 0x30a461b8c3b164e312a386c53d0d8621543868891274555ae08b8839224e2034ab5470d8a7a215443f889122321f3c38694150c8a0d2cafc56f1822e3aaab2dd65b0cc219745ab5399a73215bab74c58f0c89555e106955704f9584637c9610adcf4e8417a547fa24212bca8744c5894e1572260c4c10989190ea3f8642a4db016c936547789d25604a3b544585e6183ca2256a390aa1f4c0e093c10a6e4d34a874b2789ba5a8a592cb25164d5b9629c856eadc70ecc2024f298df21b0c86c8f28adb3012409156cf822e5462b65c5c500a6085aa2fc4d728bd2c8e2968b22ad7b18b47fc4b238a662c8ab5dc6cd26712c8e5918bcb2d762e92923c595248d5aee3618bbf2cc621fc88c96bca8a3031415a9450ad4b039c0ed80c3099d5a4e9ca84f5026615bab45c6bf29f149ce27e9272abd30704af48700acf7129c22c5605a2321432ab1c1c12781518600e96caa25f0f0c25a8b2fa25e3c6a595c4b518b92c8e59596730a5a2cbca308b22a22710fcab14b23a2262c8c3628b2b0a665812b34d46b0b895816692966310fe1f3c440882510aa22441739669027a5814694968d1a395816b3796330a7a505421f9605190959be8e38c972dc6331aae3c2e12b8d518659585952c4e14ccb34814d28c216549ba9626a2973b94599c30106812cbe29685332cf62cac3138b230d8a0b9cb3786f92cc622044128b2f166632e4b718d2896675a2c59c4b2f8df222044128b2f22965a4a597d68b16662c8421f8b2ead2750545a3514b8df221fc3e78881104a452ca0a8d1cad1733a437c887f0f9e452c66d567b8a5a444e299966316461b1467091132cdf04f4b678b2b05ce58f4b13961b805a00c427151139a4a22044128d57282a3482591cb2b2c362c8c88981512cf5576e08b95da9647586c2998b230d8a34dc37c87010f4e59bab39c3732c8959be6208b5115ce0814162966f04f5586e69e85331a6e14b4b0d8cccacd30b9c36c963d00625a4ab0dc6c51a26327c26c967321515186aae83d109c549660598562a2270d8c8894d1f8dee1be46ac4ccf8ad620bc4059460998b2154448870c9983129c22b4ba387864402595c52d16552e4e37c8854965714cc595952717262e8c5e18bbf29e22eaa5dbd4f917892e8e5958ba3174e14cc5cb8bcd2a4e13645ee8bb721512e8e2998b2b2a4e33146608bbf174649645c98b8d087e2204412961a974749645d14cc58a662caca9396bb19832e4c5df94f117592cae2998cc11656349a651cb6105ce0d0c1a5912b0d42328c1794b2b9656331436292589947081457a4b2b998a1b14b528b2b1102580c1de88251a765b9409e82e719453316b5286c5165622044128ccf19c6322c21f8cc4998314cc6608ccb2d161b1468f83732cda092469086f910fe4cf43e7869d0c8a19a4a4a4d1fad161b146928d1f0d3e4cf268fd68b0d8a349441c8871221a503c1de96d92dce1a843658d1f0b2a59a2b73cd252b715b66362968b29f14dde0f796a0998314cc66093770d8a4964b6c56698dd259a417955838b2a172292cc6fb2ce204f4b318881104a5b9c29b92592b055b66b6c96632dd15bbe235856aadd30b9c26c86fb0d8a2204b018825077a328c09e9415238e425c68456d9acc60b9c37d86c51102580c41283bd194604f4a0a91c7192d4dde9bb8d371646136437d86c51102209464f90972c3f04f4b3853a78a6e1c629bbc2e70df61b145918881104a587c26c93a7087e425c09e834704924ddc34e86c5107221c4371860f2db14e9eaf68ca0a297452c3358591274d587e69c8b232bd933066448cc12c3d5b761de85cc99833334b7486fb0d8a59c4b36813d0492220441291c72dba3302b0fcc89199a5ba437d86c52dde10fcb0f86c52c655bbe17386fb0d8a3394364853d11024634412834b068604f48e38cc0addb07041c356eb85520e52b59c50b2d661442407c3c3096a139423787fb101d59a61009668a207440c89256e9add2199c32f8b34add3321c3308b20adbf59c40a5814d2dbd43f685396e699475b3c87e85ca9727328c5c98b08adcf136428656e5a82a4cc465d843f1ab15b8e26c9096adc3007401883dcadbf4e7477286dd14115b7621f8698adb71a7ca0756d9ad9e43f42e353af8b2a4ebaabbc43f2aed349637c8d24adaf4d1c3de82f30d4e1a8499e541589b25052591d6d70cbe198459156d7993a199c5a756d58d4e0bcab69cce10cc22cdab68c4e5211b204c40887bd10ee4232664c6fb0df23322b67c6b90b3658f2b66c2c507055b2e0168122ad2700b42719692ad935aa41a056c78a8214f467756c582620c6ab3dc6d506c65a6489084af0aba02d4b3d56c388b25b0625384a92ba95ace09e96b2977f1bec37c8bbe976f14e45db56bfad7e2f1429c8bb8ad7f150429e8baaad7b2ed45ca8bc128a62f6ab5dd663172a2f045ed969517c55adeb5b8a9ead732a7c3108b88ad6f185c5eb51ad8d7e46b25c9c66717255ad61a1834500ea5aa2b59c5372b895ac6039807506895abe25781dcad5b02ac05a81db284d58feb38814d2ce258fc0a58130ad5701844b656a985da0bbc0195113868a0d0c03a86b52225449e3629126ab8b5714b4c56a78df621fc88c91c70a22308c21f8c32ad4b1bec37c8d22ad4714e4854534790f24d1ab50c2a904c959ee0d5967aa2270d8c88983452d3f) (ReplayFast.packedGroup 6 0x10f4170852d040206cc14382dd015e03948a3818702120bdc3d987bd223221e43748d5b1a4e225cb20850a83670a34042817d0306061406381b305fe13e462a44718b2e196425486910a62165c32c84a90cd202c415782bb0a5a51b426785970cb211541db85970cb251b414680790b860804307843d17ba326c36c862d0d7a0b846688bdf1a2e11c464c8c8917e2552caa091a288e332bc17987b90f661fec84991191ab212d423883c317fe336c1a893e89ab33174aa58c6c995f307c6168caf1871345e6388c41193e33346088d1707860d44376905697bf34f463f8ce919722f7c1e184b51a8f1bb481a4d2383ce1e6a68bcc711882327c6668c1107860d448144bdf9a7a31fc6748cb9096a2f7a668cbe317822f2c5c48ba5172a32be29e912e993708046578cd11ab634ec6938c1b1a9e14f48d186cf1935340e37191a92c6d33ee3658d0299a32f24371886f0f6a468c6068c0519a23072657ccaf17c133462a48f00995f2ddc5f18b8106a2215a651c28f0512021491f4c9b8f661ef484988790e0e1b8c6ad4bdd8a5a2f7262acf9302723a7a5eec59704ba195432c84a90a6611541db8bdc98772e5425a8b8897bf0f0c8324bdd84ba0b9cb36859f251a0d021b0c35f06c12f3629984548c37163c30d4bc98d921b346864bc58a922ed25dbc6df0c092ece37b86f919c92c8e1e48b22972f2d941068be0970b1ef4ac34b69ac0a21fa5a9d4c70e112d3e3f8880096871b5c27b9142967b14c4284437786ee052c1a14b23878e315244bc4d92c391cbe1ba969f0681142639795f71646225c39785091a8a58fc6a386c919a233ec26b854105ce14b45a18d16961f2c3c84845099646596c28486f90e5e33f459cc6bf29e11cbe173872e919323242da472f967a1cbc59c8b4f041a1994284963f1a721b24b2a861d15c92ce63978b3d0a1258fc32e8b390d8251145a94b6182a20d0a5a5c54916892cf63978bc9167a1cbc5838bad0d9a397a59ec72f112e2f32584c05325252c168d384f48e5f2c24582872f0a122c8c37d9565167a596cb2c4b09960a142459c8b0896872d148924b398cba57b2584cb050e5e142432e86fb16122ce43609671027a5aec541820b2dad2c2632e8b08967359645a14b098d825112582cb050e5e14245848b38969313645a2c86f10da207c84995610a192ce65d986cd224a2ecc437881f2cba471a587c86f10da21dc405881510665a4a584cb050e5e142459c8b030cba1b045848b0f14f21874a904b098d9a2c225a0d6bb17692ce62848b410d922ce454f4b41960a1cbc2848b55027a5b7cb5d8bb896132c2487c4b398b1e197459c4b09827a4ce2582c72f0df614243608b051612199444088250df62ecc8e394f3027a59c45ef488d8d922232582c72f0a1258fc32e86c129f21414b5f865d0df61b04ab18b8491271c2cac988928e5f142439786c90dee2c142968b41168a1974adc4b418cca4cf2582c72f0e061424360852d160a19945db4b398c3a5802397c5092c7e225c2968d2516721cbc32e8b412ab22f8a5a0cb4b2aca2f1259cc6bf167233945d495eb2b49142644b8b231a92225c2848d3a8e1b1b7c5044509912e58ac360963f1a3e14b43868b6916c22d242c796330a122d02386c2e7112e58ac360963f1a3e57e443f91190e021ef442a88910a5a1c346ac8bdd1a4614f4a0a813d19451c3636088972c7e347cb1595f910fe1f3c88c8855112214b46ad968d2c8a14cc64d8b97195e1c34a0a8c3b2b4a1b7c334813d1dca183c30281fd2c79591636096951e5208345e1562b8cca19745b055f9912e339aafbcb231a5d559636086652889556636096d710aa580c2d79564aaa7037425c5445841a5b5a9d1c7db0e854e4606e829b2321397e32e8a9b186e187472f509d82a259c213dc24904f5397e371909d1cbd4cf6360933ca41f50a42745113ac0a1eca852d689018d33b61e483c718a5312e124864695ef51147fc489795ee2c8c44b8d2e986f0834b154897abee225a619c80b2729225e57b96730a5a59141a58c411a2634f45e58b51041a33dc36884dd0a9244ac4488893112e1ed440c87d9070a0be409984f4977b543ca3f855c972301dc9074b7faaa634f257bd5f715ed2c9e29c8d0c964b4e448954af78a5a2c8c2998af7164a59cc6928b7f177a56545938b9118471b145e84b9190aa5a544488c3719f52c9e5928c8f17221b445934bbd9952351c67f8bd509ba14e436290a896ff346c67695950da22ef4593c6c52cf2463257bcb230a6659cc29693a30d822c946928b2716fe2bdcb4a870110fe1e9c88c8c3317660b9c61d824915b22cf41068c2298671b0442a8891186d2bde3608d2510fe446457b8b6328a62d0a57bc6c11a4a21fc88c87010f4e444c5ef8d09041a471c09e82e7068e2bdc1248c23858a09ea5bfcb25164e2dfc3608d25164a21544488c228a1321fc88c885511221b4438591c72ab21422611cc3719252dfe3608d2518952c9e3608d25164e308c5bf969516352dfe360969510aa1c0443f8b7f186622443de9119041a1c2c8e3834b027a5a1c1a14c238a7a1b046128c230b1e1b4426e918d2d4e4294aacc34b027a55629d1cb230a6659cc2968d2518721b0459288550fa659141a591309897325c29c9562987714f41a08347069604f48c6869f0a1930deb3c870a964f))) (q (ReplayFast.packedGroup 6 0x26e04d899e82170d2c9d340bb81aa019204dc0bb013614dc2b6810b015a076c27e80570042005c4ab410b813614dc05d80bf0aba22d4085856d124a3ad4ac8805900ae0da419282e1022a253c366944b0a5a229208ad4d3131e02ec0568057125a24ec775410b813614dc46c409b916a51cc48b89b70a72026c0dd81c1115214b44ae409b936e564445a891712ca02b405d81db0a7e026c75a893129a6254a04dc917015a02ec0ed805b0042005c4c88917015a02ec0ed897d116a259402b8ee1013608fc19486ed1ddd026e48b80ad0176076c02d80571dce13b42778d73136e564445a89650a7e25f436280610bb244c43ea87d10ece07a409d81150216026c032873722d2089411480a307d64ee204dc6c500ae35cc0f4805b1dce02f404f809b01aa032c1128edf1b6a1e3c8d987231db60e9c178872a8bb322d4ac8834b0e3114fe29f854300c2016c02c80571136241475a81c111fe1bf44be89951ae23b84773891109de13b41c2838706960d3411d90f701aa543c1928f3112560b842ec49958382016c0108017132313c409a81231ccd25f602d805900ae3b742788f809223242c02d87d30faa1f5c40588711066424449586ed12224404b86857292cb51cc05d80ad00ae008400b81db12af048c723492d8d9a3a1248bc8b52b2202ec056805711b2414479a81371f42076c1c5871891b315b427e48b5916a236437084fc91e316749a448d99e0a23c448b88d9022e25f246cc8f1134615b44ca88b5136e02ec056892d0dda0c9c46c895703b60704a6b492d817602b483348f1936e23c4495892d0a8215b2478cf05116a276405d89b7015a15b44ca854113aa076c4b2887303821bb447894d7022e26424eac0bb015a0c9c83348b59e0a02fc05d8563136e015c4ea97271e0a02fc05d8563015a015cb8e89951c8e07540b088b4ae3b015cb8e57278a825c72b92d4c72a815c8e27e8e46916b14b445a572181ba0e1aa6fd4df1e2d5c7e21e8652ae33193c22b5591817e02ec36e85632b225c6437080570042005c09184fd2e3b3cd409a8ec6ab231b74ac8571b89ae13caa91c5db2a4527664db89d9017e02ec2b1898f0042005c09184fd022e3b1a833c93b29cd26962069066932b26dc4d285410a7a2652b8cc6d9139d27664ec85411345436686c81eaae2f046c27557158d721ac419057138dfa0b8c39553b9a7720192a09d4130dc55c464059100ae1f016c02c80570dbe3f4435c8324ac5f4d2412e962eae1b0ef42598434ae170ad4a0394b2ae1317fc8d354e185365382991c19526455ba632e96e8a95b193ca564f97819e3e5a607c6f7181d306637b8c18a3db0a9c8f65315831e4c52923c6d7248d45f62ed93f322fa08aab0cc6c12c3156de36195b6ae0f0b5416980c6ae0b014487f811eae071b5438a82bb2a1d5c0608891a4adff43fc6ac56fd8db61a1c38b56fb82364692b7cc0e72341443e88791a4adef1c5c15a872f068a040c0ac5353a6a61b8ab7ac2e328970444a2556f3855e4f92b73c36d06d6031ab6fd6e72a815b360df856ead4f355432f8cb6ad3f3a7c09a8f14ad2b0a4414782d304d554e60429538ad2701340288186a33b02c48ce56878caa42843065679abf20b6ab39c2e306a21edab2ec6b30d6a041ab2cc5cd0b8e16641ee5531816e54c27eac6b90d620c7a2fec5fd0d793f4636f86089f973f2c7e88fd4acab166c10985c6ac8b55ec135563f816254dab1bc0f727893c9e019814d2d6933ee7938cfaac671504908562b86161af2199c2e3066558760d58186ac0b2a5454883c31525082610491a298331bf437c8c18ab271bf45bc4c0f8df61bf46074c258cce1984612545984924aaa900c1a32672076a834c07300ea0d1a407c3512d9911be25a880f08de1a949005003a0d2415a800d00128b23eca7dac0772b25384e2b08e8903620d0a6f4cde92006384c1398fc09bd337a413782751c0937a66f482711f690cce1a883329fa31c147e85069a0d21c1483656018552099aafcc2a9055e1952afbc2a904c54a4e2cb85c7252657ae02985c4a553010c95455b98d7207c4b6555a58352451a994c02d2651564e1d58032aa431afca90558788b616641d585ca9c8f3bac73681371c8d3bae09a81391dd55596159826aaac319041275301876e115268ac32126020c72012c597004933c6b208cf10a8234523dbc7b705e5549e3629526aab30adc11a554b85761a4aaa0c351070953e681690510e0a4152a79c6df237a1af2a64c66704fd397e72f94c91f4d53c610282c504f1511610291a2a68b0c8499ec1010d794ce605880af06f94a4e2cb865923aa171a8dec2e92379397e1208e5e804b009432a51bd85d600ca7f0c23f048e3f828d3c2b904693c263648f0893773fbc11c8fc8935f0d4489591bd066926964dd89af0a722692897d02104763fca81ac6c5268940a61a883309cbf53247ed4d5980a2048a68bc6d9195d334607c80fb0d79333e08b89ca995f0bac18e4ca383460df264dc247047e3f6a5efc6c3199d11c6a1e91a8804b165c01285c50cb214b41d584a917990096651860f0a62165c32c84a90b8611c4aae867f28b617a4296853319a2156c5ee85330b2e19642968455076e1af4012837d05f602bc0d182dd09f20a340d9c18518a900965ee85330b2e19642968455005e0edc35e802500ee) (q (ReplayFast.packedGroup 6 0x176c1ce849907e917a62f49422a58f108477452c5881a10448324c0b8df2302a617c5691f0d2cb63328663165930ae12382411fa52fe6615835117f12e0e6178a2902362e0a4fbc533024127be58089f7022e27ba580c11102262c02605c6fb0dfa302a754d3d11d513ae69628eb908d236aa962c46d08c236a2897c0d72952245a82ec4ad2e1217fc01884049f77014c1f14fad809204927d2c461122e190440087f108853dd60288124922f118448b4e8b854a08fc9154e57895a1012729d1b509713936a059409051d35a615093be802300441f74a0b847e09147d3499d948a045c505498d993644ba4c2c117022628424adc245047e3dd24aac4d926ba142a451d4d9114608ec74549478206055a49acfa51f59248e333827c882b1054837491f88f6145c71e421f87c200c410f4919803a00c41f04915883a1712484c6fd0df2252a16bc2d71251240e0dc88810efe05aa467c8cf1cad22ce088952885af0b5cafe898c8c870ca418f432f887e197c321850a85af274c16b80b900560cbc20248a78836106475448a3847e091c740432f8c1e3ea49658fbb016a02ac0ed807100e600640138123030e50c403b8909065e24d4962892305c622cc4a3891912950cbe48480b50156076c00c8027024601c403981872862229c48a890305c6247c45181bf1ca60cbc72649039206250caee893e914f01c403981870dfa35a46af8d6b02ca229a49ad2c513092426484895b12aa534c49a498580e201cc00c80270246061ca18892305ea1eec3da877f0fa622cc82e8947130a534c4ce48b3916e22cca6988a6a0bb01dc0df8e532a2a39a41c2863f065a252a491c07100e6061c03b891f1146248c48cc1bf1ca618fc7344915816a02ac0ed807100e600640138123030e50c48938919122a3efe9ca86c327013ef636b86ee9f770b5c05c802b13a643945a184049f6344742884f4580ee01d4a514f398d6a1ae43014ef3a58e195a6f1c2e32dbd1cb6307841320b90b5e05b80ab13a65d2c16b82dd288d0b5e476974b015602dc16b8245048e01dc0388067003201d40148073042e5d347dc8fbf1e8a3ef46f18fb1046a0c1c18084910746104c06585cf1de63eec1f88193053e1cb2727d4411c9d375e6eb8f3902ce396aba6c0b70156006401482d7042e3e92ba5c60f1f513e9611f8247048a3e926ecc1671bb15d266cc85af1b494b2e03a8073259548d643e923529215bce36d859d2de55d1e30e820b2a9a46a2ba2c6f92e87197c42a574185060ab41a381a9018d5b9e30e96e6ae7f00cc0aa96b4a6c74d8c14652e58b2e00bc12e82ef26924adc1a384a902aa1152950c07500ee4ada946c25d1b8645ae14780e101252d4e19f86bc85cb0d445a99540821b0b9408682f4978f12a49464b4d8a4a0772583d2e50e812a6e54d8bc7040e2c1a570c05325420f82542ca8515c22d324f5c20b13d52b568b58ad4ae7b1aac179573b82a22d52852d7072149232633288c8ae7309749ce573783de23fab08c65d2c21268e06e89a2ae6b1b7c19257338b3a1952b98c25d04c2086ab97c20b08e15cb6a3995e722b15caeabe8456ab8b06940cf95c4ad370cfc986969aae53167433d8654ae4f0dec098571d876e148422e570d863a0c840d69345026154761b18390919308344644d479a8e41929bed37d2a395bce33d8602adcf082c46456978cf64562923d2472241579e25796f2ab2319ecaea5533895e129c98b4fe38db619ec3024fad9f5a08ec11c8fc29f5b3eb41208fe2932303541238990838b15a40e254d781aa0a5405442c987020a6416454b5806200a4011801d2d91513629e8f88960b135c368870b0a822c12760c5291d814ee61cf8443294e0f3a88ad10109ae44529d3d5e7068d39ee12e834506821ae40818e7b0cb143b613a80cf21d9371e0b481631b8d4e2e151822aa3df175415191eea51f1264a5a51b3871e48fa8b1c0cb00c9455e0c780db0eb1419e344868d095e1c627d0c2b504d53e6e24f84029f035b9c38c4f358d862152782cc352a663432728ce511b35395e6d68e5702ca39b2728ce5102ca3972550cf151e0a2be2545caed154208345454bd3840a081c5e94f159e2a2bac3088aee9e2b185c30e8d409e0b35243098d4e9dd704dc78a4ee7846a0c248a24edd806e01f276dd0d526413ad607981449ccf501c1314e3f9d86104475b4e3d894e52626dac50502b135cea0391069ae30e8c24883f0996702bc06184cc945b1274b4b49d9a45a4e724eac06d00d637224dbc5c1043d268e14d915729c1267e2478275272126560998da093230a5416747e18fc21d324c7ca31145a14f4515497d8b2a259631385c692bb12941d8840492af174ca578797109a188a4a9d32f07e2253e006801323f124ee1579217216524c621691f0925b1984339492b893619e2464c92b0d3a2322495ce3d0dc515c606a857100c9245e24484b8843f014c10f49118462085a2a5c54b015124163348856872f0d9c1cb48ff80a63ed246cc4792715231e27b86ee916b51349ac48a9852e3e6a452caf31137197c56347d58cc632ca3b3c25f04aa1422395c1a322c517660bc81588adb01d4038828b118d14fe2f992ea89df01d415880c6874f12441d183ee84cf107495841fd84ce098c0fe865285e303f473d422983364a3a0f4c139026e38fa08ac5970ca9) (ReplayFast.packedGroup 6 0x34c0c481ad1b460a9c0d38d9500d61f9c8bf91fb09fe101c21693bf07e1540621384fea3f7173c2ed91fb1b4d42de8f683fd1b6203040d0819f034a068c6c98d951b5e368c85b8da11b365dfc06a80d71b3e54046d5577f854e1c14035818901861d64441885d09e219dc6d385cf23f50ff66d083fd1b5947b67458dac87fb3a2c1fe8d9b216e5382745c499091e12546d38dab1b52108c86943fd8ba608fc152818923da364c0d08d9701a63a2c20384130832106c6d38da507fa36aa8f6c2a5031204dc6cb819f034a068c6ca8daf1b4601ac11591710f2603543e591ed1b3d42de09b8d971b4202bc060977f01aa42dabc0c4f107e55dfe0d18da3054e06946d787050936067c6ca806b031202a43ac87cb10ba19dc2e7940b296f4c8c6ce52bb885e481a85bd0b71b3d49be05785ed25b2502c147400d801a36741fa85cf2815458614082da8ce3016c16b80c7277a0a4c15b82ad1b3a366c6cf806d03ce49bc11380d5296e1e5c338885d08364aec6d5864122c236a2bbec2a5047e121c255849f094a19dc6d78dab1b52106c06b8cc10a8a12f2bbdc0d70ea55c7632a971caef317fc72b577385ae5dccbbbd2091b455dce14c82a72ee55dd614a82a12ee7367c6d980e9094648924e1c413047e17544e15771894e36ba9d9c78909160aac06b84112ee65dc401a803b007a36646d281ed27655dce39b873b0fc60fc42e7940b046a367401681f706260c6435e8da32e9a06240ce81951b5e365429194b5228d5dc620880d709164e2ca4b8d9500d65dbc2e785ed07e236cc8bf83131b460a9c0ca87e6aedf5024b0c8d98aedb0394925574989120e7c22149579b325d244ab5751880e10641ff83a91b4949be16b85d50ba6369c9378db28ac7031406087030e0a36bcba88562aed70ac46ce806d0556367c15c8db30526031406080dd091e1d643a8885d0eda19cc33b86410e061c146d48daf0aca14142928d9501de5da61968148801f0664a5f87e722e61e44007822ca97f002400594beaecf0adc5168d9aa91f08b43b0948eaecb0a5413782caa67b03fc99e5763a64e36b2bb0c0e52ebf04dc6cb575d9b5225746d3575b9b565d662118daca51306c494457578c7209aabaac28105b15d4e2088dab2ea315ec6d6574f831e0a6441a574d80da0a7c3f356df814202942458489091a123c6d38da91b5e36cc03b895d2bce12fc6cf5231852e0a746cf92311b39586611c95299b4253de1838d9aa763488c9d854e1860e364aa6cc0fd026152a66c994a3a92e3652a41cd9f0482037414d940b059609bc6ce45438a8612f2a20d3cd0822090401d938aa8630e246d05423a36e4ffe1c78da0a77f0e746d2538b81ae01929c0c0dd097921665168d9b01ba1fbc3ff885922fe20ac24c8411097a150c2e7940b27fa367415b93ff1b464c2e0cc92f79b261d3e1838da08a87104424c8863242a0fcc3a78da90a861ff46d75209860236828c6d0d31b4d44fe3ac91f90fee004c2234d5f80da53da516c0dd054a08ec446c411251d213623a8a2c8ce302742e9823d22f61e5c42e86710c7219046d48d5f21e519c61a585d3047a0a5c95d8671093608ac3cb884d111a1892745c5d310f63a2a6afc189014a357c2599161279a365c0c58191227d4586252805b0ba608f414b93bd1b3a45ec3cb916910ba1cdc33986392b6211d471ed3191b49357e0528dab0f62369c71e91611abe368a8b0c19d032a44fe6d785251b2938f61d884a52162117422f863909724aec41588049abf357c6ca81970a2e36ba6afc5251b5e066c6c98d5d860636822facdab0b9e0a5c43d82d7057e48ac245848f091a369c6d98daf00b612fc6cb80eb2192368c09b8d93035e17d4869487b8002002c97b44bf8b9e016c2ff85eb1b3636c414b823d05ae12fc9218dab083633046d4887b21a533060378489245521ee2f58db10bfe366c11e85cf10f6368c48f8da52716458498c45f587ee0b5c11e85f50b9e016c9c591690e6e019401a8131020253ca43dc5eb09561c4c92e891f087512fe2f58db10bfe366c11e82970b9e0ad4343867f1b3a01b40f3917b23f21e5c40384bf217e36ac24490d31b5112fe0d284ab080e158c2b3857f1b56122425f8da908be56c23fec48b10f621643f7917f0ffe0fc4aa9839b00260e7422f87fd1b4921ee14d80dd091619cc33b86390e0621ec1f8917f100612f42b38e891b2a06540c9892d9b460c4c6c9487b8736330429590d08ffb1ec46d8829b091638f466085250c7236548b38195032636646d18d930626366c2ed823729051d3e1ce8da5001a0e6c3d88db10536037424587590eae1d3c42e879f08be1ff433985cf0bb6366c8b38d992756502c6ce47fd87460e746ae8d5f0cbe1ff23d8c7b110f6091ca70487b848e1ec42e8840f053603742458d5d1abe0b2c43d83f10fd645fc425882b1006188c312930b0cee24b425e961910fe22443e793330fce0d4c2a2913e90f70a6c06e87b105961744207848b001a46341f987eb22fe212c41588030fce189433b892d097a0d4c2a2887aa31b003414d80dd0f620b2c2e8840f09163574904880310b21f9c25e8677125a150c36883532319482600380dd081e48223d8c5d1081e0a6c06e848b0f5a1ea43d8917f0fde201c9d483f3261619dcaa984bd07360e8c2a0863908be36a46608daea6bb))))) (q (q (q (ReplayFast.packedGroup 6 0x4a247908d99275a1a3c346803b047236bc38885690e56173c053809f0d7a4bf42f48da71b62104498e93091b52117ca3e52899b360a8c6d18725054a36cc9ab92891b5d4d5e6cd829d1b3a0a946d9864f1b5218e41518da3132a0cf46ca832b0e4a00849188dab014e03b428394910eea1fdc223844507464f44bb18da6932b366c14b8d9f01de009c14987250546368c01093e71b2e031c14e8d9d054a36cc016826b220e0b549ab82eb29ee1cae0808a7a8e4b366c14e8d9d052e367c1518da3054a36cc149802d01de5584392872b06fa09ac1758d97071219349a28317132a364a392c2a51b6612a46d484ad1b4e0e8c2578daf00420a746ce82971b3e0a8c6d180a7014603b4017801b004e0cacb54833d1b2a141ca48876f0eea1fdc22386391e4236640f08724aac30a946d984a91b5212b46d383a3095e36bc14e8d9d052e367c1518da301460a4c076802d0d020994135828106560cf46cc8d9503c252443b7872580761c92918c2a51b6603bc2519230aa035dd414e8d9aa9ef1c4432686bca97706741818da2a953066c0cb94a8a96f04c46c951b3806210144ae8e57080212ac6d48db300de52dc6cd948f03ea367415081ed1b3236bc06b8db1048a00ec8d9892d8336067449654b783be523ca518db0a16b064485a54a38ba60a9411f82270f2e201c42e977ca91f109c6d65423884a4a7a9dfc631154236c29d9c2a509e2176ca4752d3855e031c16e84af28e54ad614f8d9ca537123c15387e6a533368c8abc1991b260654a5148dd81de04c205dc23b01751a2e03b84a711ba36cc94c8d971b4e369420384b301de10d48ab85cf0bb6366ca0482ab244a1e2402a940b046a00b4bb0971d0d16364a8abc39d09160fc409b87ed1b42364c9d994971b360c0c6ca82a51b4601ac8ab5299896603bc07284330afa4ffc0ed48dd9b4e369420384b3055e10d446e94231b2d237646e81371b26015c8f0801b005e04042f194f291bb00f41ce848b01ae3d0c9568d9d1b4601b40c7829f0ea61d4409b8d932ede47846cd80ed11b949d617581012c55468615791a0a4df03a407792751b410046008819d0322368c6cb943125a5004620880d709320a8403680a9106a1d6487087370fda49bc94c85db1b3650246cc803b00ca5dbc6c984f1002208a294cc06d0542126493780d70eae457c3ac87ed08221c9cbc08d932ede46646cd526f81ae1d643f6841101de173c39397811b2604c417581012c324ebc8828d98a30710248c151fb854255823cdc5cf0f36366c8fac2ab1c9a0b6a3cdc5cf0916035c07785db1b6612bc157868d255a18e46d191f1245a031c6ce807303ce1e6c6ca51f180ae364c6d094bb2ebd0ff6036826f2321083e8af8f2c81df03bc1078dab23ea369c06184172efe36b2077c20f1b5603bc24695011b5d03be9378d9701de01ac6ca81a714f503be1078dab01ae47ec0778d9b03120ff46d8823f29ee48aa1fed1f51b4e0ff46d985eb1b4236b421391f0a4df083c6d580d723f603bc6cd8189033e068c6ca8da300d60a8c915823b1b420ff46cf94bb1b6547ee2e791f51b4e083c6d580ef1b360624061926f23f60ffc9c4839b075236a46d2806f27a200f46d687e70ea61f7c11f83cf1b4236c42d49298a4df03bca7b8d9aa3f7173c6d691f51b4e03bc6cd8189084e107c6d88da5047e00f43a9806f23f547d61078dab01de366c0c480c30182122c8fa8d93035a069c0d781a11b4636546d78d97054601ac2b480db0fce02a441a917f0f961ffc20884b724de36b41fe8db32536173c2ea86911b621c0c2168da51d723d0ca5b529b9e620fc411f839d1b6210b46d2526f81de366c8fa8d93035a368c1518189034e3654035820f1b5606846cb80db0822122c3f3917f1b5a4a6c2ed926f1b654a6e79883f1047208fc1ce8d991b4236c494d8da4a4df47d46c980ef1b3606b40d780c30182173c2ea86911b62543c31a520788124b0a8fad75f041e36ac24580ef1b36067c0d281a31b2a36bc6d180d709e2220a4a9c42f1b59083e4a98db11b5a10bc06180af041d47be9038d9692a703bc6cd93bf12a6034c6cb81a11b2606946d781a31b4647bc6d380c3015e47d46d651ef847e175420984f123de004c95a4953a77e03bc6cd823f031249bc6d385d50826254ca7bc2a329ee368a937c0ef1b3608fc9df818924de36a4037975907fa36cca7b8da3054645c42e793dea9ef068c0d694f6aeff4c9c6d25709a80e09aa9dfd5011b5e125c9df8da6aa0306bc0d294f7aebe364a9dfc4931b5249bebac90d2a3f725746d451b3883649ba85bc29b059d03be3a780ee83ef17cc11a40ef81de0ff46d940ef9b2603040fb97091b4e04dc6cb8da1033e06940d18d9501de36bc6d191fb045107de0fb8a7b826e364a0fbc1ed03ea36740fb90b7015e365c0cf81a31b2a0d246d18da1065a46cc53d526f891a1d4a53dcd9d1b32367c145826f14f547ee3ae8765230e1fb48fd81df03da07d46cc8d9d049a09b413793f51b3d47ee11a97090b9e17b46d38db1092e104cbc050b7a5ee03041fe813700c636cc6cb90b7033e06940f693fd01de36bcb8485cf1b4e08a427884970eca1fb41f951ed854e5dda85bcd99048a09046d8926f1b3d0ff66d683fd216e365a1fec1371b263684a7b80c323da0ff46d881371b26368437695011b4e) (ReplayFast.packedGroup 6 0x8407780c700be364c016819b031a064c6d78d971b2a073408185f90469089e3c8927f1e5903c6bad90e481431dcc3e6879f0ede1e440f3824d044a0b14932405f805e017c6d980f10fea028402f8db30572366c11382b51b3a0abc6cf823d8476456a113c0a100be36cc15c8d9b01fa365415d8da3056a367419681e7055e367c06a8793018a01ac04f80ed005e1e3c3c891870eda1f9c1288149092218e431140f18142017c6d982b91b360ad46ce81e7055e367c06a82bb1b46031407e8d95020203fc04f85cf25fa17a46d38db1047a1f2c3ca822680bf1e4c05080fd1b2a01ac08080ff013e099c6cf82a9055636746cd885b0f1e017c2e7917b047e36c407890df1b4d03c624c875101ae034c3498daa80bf216c3c780a104ce367c1558d9b01fa36541548d9d03ce1e4c035809f0f3a1d444958da700be03c2495c0a1018a00bc202485b81fa365405082671b3e0ab46d182a91b3a0cb41558d9b03ce1e4c062809f01da00bc8c3876d04a2052431c86410c47141422e8da884cf54a411d80d504ce36bc24d885a84cf035404f802f003600b4495848f09321e746d58da70b9e4a7c1339423080e36946d8931912ae1cfc3d7884b0596486c311492b81aa216e3c980fd1b2a01ac04f80a1018a00bc42d8da70bb645c242dc40521ca173c203922a8f27028406280b101fa365408080ff013e00bc0108027013a02940cb818b032a36bc6cb8da321924f9c15b8db31b3e366c11d87931b4e4a3c51684072ea613446d5479381de19c46d890df08091cae6d485cf12b91a4e9378d96814302846ae8da28633107c6d641bd890e03b401684ad095e12a46d38daf1b52141ca4883a30631028607e8d9500d603fc04f80ed005a0d2c0ca80a106161cac3b88693090e12b425784a90eb2369c6d78da90fee141ca4883a3065a06f422346938e561dc4050830b01fa36540ca834b0e9e366c035810101fe027c01680ef0d26173c97e85e91b4e36c411f87cb1b3a18043c986390c9e36bc6d484970a0e44fa3e5c195013e03b401781e7065a357c8bd814909221e3c2828da9230e117431c82508f271804326867b0d7a4a1c69146938e561dc4050830b01fa36540ca834b0e9e366c08080ff01da00bc0168793132a1a4c6d4892b0c0243446ce85052ed11a4e01780a1132a395c6d3830b01fa3654035809f032a1d3c6cd80ff02021e4c3ac87f70e561f2c1a5802d0746216c30086931b3a1c0c991485b81de18e422385051a461af4326885a9a471c3c2b2499581420c2c07e8d9500d6027c0ca874f1b3600bc07f81010f261d643fb872b0ee20d2c076802d1b5e26546d4850729220cb46ce86010c72111c1d187f4932b3654495845d0a56115a495c6390c9e216e6918d9c8f271e4c6d784970feb395c6d347939cae369c42d84911b511cae050830b01fa36540ca806b020203fc04f80a90e56122c2448da71b524bf44ae472b805e03fc08080a101fa36540ca806b013e1d3c6cd830b0152009c01080ef090e1fd46d78793069600b46d592451b3e08ec3958da7092236a442d85cf22f63674327860090b71a34348864b0e1e1af23fac48d092e369c395d2fd2eb65292185c021004e03bc06480d7018e128c6d540a181fa36540ca834b0e9e366c07f809f01da0084013802d01de36cc18580c901ae031c6d5849f094212746d38daf1b52176c38285070142216c3fa892b110a06f631c86011b39028606b8dab094236bc24e8da90a0e02843b88829028a15340b08567037a439c6cb430b9b661cac07e8d9500d6027c0ca874f1b361e743ac87f70eae20ac8af802f061636bc4ca85db0ba6369c6d8895d0802508c6d484211b56141c77c8da4932b1c141a5874f1b3603fc07e809f005a24ac31c86011e5a3672185c79d005e4af46d38da10e9e366c2ed80fd1b2a01ac04f81950eae457c1a5810101fe006c016830b1e5a08b48b886bd1b3a078411d94b31b32367c2cb973127b51e7624c84952eb91cae36f85cf1b6603f46ca819506961d3c6cd806b020203fc04f80ed005e006c01686bd0b3a16543008d9d0692079c196872b049a094413686411b521e740548d5f0ee2052410d85051b3243441038daf0e3a1c1460a479d805e008401380ef090e123c24c84571b56369c260929e8e5701ac04f80ed0f3a461c3b887510292126424a85051b4e43cc6d44601868609aa2fcc5f90c021af218cc44706565d5a053d3cd2ebd027e3958db3132a369c18c809f014e03b401380ef05d6438c2e785ed0cf619f42fe8db1020213846c985651b5e08a498d87651b521fb432797811b3a103ca808daaa1c7027c1498f21805a08d2395c2a70e56368a4cac09f2eee027c01782a72ef236ca395d209013d0c6604f831923da36ca392c72b02590c660768725094612b425784a91b56369c6d78da908220c646c984f104521cae87183a68633027c07e810106320c4c6d1970b25691c9604f8293005a1c941358d9d053e5dda392c0270526008404f802f003600b4b548725046a17f62fb85fc8e4b00bc013802100365aa4195809f052603b401680ef020213840828d9308ba36546d487250b9e17fc6d38343246a49f46d747258d260dcca599620813f0a4c017801b0042009c0778d9b054a0a8c14b829d1b66368c6cf8d9d246236ac39293e7018e365c4ca96a9067a)) (q (ReplayFast.packedGroup 6 0x5214bbb430b862a00346d780a11b2a03c46d3805f1b26027c0168dad025604dc6cb857d06ae36a418590ee8ac712bc389925c86af129c5a64315801a36bc02f8d930042009c6d592432ebd06f6010802701de032406b80c7094236aa006c1bd1b36003415b805f1b26066c0788da709e202846ca81050206027c076835722e601b40378d9d1b520cf4a898651062a1af21abc02d06ad00360de8d9b005a003406a8d9f05560d5e1ab830b8b9e08d2006cda3001a03c46d380ed00be364c114875f037a366c0cd84f101423654081809f22e65d346ce82b104ce36cc18f86dd0e0a269a006c0f11b4e03b402f8d9304521d943f6875f037a366c0cd84f1013e0c2c8b9974d00190c2e0508d95020a03546cf82ab1dce173c1ab41bd837a367c0788da7061636cc2ed856300be364c0cd84f1013e03b41ab94bf22e5158e0788da700be364c07682a91b3a1a4c1144447801e368c6d08389236d0c2e0de8d9f00be364c0cd80f11b4e13c404f80ed055e0c2c8b9826781423654017802d00da01bc6ce82671b510fd63278fa0859b176c11d8142837b035402f8d93033603c46d384f10142365404f802f005a08ec0a185db1b6606f4036806f1b3a36a415a82678952193c135815508b906f602f8d93013e066c0788da709e203b48b94143a65e253c1fa40a1804e099c6cf80a1004203bc06a81bd018e017c0788da71b26050c24580a6828701ac1668d9b00be364c0c982671b3e03540a185cf013e08ec8b842678ac636cc02f8d930042009c07782af0616099c0dec5631b66017c6c9819300d603c46d3809f090e12a425784a30eb236a46d78dab0fda0e8c278841107dd050e6cf80a101e2369c02f8d930042009c07787931b3e050c6d180d50ac636cc02f8d93032601ac0788da7013e03b48b984f102934ab46d74143814203542b18db3059a366c02f8d93032601ac0788da7013e0084013802d01de05243a8875711061dcc0a1876d0fe21f342788d9d065636bc6d681bd04d6031c31c864f1b520e8c223850524921574381857d06b20e046cb414981e2369c02f8d930042009c0778792814303542b18db3059a366c02f8d93032603c46d3809f01da00bc07780c505760ad46d18d9d065a02843b98149092e12442828daf1b52117434185648ac7158c6cf80d50cf1158e2b180c501e2369c1668d9b00be364c0c980ed01de0aa41568d9d1b46079c19693b3233219e46d78dad0f1e035c3b68dab1daa0522345d2151b5119e60788da70932017c6c98193013e01ac3ac87ed0eae457c1668d9b0bb60d6e1ad91708ac703c46d38499059a366c2ed805f1b26064c035809f06ae1d5c3ac917122be1fb41adc22d0026018c1f8435781e2369c02f8d9301da008401380ef0192035c0638dab094212746d7931b1b510b3601682cd06ae035438f8d9e86af0d5c1ad82b1056e0aac6ce8da30ee6367a1adc2cd1e410d5e0788da700be364c010802701de12642458db31b560ae4b7c975e859b482402f813d2cba0b3406b80d51b56367c15592ed05d60c7c1c780d31b2d0b362e78da306b636c42f680f11b4e36cc24c805f027a59746c9819300d6027c0768021004e03bc3ab875922e61f343f684f11b5e36b42b182cd1b3e49146d582eb063e1bb490a84ff1b5210b434542cd80be364c2e78da306b636c42f68db301e2369c24c8193013e01ac3ab87cd0ac620ac01687731b3a050c19582632a2609b431c867901e2369c24c805f1b26064c035809f06a20b320a1c0f11b4e017c6c9806b032603b404f91731b5a13c46d787570f9a1d443b6931506ae050c6cb837f02c2497a3b9c0f11b4e017c6c9806b032603b404f91731b5a13c46d787570f9a1d443b692cd065a49940b0931506fe497c6cb456383260ac4bb58d9d1b56158c991435b9b4604f40788da700be364c010802701de183c3b982b906b61e4e243848b014e031a1adc05f01e204f4307877305720c2c2fb85cf1b26064c0358da7013e03b4017801b0042009c07787570eb202a43e687ed21c208a46d784af018e029c20783f1074636a41ad87030aca1384a79435ba6460d6c6ce832b0c9e544a3b9d65d1e72180c35b81068ec3127c6d545f9820604142fc40f180be364c04f802f01e2121c25584a5093e36bc6d48dab033601bc06b8759100e36b43b08401080e107c48b8da48ec303c42558daf00be364c243819b093e36ac06b80ed013e12946d4806f22e636b43ac88070eae20ac2568db30b9e0fe409b8da11b2e1d846d886ed0b0614023b0c41b097a150433b40f1805e03c487246718a7e36c2311d48f1b6107360328005044903c6203805f1b2600bc07786231b461d8404e80a5033606340c980f11b5e365c6ca8d9f020604140e68d9b047610143b992fd1b564f346d984250ce236c23b9c09f005e03bc20285cf25fa08ac6d98797100e217425e86770ace53d20e6c2b703991d863118da3080e017c6c9809f005e008420285cf1b5a04dc21184271b2e36846d58db101ae5b7c11383011b35188e203805f1b26027c01081991b5a04dc9938423084e365c6d28dab1b625b7c01e80d701e2367c12388eb0ea5089e11f887b22e103c602f8d93013e00bc31182ab055a0aa46cd8da31b3a066403682270fce035c07846938ec23cb2311c05f1b26008401380ef04cf5d8406341cd804e) (q (ReplayFast.packedGroup 6 0x365a113c7951b660b5c30780ef0fea0fec6cd8607054a1fa491680c71b3a0284156806d22f6368c3c8882b01e2364c6d681991d16089a415c4191b4a36b49e98e8b27da36ba1fdc7f50f2a0b5c30780ef244a121c1fd8da71e7220ac6d5849d09425dcc6d48daf00de104c49680a10e4d20ae20982d7001a035c4158d9903da1b7c9d88da50e3e00f43f6874127150fee243800d07f60fe442e80350462437242ec2ab05ae03bc4348dab0836035c9c5873f0e82212c4038625097a1b842b385011b591fd616b80ef0fea366c22e82ab28123664050882b1b4e21a42238daa90b7451411a482b882600ec243931d00ca36a439b84a70fc636bcbc092f68feb1e546d980ef054a1fa49168d9d014245ec8b487370fea369c24c87ca8feb5d44032803d1b4a36b41d4841f07fd1fa615282d701de031424380a10f96369c43484ab094a36ac6d78da908363304a518197033a079c6ca8da31b3a0cf49ed81e11b311f2e2098f308f2b0b5c07782af0f2a031a3cec23f048a366ca048d988f2b03bc16b800f1b5612a46d484ad1b4e48543f5915f090e035c15789c31b361d3e3a78d931b4242e4baf4793871a365a3b9cd9f1b321d9615491608ec70a6c3f3475f85b609b48fd475daee236a23acd1e11b5d1c7e245840924ed1a4e6d38d9b052e035c2438a2d1b6612a42578da91b5e01bc20894a9039b1d5c41a915f0e6e07321fecdb3095e36bc06b848703da07d46cc8d9d052a24b41fe46799b3e035425684a51b6636a411a81ed03ea36646ce82432795111ea048d990076111c2528da90c5e36c420d8245225e36941d48dad083e1002317d1b303ed111e22380ef103917d606b82b705620ae46d18d9d1b660664036929a88bb03bc912844781ca0fce6cb83b59b420c1c53d435b896608ec14b80d50b9e330443d8da9106a17d42478db10bd636ca1a9c5970b950c2e01d829b01aa4a3c0328d9b0e6e01643cc80ef05364eac9478d9d09de366a133c5eb25d63ba431783b50b9506f66d881bd1b2e00340778137296d08f631a86ed1b5908ae27894b6841f0ae42f6881c837b36b407384a32575053e1d492c68287254c096cf99099903c600688dc8143034c6cb80d51b3e035c9378daa813f46546d6409da28e365202fc0ef00b213bc6ce873f0f5e1cdc3f782d7018e489415c82b71b3e36cc6d180d5048e125499690b706a635a202ec19127e1003e07491a0801b00bc02f8d9301e2369c0508d950206041400684870932125c248848b1b6636bc6d48dab0a4a117432586bd0e1e42b4baf400d80be364c010802701de00346d7800f013a36cc25780c7014e01740968d9680bb03c46d3830b1b3610440138021013a36cc0068daf2bce367c0a188a90b9e017c6c9809f00ba003c0de8267252206649568da2828702746d9830b1b3600346d78021004e04b46cb95e70476367a096c05f14f5027602f8d932ebe003c0068daf013a367c02e805f1b260c2c6cd81bd013e03c46d385db088d02760788da70616366c2ed800d1b5e003c0de805d00be364c04f8021004e08ec0a1818d1b2e490c5168daa801f01741858d9b01e2369c02f8d93013e053c04e822b1b66176c0078da3055a0acc6cf8d9d04765d9c8bd8dab0f2e1fb49f9935d1b5242ac6d2409d80ba0c2c6cd80f11b4e017c6c980ed013a03546cf82af055204b46d98d9d0ec6176c107422b80ba017c6c9809f01da0aec15a8da31b3a066489c414f80ba00346d780a11b2a017c6c9809f01da14946d4806f029e08ac6d982bb1b4606648b9422b829e02846ca800d1b5e14946d4850500ba0c2c6cd80f11b4e017c6c9809f0bb6003c9fc8da30c820acc6ce414f80ba00346d7805f1b2603b404e80d51b3e0abc154812d1b6636743ae87f107e501761858d9b001a36bc0788da701de36b402e80d701aa06f46d58d9f018a15ec15782a90aba36cc6ce85db1e5a23bc1f9405d81e2369c02f8d931b5a0c2c6cd800d1b5e02846ca8021004e01740c681991b2e368c2be85631b66053c9218dab145a367c9f2838d293d053e2be80b1018a49740ee836b029e542a02ec0f11b4e0c2c6cd809f045608f46d982670fce1d4439d879106b60fa41f581cd0616366c076822300ba1c8a1adc09f0fce1e448bf830b1b3603c41ad8da6847b08ac1858d9b001a36bc0508d9501e2369c04f80210bb608f43f3917122fe1e4411d822d1b3e004c92683f1082236aa11ec0f11b4e0c2c6cd85db0cd200346d780a11b2a00bc010802701de01b403789c71b3a36a4253852508ba031c92486512afd08ae1858d9b001a36bc0508d9501e2369c01780ef018a08ac036806f1b3a36a415a852508ba36cc2b286510bb655fc4e3422b8cf2367c1858d9b013e1f9c3c8822b1b660ad411e8d9c845703c46d3809f0bb608ec11546798616366c0788da7013e0abc1548db31b3a176c0368315a2ba3cb2185c00d1b5e0c2c1588d9d057236cc036809f0556367c06a805f1b260adc6d181990eb21fdc1f987570f9a031407783151b2e0e040cc85650e060d621f9c0a11b2a03c46d385050a4a22146d4431586160ac46ce806d013e0aac6cf80d500be364c15b8da303321d643fb82b91b6603140068daf014236540788da71b5a15f41ab81dd1b521414442430b86160c540788da700be364c07684111e42173c1f987e921c2) (ReplayFast.packedGroup 6 0x31405b8059001a36a4320805f26323694029803307520ebc6d3865b08262af20a1c2411b3207b49da40a1876a365c6d08dad0dda161c280402ba6161d4a001c0590022035407780031b5645d46d4806f0056369c05084910746091c1208db1037a36646d08db327fa0c04183829b0b9e368c6c981990fce45fc1f8887d080e36bc6d69753219500ae0018dab00b203bc24f80c700560b5c6d885f3084a4bc2050c0031b56016400880ef014236bc25084ef018e367416b81bd1b6619040a18407061636649fe8f4511cd050e25084d12ea6234a050c0031b5600440508413037a36b46d9892d0536035499687a901de0fcc14d919723290286248806f000636ac02c801101aa02840de8db3053624b439387530b9e00ec9fe8d988143004407782d7018e128c6d985d1053652a48a9400380b2004415f80ef014236c416b82470836031c0a186791b4e1ec46d984af095236bc6d4892d25ee13c439283a700061fb43a0845c828736c420d8011048e050c6d383f9157d050e2e784870836004412380d501de1ec46d984af095219f46d78da9242a1fac8bf87af10064e0444585671b2e076c1bf899105a236741368ee48143004407780a11b4e122c0a185cf0bda17c42f38db30536089c11582411b32368442c8301060e19dc3398da305fa364c31c87050d7a06646d790ef1b52129c2908b908457035422e8035000e00f401d88631b4a36643f585c303da1ebc91d821a844f122c20880d50e6e1d043f188070a85050e0508da700220afc07793fd1b3200ec120845d0e7e1ebca41823507fa2072050c5f30c5d00466cf80a11b6200440a18dab044e366c15585f3088d089e0a18dab1b3e004402d80ef06b2089c24784891b6636a41578077018d089e311822b1b3a0a7403681431b56035c6cf82270629188e6d08d9f25924a621acc22b1b3a079c14e8da1028636ac06b8d9f0022031424384ab094a12b46d78da91b660d64a5d819b1b250d6603687570f3e1d7a115c22b04721dca115c1431b56035c6cf801100b6089c0778da106b248b41158487095612942568d991b5e36a46d981e100de52bc152915f0d1647e21accda1028636ac06b8d9f0022016c11380a11b6203bc6ce806d053a45ec3c8915f0c460d64063848709561d5c6d7868ba97652346c943599b3a01dc47283591b51188e6ce806d01ae0abc1568db31b464a6494d43598bca17ac32d8db30c82239a115c7651b3d083e01e83588287367c0508db10022127c212812c802302846d880110286083a04ac42b0129083e0088da7044e03bc6d586231b52083c6ce8075245a48946cd874f00ae364c11590ef05461d72115c18d033208aa107cda7044e36ac3118da9242a1fac8af820f1e5a366a107c68b0492369c1138dab0c4636a490a87e50fe200440508db101de1e2410792250cb64e746d98073054219044428d9521de05044a5468b8c4636a46d38dab0d1646c46cd468b844e48543f2918703ce0a74877923f1b664a648fd82ad23cd188e6d38dab0916035c00880ef00ee48946cd868b0e9e367416e923f055a36cc6d192990c451d3e07794cb24591a2e00880ef00ee48946cd8da70d1636cc15791f1018d1a2e24580d7054a1d3c11c8d991b420e3c1c48d971b46063c3b28d9d0c475d343c891988023369c06282dd243e121c11380a10c46366c9ff8d9701a61d846d580111b6612bc254868b1b5e36a48bf806f27da1d76a188da280230a943a782391b32368414083891b3a4a6400890ef0eb91d869ff8d9701a6121c06280bf017200340779245093a48c46d78da9032201bc3f3917f10fa52da3a7c0d711191a2e0de84a90d1636aa311c0c50e9d1176208938a86b3105c897422b8f26368a113c2271b3608ac91f8db30bb6369c1ac845d1b56127c096445d8456547c0508db1045648fc6d982271b36176c6d385cf06b24e246d48d9d07fe453c6d243ff8c8212cc24a803d082e3ae49dc85a90c6508ae1138d9b0b9e02846d8822b25b20b6c6d980c50552176c6ce8da725d636941ac83ff27120e6c6d4845d025a36aa22ec49501ae105c7d243598142188a115c0a11b620d64115948f1b4d08ae1ac84070142089c6cd82d30ec236ac06b826d0b9e003407785db09161e6c6d98daf08ba4efc3c58d9d1e860a046d48d99047200ec03287370fc608ac1d3478b9b5e035c036829d03ce50c46d1950f033a1a243ab8639248111766d5848b080e035c13680a11b62003407785a9042236642e182811b4a36741ce806d2862368c9f6917f04560fba1acc0a1044e366c16987611b5609b42e78db10c6a18cc2d483591b4e176c208879b1b6608446cc82812862543c859868909524ada108c23903c200ec9c582110f161cfa1acc0a10b9e089c6cd87611b5603bc9c4845d09560d642568db286b336bc6d4848900de035c1bf82a52862368c382819d0eae1f341ac445d80b6117406347618b9e36c407781bd1b66176c6d3849f10d2109422ec02b07fd089e2e791f481430b5c11385cf0f3a1e546cd845d281202846cc803b0ec2369c2e884131b66019425484af0e6e36a46d787e3074e368427894e08ec30aac22387608f2b089c16b80ef0ba617546d98da7055e49b2113c22700b2366c11f88e31b42089c3ca80bd23b51e56307970e844f089c11f8d9b07f7368415583b52172)))) (q (q (ReplayFast.packedGroup 6 0xc06480b300ca510401540a181e2364c00180a1014b5d846cf40a1812a01ac6ca806f1b5201b46ce80f11b26000c05382bf0006032405984b3082e03ac05287e31b420bf418480bb0e7e1d043d78807014236c41239381059e12e4165856706fe117c13681d7290e14b432893010d7902860fa80030162502c0fb80a08177000c058809d263209046d8940b1b32528405040a5882e000c05987370ffe4c646d8940b1b42179c36f82fd0d7a554c293845f260102560788d930332000c06480b1106a1f9c39b917f013e0fec04a8d9f1b4a027498c82411b623664a5093fd0143369c2e7871e813f03c46c980a7000502560788d930332000c06488350e6e02cc05680ab001a12cc1fd8d9f01d6368417e83090026366401d824128821d4c015cda7083619c2009c1ed276100460788d931b46066400180c9016636b409b8d97279a03946cf823b002236949938da708220734000800b25de02ea008c03d013a105c3a98737001645a411240038026369c0158003095652a46d740038056004c6d3805b0006366c00880ef01e2364c0cc819b031a368c6d78d97277a36746d690eb0afa49e2015c0951b5600ac0098da70022000c6cd82970476035404f8da5007a105c3a9887b00de1caa04fc0a11b3a01d401580131b4e016c00880031b360a5c11d80d501de0ea404f87e700de36a425280c7056a36cc05285cf10f6101c86940a58026369c0378da9094a000c6cd92eb138e174c6d8409f8026369c04f90e5013e004c6d384a51b5201bc20085cf0149028601580110006366c11d80d525bd027e00880031b3608ec04a8dab0e7602746d280130632369a04ec03d082e4e2a04ac02b0026369c02d80110006366c14b823b01aa03bc24f8095037a0b5c06382b51b3a01b404e87e71abe1cec2e793190abe369204ec0950026369c02d849f01de06f416b80c705764a6204ac09f0026369c0a480951b5236cc0098da7093e03bc02d809f044e02849de8d9d0c82000c6cd81e70056004414b823b001a45ec3c791870fe2094419584cd08be111428281410139089e04a8da900de02940098da7013e05262e78f9a814b00ac00880031b360a5c11d80d522e102866d1819d031e36bc85f8d96813f004cbac8da6812b004c6d3895d00060254a888dac812b004c8c6402b9b5a03c46c984870026369c0158daf091a36ac211813723dd00ae7458db301e2364c05280131b4e004406a93d31b4a00ac6d584232ebe12fc9ef402b807a02940098da70022000c6cd823b0912105c9c58da90e6e0d6c4ae4013801a03bc00980a50055004e05080131b56004406a80031b360a5c11d809f0f9606f46d98f31081a36946d8814322fa36a424e809482870034077812b296d028600680ef005704c4015409f8bb617540de8db28057004c6d580110006366c14b823b01aa364c01585cf013e36cc0de87cb22a6125c6d48daf2ebe004c6d585172189027e00880031b36364c0098dab052e08ec06a928f09320b3420384f11b5a36bc2bd90bc805700440018d9b052e08ec06a802b1b66176c24c89c722e100ae6c980131b5600440018d9b052e08ec0de84a30baa271c8a990f71b5236bcbaf857f1e8636748bd91690e6e4c646d68da5085211d4265401387ce00440018d9b052e08ec06a80ef145a1a4c208848b1b663cc42e780131b3a01d415a80c700ae364c0158899039900ae0cc809f1b45004e0018d9b002208ec14b848b01aa104479885cf145a36cc1f38693001a004c6d182bb0056027c6c992e700e636540cb8758813f066c0a4405f8a320562015c0031b36079c036848b00220a5c11d80d525b9004e0018d9b03ce01b42458011052e08ec06a915725b9000e00880d500060a4c15c82b1056e36cc6ce8da300da004c6d5848f00be369c20887b1014236c46cc81ed10b200ac2e786770ce61c143208daf1b524ed43fe91831b4900ae0088003057236cc0098dab00be369c3d88db1005608f46d0405f8056004c6d580030562367415c8db3018a017c29f85f31b4a4e241ff8da880bf00ac00880131b5636c4123841b157d00ae00182b91b6600440098dab0562367403682b71b460a4c05b80d5080e02846cc805f080e123c06a802b03da01640068035007a00cc6d283d10439017e00882471b62523c6d381431b4a368400182b91b660adc20380131b56123c06283e7073a10cc1da83070612365c6c985f522fe0fbc2788daf0e2e4972009c0030022017c009824712a636c2009c293057236cc1588d9d056e368c11380c501aa03bc11580130f5222241678d9706fe027a009c06d01aa03bc3cc87db0fde20d4ba78675033a06546cb870306aa36bc6ca857f0ac2094474485050026221c6d4422b85260ae46d982b11b3a0adc6d1822701aa126424a849b1b4e36a46d78425083a36c46d293190e6e1cfc3d78889059e365c1bf857f25a2058496783571b29089e06a840700da18e43208da9109a369401e80650e6e1cfc3d782cb11120b3c136824b1b42365c1bf83071b26066441a849b1b5e15fc9688509155d028601d824100ca1cfc3d7976480bf000c1588d9d057236cc00880d5014236c4123805f1b32484cbb286390c821eb46d4873b109a38f202fc011014236c41238059001a07b402f88ff1b4a106455f405f83da004412380030562367415c8db30526) (q (ReplayFast.packedGroup 6 0x24526d3c13f222646926d2c0530b8649aa6d1c4650912463a6d0c40700c9367ea6794328f9b046cb2487cc9b3b1bf48d6430b82220c2c35691269b3739c41238e609b3339c409a8eee856f1ae415b4d978372378a6cac6b905d659a26c9cf3d026e3b4251eca3d2ba232325fccbf919ad1fd63fa93589ad3443c3e64c3f97fe298650d811b16ed10862e584210b8d0a8e621865d18910a7e151829f1fb1222e4458c3f037229826afcd3b2a1a29ca6aec1632a81348ea1482f699f7299c5e88cd32ba23522679c6b50d765c22676c6b90d6a1aeca0395131f421812660c6b90d6a1814186871698df1b346334c6b99e234aa3d2c6cf0f490d66175835898c71b44afa4c5b8c3a5cba5e1c06d29ad2e462479552929703044a54b4f84764fba248c4911dc52d3623097489697122c90343098ace0c22587c1a123292af62ce8fe2936f07cc4db4a7b806e458a46cc49d11b124ae370892a89d705cc27549d580d227520afc1a702bd0dd61ba96f688df1b0c23746af8d861aba34cc6fb0d3112062048480945b129c7094a2585d64d12503c6c52dad270e2479390933b198c79449958d7e4d1a4c8c6c32b7d255e36695f292a7199492b494f8cca555a4a5c36b28a124b6294961692571b2467d48ef98c631bc2a08c6a91d7194c32c84ad2801239e06f932491cb1afc3628bc28453149411448e3809e44ca249c49308c215a477c8b4f111d23761388edc91a7033c94548a983524ef202fc1ab01ee05ec02f4899856a193c99f47efa58a1fbc82f488da3e640f2445c1bb03822892444c3c926f9134e26991408aff2204b0188250afe142a443c4271dd122168d590909107135c3668b0e90fb10ec940843890f718aca3148699f3e1bb47c8485d834a496a41fd151107e470242cc1c10add213611881fe905704fc5b4430b8d860c2a3fec11328251fde0dc90910feb46bcaa047ef882e41ba3f5c6271f511fa60f985bf26411f3608d816a8f97353c3358d548f63128c26847ad846e43b23d2c5910cd6177a13fc07b0f4a09fa3d4c205040e2f423cec67b262d1e6e36e831d2e4e0c823ccc6c10d86316a3cbc59d0b4209aa3cac6590ca61e4e15a86908f2301b48cd478f80a20f823c5c0b3016217f43484775a6523caa3b9c0e503b51d8e13081fe8ec357bc9cb42b7863e0c8415b885a8ebf3dfc09b8efc8ebb1b0c9ad46778cee1c623adc3630cee5a623acc20b0eaf1b14432870110821ef4b9e85b48e9f162c34e944f0ca91cae36296f08e4f50f49ac47258d8a55aa38fc3510e151a4e6768c5d078a3222345c6db0aa61a1438a467987aa1732308c6110d96464a33bc3930722579c38b46759b7a3c7a339c0512b120f82338c0d1006e3f7490a465b80f209c4800462f87664392311c0b125ad17d601680312dc24da41f045d9933a044c0888ba08b67127422a457f88c2119c908457b89264f1a2afc0c327f5150e41c86a30b6514fe1e494768a2f09749728bdd2b5114068fb954b068113be07b815889d703dc0cf81588997012404944bf87661002250c60d0c1219a43078f00888f14f49cc44458a7a500c286441d8cb20a3c254949a87ff33c469f431984160c6417c43fda036105c80a43fb867a3c7210dc02d0036086a1f9c6fd2c750ee612e828e876b0ee422d43af8d8a422a1adc35b1ffe08e47eb435b847e09147d7435996aa4e741ae80fd28160c921abc3c903d50d56351909e8633510c2db4309861233ca18ac69b23590c2e089935a86132e7c68942cf805e007c08e42cd859a044c08b8a0c859b29240888ba485970b2c520811117390b2e0898117140d0ac603b84a727c500460088e151bd609bc704425194e604445f0424b9e2604d474e423d9932198c68c422b9a265b1c694422983561312113c2e7277507de35986bb063d07368d38654837b1b640c6d497063d004e02c801282933bac7c941458236533c275414389ba2d2a078c26128d64b82077c4d70792139206ac25d0cb102ee2268658814f1bec36190fc814b1ae4358831c814312340ce8834813f0484a71409581ee1762015c0d90ec5001e24680d108ca141c0a287750ee21fdc3a48441000e01fa008c011200a09cc7e1401184ea09c47db400d81b64ba2004c4850a5643ca002c6890d2212a432c400381c20a0c9ee400181e2364cbaf800301ca367c00082991b460a5c9048d9a800303c46c980032ec2000404f84b3000602b4b6f80ea800300146cd92090001001600880051b32078497780051b3200ec00880f11b26000c0598dad026e365c9e6809d08ba00246d24005802203c46c98003015a003409b8d97279a00ac39b809d1b4a00143cb879122be1fb404a806d00de3674b9b8da8812b000c0788d93026e365c9e6809d1b4a36b406487e7291a050c6d793d31b4e1044913845c800b004400180f11b2604dc6cb93cd00561cdc04e8da500a6089404e8da5000602b4055800d03be0014019845d0752369a015c00101e2364c09b8d970022000c064800d22d200ac41a819322b636546ce817727d500ae0058224802303c46c9800304760292004d3271b4d00060788d931b46000c0088d9b012a02846d280a7001a01b46ce81f500de36a400180ad11fe36640358d95001200040788d93016612cc1fd8d9f01d636b401587370eb64c9c6d382291b5e15f41ab402b8482) (ReplayFast.packedGroup 6 0x508241fc1c1107d476e33295e8a3a70d8c36e947322b25a6c9ce416d82da14428ded0670e2d20ee41d87cf2dd142ee05890ba9c2f46f423284611c2d46f6819846d1c311c6e2aa868d0e352d8638c96af0e2d0dde173837306ee2d845de50a78d8a429a321c2e706e659c4a4b8642a373215408551b38cf6428a856d25305113e6635b86bb1f3129f613a8a7c8e671ccca5c409781c2025a00bc01721592eee00b8bba9b7b005c6de45f9802e17e251dc01714751d6e00b875a91c7005c47148eb802e23aa48ac0171229365600b8d949153005c4544677802e19da078c01701e10ac600b82b08beb005c2fa51b1802e4ec247fc01711fd003e00b800ea35f005c96951ab802e5d02852c0172149468600b94f2a337005cb9f5199802e4d524ecc01713b1465e00b972c9f03005c7c0518f802e5b228c6c0172e0d460e00b95e69e4f005c7934fb5802e3ed21b0c01706c1460600b91bc8983005c2605171802e5aa28afc0172d69432600b946a9f0b005c9f24f07802e4f9a720c0172655316600b9242976f005c86440c7802e031a019c01700651e6662e8c590f322edc63a8a2f17123c1c7208e811ef70974b364f07823609344408811272a319a781d51729713a160dc8386976f1e64126853318ea3a145db8c529d0b198c6294e818cba31ea720c665163d1c860dc81110e4131de2998a2e98b32fac595cb2b18b92ede41c880d01de319a595cc6729a62e22591d40f0d3e58ea444c4fb1ff107ae1e488890d3a1a7ca2a81ea939f09ac7d082b30e2d26262ce968692db2cac62c4969ade642c43ce49678d664c0489f92e292b71a04aea44cd81c61332492c09928ce012c1a9490babf24742126cc5d049a14b435386a5145e2e2408d942c91d3317c5918c76917f005c93148738cf623c23a5c5510e29093637d8c6c829319eca3d411d867a056a020c04104e6078c03e874b0499026e27890b680b70394a8f405784622eda011d33d0261005e0118057064e016c00b809a80b7015c8af805a817f0e741e640bd822e3a12056c65f2871016611d8f0680af026c02b8531117d015e4e789892ba22492010ce81047239da00bc023002e015cb4f802100b20522030c4f72269016e4b3806112d2008c056805b00ae008400b81231216026ca73969f022e073c9308e4080b3073c08e402390e602fc8dc802300b223a411d94cb12b5016647480bd00b23c0c7d591b704823f7a011c0232d56005c10e80bf10e618b4194495b91d201647e082391fbd10de4ad8f7b04723e1205fc8e9017a02b402c82dd126a5304439806112da02b405f805b0652457c36c84370872231c8b8517d86963cc28bdc50508a945de21685caa2eb1bec41c5173811e0a428b8c3d5099d22263318888a2c71ccc88050d98cc6163486c48738042005c091916310e539067208e9b09e23a828b1c057002e0084091969f22c3160ca71515f89ee026a839c261068d3c9698780fd034e282219fc6bd067e399a3adc3632d621d6a4d2cf25134a41ca8aec6530cb20ad47334cf3856633ca8abd40b2471454e33d92469c9f0f542e2499193220bd435386ad2ab5375e12282f89b8b166c0f685c6953711944304a65950a2a6a0b4c1691c9d296652c8a4f0a9229925ddc0732a4905a66eb816902c637125d6d6bf175a2eea6f2c52909c5268e24789a284df09bc6f24415a9d20f82205c40b0829348e835907708124202292d7170236348a113c525044d373e034806f1b9d454635e913f8a42129c9804227844e0d048a34f2f8ca63cba02ec56900b944e65b382c5189d44ce3208b4ca25f10fcb09511d858a2d92889c48908ca12dc8da80808f9301b4034806f1c01126624c91808edb0654991832d0f921db40a350b581b642d2797d513051936f635e8a3b89c2137c01945f987ee17e401946759b7a19d46e0846d1e5d159638b8564946b28ec59c8a34a21f29b432f8a38a1fb123c25e4eef8c5a3bba6d4c5971b521e527bacf2b1eea172a87bc0d509524d22879c04b043943be6978cfd0a82352a81ac663206943b66ad8be32ba233a2875c1e7053a093a871c5a504b61952870c25d05194346362811b1d55432e5bf8d36a18b12a4b8c50bf82aa42f62708106a16f2d2c98f9306a15b01d4a1f509f80d648727a2c4070971017624480db00ba49a24a3c1a90676251a096c0e9094604b2268c0af018613425e7c58d04163d125d6cbcf0a922eb267accf51a6131a629e853918d141be1b18340a00b47841924fff891e55127eecfdd030d3f8e0c3852d2b493f76296815e9faf01b414a87e68f971f2c6ad4dff80da01a46ff4fc3892248bc1d34fb784ba04527d7d36b2a293e96332866316513e7e36e85510e313e6e1bc96fc9f3318bc3064f458c2616da79cd06107aa18d2798c6cf0a7a44aa5b8c6fb0dfa2dc2794c6c12c213c8688e93669e3f06e46cd478d9f2e45dc3c64e458d7e3912777c3d525c125ae1c391d30fa61a844b54ee98e3220cc771c5372d993b7636586170dc53b5631494e89bd70d446f54ed199c2197c644410b905e1f4c0e09131021615ba745c0d11b4538f61ea83529c2b12a422a4e1385760df26f5c385235e46a26d9c65f172936c64c28a4b02222ea26d7c13f059536b660b865f17e136ae5f88663182535a609f811b1ad136a633f9316922b5954b344425884a))) (q (ReplayFast.packedGroup 6 0x5d146704057817a183c02b8425153e2b3408b889b0b2e2bcc49595a1040219e424149edac5a171a44dc0571256226c1008acd153e02f430785c5077a449443787b5101640c244dc057084a02f430790610cf22bcc241c89b0905015e24f80bd15de516c02982d707a246042ca860f06221b84797832900ae24541de820123421354082853116aa27b49ac886f1016139454a8727154d015ea2d83d100a6165436f9329042e371402b94c31bca4bf2797c49f017a2bbca2d805305ae318486480bd28b63cbc16b83d10b2a1b7c18891a119a204042c1969e9e5f02f41e882d7017a165436f91a119a20404a714c6185ae516c1e880532302165436f860f1b8a5c32577c49f040202f42ca860f0b8a014c630937515de0f72630c52f06212bbeada8aee931f03ec6ac4483953e57b457d447f931e3cba188c311017a183c24192e1077a318423f4f2f953e1cce3998acc98c3185c6a88cdb116a340223fc0bd09060c44212860f25c20f5423f82d70b2e08045778f09122a03c46309293178e1952784d2e52651318618882d7084a02f430792e1219203c4a5a4aef953e2bec3938aae89070c444c7831115e6109405e8aef07aa226c241847e8e671ccc56d44838402120a260c4c1249a10d223fc6e1017a183c18884250cf2418423f892b09fa4494437880b1e12318429692529e132a7c56694b915b534ce0589324855708d4155828898c3185c6a68cad19b6354469995771a3911fe05e860f0622109423f86e11b8a3182578c6cb15e131863078235018a21f627e887c88ff0c4421280bd15de0f5430a82350b3607b423f80bc95df0c4421280bd0dc2183c2e2859924e5263e30b8bd72bfa336a3aad08915111a3e6a6866116b9185605880c5099d10962128abf0c2e31e2212c6210c2a2bba188c0bd0b2a109418882d70d1e0f5c1e891810dc213f4307843907f2263c36f86050eaa5c348d0832918c2595448a8dbd02020c941c5922498c302f42ca86e109fa0b5c1eb83d10c1e10e41fc91a12aea4a4c28d84548eab1b7c3aa920d1547008cb9a498f817a0c4434783d705ae16541e884250dc213f48d0860f08724604aba86df046241740198dbd0bf2334408090b1131e5a7c1948b55244a0e3c797818311cd263e05e83110c1e165434783d705ae0f4411880332652171a3c5ca07281e2e92347c42506221b8430784fd0875120e503968b15450c4605e860f0b2a171436f86e109f2120cac483a92446530c17e83112d3d120e37084f90c1e02f434785950b8e0854b5c85c52caa109436f82d72cfe00cc1ee9181234233446de8101020a156cb4f832916aa4894299838f21ce11ec241862f1e5e182c334898f1e123b1c08b8c608d1f02f42ca86df0c1e127c8a6967f04625b2a24fc0bd0b2a11fe30785c688eb08cc3474425817a165436f82d70c1e127c23a96550b8a11fcaba8915084a365421484cf1e46530c073878b01f60404723447f8c1e165423f85c488eb11d405e511f899e039c9fb91cd0f61127e24f84a31e451ec69fb911f099d11d623a85950dbe183ca7485c5084a0f5c48894c288eb183c26494e90b2a17140298475042e4a4c02b919d0f6127b65518ad113da051455845258a4a13920e6d40b0399495e16b860f219246642e252538242185c2ec823f1d0d2eae11a91a728e1149626c84d717561ab426c84d70a4a2932926c95d0909384e0d48e12a493573c146524785563b9a922c0b3018607624c7cbad18ca263c921d5d118c10d2636e966d1dca0d22920d10b19a148ee36e837b0aaa1c6291ac65f087e574a919c66310a948c60df8b249a2333d468841fd83fa195a917c0af24b148b6b888890a4575c5c54b4a3d947a2e62913c379018d48968638e46a43f0dbc1b880c6a43b04dc789418d85ce06341a150f3851243cc146521b8d9214f48815215893e18ba854d2330e113c565cf8bc89b4f51cc2579158968b0b9c1ae957316a902f605e861d159a1b84afe939a8fef13746d340bd8dc202f4550427f8cce09fa05eccfd1e2a299c05e82d70dbe1fdc5a28d4b0d163e6c1b4947322b22f4429b85550aa219ec08880c71a32074426e8da718260b9c83783491dca46341ca4b458fee33f478a80bd14ce14a468c84dd0a924d64437881f0a1a04f409f8b5518251fde67e86df1e2a299c05e86bf188642440dc88790fb20e141a587f70e321c5c29b85510cf634646a184dd215214bc65247f79e2a33f405e8a671886352c3fb8c1305ce14a45a28d1886930b9c1b995bd064a1554a4b8131069200b4a59521386ba0e4a908d1a3274246fa903c5331bc13c5629880bc968b152426e8b45212102f605e8d2e91270b9cb38837310d7525c192468784623f4205ecbd110d633f43668687182602f4669468785ce1a1cb3883431a960d2c4494687827a0544b5d8d188d0b1a1c34280c690d734bc5758a67240e2f4443591cb16aa04f408881bb02d61dec8868dd690d73c5436f920705ce21ac1ae818d16a921ae5338bd115d6310c0df81d70222398c4b5886b04863dda907d5d90685482614c80a0a40f299c6098bd105c633f4366944a99f7460435e4c518dc233ea4b6c96d18a147ee10095faa3f3136490791a498cb23bc29e854918c947de0e78394a3eb19f433f80c6a3e30a3486a90f2a3df0b9c0d58342a3db55c419251e78d82) (q (ReplayFast.packedGroup 6 0x35761998d5d23492cd6331952093fb27f408d8b34a4fb1b8c4378871107a150a93cc07500e2507a93bc6a909d149ce1e1824ca4df01d4038828ea4db1b8431a526b8cbe46b2934d5d11471499637c86bf2b5d498e86485ca963306ec58c525f8372298a92dc2c5167d4966147958f0521494e2998b94a49b198458e4b178cbe2c5a924c085018d298e51381c114c5288e51181b92b3630f20a9c02702a547be1b891eea1fb1b14b8940dd81ba43f246ec0cb11b90d5634d83548beb00a42fa5225894e5c720e2c0db038904760d4811c848716641214dcf80d6373a679c33919e548360c08120a39b1b14a0c51ab867a5a6a3d6c2970f5920ae37e882aa33b1be49a7441d883a19520dec3270379150e36085428a7f198c29f4267895a099a7ffc29b1ffd466e03891aa86eb03041ba446f878611ba240c0d1090103c603a80f086ab1bfc1aa465b857e196a338c4650ce117d600e85f4801b06440064007832e001a8c7d6b1233507160c881c4a1af1bf486b515fad62463a511ca230382297a7ccc6b31f31447e02b8c0b2359359e6b391aca17f01441f148d380d2234a538c1351e6d1ff635286f917661ff453850bd983246b2846c4fd20a5359e02b86fd0d361a9437c8a190ffa2ff21c1c6fd0df20e0c6b38a1900f62fba844c363237940c64e49333137d0b7e14382de8eab1d5442a4f3ba9fe3382775cc990cbe348272bd39519f9394688089e29bb32ce45da4dc79926197c682409b9f2a3e446ee8f8d1f1e026c7704d11ab2a34425e4c1af035a1c620a9c02f0036463c8af825502a6031a591d61d0ab92c4e7288dc71bb23cea569c2ef217d277e4ef865f13cd2af61e48c28914b4924144478ba2e60a4404496588eab1bf437c8c168bf3118c59145518242000223fcf1b1781118e35284e4884b0304b4e43838dfa1be458942ab9cae4af438a424387a617120fbc115256e1a0422a40bda8160aaa02bc0570dba02f4370860f048607dc1b4846308fe0e0c21285290eaa5954aac92570aa2165c1948a248aa30e0cb5b805703ee11fc1b98243040214bc45285290a62302c55e43838c1e02f43708057048607dc1b4846308fe165416b85512caa1b742fc878b1b2a36f4aba83730a6217141de820107052af635f883921ae44344b4cc3f05f11e2e30785950b8a40c4186852f25e5154636e82d7229a085c8c081ed06525c3223fc47f0c1e02f42a8965500ae07dc23183730486080416b85950b8a0ef42fc896917b65ae45ba95751b2a36cc9d784d50f1525a605e8057048607dc231855115a617e630785950b8a595436e82d70f3a5bcc55e88ff21a617e4189830d19a255d485e896895a7183c05e85512caa16542e283bd0486080416b8bc915a655d46ca8ed1275e1354b684ad3817a183c2ca85c50dc2015c0fb83690696090c10086dd09f240c4569830106263bac9eb4bc984860804503455180ae118c12182010dba02f416b860f2652085c8cc90d509aa1544b5b908d0b8a0ef42728acd0c2e336a2a8c24308c6085c0f682d7017a4ca48cc914d00ae07dc1b982010dba183c55e967f2aea598c5e444638486080405e860f042a014c97084630aa25ada5e4c6bf140e2dd442a886f15e742445da48cf8af20e523aad329229a085c27190d483ef07dc23f468f89ca233c52446158dba4014a394551940e1a3c30b875483ef090c10080570dba02f437082d70c1e16540fb868b1f3648ec38c85510e2e031c33d84630b8a0ef430a852f0cf20ca40c68531070519e68c681d107291856994914d09c64682231c0bd0b2a185412141f7817a165412180570dba1b8416b860f0cf207dc2e28af306522f24b2a8463275e46c4630c101063d118e37084fd0652090c10080bd05ae183c1758d95230223fcb5c84c90752411c503904b0c16118c6294bc9842e56e4118831c95e7183c2ca82d70b8a1b746d3947322b22bccb2a86771792495c6ca92752e6a41748444bc9a5e60bf48184af3a652085cadc8231200907de27e85950dba0b5c30795750b8a40c41e98231234246040198dbd131e04040fb83291b4e51cc0ee8e468cf302f42ca86158c1e57aa292cdb317b50e0e605838317b636cc88f449f8d9a2e6a1c1ca07211a14947684243893e5adc30a80bd00ae109430790610cf20d2c1b48c61114a281c4ca87d90706090c57986f92c0e2ce456b48b38182008a30ac49f00ae1b7405e86e10c1e171c2cd861506522f240524615817a127c212860f0dc2015c2e683d705ae171c8cc83bd20c219e445286dd1b4e51cc8ac8359237a0abc30a91f70aa222ca30ac61510f922ce60588b3223f2c8c5d248b3964622ccb1d86cd147d422627e911f087140c62ca94c3075259fa797c1af06493c2636e91bd0e2e0ae41924c619576185c62348a595de185c4524bc9a34e1c5a577cd4d0cbe32b2569cc1f0c422aea4f6c667193d1c9e173968c8dcf2e545ed843f1781120e002811486233c6c8808ad280af0c4402b86170906336c6a886c90c2e2f5c37385291a39120e05e85950c1e17141de8aef017a183ca7485950b8a014c10080570c420c4437086bf05ae3cbcaba83d113da33a466190910e4e21bc5ff91a117920ca463090c91e12120a5e4cb55020a37924f6cbc90c1e045c4f64f2f98ba31fc08b86c913d92bbe5d28be3113722d45da44839912) (ReplayFast.packedGroup 6 0x418431a90ff0dbe4cba558c6e9156221bc4058d78a80f2d5476081ab033e500e27f8588a7f70f5c1e88f269dbf2dd43724b2996523b7c56193faa80321bc405847ea7ff4fac8ba8bc0a4372ffc8808c0496532d445948b472d1e486c5b34eeb9dd6447a76fcedf19313bae7688f1b1dd54fee6948f1b19d14fe66068f1b17fd4fce32f8d56a7e318d4754842d27df48847d5447f88fe2e929f6d1ad27d72c2c3338b94a7cf046c9f2d4752ada1b8a9f1c6a523594f7608d8e44952b50645b6474b8d1619ec36d879d0e965262548c80b152a2a445498ba3152d4f3e3149582a6231bec8d6501d9f92090480e4ab1aa4246b437e8ab0a56b0d8c1ca90e72b8a39021c5c8e7039207441c585cb26225332946c121059a0002915c6bf10aa54846c8c6f9196928465088f791495324e8808c929b1f09346c784111b21480e12e841c9af74a3402683b8953349b483045f98dd221bc40593550bf12796374886f101627845668f1b2e2e2a624f0c9e51e3627822fcc5f9240535e66bc91012456278a6bcca810cce2b02649d2b5192535966bf8d791aca35ec9e78d86a7af13949cc952119d14f4621684f8a79f09d4108446388c6215295ad3990cce4ad29abd40b045e42b28f6c5eb21624dc2265cc83099602c41354fa5a3da0d0a699d6951a6609aa3b1d0610ec64d5a188c31115992ccea058b328907165c830842d05b23eaca0581cd045e120a482c905022930ae27f8c2b204d172631a85c895572a9c78d8aaa950f3e945434ac38cce5482543ca870cce2b0a9e6c11526e2098c0629498a7234e4458a53cb8bd24bf49e350eb8dba43aa9e3c72d086a1e629dfc25b0839447688e8af8a77b1bf45ff456d816a15b2997c597265d15b603a80ab016e02e440e856ca76b541469b4de99bd22a229d9d1991b792b5e36686cb15ad15b616b80710ad915962b282688adb004449a856ca7631b74060837b2379489e9d685c69acf015c6b351898cf604528adc37b244d43ae1bd812f064931a663487989b03456c4fcd18921d527ce4fa89f9174627ca6becd81047635f288ed11d18994eb6a978634907720eca7553a187a63e0a248c3a3279e1242340c6830d02031a16fc04b05bd4e666448667166d4e463338bf0958f2b1c5755389a80e273a1b5c36b2df94df665686631a814dde124843d256d4b269648636a6d718a49645369840e4bba9aec66319113ce679c8352a1b30f2486c535b8cc62fc29abd0c90c692b1e3318ac6a6ab2a243338ac6a69f11549b853478dc61b9443786fd0d4a202c2728aa6a68b0d4c4988faa8e370304061836d0e354c6e98d8b649297252c9ec51518db616740a491510f39416682c8d2ea67b355432e8d48a247448ca2e532f96b6172a996c2bf2b8523a6b81868c878b0f1447452678d82499a96ed2dd196d33764408865102221042dc86a90b1a13a466e532b887e1a62991c6590ca61a0c9ec531f8dba0c7c8f08718a14707dc1d592b68443428c11087168e3b140c723456584c6441c06080c50d06159438e531d8caa195c2d18454a637199c65b4edf9e3632220f4c1e91cc204d476f4dbf9a5e198c64f445d807611725add2231b7d2cb65968b5a93f707044fd531580ae46b2987c69d25dd4c2e2c685dea60b12bc3ca52f19826199458a49fb837227ea58ecb1d0cca310a93dc6630e011f56ae487d496b732a43338b5a9a571bdc37d8d2a9d4f030413295aa8ceb3a9c09a8674a2d74e2493d8652a0d702340194c6b98d62d9282cc66516a12cc62d28b30a0af416482b505b8a06416a598c8bf166201d48355149a5e23e3286ecce92aa2338282fcca71a91348e34e914899ab02c4059869096631a2445f864d016e437239ac6f70e69102e2058d22881f2cc433186651641102e2059065081e417a5bfcb7f1a71329e3318cb6990745ac14443c5878a329c66a4b319662199c64152f78cb24b143294ca787860f1c65343c5878a0f1c64552f1881a3e3a977c6c12b4541662069058a38b58543ae4c098df61bf46044d1ba38a346a975c0c30f294ba61318004a5c7066c7b350dd8b4641ac86e86908897112c32c52df894e195a96ec3c919cd4b6637e8c1499e33e945ab8667194931ae3328d4887ff33c41ff8c6b0a72343a96bc539192d3f7e2b494de9d73112c95b4a7194e23b22725c07b299136666cc8139026e392a754d4990f293a9e75c8ea91d4d2c4e01783e0896b2b9c25a8ac688333f7c20b8419210105a60b4823916254b4e86993df26e14b468aa940907214b3e02983dea51f4a3c63d4753aef61d4c0658e1aa0874b3c2e985d520854b3e7f485d11fe94b367f484111fd900160028654a593434c2f59370a58f0394b3c52c5856a098a835c6550cae01dc45f4fdfa0d6106c8324fab9f5608e411d8fc09f573f7c1208faaa47b0f6c3f750178b0a48f210fc5c3043d405680b840d20294aee28e86bca56b440459f45ef8bde18ba94dc0b101820752901d52115a131ce140937698d343943f74c65a40607524d2c3b321ba18ba477cc6511de31a4639472d8e5a26928f9c0e92609223644691f329892c9e26487ee84572c9c1155299a5724f7caea5281a50240da948c62728c54a3eaaa8c7ea51712d465b422b99ee34f42a4822a964f5b1c593822aa51301c403b8484a50f0abc3465281881a40fa93fc3731f3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40447e98e391d9209cc4f7468f86d21b748ac82af20cd172636e91bc87070244b3180110b92025c02b86e10c6a0e0c8d645c980220244370939d2d425b842cd85c88023024400885950d1e213414482910b960224484c6df2dc20f741d683a92b6a544c7d0860c91cf142485e484d81221a3c298878b8a12598c296911e8d1f00442ca80910d1e0a2414885cb009a5b841ee8d33075a56d23b1c909235909a61cb82688d1f024400883972cc6359a250c2e910990e5e36f82e706ba4e745aa8ee51e4a5cd2134c05704d10e26048966300ae548463f806315f509a6b3190bc80231b8413480110c6a1e2a008c01100ae1b8428184c90c6a409c7e98f830622453c71c8c2b0c1629f2188c6351f060134b2c42ff995e478418d42698022015c3708503024218d41668ec88023004493685cc802314c487f96e101221b84008828905fe34ca008c09100ae1b84b7090ff062209a4a3397050c6a004427f89ef1d910c461738b551d4e3b0217fc35d072a1614a0340918b2e0d4c95082ff1daa0f5c1e8918107120244a9c852d277e43240e6831122b243ac3404311872e0e241a9859705fe418476a80910a5a4a849df81cd21922f7421683bd00ae24ac371831110de500440589bb24ea0e3c723810913064fe21cbc38901220d4c17f90611daa10b41de80570512502c7d5852d15ae0c46371886f10160c42048c0910a6a0d4c17f83d725420f448c085970712320c12d90c91daa502c830842d077a015c6de86c7072e3eac4dd859724ea0e3c0908e46872f1b8c437880b153e2b34b8b8e5087130d4c17f8ed50122165c1c4868f11ce57e416d83970ec61282473c35305fe0e2434783d11daa0e5c250836922b251cc0fb83952d12069400b44a186a60ef42cb906100ae1b8475480c5000a502c9f8935509425484578468fa5420d749ce826127f50e5e296838986a60bfc1eb83d11daa02442cb8389072e57e4963922105b602bc090868f1d521d8e87494728d1f4a848c08597071a1a3c016813129c51a3e3478dbc872f024429a835305fe0f5c95083d12302418476a842d077a165c02b838d072e00b40e68dbd1f561b1c250d355268d0e5e1a982ff07ae0f441c692a1071246048308ed5085a43241cb8369263d0e361ae939d04c2463a1c4c35305fe0f5c95083d123023b54048859702420e34afc92c707120b6c29a80af094200b46de918f0d1f1b7497444a186a64184216841d8262391a1c6c0910a6a0d4c17f83d725420f448c090611daa10b42cb86e1083a43241c683970dba51cc28a86bc872f0d4c1de859700ae0e5a20ed2a10b2e0d4c1e883d70242460476a9061077a015c0169275039a36f456993450dba2ac21cbcab11f5642841178004871b0d4c1eb92a107a2460476a859716661d8a17fc09106a6165c95090610dc25b8487f82ff0d1e09b431a84c909420584a9c8bdd072e57e4296841d0506239c0e3838d02ee42948fa8503090e54cc3298fb5006a38748259055205a3d9482880d100fa0a9c84f874291cf43fc6ac8fdd29c50e5ea9c835325420a449c2937123ea071c1cb44a1a0c21a3c1a982ff0122165c95084a105aa5c1437093d12bf23154873924b2d3d128625083528d1f418437086350dbe0d4c87f85970d1e474c1738b5a8d1f14b454c892506a65c1417f96e10122165c37092130a6a1a3c96395f70726196428d92bf29c51a3e2cb906124260d4cb708391220e04542f684f911cd0bfe1a990ff0122418437085031ab2261431a82ff17ba1b7c1a985970a5a1074347838f05063f74723468f86a60a4404481831af10bfe4c283530122418437086350dbe43fc6ac8503077a015c37493cd071e0b54992868f275e0bfc723468f90de202c29a84d50a3a1a3a4c2ca9920c20d4c87f8d5901220ef402b86e1130a14b48e9835d16aa05dc1ca922129321e74374886f10162ca24c2c6df20c20d4c28196e10b2e249429a812d2592262433f85ed04c6196428d93af05fe391c9fa88e79f5637a2096c2e725762d52048d2a113ca05a42cb83530a524efc13690610b521b840968091080e10b476a842b1f92412c05e82111fdd02461a9853109420b542cb8529083a024495081691af64184b82863521fe1b7c8f6815d11ce0d9c1c691f50c1a0c4c04f48e7872607242c1857923ea3a7ca0694f9130a292a250c29111ce0e620b4c36922b2369c91d86790d0104b6298812113ca165c1a98529277e35ec950812d1daa0f5c1e890c9017a3aa48c092750166030c992815b052259748e7412d8a6227941a985970a5210741248d7b077a418402b86e10c6a1b7ca048091071e04b4374886f0f82202c5488aab13c20b8c4c18daf066d04b61a990ff02ba4184370863523da0ef42cb80570dd221bc405812d05fa4ebc26a84e500c63172096c6df02421b843068169025a284425085372805502629893cd8522239c0268d79872a0bec97949e59af214c42cb92a10a52484c4f2867786d21b7433b521386ba484c96383909af314c42cb83532542418437085291af2474c1eb83d113ca46040fb83690dba48ec01190a106492796370906106a6474c76a83bd0b2e015c75480c5000a42844f251d38b2e18d4b7093cd0cfa19fca4c82630cb135e6294805706a614c41de859720c21b841738b5523a635e476a8b3313cb4fc44f24d7986a6) (ReplayFast.packedGroup 6 0x11c02b83bd071614b460786e910de202c3e080252359011e00186e1008e06ce1948482808f00440488bdd0dc2000c4c186890a5a561c1c485cb017a1ac4194923909fa40dc8238fef20aa12541528047030606ca023cfc9008e0a3c1488e1d067a016c2348f6511aa3e4a1c4c09100220ef45ee852d1a4a015c1c4439186524232096c2051f7100464c1801106a61e2c048401180ae02444c180112cc614241de838908c61a3a008c0110dba239c1eb83d1254246042cb86bd09aa000c16c9061085a0ef402b86e910de202c09690a3281613947d58acc825b004402b86e910de202c1de8091213a241435f91ad025a4ef2008c9830122015c1c8801111cd26ee8748016930714c4048496786960afc77b486b85ce21ac1a1492b84da101c2d4842d08560ca47e4904b04223fbc05ed35701790e26374886f10160e248d6492581a2444a473c00300ae1b8427f88e68ffb19a4b8f4025920a2f7401282490ffa33a48808d0c8ffb486c3fe8c2d222e2e923fec4e522021ab43fe8c34920b324c9cc48e78c6a0ca482948cf8cce3262265c049099521366128b1716351fd65f88b951aba28e2241c6dd06e6455cb3644638d7e04b443786e30d365b6a096c80b08c5024602b812d01223b4424186f919c11a3e37e86f917f9024609680910fea17e666186cd14922e94b7a8bfe825b04b404880570bf22134134868f0d9a3b7c8d693e70dfa1be450c484d8dba0dccb36825523791a3e6ce868e8bf3024402b83530fea0ef4374886f0f6a202c88085f88feb35ec1a945f9976a3014b7d8a54825b24ac02b86e310de202c3e080910fea04b4001805706a635ec1de84e522021ab42fc868f0ffa295cae88bb88feb015c3fa8bb304d2120a3fac0031256015c371886f10161f0404883531af60ef46748c2d243629245d287f50666058c89e47fda0520d4412489048e3b135c87e468f942a4f9c5b745f996fa4f9c51040918122015cb3184830d361a9c37c86e317b621bca8187b513fa5a1456c89e926ca2b2a241c6e50d9a1b2c5d88a5327ba32fa169d1ad0d361b8c43786e5245649cc5d9409180061b8483083530122075c0908a99085a0ca462a4097a55a44fc3294091924a165c1a992a120c2000c2d486e10d7e2a6420383d707a210b421582d923020ca404b834b01221b741b985290d7a428c4b3940b26e2359472f92ad26aa16240da9237154a2adc4ed8ab51ad22a3a04bc6e11532000c19492a106a60f5c1e891810b2e024436e923b00460c7a048ca9906a600461de800300ae120c2fc400380063b54048801106d20d7438e4011812e024434782d30b920244008871d80ae0e5e60c83968023025c008800325964e745aa814b04b2502c0a693fb0b961ac4504468f812e0044148818307290c462cc85ca812f0c441b4835d0122025a188c09106221a3c008809100ae14c41c84311802247dc18894731b4e0e540d294da862300448fb83108723598c473438b92561b8c437880b1256306437283899da244046e343118122142404b401180063b54008409780ae0c42008c01106d224ac048835d00ae025a15bc6b7056d0c46188886f1a050e0ea398da727621572188cc190d7e0c421b2d39d16aa502c1c1401180063b54008809106ca45646d392870d1a4a6c1ca43658122015c096c269062a04b2188d66310a9063e2e5842d0b8d00460018ed50122015c008835d06d2306404b86cb15de46b204bcc1904d21b9201ac11b221d004600180351daa004416980910b9202442948057130500d60018035024200440488057031e1b748ac94731b4e48ec157857d0d1a165431480231b3100d600880970006024402b9663006a5804426862924424a1c8ac90bc806b4e745aa96a1005a481476040118006024401a831100220a241c483652aca59142cd91768713160c1ca4311806a063c1b494730afa0e520c7c0030122015c76a892b2cc604b201ac03506d2233ca3940358122015c0c780110512544c7d58c19235a3b4429289df023600d20c7c00300ae04840c793cf0c52519c8138fd31d9238e413a89ee831f24ac048966300ae04b68d695210ff90046148835d07220e2c1ca4003812200440019473025a1b84298818f05aa3e0cb7090ff2dfe099cb4a818323c21c72133cda716aa052c4ec418f825a000c00880a5a2b20abc298947305b614b487440038122015c0018c19235a024413440359da24f9429240038dc204b4048801107123e0c29883bd00ae0b9c1ae939d16aa5cec001813d2cbe00d49d784d50dd221bc405881f09ca33846449097199500d62648f832dc209b434480bd0c6a171cb2c80a5006a0e3c281905b1c7242147d1907d21020a9c06b818f1b4504b600880910622165413382d505a6172c992828f00ea5b84096826b22b251cc8f791ae825b099c18885950b96004416a9325051e0b4c36f809100ae5b8413589bb025a14d24ddc529130734941cbd1ad04d33b44afe852484cf0044188826923e6024404b898322b20e5cb0080570b521b840908503109a099c2f682cd251a39f47488ebf1d0e3acc1398411042126166688f7493070c442ca82692476004436f86e12822465c09084ff0046391a134c09104d20c421c1d57106350c4600880910dc20e0c16983110c6a0a3c72685c72c8a1ae4358835d16aa3c94192484d8242)) (q (ReplayFast.packedGroup 6 0x2f637b86fb15bd011e001804700ae02f45e88a6702221d8a05ec047004a000c05e8c431bc20b9c02b800319e2370c4b39342817b000c0238057017a299c39886cd0dc621bc3da970118251cc6023800319f9132e37b92d8893f0b9c3fa440f899649621c8c3c909d102f600187d4808f011c02b8731008e015c00180bd147a0e4417383732686103a1c8c04700ae0e4424f882b0e961ba21c8c05700060e443ea47318dc21cc43c58a370df2197451a478b8f1620aeb73876302362b023c5c65d190e4d94648473197b61be432e8730881f33c43c5840f11921d8c08d8b20881f103c549478b90562802398cb39171d127e6ce8a12817b18e40238057004a000c36495212352199443c87d9093e0b9c398878b0fea2a1c05e8afe8feb4d0caf88dc28f57046c17c85b129f51e2e6108b7b02365d1c5594731804a287c4fa93431b860d2c15f8730893f015c8d488790fb221bc3e087b52a4219940238025093e1fd46108b7b2b0a2f9a24fd1a910f21f6443787b5143e284c50091bf2a82445c62d91a301b21eaa119c6cd1769011e02380570cc62324b73849f04660dcc17388d507922a049a18acb0df24c52023c66300ae011c46a423380ae08cc02b86632a425b9c46a83c915a1127e331849f2dce015c46a83c900ae3674553461d8b3a468224fc0570cc623541e48b6d0dfa127c37242338cc6548411988d4881f187457f878b081d241628290b091cf092481448d58d7e49f434e869b284120ae46489f48e971afc437874b15291f5625a8bd08f1719943318afe8ec7391434d86a72a051a7e08b8f028d0316a43ea467985d643aa250c5a10941168e35b92248897168c22546158df248d218ac0ab0cf10c261b4861485a71b7444942cb818a36a2133c161059506be1748d94814b03848cd4025804a369c18a805705a60c2405282d522b20abc370826728e60da42968531099e19ec34f90a5232e06bc27e86e910de202c34080030dc218dc2f58433077a3baa34fc02900e24962184c02522b20c541578da70006015c16986e10c624a1c184869f232e071c7208075051d1a7e8ac82af06d2369ca399427214a05a40d784fd0d033cdc09b8fa28613009418a9159055e015c169947305b60c2429890e88adb491c1924315804a0da4001805705a6369ca399159072a5a240e380172cda0c541b5867b018e37843b14315804a000c02b82d306d25a24a399159072a071c00b86e10c6215b4340828906d247dc3c5430980ae14b4169c02500060b4c18a8ac70612242446a86e50d9a2b6a308c5fd10d50c260018315158e0094a39853722b2369c1b482d324763e7c4b688e718161b9435f869f0d9a0c244f1882b15510c56012915905a6000c18a890512121844b738025120a51cc29b8bcb09a62832308cde1096a36ac33d820b05c618449be4905862a0094a39853722b2369c1b482d3000648ec7cf88e7120a24aa4b6c16900ea0064641492badce1afc5b886e50d3e1b341848b6f10562812482c6631bc225e40b44315804a0b4c0018905121224ac18a86e50dfa304a495cdbf28e614dc2698a669213369ca3992cb273a47bc8c68255256a0a42482d4730a6e369c8ac836924763e7c473890518121afc372869f0d9a0c24601882b14a124166f089c102d1239e965939d0cf2005a46ac6fd155d1d2e35f886f03d650645b544b58cc62e52231c25d1cf64a8a169c00305a633c423196e7092b23245444463953e33c4585840f840e0a92169c02500060244575800319e22f4460990d7040a2d5a048d47322b21b749ce91ab16a9009602b82d3004a02441cb96e715f50e5e3318cb885a700940018d4a804b009436486f70122000c1cb82d30dc90e5e1cb80031a5e32943648cd32a4243bc67e910308d622d21cbc5310122000c01283972a420b4e33182d3158d0e5ea9086c91b565bd45334025804a000c1cb952087bb035487b8454872f5ce46f043918cc60e2e51c93e719110e26331962285a7316c5f8423387922ea2048cbe300061b849cd8091166a2e52048c00317a100960018091004a08cc596805711925b9c54642a586aa4c3c3724233804a2f8a05ec663081e5d1c08d89f48123000c6a5802580ae000c012404787922e92012ccf12a41004615d83948007011c0088595004a172c76a800301225b8436f9259009a24241ee8c8305120ea404282dd247e08cc306409180061b8400885950b963b541de85c700ae0ca405e91ed012214c437486e109925004281904b207e1044afe896c817b14b4048c0111daa1b8427f80110dc2000c19485950b963b5487f8d59059a3a7a023c0110b2a00942e58ed521fe0ef436f800300ae0b9c9d792f32446135402683b9051e0a4412a92ed05ba02bc05980472ce23b04374886f10161b8487284f909ca363c76891ac808f13541de86e910de202c2728ed1176646b2012c0111daa004401280570dc2000c19480472cc613fc6c491ac808f0d4c3a5850309920b64194904b203a12d455f402580223b5402b809106a60ef402b8025077a011a048d66305a60092023cfcf12090096374886f10164f8c9eb40118122004400186e1008e009436e838906a6172c05e86b90b360ca4152831c87131b84001898300ae0044473892b07210a961bc9565051e0a2404282dc804b011c02b802506a60e5a012c0910006) (q (ReplayFast.packedGroup 6 0x2afc3cc499d933a28bc2988a8f18fe2674517824d18fa42746369671027a31c4b5d8c66951f2674517824d18fa363c4ce8a2f0a622a3c6298b89049a31f48d4886f0f6a2c9410091a317d626745178b2b17ba2b0c58f4b2b98e22a3c6298b89049a31f48d4886f0f6a2c9410091a317d626745178c7b165614b46364b2b8cbe46a44378851103e14f421f944928de4d9c1a586a9027a312c1a24b25849a2afe63e8003151f267463b4649849219224cec99d17111b9638095ff0dc926761268c7d18ba4f9c126805718f9259689491a48e17165ca96852b04ba4d2406a8eb922be45c45e393732b56423c30e424d849a267460f424d849a28bc4b2870b18ea2e2408881b9157e0e1410595e4849b14cc633870b18ea314c1268c5d09ae582a4cecb2b037a2faa4b2c34b0e1631d4126896517d62e2455f820b18ba2a3c5088c7b1d0226748688c7718a52a3e17381bd183e2e243858c75157e082c3608b1f058a2a3c5178fcd068231b4124909b1b292a3e08881b9181d25963858c7517120b8c62e8117286e50ac636852b0d251d6e2cb8bdd04ba0d4c90180bb1af51c2e5c4875b18fe368c5f58a8f18e206f460f8965069644c43e890930e16319a4b2cda317d6259436c82e7063e48e4592940b16d92a3e6d18beb18ba045c4b2875b0db20b9c5928a8f0a621a2494781211d49368e62e81171b45333e0e08cce92cb37dc2ca8b8912ca080462e869f18cd303e55f8b1f181e0814af24df797120c9c6fb8e1d18e2307c55f8b1f058a0814362824d0a5e314c13f8531145d38761938c1f0eb631fc55f8b1f058a08149088beb05ce31e436c81c1181e1f4c3e887b521260be40888a2f0a5a2ccc636917d10d537de63c8327183e1b643ad8c7f18ce37dc63881c11b3a2fac6b3834b2262531c3854df78eb62e243628c7f16562fac173852f0a52314c28b8c6d0c2a31ea6f4c385298e4fa23adc75b171136ae1b184630e2e5a646d5928701620ad41ca828d030642ba6d7cc09250d36ae23191bc8eb72cac5f595bd0a6e1d6c60f8dab24fe319c6368c5d09ba583c40491192c3e14323adc6d5064e1d6a6d5cc710daa31746d4c11729fa042a6d1d4d118cd19de19386769b3b5c9438f4d8f9b1e36562998c529b1f1e6463f80570d921b8c4378c75049a2a926c4c80b0f6a1eac79a4d7984020092231cbdd08c5359e1738b3310d50f764e083dc92231b7c17392f2882b4e9484c42438dbe165412185c507b259fc488841496432c846214d65968e0b1456e4c0f981e2afa6a9d14d265258c422a4d33842a084c01949178db20ca22b6c6b10d7215b47ea47dd88c2245c1cf87dc9a230ae477382fd0bf91eb62df9104844b078411b87ad052e0892531ca630376497c62042a580ae0a92643cc871a2233fa68dc0570d921b92473c6ab11ce1d3a68ac6c51d551e2e437886d103e424c3c54cdd8bd64f7a067c0cf1fad32fe0908e62995f1224230888e994f0cec9dd4c9380da515a648d61b21a9321e6888d1a98c3068c0d2950e8d23527c66a95370d21315659b82c5185930ae1d982aa984b095c1474c21a4b630d2607d1c1163d3026062921697fb1dcc06091b69627006c5894bf7a91211525ecd49f2ad12ec61569120975b07a41238d988de71b643794b979d36103474c4b8ba5724f7c38a4b7d82723e525b6c2e7292e595a5a2c4a30d21286617591108d671acc50c4b2d9fd2125c7f84b2980ae215a592c6270de12c8657582c516ad2c6e69591c5159d1286162827e853b096425041e783ce0a743c848e991d2575258bd559234e448257fce4105212bc6a05955906811cc629e873095bf18b47d44ad98b36084c2e54ad7a6fe44b4a1945d998c21af21ffc1211d9241dc7fe8db12a4617621c6c4fd16aa0e340a6855b07fd2b4e290855c95a3165c00243ff84a204841ff4ab78d9e2c92475d14114e5129625288ea951f165c55b86d91a2a2a3ca0581cd265e0d4c05d96e0959707b40e64ab78db200b40e68a24956b49346244ab18a5a2eb2555c2352c36216a554c6c30d8a2e922ddd5cb0b752a9e57e86131aa52a963609232953329bc08d8ce2952b50148e3436586ca1b7c5a2444589b21112549d395225a5992548c2c516150836106916d15110836103820d153d2a3e68a915527fa0c7c0608130951b179cb8a4a878dee56ca529c02d05d24c7a525c11717150f1628183c507b627d4264906493bf2e5c65386c113be337467383c921e10ffea3983ff1d8d28f6011910b026106f6173835d037a2d5251acda70aba51ca510cd172d89287e36c8a198d6e1aecb864a058d82436239ac6d10a921cd2332c6651409285637b9632942748b46314a1185ce4d0a502c20d25dd28061738f7b0e5e0dcc8de46af89ae1b4c35749fd99760f2467549f59a764a2c63e49df8d822194420939713be2f624f2c163238d277e36089de93c7553c5ed467dae66196433e930093c34c14329442b885210ac829460d8c1a109c30249df907251e497749dbab2e451a4ecc9d925c63b4a4ecc193032e3c5a4e0c0312a79260e2a08bb492cf259c7934979843200924b6c66526d1176e6fb85db1c551fd610087f492cf09848af492baa0e574467048d58236279a415d5d117ed1ff610589e68f1751343fe946e8e9728345e08ba5179650cc29e941502c615ba398c5411499) (ReplayFast.packedGroup 6 0x3947ed806916b23fb42468b87019202cc057845f08da11747f38fd907560a5422b8639019e461c3cf8751291a065c77e94d91e91033e13882950756093c9d581df1f4e23fc23e80cf032e066c7a480fd1df911f639d916718a5117622f846d218a0eac7f340dd836a2c9204ecd591fcd01967fa8c2300d22d647f6848d170e032414d80dd0ffe20d484f805d83362bb2006c00d1fd23fc45c38b591fda038406f8fdb1efe01947f5806f00ba3fd414d90b480bb3fac1d180df1efe03847ed8b591fda3fc45c3866900ba02747f3405d891a00f465784612612200c400805d048e09043ef87f1052a0f3c41d8b4c813b3fac03780df1efe03847ed8b591fda2e1c04e8fd9052a42d204ec04d01c22d647f680b1013a0334142933f1e16170c94940cd9cbe11747d3409d96b23fb42468b8701922c1a032c0df1efe06440708fdb16b23fb42468b870192019439b87410e761f8c4038fd7013a12dc06e8fd90736117c8628ff480cb03847ed8b591fda12345c38065270102765c38b591fda03847ed80dd1fea123406484b708be51f406f8f7f032202cc43185cf1e8633547ec8703178620a42a6850526021b7435e406581be2d647f6848d0192200c3ff917f17a603847ed8b591fda02cc14c829b052a3f947fa8fd90c9e019422b8031073652241fa88630e22173c280406581c23f6c14a8fd905363fd45ac809d1fd900365ac8fed1fe2123400680cd1fd60ec458d8def01c23f6c14d829500ca3fd47ec8803218a1cec04ec08708fa22647f38e5f01392c6e7f88b591fda123458d874d100e01946114b1b9fe200340668feb16b23fb42468b1b18473f6c0728b2a96370ec45c3829b052a01947fa8fd91006431439d845f14f60b04430411d815e312a066cb591fda12340578c231006200439d87f10e8a04747ed80e101ca37bc7bf8465019a2c6a625d1fd0ebd04765c38b591fda0a6414d82951fca3fd47ec8c4b1bde04747f3814f18a5047677c92a90a0a141c0b0811d1e91314e5a78a7a9897037c7bf81390ebe4acc7414c23970e2d647f680c9096e11946f780e127023f6a006cb591fda3fc4246800d1bde038406f8fdb00ca2d647f6848d01921ffc5e9d09f181e1d7a032cb8716b24e047f6400d96b23fb47f8848d170e03240598069001a3bf40cd883517a500365ac8fed1fe2123406480b3016202ac0068f7f2eda3f6c0328c1fa13e303ea4b8f4880cb00dc5c38b591fda032439b87ff00ca12dc06e8b4f08da3fd40a78fe697d700dc7ed806916b23fb42468b87019202c42328925096e4c2413682710ffe397c7ec909f01424f647a4833d1fc900360348b591fda3fc4246800d170e2d647f680c901662f4e3ff84b7178f11b47f393271fdd2e1e7f78b8701662f1c9938fe6978f2d6420b8fec970f2d649664b6d91323f625acc0e716573dfc592c0af16192c7e3af813923ca3a0a586c75f02722c3258dc75f161b47f47414aed9e92525c77e4ad9819a3a0a561c20120c12a3e8a6932909c52a2e36e90052a1d2a0656c96550c5a5b82304c213042a4eca0edcc6103b518163028609095a482a1adc35b1b5e24d2248c06f09211c2e5ee870a94f35bec3d991190f7e4cc49bb9340949706fc3ec8781070e4cb4aaf4a2babf222924c8c6c31321282669191e693bf06ec56b42f785ee572c3dd85b91263204493b487daaea5caa386ca792bb62a022ddd14d06a515ee91e87988a3f3fec11d90248a3b315c5c3811b145513be08d85ba89830e7c234857b274601fa083c6b70d72041a1ffc6c118450f160dd8572871b14142ad4365817a14220bdca8b151e2f4cb218b0c817b2d5417380bd0a3a05ec36f859d0d7905ee0bd9739017a5cec29581bd0c622a8410c8121008e094473f8d6f13be2a3a0bdd739017a5cec0488b550a3e055428e835d05ce165c9d793710f2a33549108dd1072902f61ae8b552e722b0c9ce825f04c20b9c83481bd017a14cc298817b02ee0e5416d922127ee0d941c68025229a085c22a805325264dc451a8cd528b647b428187ef04990e362cb853305ce0e348a6821708aa014c94983c515e20b4c3ca43c5a8b647b44fa85030fde3afc5258c5e871b0d4c9fd89f50a063e7409c8ebe86cb0d745aa80bd02ee0e54b9c8531244214cc9fb81bd029a2b0c173821919e200941e283650dbe1674b4b86bd1a5613549809317071a17b4504438d837a0d745aa8ac30e1a17fc21a83bd281e339a1b2cb5506ba05dc1ca9221037a18c443e40bd86ba2d54b9c8ac305ce41a40de809106ca55c40ac84ef211e006c017861d06b21ac405e838f24421e5422a852f2e4502f61ae8b552e722b0c0ac82e720d2423c00d802f0c3a0d64358939d04c22bc4994809104be06f41ca9017291624c45508631126a02f48738795080a115423d84c109fa0e341ff841911dd02f629780bc92632d54b9c835d1586056400d82e720d2423c017861d06b24ca40de906106a618d41ea89310a692b0e902953a92631b7c9ce826105ce2bc436e973916aa0d740de85970a6214a42978365017a2b0c830835312624fbc7544ac38b2e4ca46a992eb1d8102f605e9355262a094458d4abf8a32156a547caed17a62d62517c6e12742000a4ced34b26a109361268c7d00ae093463e8b89133a2fac517820123461ef443c8c6f0dc528be1268a8f18fe)))) (q (q (ReplayFast.packedGroup 6 0x2747f48427033a477c017810121be100204ec39d079e16a488291de8093123c2468ff523063fc2020c041036a3fbc06781391d061d7c024809d024206b40b080c31e923fc407a80d31ab23f9c01e831d0a5a1b64ac496d909fa37bc29784c108aa3faa04ec1b5161901260da94970ebd01060da8fef019e3fc409c8e830ebe03d406986bb0d6a1ae40248def006e0c3c17382e91fca35647f380ab00823fa459688b3181e00dc7f8819101a605942608feb1fca00dc7f8809d019a3f6414f80a8819b01a413183f504da3fd403e82a722dd010607a8131292e02d47a4816509823fac1d8895d21a6238c3068fa707ea01047ec40ab81ea35647f38037080e519420b90d31fda4a7ca4b8feb059e3d240b084c0813b02747f2803700d2003496187e522fe1d143f3807d053209b416d8fda809306d409c8e830ebe012407a812281530cb40358547065a01ac0a3876d0ee2152a006cb2b01523a0c0068135033a3bf2054c0af016202cc7208def006e0394054811d1fe2003435a86bb170e2d647f680ab01f213ac7a48197019a03740f888e30736040c4c6821d042e16a42e1826d1fce11b498387e1079d040e00680dd03e202bc05880b31c8237bc034803701ca3f6c5ac8fed023a3fc42468b8714f61d4c39c829905360a543a28fe51fea3f64679833904c6193c1368a9b1fd5037605780b1016639046f78069006e03947ed8b591fda04747f8848d170e032472f8fa714f61d4c13a873905360a543a28ff51fb22a6c040845d1fd503360728fdb015e02c40598e411bde2e1c5ac8fed009e014472f8fa71fce29ec13a91c9260d02a65ac8fed0a0a02a40668f490a5603746f7816502ce3dfc74180e51fb6040c02780511cbe3e9c1488fe704ea11b453f4103801a141405480cd1e9203746f781671d0603e494240dd801a14140668f490152058406f8f7f02c63a0c07c8fac819b02a40b0800d015e040c173815681532d647f6811d1fe212340068b870192077c6f7806901ba3dfc0728fdb006e066c0ce8efd01523ad47a480cd03ba01f47f292090e8502a601b80690ede1dc439d8749015229ec160807c83bb00344a38173026a3a0a0cec0ff23bd066e08e8ff1001a066c0ce81dc83bf2d647f6811d1fe2123400680c901c2037c7ed8f7f03be0c3c7f283810532071460f878283bf037c3af41dd9fca0c3c77e411d965602cc08e8fe71fde49742be84fd09f610b448e411d823a3d2405780b1016639046f78b591fda11b403480ab1f0a3f6c00686b90d6a2e1c0118efd1fde04d40c9857d1d063ffc8748ff50ac63f9414c81dd04ea3e9c29690f483bb2d647f6846d170e01a47ff8ff5001a1ad405786b900463bf401b886109023a2c3a38fe91fd61cec4ae85eb18a5047605780b1016639046f78b591fda11b40558f851fb6033443087431fde1f6c2be90e90452141408e40cd801a1ae435a86bb016209b413880cc823b3be47f540cd867e3f62006c00d1fdd019695e85eb0875003608e8def16b23fb40328fe9001a02cc05880ab03ba3dfc7c281df019a3dfc5ac8fed09162e1c0648e53015602cc0588f851fb615f401b80c910c201fc136827102c23f640eb93d92a3a4972066cfdb1f4e03348e48f9683bf02ac059800d016201947f4811d03ba3dfc7c28fdb1bde2e1c5ac8fed08be11942368feb1fce0eac0ef873b18a60e9c06641df801a04746f78b591fda11b47f380ab016602c40ee8f7f1f0a3f6c29b8b871006077c92e824d085a263448e8adb110a2be20efcb591fda01947f4848b170e4e020eec1b5019d047600680df019f2c7c7bf4065801a2e1c5ac8fed01664f4c7f380651fe6033c6f780e1131a3f6c98c873f041e212c7f5895d0b9e015c31240cf816600349e98fe7170e2d647f680c908da033c7ed80e5023a48647fa81dd2dc61c3c85941dd9fce2d647f6846d001a2e1c06492fd0bf607747f58489096e159c9178713063904767bf88010e8a047456c41dd8a4244fc29790e8819f00349e98fe716b23fb423680790166019415f80eb131a077c2be81dd041e123c7f58ff512ba148497e4065884e17bc95c400d96b23fb405980af01623fc4246800d0ad23dfc7f78e4101ca37bc7ed80651fd2033c0ef842719ba100c7cc90de83bf2e1c5ac8fed019247fc62940cf801a01947f480af016202cc5ac8fed1fe215a47bf8e41178e37ba032c0af016202cc5ac8fed1fe215a47bf8e411bde00dc0728fdb1fde2e1c0328feb03be117c23680cf1fce3fd41d594990536093c2b88b4f1cbe0e9e2e1842d259d093e7f6846d1fce3f6c136827504e201ec7d38fd900a63c2c29685c3131a27a20efc0651fd602bc05880b316b23fb42b48f7f1c8237bc03480e51fb612345c381df04da09d41388fa71fb2226499f8ff50c720a6c7ff91790a8a4a0c40241df815e02c40598b591fda15a47bf8e411bde12345c380c91ca62182032cb591fda15a47bf80e51fb602bc05880b31c8237bc2468b87074611940328a9b0e8e1d0c8bf87db074e14e4220406596b23fb42328b87019202c4136827504e23e9c7ec933f0c72110c3ed9136801b2d647f68ff1091a2e1c0068def01ba3dfc0728fdb006e01947f5846517d62494160930880cb00dc0728fdb00ca2d647f6848d170e032406784b72612200472f874510c209b41388b6c819f) (q (ReplayFast.packedGroup 6 0x85497284530065064e295852d176a28345bb86cd174a1bf45e58b95224a458cb1d887708d620cc1e241898a660b320b3c16702f72ed45d2909110de202c166939482cf2e945da8bd1212221bc40580ef24a505961a88b7682c713643c5415796822f020a7cbdb00ae4f520a3c13d069652c2096ca91153d04ae0df94810dd20d2c7748876823f16548c489892a66428473393d908423e6208ec0890519040e82b9003081a41d4382907881bb18f4067c351165103369cb88450f7a0bcc353875681972a5c1038b02814308640508b5717a20ca406640a18196028458595fd166d028606580cf01ba083410c82d902062e0454880a08207032c06788c881f314bc298804681bb125454f40cf80ae032a066c2d9164204b457540cb85b2447410c817b01430ca47dc409dad0634da03fc6a715ed01f63868a8280bb3bd409b8f7680b70654ba640519cf2090474940499a42598469b404183060a4201fd3a30881003e245846d08120282006c5052155001e7f7803f1bde032c03480071fda01047bf800d0b0e003c0ea92610312068c0d08ff11fca3bf40248407085e108c2148ff31fd22cb47f384f1073a0fbc8bf87ed0fce1d0414c829f14f63f6c3b28a0a809301047bf800d000e3fb42c3800f09a20752007c0411efe001c7f68587001e14cc264400f800e3fb42148fe708463fa41ce842f1fe6101c0b080411efe161c01f8def0092314c7ed800f02ee3d22024c03f1bde00dc06580071fda003439b87390fc61d149d4807f1fea117c25184ce801f0b5c7f4803f1bde032c03480071fda01047bf8bfd25aa071c7f2800f032a3fd482182a7093100fe0208f7f0306001c7f680411efe003401f81d50b0e3fba003c00700823dfc006804903aa160c7f7403f80823dfc0d08efd026a00fa024c0411efe068477e8007026a04847414007800e01040c18f7e807f4bec74140079bde01047bf803f033e3d240038efd026a3a0c07981a31fca017405a804901a204840b081c71f16016c7ec403f800e3bf40208f7f001a04d474181d300823dfc04e8fe700ba001c77e81351d064b54028803f26de049a01fc05d00823dfc0038efd001a04d474192d5273e0752003c09d1fce01047bf80cf1fde001c27f81a1026200bc00d86eb144a16f41f0400780ba033c00384b3259a01047bf91dd1d0637bca4b8f4902ce06840988027009200fc0068ff3019a3fac03e90430c0e31e2067c407000e01047bf91dd1d0637bca4b8f4902ce01740d08131004e012401f809d1fce00347f7842d1fe6015c0668feb00fa410c3038d4f21864c0c51040cd88ca0282003c0411efe47747418def292e3d240b381a1026203b404e8fe7000e107c7f74007a562434c7f880071fd501f615784a9249501767f7809d1fce12cc0208f7f019a3bf402e840708364b347f983a9033a100435990de80bb01740b08def006e3f6c03e8fa71cbe49548e4938a80fb01740b08def013a3f9c01b8fdb01a2014c06e8feb075603e462987390e8a2374067807c81f3014c21685c304320f7ca84946c81bb01740b08def006e119424480a0819b01740b08def013a3f9c01b8fdb01a201047bf81351d0601440b98f49032603347f9898d08364e2c39c874524aa237403e8fa7019f3f6413691d4819b37bc0668fdb00d2053c6d28ff51f4e397c4cf40cd885a37bc2598fe9259a03343c786330756173c3388fea819b3f6c6f785c31f4e397c1488a7c815303d46ac405d813a3f9c0548ff300ba10b47f7405d9fde0174055c063049901760208f7f001a49847f8848d01523fcc04e8fe71fb637bc0688069096602ac966814f1fea0a6c066856700ba270c46984bb04da3e9c22f85c3161101760cb805c819b07540eb818906fe268a055c03701a24e2c4ee873f0e821ebc40384b9015612f2054c0a9017f106c12640ab8ace01ec0eb837f05a102a62038fdb013a3f9c6f78069096601047bf800d193600dc9c58fef0e82498420f8807165a4e042b381d50312068c3a982991fc902860688e5300fd027620b8def08da0ef425980411efe027405092d5015102860208f7f009211b496a80a104da4c1c3a68807111e159c5fe80ab2452068477e8135241a3a0a055c0411efe09b498387431fca01240e3918d01560a9c7fa939f230612a40bb8e831fe23fac3948f4881573f940688069106a06640ca8aec814301047bf92d51fca01240688069001a02ac0b092a90e861f6c16d920505260aa4157883501423f647fa8199032a3fc48998efd1e923fac07e8226815701047bf92d51fca012423680d100d2003405588010ffe1fc416d829305520abc41a80a11fb23fd40cc81951fe244cc77e8f4905e23faa055c88f0ace3192054cfe500e601d403b96b11e923f64242832d127102766f78fdb01521f7c7ed8def013a02a623687470fe6200c4308f97172209b41388fa71fea3f640f78899056a09947f586392e9102767ed846d008601a40208f7f22fe1cec53d8c532632397c04e8e83009e02a40558fe923ba3bf47f78427017e3ffc66e8ff4817f04ac63340ab9d0601047bf839d09160fc405f8b4b079e1b4c08f91dd186605cc77e88471e92064c7ff930a81533a0c01780f501ee3bf47f78f4903263ffc7fa88871fd20e7424583f1017e2d2c1e786d3261630cc423409d80823dfc09a8fef1dfa) (ReplayFast.packedGroup 6 0x176c0658bae8bb7082c2ed44198c16453c20c460784563a822fdd105278917be7b784111ed9176e1028b3a8b430be4206457d8dba59c41b9966d2b7a06ac4dd87168ae714e452e402182e20b3401045718c9a1a32010c021048208ec73a45638bd64abcaea43fda02a48541fe45519572279c0df8ae48a9b0abc5d8454b98c246522a3c93502e105ce0b981208a8b49c4742453b93f62c644f84527a3463042280c5970caa2b4466a8a2a89d3163433244d18dae450a260c4f70c5a1bbc48b86f4897b2794b7244bbad82115a25cc11b04160be418c89310f7512667bd870a875f1b141d790d70e020afc10087c728b20a2224ac53d1989123e10581708903197468d447f8cc61d6223ece5f02e10f1627b96bc876307046ce4171953e05c43998af882e30ec40b8847d15f62b3454f8ae7157611fc4f481bf02360f1223fca9f157611f457d8acd02e22b9c08b81c115ae14b456e447d959a2a7c0b88ae70daa11f46d48aba88fb23b433b42d1a5420b42237c11313bd118e06893c8856f1ac415b445d817a578a20bc5a10d0d075636581d4881b04ac5f044038352329a1fac6f71f7d025e35b809687e70bf459943df8b3a2cc210fc053043d0c56057831482e32a7c29889e902e22aec08883de801f010c00743f1840214cc01241718a620ec40b843ed878609321efcacd07be27a40dc83ed155e35a42948adc87db0fc43e983ec87e327a4405945d15b50fb64f481b9070a0d2c56d945d2bb6204c1708781241d0f7e4f481b906fe2b9c0eb8acd0242398c48b8da915f60f164e58ada84ef292c409417193d22be454f811100ae0f1455d81b902e22b9c37487632c9e25ac43c82770402292c544417195f205c443791a90dc62e7c57d4171957627a454f8af90ef21ed417c82f504021a8402386e326a6117c43c87d9070e0a643c68170878b2be44f48a9f0222015c1ef8afb26b244f44378aaf0ef22d5409e83c507c30444b2643df95f227a402b94730a6e134c1e2cae713d22be478a80570dc62a7c43781110f6a0be4100852f00490ec60de8acd155e2a7ca698ada87530d44473419585ce065428b43a78d7e1b921cdcc81248628c21b5d3e7199902b62c880ac827f04fc7d8937886c7487c508434d85c21af219cc65f285d0cb636a8a00823f19ec36d9185023d0c3e1e8945a85e3452c43542efa61a2d4a168c1950eb50b0e89c8afa8583161c5ec42a99d86105c75642a79e1a04d474b429fabb61a9caee42958d3e3332149c5db1c7509f6a8b84e884eb1cb41264271911a0932132c6dd0c85098e6e28b16849f589c1b982e7119a040454542338c4e3ef2113d5f924a1083e08d8990840f4e547bc83c318cd07c6af585c683bf0b9c7d241dd86820d141778ec083ab1b3c3698d0e839b199c41c41c3a29a475484a419d827e29e20ccd14d08a905eea2f94b882af09442a841498a4e423a0a0c6d307da5c6a095c9270d7e2e940c98bc10df613640958b7702922e040bd8bcb15e621bc43b88791016207c42a88330fb211fc0ab8199033a050429d850b091215aa0a0c141106a1ffc0e0857308d6105c25c419d83865c842b941998292015c0958b8116ee0d3477b82c3153d055e0c9817b02ae2f2a0bdc17b173e2e940c98bc12a7e14c4506414982ce04ac0bd8199033a073408fc67b06d6052436d811e839b06740cc819317821bec0b396b703a6073429993ec83a71b8479c8002839b04ac5bb81931782283409f81670332165c0bd8ba5264610f49988821033f21c4374419d82f606644948169179605ec5d294730a6e220c5da419980ae2f6c0bd812b16ee2e940c98bc109b206646d98533141a04fc11986e310de1f0440f93310a1a18fc29b8335069656ea0ccc19326222f020bdcbe3174a06640ce817a83332f8c02b91a910da424c0c98bc12d022ed20bdcbe30332015c8d4886f10162f6c0b386c902562ddc5d2819313c6516c5c4847f07862e54299817b0c760fca0cccbe303262f040b3819926e219a40cf419d877a226a0ccc43d17c60664298817b97c61b240958b7703262f045d28a0d027e4cdc998412b83262f040b3812b17b6165c0bd93490cd206745f1819f80ae2f14780419d82f604ac7bd8bda83370d8c231417b83261afc0bd8af310e214cc9ff419982ce165c0c98bc1174a2f2c0b19358831338f4001412b80ae2e940c98bc10dd221bc40594330312066431c80570dd221bc40f812b17962e940c98bc109b22e5437395772d662f8a095c19900ae064c5e086fb0d7e1ba4437885500ae1ba443b883310de207c4058b811796064c6d98533141a1d2c5f186dd0255066602b819317820b9c0cc8be32352050c5da419980ae064c5e086fb174a2e7c29786e31b663cd4437419383262f6c37c852b0a4a37620c9c529179614ac0c98be3174a2e54b458bb50d9222d42a0846b2205064e29481670a56000c1008b951252064c0ca93eb1616066495b879d04922f5c365852d141a01ec13e93350f45066649481670a56000c0c9819516164fac5e5859704022e945ca843d03320074029804b00ae14b454f8a0d00f646b44ca846f0f4e0934725945b047607346b0419988a624a40b3852b0006064c0ca8b0b27d61b848b88bb5033209848378a9f17020b641628b39065235fa0ccc1671252064c2958003042e06562cb80d50426))) (q (ReplayFast.packedGroup 6 0x1bc61586ed1eda17547b940a38016023c36a806b00de01b489080a31eae3dac8508221258a44247a581ef0306242c7a38f411eba08dc1c088d08147002c0be808f8daa01bc034806d1c02373c110808f2a1e448478e910922b9023e36a806900de01b470082211b9e441c6b981fb07f638ccac88e1918560c0c71482d91b8213c47078c2111b5002e037806900da023c29681f304b60df47008dcf0016543caea97032b4a100c016810529ee09aa005c3b7011e0df46e7806900de01b470081f30016388c99c88a8801701bc1be8069011e002c71b852d03e6096c1da8e328017023c034806f06fa07cc6e78e131c460edc296815f1b82096c719821109e238a471893271c4e028c005955d190d028e034806f00da1e4c700400b80d201bc0368e010016028c2e785ff0bd637cc71a85af045a379c8b493db0e6e4c6470743b78a5a07cc047837d1b9e096c037806900da380406280c3228e00b4135895b00d201bc0628dcf02be3704719958b1c460edc256849d1c510ede03780691c660ed471b437d83e614b41db80c501865b04254837d08120f742e993bb1db21944b1243b784b607cc296808f076e275420484550daa14cca87840317ed11564ea806900da384c6fe84ab28da46ec22a44ab80da01a44ea815f1b6e381c8588dff093b13c41084455a28e00bc5e64409811e275412d81f32baa10248e1828c881301a4047806d1c16096caea8e0703e614b41da8dfc876f1b641db43dd84b657540f9852d011e01ac0348dd31baa0ed46e643b783e614b4a56853304b657540f9852d011e42c422a8bf7005e0edc0af95a507ba1cec204896087bb01a47128e211b7613c44cd89a70a7a265a1dbc25b2baa07cc296808f00d601a46e98dd5076a373417d8dca876b1c1410889bd0a7226c212dc1f30a5a023c035806900da096c0d581b11b9e3724a5691210ab5096e29681f3011e131412d433b85f6448212dd0cf1b9e451c9dd8f1d005a1af42ae806900de01b470080c5095e12ac3cb83b7138d07ce299852d011e096c0f986d52d825b0c5fb825d07ba0cec4ea41f384b607cc296808f00d201b42e883b50d3227547038403093a1b645fb449d811e01a4000806d093a527c7018ddb0ad21cfe666811717951a6619e825d030e527c22c43b5811e14b412d83b507bb0ee45ee962f28fa0f722e8c06b00d201b4b3d8e8904ba372212dc08f00d214b4037806d1c02373c19e825d0296388c5de825b293e377c3a185d1157e38ca2e8c06b00de01a403687051c6e128c717856912ea26a434c89b484b7023c034806f1b9e01b4700833d1c46052c12e852d0ba107ce0f9825a8ba301a4037806d1c02482c2b08e370ba238ca12dc08f1b9e14b40a6814b04b50ede98982351be5096e03780691b9e13ac6ef8131026e37020f9c52d011e096c0f983b5876a116c1db962683e70ee45ee844f009e07ca12dc4590772096c5ee9320881326f41a88c10842325644d383511281023e2968749011e0844035806d0bde10244b98945206a246a204c06b00de1bec20493308bdf01ac036896f127a40d448944098d8220942049651121d102641387c7104a1b04a499651126d08463a4806b00de08444a489ab1242524c3e288252662261a108c7490e7e05f4047826d00d601bc540874b22a6165c5d58409050a0d4c830862d09924e148b585ef1ede3d2c1088f4688132a043a5859700d601b495b90a311b242c42e28f531eb23d54316840904991d2e36a806b00de01b4b6189cf1ead1d2639f817d2ce11d0e96d806b00de26c44bd89930d864cc488c887f0cbe198c4e68bdd13891cfe0be852d0e7d1d062a4899a8e7f01ac03789b913ae26b439d936710462094427889505ce52c41a3937306960a148188f3112fa271a39dc06b00de01b44b189d7129a26b4790937887bf0f7c06a46998cbe1a622e9d5792b1a451a2e8c70513ad081e2e885310ba227442e98927226a13dc297873b0a5201ac034811726c2081c45c88130f024d4239dc06b00d222b44b8912326a1174e4e889131162044439d87408ba326e42e889d10ba61cfc493806f00d61d0c2878537210e4d9ca3989a68e87209c3e394930e8306f449e473fa6c21cfc08988a10e8214cc487474180de01ac88d83c32c26243456f89208e7f01bc035933110422034a1a45d38ba6265a39dc7c32925174e48d898129a606f44a245d193a206f44a6898b00d601a449394930a5a1f14460877f26a10a4e4e3806900da0a4c2e98ded1be23d0c2e88df88527271c39d806900da38247a182928ba701a42e985d51c5a193c6ff473b80de01a49528df28e7317b48d34733840a237a389c95f0e2314a44b0418b831606447b3470f8b52119637080a081a31b8402b88c90819020603a8077016e02e4779403f81a2119401f80808e1b47c4144425b8062169412d41f3843a07cc12dc25b0ca91c2e9c483730e2d1bd6179840c8dcf087493746558caa385432c46e5841a2d5a36dc2511cc5064e8d686a70325149e2938bca8d6b57f4b69419385e6064a343c58d0c2625b233dc5332d4d19de0c183988ce314b42ad4419883209322b9ca590a8215ca332c43318d118ee31d92ae8c873eac0b8463f8daa30aa31dc4ab257a18ac86646258162478a306c20b0c261d8217bc20b0cc60f2417b460b8b3a17ac85886528197) (q (ReplayFast.packedGroup 6 0x1442034c067103e1de4035806f00d24cc4051852b02da4d4429988b8814701bc035881f26621de40348973121e4d4429688ac811f023c051849f03dd01b60cf80df040207cc0ba82010f42028c034806d012a09e20f9c7a1014601a403688f704f20b1446b419f8f42028c03489bf033e23dca3488d6833f26fc3d080a300d201b40ba895328d2232a0bac8f300de01ac40f933111f21de403481fa81bf207c3bc806b00de01a40ba87a1014601a403680df122653c446b40df80de01ac40f93310016000c29589ac80cf002c22f80df03e6019c0cf8003137d067e037806b103e4cc43d0877900d208040cf88f911e607ee9a8852d1139019e037806b103e07cc998845f00ce002c00180470a5a26aa033c45f03f6207c3e0808f0146019c035806d124205b42cb82150426065451d890126f224bc19b86dd069907ee0f9806f00d6207c998845f0f821de4034949326a207ec4d5852d117907ee0478067032a25320f9c45f0f821e84047800b00ce261c0018201033e23dc4899493032a24f20cfc06900da248a06fc7f903e6117c047800b00ae037c4898993119217bc7bd88f681bf002c02b8b34811f023c00580571392037c999408f9392002c02b808f01bf067c429408f811e002c02b806f00da26fc4bb80030cbe080432386ab1c92249a047c00b01be01ac03789d726b221bc40f852b011e26b206fc06b00da037c43787c103f60d2c1b98335129907ee06f886f103e1f043bc806b00de01a44c5892726624d44a4989ad11823f344a640a38016022c051896283e701bc034866326f507be40f87c100d601bc0b681f3292607ba0f9c81f0f8224f4a49816c814707cc437881f0ef201ac0378b55124e07ec460853102a2052c4dc89ad146a028c28741fb80d601a49a8898a83e7253443787c1292604ac00541efa66225120b6c06b00de05b20d8c25d093214020bac8f311ee4d44998889d0a5a23e20b6c9132662246a06fc00b0117015c374400b840e258c045800b11f9022e0458927040a05c2045c9270116025616281708117037c034806d04f21e8c886811105f1002e04580df001602544bf800b00d601bc0349331104e1e049a88926812b01ac03784dd00d206e40b6408f8a262682005c9ad011e0254497809513a2002c10385291142241c5e5933b037e1dfc3eb934d0361025604789d7012a274400585290daa05d460896712cda0dcc1738f7b2b7a055429182ef04aa1c2c54585f7237905d60ba8095040e07bc499893d2676046c3bd880d272a25020f7d6710a3256f20bac207001622ac04788c30a5222ec4e886d51b5222c204ac0df02ea01ac034852917960254666417582ea01ac036933b0eee1efca4983350696023c4e8892f03634cec3c0883702f33b8ca8741758a0a002c103806b0e2622ac48394930f8a1dfc1f0408f840e023c4b14095933a524a047c095011e1bdc035806d01be4cec3bb87810f7e4de4295897702ea253416889be82eb1b0493d40df8016230204ac2070e22023c37b80950a560b4429489751366198c360806f00d221943fd84730792333204ac94d06a2249c00587211181023e045852b1392023c29489b8811f002c37b808f118201bc036933b0efa1e0442781ee811f197c4bb408b840e258a005c9d1040e14c4296800b011e142436c82e70116037c04a948902f10256045808f012a0cf44b1800b00de01a40d88e2302ea05dc6ef417580de01a40ba41b182fa025604a808f05ce01ac0378343036239547b08303026a3b5a0d8c0df011e0b9c36c94890a5a002c284808b02f31944271962681bf0254047808b0ece0b9c36c852d00161424033801b005e259c1b8814d00ce01ac037853302f22fdc0638e551b9e037c09c8f4082f3053400d80b3293e0c8c0c3415f8db2359a04ac00b011e142404582610a5a025442f87670db2258c037806902be373c19e84eb1c46377c0bac38105b2383a0afc10900d601bc0bc96d923a23d747a38cd10482165c0f940958016023c284808b05ce1b6429694890ca2589c66884e28117023c17386d90a5a002c284806900da0d1cad6834101160c040af80950f923814376853317ee42c4a4e829282bf023c1738341001614b40458303068e01a4036817d000204d46db408b85ce0d1cb3686d90a1201bc034806d200e37eca448a2d02ea402c0fd8fb30362022c02685b306a6057c4d98c3711f506c60368fb300de401c0348dfb0362057c47d8733179507ee036806f200e01a46fd804b0362057c4de8741135107ce034806d118a232c4a788e083df191c34b870082bf30bc804408f811e01ac036815f13ae258c4a689af0da226820d8c479270d057e04789b90147275c2a089a0811f002c36a808f2d82028c0af950f2baa5c0c0f7837b036107be3278220836301ac03689d51e9e39041818d9282bf028c047800b00d601b40af89d5036207bc79e80df2c7e0ac20f7c06d00d63d44035806d05b23d341c089628363023c0d896c129b5057eb6086d50442193c89081b115a635ca051c08f0daa002c05182210c9e575489083fb1ae5028e047817d04525b0436a806900da543caea81a91db237ec17d86bd0c9614b44ed408f8016023c0be80a300161b54035806f00da3d5c11082b303fa01bc035806d1eae002c051910703f642847a591b31ec23dc44e386d500d6) (ReplayFast.packedGroup 6 0x2f6c54085911b7a2e7484b96090671065640f82e725961b7c2ca829d275e040c1c58ba7171a189c4be81f126ea06546de8b9b1686332c5ed945319990e2e08186c5071608544be875b07373b445c98ce287170b9c14e85950dbe4b2c6de851719920dae36283299da2215202dd37500b60c0430242f18d8a46e2121d1270d5a1d72118c71916c22c8a0e6c1f123a9037e36f859502560f6417386bd03da09b406f8003151e14b4045886f0f6a000c10082f30d4e21c402b86bf039a0e2a0f6c23101bf040c06f82430dbe0f6417886e1065207b2118c10301be04ac36f83d90b2a0b9c35e808b10de202c02b80030402281c9cc93e7229a4ca4271852d13e507b637081ed04610bc6178845c82071b7c2ca83b507b24b2c173829d1b7a037c09583f90a5e040a14ec2130539040e37084f90a662614173808b00ae15f41cd8103082e0dac2148a3f149a1cc45a44429a7ce330a1b5c36b149d105e52b95d1198d040e2ad8533130a015c0818d29082e36c476344178a72105a081c55b0a66015c0818541082f0dac2b941038d9a0b9c35e84d5011621b4849881b22563e241f3834b0cd20d0c0828b5b02050e6e2ad86e109f2319c477839b1d8e050c28e43f981be0fe4126440396aa041476081c926c50fe636f8595076a0f6417380030426037c97986bd0dc20fe45aa84ff020a26943f7841719663b021fcc6df0b2a0ed41ec82e701be4bcc35e93750dc20fe42f984170652100a20bc4f9164d0fe636f83d9112604ac00186df0b2a0ed41ec92cb05ce084c6de80df07f2015c37084170dbe0b9c979853109f2132419493e0882f34948d684099da24f9c8874403911a160494043f984ba43dc06a8499274e2fda1ecc3f90a660f621fecb150cc2305a1fcc12b011621bc3da83f9000608041fdd1a317e10fe6095808b10de1ed400182012346037c4058bff180a2e8c12643d98256022c43787b507b2000c10080f087b30f642fc43f7859a46921ecc59507ba08042e583d9077a037c517812b011621bc405805727ce1654272910109aa22dc8d043dd8256022c437830f8f6a03c68d1896881bf0c3c1ee859501be080402d86292aea04ac36f808b10de1ed41fb82e7275e0bc48a6932909c603c417986a707f103c694980f1274d0fe6045886f0d7e213442a42f185ce02f41ae82f087ef022c43783e18f6a080417986a12c1a080417986a723462c445fa8bed0cce2ce2187c12b011621bc3da859501be08048d18629101617141de830f2596250c880893e861f18a42ca830f01be084c1da805b2342245451d90c724ea015c3708a711b32160c27e43dd86fe472c02d43b7811621bc02b86bf10aa548437d8d28876b0854a968002874f086402343a3874e1a6c3539192872309b4333840d072205c433080572c9e1ba443787b505e60b8435083a302363154666954318590e8e13680a10dba29b41a9852b061b4ca41864391a4d24e62186c5970d7a2d6c2dd84e285af035c77f402b860e4a02005c00b00550b060059164802b002c00a40d780161c8a039c00b2321016e2ca86290b8a18a436f86f107a2016c16b83d723021b7c2ca862901ae105c9d7925702023344039916109f9035e36f8ed507a2016c16b83d723024ebc2ca841f00e6004cb86405b8c52016c2158e4280b7165431482c11fa2035c8208417072210e402d843481af0b041db407382023344b4f405b8c5210a4827805b209212a443e405b81ae122c31484070b9e35c41d187e522fe1fc43a283b505ce06bc676830d00e64034817805b1ed10ed631485950dbe4ebc1da90c916b601c42828e1f08822a6c03d8462876f18a42ca84170dbe4a8497081f1061e468486483b58202334478c81351d450b06314957507f20fdc160904f080e16a4829841f25c240ec22b803d01ae1f7482443918b2a18a47919053083e1712160c42320a508c636f859505ce5c320f6c24d05824b2c31b81ed00063e0c1ec85e7145e0b9c36f86bd0bda08c40198105000608c4173963d08f64dc2160c5f30dbe11741739329284a467c0098b97111a4a0409c82c122910df61b9949483db09345b282e70dbe1174206911d05b2274c0b8820506fa3ee46a7932903da1b7c8d883fc86fb173c30c863520410d3608b94ee86931b7c7e884750c050cdea98823485070a0c33b42f78792082c33182f70d561ab42dc958107210cd66228abd18610c8e3818292835706a40d5950e85ff1bb444642d1864e0da410342b3897205c2158cd6518710a4e135827980c62b72135cd2904d6349c1268ccb04f22f041e28d1915ba082c34f8cee84f308446898ccb18721b546d48bc080ff1bfc03f427389a6296a135cbc104b757f4665422d8dc20992114c6e310de1ed48d1882b142d088629780028123028c1b2809084230da47d483270c56081e36a871914a62c5c17f41fd822e53f20fdd0010cb609cc7dc41f397b6082c6a241ef8b8e498c31a419f8c6218d42e1843282eb4eb4318416d8fde10cc12640dfaa5e000a051d23b22b20da4a398da70dba4e7405e82e70e5e005c18a8348811f0ca409081d71abe1b6a037c6f7094101b694d8c5880cf103478a959e8017002c033806b90de022a033c00b00ae019c374406985a2145a033c06700d225bc295806900da21e43ec89811226207c3da806b00de023c10082f30d5a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe408d82f30d5a01ac3708a0710163dec27283bd072227fa0e6c5970dc2074c31a81cc84df037c0c982a7008e0864045886f0f6a064c153804704020c247bd826f0dfe1154220426f854a09ba184c193054e011c1008de1011621bc35f82ff90aa0b4637f86f9140e2f6a153c1930502022c43787b505fe0a9c16842ff83260a04045886f055e0b7e37086bf10aa1974495840c85a31bf435386f916ea291c17a42af80ae064c1b842a78dba064c1be95bd06e60b9cb38930d0a5617f40ef4281811621bc3da819318a20344095815902e23dec1058999187e53ba118c2ed20e508865e58c111b7e4732109c5332639064e0c980110dc2084c7bd80a1032659b40358767213a3decb3886dd0b2e0cfc2998a8f0005084e299823104260804370840d011621bc3da83fa84270884045886f0f6a01ac11882010a4e064c40580570dba1c0c0f5826f0b2e4a8414083b5042a084c09591a305e61ab417084e51b7a11ac1e1846704d64a9c60242818402281c095426f811621bc3da8057087209a41d18b7284630884001823104d257f43ea42698dfa4c52118c00317e2015c0f58c1284434ef4045886f0f6a1b842068bff234608040018c89154a334a0c9c06b03261424370840d011621bc40580570d6a46b4352960f0d1d064e00886e10326088408181b28443022c437880b032642741188057044246b2118c6a51992583c5df42218dc21034afe8f3a8327064c11886ff044108c6045886f0d7e1d520c9c231011621bc3da80570a66000c100822d032508c6045886f0f6a015c134853300060804116823084d3302c110c08b10de1afc903885480d714c4035421b811621bc3da8057000608041344159966e2cfc9b289fe80d714bc0958047044214a4035923b04de086c0ac967084df088402382010dba01ac1738529140e0c34b314269876a0e8a035c22100d60f840234221811621bc1108f7b0a5e1b84206804704020c3a118c6bf10aa0e8c5b8422d8a4a468c6d64221844214a4605808b10e214bc35f826910710886008822c83f7126403440f9840203e209ac89f014604d20fbc2e70c2104d6a3995c516aa146451a4059914604d402c82a683db0bfc396416982d20b420e5c06514fd05a6a3981691f5217b48ac4169864e0da418d8d1723c1019e37d8b6880cb40040fd826f1c19005e4518170802305a4032801700ce1b741b49159020600448de406580ca15e4a39416980ce005c03292a102d105d610085a0823f1b84913800280cb005c033826d00ca047c0f68382823f005cb4b8597023e000c5658201011621bc3da80650dc20e9c51a411fa8e60da436e801700ce01943708103146a2d8421280b527620e545558f39050219e42258d3280cf005c03381cb023e05d42e3411f802e072c2ca8221023e10a20e5c2010122019c29983dc823f005c03386e1023e022c8ac886f0d063ce43da820126524ff41c5830880cf005c0fb800304021b8402b8da706d2456406f81cb250e47dc16680668397024403286dd002e000c6488565039507de0328091002e000c4a5914d03ee302cb319314839745340fb41c78e3212bc38b4017882e14c41ec801907b2105ca398231038e45640e580171b4e019437091830d0a51b43188025099e0abc4e08fbb087643ec9e34231882e0da46d386dd00ca0e542998025220a4f1416f823087b30f6420b44558faa468c9ad4441808e08043da86bf10aa10e63ea842ba346304a214c0650705106e5328526882f015c374886f0f6a3144095817107f30b34b2543a7871607621b8ca6702564f9c66942af9382529496793c680db128c8ec4011855e004200cc02900321b9a032c52b22b20da41d3852d28e615642ab83710a521b8402389c1283646341ca806d1f7613f463480650cc90f662998978874f14b41b8852b074d0ed69f591a327210e6e3308a6c86e314b429486e109fa04841b882010dc20b3402b808b0dba51cc764886f0a2a16fc3da86bd07170b8437a43718a56000a0bac6e101be05d21b5ceb108363ada19ec80b105e15bcb678ab086731b4c38e43299a5234e469a80ad1941076636e837b1e5e1c620cad0bb248a2eec0ec8371068504664fc8f2c814b18b4463405b814a046417393af068e52c4b38886f011601a402d862719cd016e2ca86df00b504661738347049252c41a59671014a22440348ed121ba33a438493e90d2a1a748ce8cd8814b0b9c03481950672029412481192ce252c41a5852d17660cf42948c2d199a0dac32f88550d2e0ca21b5cc85191a28cc367866b037e42a219ecbb306d62f6a194c85110aa19143628ba10cd62ea208cc1190006029419e8259032a0b9c034838b05ce1b640af8af12471046619c815102aa0294124819505ce01a49658201042a18248cc86c70dba0ca45d9808b00ae21d4424811919ca2f6c76895ec8233141442887b524d62e345608c85191a28ccad085910f4a088c3359535021a046424885dc814b0ce41738069259630b41a08347069605440aa80a5042a182479591990d8e0c1418b832900ae53949a940a586820a241478c0901490ce6173806919923b4419c438b9916338ca93974486732aa442a432986521b6436e8c8b19c6549c5d9974286530654428881f05ce4b2c19c86c507360b9c9658a811b7a332419443398d7a13545d38b8d1742) (q (ReplayFast.packedGroup 6 0x4bd401082a51382441414686332b2233cc6f285e8854b03941528ff921821b5438c8531004216fc4c282a98606391a152c585023f047c07280211ff20a8c4e0863b054a5752151c233078a4a6208fc0e502da00840298ff90b86270429783e281cb160427b80e525321a2c94a955d004213dc07292990d160a8a072c53109ee093407281ed01d314bc1ed40e58242008427b824d03da170c08f40218a5e0b4427b802105be03a407280b3015e0c3494a90e52582562429884f7049a0b1c16682a8861b0b4427b824d00420b7c07480e5015e07b487f8d590a6204c4163811f859a047a168c02105be038407480e5016602bc36a8ff90a6214bc14782d10c5a134418682ab0866493c85f841c861b00bc167841c85a314bc1869299252a0b42186c24d0a5e1fbc87f970508390b7e010854d05be44d416e42df804215d493795d505be030c8d742dfa4de153436a8f812376031a010c02105210b1636a91210bc617b455140218a5e14c414482c505be0484a05802086131b5407185770e325754251915a85bf2d0c345823307b61334168cb43049a1a2c7fc85290daa1fbc2f5860b0bca17cc8908f9919e61af2162c5310a5e160c2c082c509ee093436a8b8b03da013499283db21fe59640578131058f1bb404f42c58b0213dc297868b12fa0f6c16242a9914e0aa2162c24d03da4a647cd824d03da4a6436a862f058a330437685f308f90b1636a82c50bd641742a342c5858a0d4c34642c5849a18cc5c5872c81af035c3f242c18b2a189caae81f112210ace294806285631b048ed42af905e599453942a191d634ea149d2cb142209741b18bb725bd09ee950941a80d30b9c034426ba6d64b4a12fc52b00c508f68ba81c38a5a018e67780631872070c0de8ccb181a534c5e0406380c62f0211bc351075d018e0318d130526332c6678cee80c714c40314231840a0b1436284152115070e0e18d21046e08c469380630a66000c100808b10da424c43788510f6a2f0464c91a30cbe0bcc60682e12d1a037c68e42379a4e018c0c98d28846308c469381c300c61c0c135808b10de20f46908d190c3614cc64c42319a4e070c6948d251a42120468c4197a35221e43ec886d212621bc3e08333222e37ac77691bf019e065c15080d909361e420e1c2371a32018c0e18d27011621bc3da853317ba000c1008bc1234630320e1cb47038602842cb82b11a4e022c43787a104be000c100914d0caa08c413d42379782018c2d48d2702e25b9c299823c8387070c69380111a522f0415780bd046e3032157cd270386022c437883d00ae097c012820129d6348212fc53300c5070e68c8d271782018c29980030402004469486c92c1a332a00fc597256e19541d5844f003e070c1a9414b85ce487c1a0834304be052c063425b878e0932031cbc104b6018a130c62d04531b6446340639a4e2f04114826100c609342608d19055e16a4130852f04790abe031826b0dee332caee8cee84e706e491b81471205099e173834104b20d0cab892cb0db2077c18f83f312fa4ebcaae8105236109861918bc114b6044411481d71872344c0df822b0ab60484737422984e614bc1578229017a0984693808b10de1ed40088d290dee2394023820105f2099c8878854845308a4157c2610256349a114c2611a4e09cc29780470402004469486c900ae08a2139cd1304e6159c1308d27002208aa139c2611a4e015c139427983fa20ba130c27902422f0419381690ab6098430342a7849a018e031817084f3018413c824c84c3044408b8a408463233c5a340bb8b4a00b413082ed046202ecad342a5895a4a72151c9c121c9091e12381708533435c608428181ca47a2137cd430cd6352a11bcc5b02e1044e0898a9283e7189c44441b181022f740d841b3810206c205bc0b7254246f2042c08501122844173921f26e643dc0a688be82f330ec5e5411f9c7e104c1b5410d821a33842d4811f0f3205e4ba583c714da0acc5ed41798b521e641e3806b14de2f6c57a81f32a35047e08f8ce100d62f6c54c8d072a8e3c0a08fc211021b338408681d717b629b408d888b024235ac12185ad0b56546a086c10d0b5201ac99e810d0dfe2f6c2d49507054634dc6c481bf0fa620bc1c2834b02f104365ed811f021a082cb6a8758821b2f6c08689e70aa20b8c3e6961f1559047e5ed86c10f721ef488688410e02150c37d86a307920c8c2da820b0a562b12086c8d505e901ae1408057011621bc3da880b00d6043408f81b317b6046c3d58762836701ac045926510dd047e0c9806b0502047c37c82d10ffa2f6a08fc19300d616a4140808b05be21ba086c19300d616a4140808b10de0b7c37c82d12b822f6a035c057055e047c03593e7025501ae370840d0502022c43c87d90dc201ac0088c2d023e33340df8385070e0a6443a884910de1ed4436805704de0434670817119b6164416386cb03662ffc8d18209069e43f410182370bbe178433683a50581047e0c9812b1492064c36e808b10da21bc137811f09060fcc449411f8f6a0a94100811f0b16286c535833914a90a968d18a1a85030a040c9808b10de1ed42cb826f0dba074c100812b2346281c17c82f305c21af41528c3f1ef64e642958a8e854b09bc0e982010256022c43787b503260be48d18c3f011621bc3da826f03a6080409580110326) (ReplayFast.packedGroup 6 0x22c43787b50d7e14cc00182010321037650e95d11801033e8e3966f1a110126035820d00920a6c29583b680930124624865f184e14cc06e8c2c8093033c045886f0f6a00d4106806b009208ac2998003040208b2115c06b0dc2103404588790fb221bc3e087b501ba29241158d5d19d108ae035820d006a033c0248bfe81bb01ac1068035019e0124370840d04d20374530956e80931b84206808b10da424c039810300b60b9c02482d1045609a68768a748457197c045886d2126015c13490cb193e3c04295822a84d3015cae8840914d614ac13442d18cbe14cc2968aef1972327c134d64700c501266ab95d114da14b403180491691033e370803502e209a4168840d156a5b4cae880cf07fa14241cd89fe819f022c43c87d900ae203c06791170c7a2d7a168c0572a4209a6045886f0f6a01ac0b886bf2d2209a214dc08b10de1afc001820105fd09a642a86a70df22d8cb4294ec806b14bc106806b006a32e49f980030402281c5f140358a62015c8d4886f0f6a08342978003040209a401a952084d3015c768952081bb015c8d4886f0f821ed4b7d82e314da037451340358dc2168401a840c841b083420b423d87e211c2113d44516ad083629880731a86070c0398d2f00e607ac2998ca52aee334a0f5c06b00e6352a06ec0dd205106461168854829f0a24113828e81b3167c30e40d185a22f2a039c057047a07ac0a78073047a083406c8bf10dee0344045886d212621bc40f883d00ae08341738a1104ba4dcc1a5813d16521d3c3348657087a4cc4031852d008e08042da84b51b1228e206cc14f00d60644039823d011621e43ec886f00ae08341cb8bf301b20b9c79a80d10fea0d520a7c06b047a08340a782690dee3642134c20d0b52378498a414f811621bc41e805706ae1a74351814e832308f402b81eb041a0094106806b00ae022c437883d047a06442d48de100e6207c068820106aa53ac2da939717de32d42c58cab05ce2d549ce86df0d7a04f41428c7308063274a0a80632e7628dc8688bda832308f41068073017a015c0f58bf080e701cc195808b10de1ed410685a904d235e422a40738dfa022c437806b041a1afc039839710a903660358c4e80e708f402b81eb0dfa022c43c87d910da424c43787b5041a034413685a90d7e309c7769541237e033c42a849b01b2064414d807313321f520a7c08b10de0f241c4814e847b0834644820d26ba022c43886bf047a0834023820100ae0d54045886f0d7e48ca168c71f171d083629982cd0256022c437848f29dd0346068870f011621bc3da883d00ae0834a758b5f017a2c548d1812a858f424c1d442c58d7e2154a90959285531adc2b641a383463c1c57f42a593d6283a14ecb7f065109de6738d55225e32da0a6c2e70a5a4dcc0428063027a438489d87d30fa2207c84995990a1904760a6825d07be035432b811d0b3a24ea133c4d90afd07ce1b996710dba0cb4890950f0afa148c0fb405b99a6004667082e70022101c0f98ccd00b6336c2c8826719ce015c045806b0d9621bc43a886d19d2437442888492126215cb3b968d0bba51341a5865f1f8619241a0426780b6336c0f98ccd037a30b41968aa919d21a2486e81c1055214cc296826680b74b2c17393af053a040caba945b19ce43243f5810500b507ce1308ce70206336c1738ce7011601ac437886d19d22144849968d0a5e3b42008cce1049a2aa400881f319b616441528ce700d6437413b42a5804214bc2948ce904cf322430a806283e7040c673852f058100466708011185a1be496582e7199a0a9416293af0b2a0a740f9862703e233a49ba8a3b198614cc11582670da229241a59230858b33346168cdb065a33a434490dd0d9e070422382a900c614cc0a8805a855304841668e72854b333467380570116040c03591ad10da33a486e8ed12126513412f4011849a06f467381030022336c86e859104ef255c661422fac5242b210fd54d011507b61008276823f179c2f886bc81d313dc153402ba07240cc2838f5e804300ac2ba95d50daa1c6408f802b09ee093411781ed005613dc074802b054a1b5438c836906021bb4010821f136e575435c86b70cd24ebc2cb835b02e10a9610f97032baa14a436a891d058a0aa42de82a48553087c35c802b09ee1e6c58982a4843f00ac27b86d50e3257541b49703004214a415282a9123a087c16c847d058b17b455542a98dda0bec35e8b5b151e171c58942a5805613dc08f824d0daa1c64aea822f03d90a8e8508a1f1ae508be36a8cdd2cfa247417d83b2823f1604015c021226a0a8c16c950f005648ec08f81710a620a94297857728ce3fe4075822f1f550a9615185792a1d08be890947f0bda08ba151c021226a4304180811f054605c2015d0c11ff21b5401582a9054a2e2a154c02b02e2008489a82d92182047c268863f05fa3eaa015c171004244d416c923b023e05b4015824d09a2131c261822f1f550a9634585eb067618ba151c2d91f5508be58b822f103900ae8608ff9080e3eac015830105fa0b1431983531e11047e7fc80210432170c08f82a302d9047e01090c10daa15dc2c285310e321dd41544021823e008403883088043047c01085772ba90396a7593971a99008608f857701ca047c25191350daa1c6493c8021098e456a010c0e5023e3fe486086d50e32))) (q (ReplayFast.packedGroup 6 0x18a199c54f00c50cc628a80628657148c031415582aa018a0a8c15100c50ca626f80628647138403140579ef6015a18ac0bd167900fe244803e862318ac2b140a3814624220fdd2a103f50ad615a857083b700840ed430f80420dda186c0b3062906366b3818c86131b0c39a42ff85d6176216fd2a109310b462ca86df00290b2e7d781472b990aee08d89ca854b04840eb8a23115e39b210dc431081609320b7cbcb1822299486b4143a7121c3207cd52706960b9c1a38701211604f43c080f9043605ba081c19102ce040c17b8142853b1f043da91a323f64aaa078c10302ce0aec078829d0286198c2774107820e22fa001c003054909de0018276858b000c6a442af80060aba150c0030541023e001808e82af000c0ab42bd8006353a15dc003154d0a7600189fc8537000ca95426f800627d2134c00325b9095e001868084a3000c98d423d8006417a116c00318d508ae001911c844f000c6af42218006094210fc0030f95086e0018b828427000c44b420d8006347a104c0032c81080e001933c83d7000c4e941e58006342a0f1c00319f1077e0018c4c83a7000c64541cd800632520d9c003196d06660018a72832f000c6aa419380062ba20c8c00315f906260018d3a82eb000c6ad4167800632ea0b1c0031a1d05660018d3e8287000c675412b8006306a081c00317c903e60018a2881e3000c53b40dd80062b22067c003159d022e0018ce6810b14bc039c0032d4d01ae08b941680af0dcca4a923b0a520b9c36e834306ea077c84785fd23790126001867a808f000c5b2403587a60c4200fc26f1a81005617386bc800704ac00a8057019e007c02380350a66000c100847117fd005601a80470a66000c100806b003e30748d187bd10f2033c035801502e23b7466f4035806a01ac00f8047002a01cc3708aa11a96304c11e840c806b012403181eb010a00d400f801500e61b845508c1318860d44aa440858a62011a01ac08504da007c00a80350c7205c40398d2d182230f45e58617222e11c40f18196810b01ac00f8073010a132c045886f0f6a05c435f88550256089c9784085808e14cc00f806b0285007e0238193008e14c4024801f00c501262968046803f1414045886f1016007ca198047006a02145ee853327320eda00fc0f9002a00d4042808b10de202c07880dd0312165c56584070c7205c4039801f1e3610f402292b726e20b2c3ca91d7168a121c9dc846908c2012207cc047006a1bec0428bdd0a664e6498a401f821214140238035010a2f7406e8189002a015c681886f103e4cc409e80f90a66007c08191d7030d040e5ee8533229a1a44a4f934e81f3011c01a808517ba0d92078c03501ba02140c4804717ba48842cb85330a5a00540cc8794810b011c00a8035017a4b2c04280f081bb011c00a8035017a4b2c06e80858a5a097404290e11276302410940dd81ba03c601a80bd08c903760238015006a1b842cb8bdd0206073431a8ad1022a07c415d915e808f03740ba804681bf50ec5ff40dd806a105c2cb92a10256037c00a80f10312393c100860f093201ac29580630a5e340c43787b52346304406e816317fd03c600a86e10c6a00d420b806b20c208040b8824d0c4204ac06f80151a0621bc3da81b301e1037e095817101be05641028073115e087a06fc0df02e20814045886f0f6a0b3417c40df806a00540b881d316ba27fc1008edd16025532012c59d04ae57e433f82bc802b01ac03980df004a0054173819109960b84045886f0f6a4c543ea80f905e500960c880df04060054173808b10de1ed406f807303ca0094100842b02cd079600a82e701be01cc045886f00d6132c220803505c21f043da859d0d7e304c42a852d0faa018c8d18201029e09241988bf909b2086a00ac0df002a0794101c6e112f202820f2c52f01be01ac039808b10da424c01a859d03ca3bc43348d4b21de3e220f2c06b006a00542ce86df0d7a1354045886f103e037c03986e100c6586c643850b0a1a10f409e92f716aa028200ac0150a5e00d42ce86df03ca043e35e90f701aa043c98041e581be005401a859d0dbe1af426a808b10de080c294867d0492015c039806b099646b43ea8c1308e2445c10080251885005601a859d0dbe1af426a808b10de037c0c8806b0436083408780150441043e06a825d274d005601a859d0dbe1af426a808b10de202c3da886d00ae037c2e7863902e201cc10186c90a8232f46018baf191e139c272820921fa043c23883bf03ca0052101c06b01be01cc265880b0f6a173c01a863902e21afc66b8ca9182a33fc5ea84e709ca0b8c10486cd021e468c1df8867040600562c98014841b00d406f808b0b3a1b7c35e84d500d6086c28d886d212601cc106421b90da424c437881f00e6018c643850b087a083698b86691f12352a0c8c0df0a66105a0a1c08b10de1ed40018201076a015c10d82c48207453451740499bea08ec7084035841a037c0248103273a0b9c1ae8b55006a0834a058175008e050c35883250a5655c20bac6e1059a022c43787b502e9050e3709227008d040e067808b10de00d409587b507ee2ffa067d5fd025500d6106806b006a01240678c190321033e045886f10a2207c284973b16aa14cc0818063027a050c067829c82870b9c045886d212621bc42881431b8e34043938d048323) (q (ReplayFast.packedGroup 6 0x804173937304ba56b45088085058a028407e83171b6a097c11e810f0b3a18c45508d8d0ead01360b382e726e60974ad68a11010202140508079010e02ec00d808d009a020c6da823d243e0a4c452833f057e195c2518ec1032a03e46c58d831aea361c2498d84817702840b3808705ce4dcc12e96290102024c08280fd01b20adc002409385ce4dcc12e96292b5a020445f83df000a052406c408782ce0b9c9b9825d2c52020405080bb003600bc0aa8087012602cc081408782ce020405d802f05ce4dcc082801b142209740508087243e112432b8669010218741a58163057902ee12e80a1033e02ec225906a833f0b9c12e8a11060a043c45f804b045d063e403837c82cf0214101820d058a1b04050819903be20e4886880d081a0a6c04582cb29f606242978268810b021420641638332077c0ba81b91bd102163628163032e0834045808510aa21fc44887cf014206640ba90d1041e1c9c10083bd12a20af2042c08b02c602840cc817503ca021411382bb0311058e16f806882bb06941ad415b8cbe31220abc7d92dd9054e15e86d306d244520a2c6fb056501ee03d82d90456358c13f4127a86e022a008c069002104962cb810f2b8e1d6a08ec6dd19f502b60458531038602b4a93811d03121bec133411d8a62070c0c4853903c90376050831503be029c06e840c80cf1bec3628701170a019a086c4a922f5040e8bd8ef281bb0b9c0e186fb01ba08c40b840dd8cce02b2053c0470143028416280dd020659c4b36813d02a2092429995bd0a6e1974053407180e24922053c0a72656074a081c0dd1ef6065a06ec531038605d437b80a1058a1b0406e8533020609749b983450d720d2c9a48189047a19a424a410381420b140cb858f0a66095c06e86c1036610fc1739635068d03760c480a1058a02b406e81750dee1b04b2940dd815a04f40ba936701ba10f40cb80bd0239037621f93672b3a078a05cc391208902860e18bdd032e02b420680490a620282056c5330365028621f86f9214e0e2a047d119212616740c481e5071610f4329879d0cd2318c0ba406b9b6a56ac0ae405f81164e6c55082c500be045c04780a100d604ac05c8873015a59c205cc08b058a14cc11e81b302060f2437b95b6811f022c162806b025602f40568b5480bf0b14045939b15420664047805f2d2e043410186f90615017e08b82c500be04ac05e820d04060c2a056c13d02a214cc13b406b85c601ac08b85ab2855017ea0b85ab0289005e1d382b3002e058c2978531017203740938289049202b402f812506a64dc41e8917a824b0e9c159852f0a620e5c04282bd032e164437d805f043e049432281d3109e4e32093c0dd017249bc15980170a6214bc1cb918d024e4a1c38d81250365049e1d380b90566005c2cb835302b6155448f8794824b065c1ab821f087e3af4207801d005a049206ec0dd06ba0c3206ec017074e02e493780dd0a5e14c41b0839b02a6049c64195ab003a1ae40f74127874e02e4937801701ba0e6c060836102a60e543ad825903de1ae430081a7055103760e881c906c2031c12a81dc81730e5c206820105f21eec40882b32866022a056c3a70dba0acc20680170a620e5c6d581b128e5005e05c9473074e0e5c05c80ad0166058c261853102420acc29795cf02ae03149fe8127032e121c1368567043e1a247628e8d02ce3abc2e183d1002e0d5411f8ebd087e03720b3c46d260e46d444740b9857a049c0cb8591010a14bc29b85530666084c10f832f02ce074c18481cc815b51cc15e8127032e16440b184c3016602e41d3852f043e1a240c786b10b32166c159835509620f9c0ea819f0b9a183c2ee884710a202b40d9419f8a5e14c499290c906b25a520c7c4c30b9610841e884b106aa0aca093c163098602cc1d3852f0a620e5c2cb821b033e172c0c783d7264a1624148838f024e3a7a10dc553094e27820cfc3a70b2e086c87b8163098602cc297853128e6067c280421b818602cc05c84a482c70af431a8163002d067e1d3840d04020e5c0cf92e101160ef4a8c419f84920e5c1008765033e0be42c187b3072a1efc1a592ab0255066e69981ee82b7072405780b5074e14c4297947300be165c280937121c645ec01781ef0eca0d9c1ca405f8d121e4c2804017874e14bc2988397002e0acc36e805f03361c64b4c871506da056c1d584a92afa45ea0cdc017074e1b7420682b30a620e5c2bc85550362066c1af9088836314dc1d1405f874e1b74b2a852f0a62261416786b90b2e51cc2ba857700be0aac10d90f90b82103a00bc3a72caa14bc29883a920c22eac0d8850127b6005a1d5cebb1d9a141c72c40178a620e5c0908016875314bc2988397043e1a241598ecf032e0b3c1aa907f087e06ca1d3c52f058a08f40b882bd072e183420643a585ee022a1d1c19902561fdc0f2439b818e0d7e1af96eb03b90e5e29882cc872341342838f628717062484381e486e30b14105840c841305441a3416386e205c20acc20902b214e40b14389880e0f3a1c1c40707990df620384b686ef101c1f7424d882209321bac41304990dc630c824c86d7187c126436987d209321b2c5050a690d8e28284e286b714142b043578a0a11621aac50508b5056e282815a869f14148a3415d8a0a0572031c44d00c50cfe228806286771484031433988a6) (ReplayFast.packedGroup 6 0x33a404382e3286e070a01dc005039e304400281cf0076070a041c08700bb045c56b81c28077021c39f8d9f19990016001808b00060014046887b00c214cc1c98399055a0d2c0b0808706fe481491082db0f620324070818703860424ac4946125664bfc8bd885f2ab2276405c800729be017424682390076368439b873d0ed6324c3c28965038a3b849e18f3e800b000c10880031f5218b489a86eb10f60e4c041800529c606b451e4083800601840e1838d226a3ea4217842d084e09b41c981612566061404d800300c20e3489a842d0c5a0dfc04194df29ba15a406d81c5091a333467a87870792063a002c0030c7201840e1838d07323ea416a826d011a509c43d8393055a061c141828701120014083878925ce001c24380911eee3e1c11c8d80812304e40c580d303ce3a3a01fcb7d007d023600181bd00060844001839307320ab4a4b81a910f60adc04682db00061b640e1817d069e3934512408d80060e4c1cc82ad10f6525c15b8adf0db206a416a82a3000a000c36c81c3069e041450c4087810e2e54048808d01262e92046c00315be0232049cbd100062ed426b808d00c22f2c33180ef1012202c40a882f17c61b442a084f50ade04cc1fa40838c1e10bc041409180060844046408f800610b42178d46811b000c1938003011a048489a84fb072e023c74c80ab010e5812047c003011a048489a84fb072e021c1ed929101562a748a78a9706d23a6a046c003011744d429884fa810f14cc001808700c22f2c5da8ba5141a044c1088be2810f000c89a852f09f502167948bda8107000c434921d0dda04dc799407980a659d2039c151068501ae14a8cf680d3082c34f405f83ae298c65f405799a633f46218bd1199e352a027ccd11ab101267e282412025011e3798002808b05c41058c1280871b04380887f23ce1f1c163403f9d4247f4a6f40158832170c0b6400380f2005406e808b0d86000c37b8881102207941109394802b1034035812a8007000c128800300e608f400a82b300d204ac0218201081a0b8c17987bb102220cc0018189036600fc0ba808b03ca44042a096ee8087000c039823d00d204ac00a82b3031200fc0ba808b0dfe0d4c1de840d05c6010c0228ed5057a1b3c0f28a13222a175c3574045800601cc11e840d06a60054159808b099209bc87f804e8087000c00a82b3031200fc0ba854103c900562068043000608f403480728007015c022822d000604ac0f2853300bd000e0018014808b14bc02281970cc2022c0f28047009206240cc8083025602140ef840d04424e540f68f02810b065c3308003008d020e022804903ca017e045805f08190116297804480f704141b1407982ea015e02b840c808b097c0c4808b03ca135c2cb86390b52117c29c80792aea0f54a9782bd0da601ec0a084f307d601148808b2f101212cc88c850b087a19648eb8484808b14e426b8083105e202c40f93950a16011422194a70711020e2b7856b01b63d1440188010fbe1fc41c48b4d008a255203dc8171032202c40f8831272a14cc25e819880f306240f285390116165c27c8079077a17141358635011e20b42b584b302d901e60c481e50a724404404808f02a5015e0f2808b00ae13f403c81212972202c4178079022e06241508199037614dc736947303ad01e6a6980dd0255015e297805680d70b8c04595db03c9017e14d94d080af015c01f80ac80af015c206803f0442505a02bc057025606cc04880dd00be0b64023840d02e20664362820504fe01ecaeb8d7680bf0afc09a822a80af04ac00180a1081a00fc02f80572ce204f4b248199044e05aa02fc0a10441013635b8323122a4dd201fc1eb047a01cc1288597009a00fc09581fb01aa21cc97282ed0672066a01fc04d081a070c0cc803f0115013e6ac8503022e3afa026c04d0f76204404594350819013604586dd04a201cc11e840d009a14c40cc8125033a04aa026c365081a0374021c12b05c6049a01fc11b29a2079201ad2ff038e0e32019ce651cd239ac021839f007d005e00b802103e5005e00182650029000e13681bd014e2d541ae80bd002e1b7c00180332d32461498681f6800706f413680a7081a0884001852f009e4b2c02f8017273a09642ca9263054d000e13681bd014e005c051804d00be02f4206836500060b4401a836280070b140358371000606440c9846f019d017e13681bd014e02f400b86df01460134090840d273a09545aa813d06ba0b9c07e8105064a0c7c168811f040601e416290b91b32017c297827680f30a4403c81990222599a00bc1bd06ba4e7412a80bd0b92087c344826d014e0884090801709fa3b2a019c015273a31cc142825901422d5496586df04420484041821d0b2a0b441778403020a13f4763803302b20ca2041c2010142103410a806b840608841068d14809b0acc026404f858a06cc1d28170809b0b9c00a840d0d8a05d437b80bd032e062402682c504be01cc1f29623109e2244b4682bd1daa07941378a14809b079405086f7081a065c32e9623055d0056050816705ce4dcc02683b9002a03dc0278092802b059c02690e104ba58a41dc820114220b9c9b995ad010a0b140508083060a30247798149002a1674550840d220a01ac03180f1047a1bdc3ab408382ce0134870825d2c52103404191b729c5020e0b3804d0772)))) (q (q (ReplayFast.packedGroup 6 0x397a013d49700be049411682290b5205c40138131016a06b40cd80490d66397c01f8edb030d012601381310182017c092885b046a00c405c403f824a048c72f831d00964602013c22d292e017c0cb812502e203fc08080f50d7a061c11980270f120ab40b44027a92e017c116812502e203d40c382330162009c11485a902022864062814b220a08c40e1812f03160144189804902e600fc29c873e846700b411a81b1031508c6338805e845f08b4023842d032d08b611485a90c66065a114c2a7045203440cb422b82ae05c2114c0051a5d089e1a18073027a2a52110cda91911087e3318004843713ec02340c9823e035406441ff84f221620abd4b90d3e204c120815683c71ea4372418b9cbe263406891048247263472f80d1138103b697787590b1a2f5a057ccb1197219ac65640ad8a920aca014c32106360b9c0c54015806200540f18400803b047c06c94c2802b02b40b6859b003a17d47e88014803b02b400e80d302da170c321401d815a02bc00e859b006200b40148d33230207fc12980ed0c8502b66e280d9003a00b4092816d2dc200c410a80ac80731b0c3628038815f086c057802d003a048c20e416f8e7e30445e591f9199902ce82c816e80e302cc05780b100e20a3a10dc03101664394073816d12320074014802d23325b84018812523021af410ac36304bd015e01d8a44809f19cc2de804e800b001402b4213800a42b2001d6a30005084600282a482b700140ad40218042000a107c54d000508361308002840f0b040014203800a08ba0a7c005029d03a60748002814b029400141ab8356000a03fc07f000507ee103800282bf057c00141f3800a0cd20f7c005283907b600291ea83d70014b1f41e78c76000a0f2c3110005078e119800283c300142a5800283bf18fc00141dd89a2000a0edc4bb0005075e00282c283ab0cb400141d3800a14ea0e8c2630005073e1278002839b2a2c00141c9800600140ed41c7800a245a0e2c005164106fe0029200837b0014b5241bb800a2f620d9c00517f906c60029250834f001460441a5800a30820cfc8e9000506766308002833700148dd4199962e000a0cbd4d50005065600287728327001458e4191800a222a0c7c30f0005062e0028ca283133bbc001417f800a188a0bec005161d05d64be800282e70014782416b918e000a0b4cd170005059ea3f800282c75b040014159ad7a000a0aac0052d59054e00291b68293247400141419ff2000a09dc005293d04d600292ec825713dc00141278dde000a092c6d90005047e36b8002821f1b540014107800a30a2081c00517cd03f60028c2c81f3001455940f7800a2dea079c005184d03c60028a2681df001462140ed800a0b72070c00503ad03760028c4881b7001462340d98c4e000a06ac62b0005034e00282d881a318b400140cf8dda000a064c6f10005030e0028c40817b001462740bb800a2fa205cc363038502b68a283368153001453140a78452000a051c0050501028666685310121024e001860f118e0daa048c03b1491023e01d8a42811b0b9c1a1813d282a0542045c005186902260029754810f096c79440398076280a01bd04b00723e4401b858309f500e601b8139243a3a74054827123fa030cac490e4806f000c00280371f2204e490e904b1d3a13dc07a92b3278a5b6404391fd20563f1c70d81612376406c12082c8806f000c002803703424774098904b09ee58fc5fe901b0072022c81e403980063a74825803929aa000c076802d0c5618b40478235220a0e7400396391f8e0a5c0f082d6806f001400186d91e26092c82584f703ae58fc5fe946102e605fc80d8f631c3603cc01b808d207a0224315862d011e08d41ce80070d6658e414b82d71db607847e340898006001482584f717fa022480d408d8006001482584f717fa406c045c4270113091c8274087800a075c0908f9102723a72041c13d238e0542037c005170101860028b7b01a22daa02dc00502ca2e0201dc1710006016c6668021174a0b3467486f700c2334c01d852f26b901860018005185a00846748ba51b2e2ffc554852f00c1016e0028c2d0ace06fc02d812103ae13ec1668e6c80b701bc0028c2d037e016c3e9882f070a0d2c00186d919864504b3285370e3233a202dc005185a2e943bc87b5059a31548d282f905ea54545ff820b05c204f49b9805a80df001461681bf070e1f4c5d28005185a06fc2b387b500de001400181d7024218b41668dd71ce101be1fc8cd280c30014616801119122cdc102806e80bf0014166805e8077082c1668d14800b000c1938005059a05c40018083000a021c04484d70156018427394d310261da401d813b037a30440dd8a1a8077000c002812101163a6c0558061010600ec09484f11d42217404f408b800644d405584271f51022600180ab00c2022401d8ce8811333340418005024200ec2a08ea110ba398c0dd8a488107330c043811700060a9c56f8003010e0a9c0b88005024244d4044826d1f5210bc213842d1d3a3a6c74c90b70002020c73c820b19f9020e002812101064b448c5800704763a4a044c171000a048404382190bb639e2041c00302e221ec055403b82d2000a002c00302d2000c0de80890076000c00281b501061bdc7d4860f010e14cc644808b19a611fc0b8408b80062b7c1534089983a) (q (ReplayFast.packedGroup 6 0x2408b80fd27320bc435387b680134fac5d2940f0dfa2dda001c007019e012400180090052509410c8075001d00a600380cf02e2012400480d3000610d403e89348013049400481d506e656f48f794b1292a00d419581f68013008401480a9000e012400180cf0012171435c859503be003a004c00700ee01240148121004203841368003019e04944e0809b041e06c4044843505565ca400481db06ca0b3401980008137001c090802101c2026c0b84077800e0124014800302e2033c01080e1086a01f405484368053001c001804902e2033c21a80290b9a01f403b8934813f07045e54077800e00840d9820f033614cc09281c3006a084c17d8077024a5184ac489cf22a20aaa03ec00706024174a4a4077800e008409281a70336083c0d8803525fe061c17d8fe325f204149e581de8053001c0018049019e10d4010815500ee06cc0cd820f036201d40e185fb220a00a203bc0070006012406784350042055429981250386241403a89c1220a0aac1b1879d028501d60d7945b03bd000e003804902e2033c0108125084601f403a8121031e000c299855f00ee24d49e285fb01f64b849c49297051901de003812506020194add80350661000e0039461021201f425980cf10be24d41808065033256ec26a96f312a214dcb2d83ff00ee2f7c07e868f000501de0108bcb199a106ca14960e80eb001c03e81e1004201d4180806502ce56ec04f818f1e3a01dc0c3409f82e20084054800700fa078404dc0cf059a366a03ec20f026901d600381e1019e00840b88f7d0152001c067817103c2049403a816700fa061c0d58035038501f6010807781c614cc2674075800e0c0c5d64071804202a201ac0210069019600383011a22525202fc13b02b9015604a805116ce00845a8810f1b522cda028c09500a22d441a887210a6227fa028c3b1034900fe04a8b148073008401d803f00721bdc37e86a7180e576c5bc4039807200ec023804b8372008401d81710096362410587d30d3e05cc1c2404b837200845f18b772a821f4c6198bb4807f00e415f82e7007e05141394047828a07140dc82bf00422f446a58d9718260b9c01f9237028e1f3201fc52f1bc2370c9b9934304ba44140d4892c807b00ec0908039007a028c0dc8d6b070e59ac3e987b51016395c9ca87ab176900f601e81211ada00ec01f81b9070e1f4c3da8f3505f214bc3ea403f837208041c387d30ef2577c148403d824200ec01782191cee06e41c387d310164e540658a82805f001c09081c704da0b34017803d01a602540b8803f0432078c73b403f814a02aa01ec02f059a048404a826d01a603840548e60806f3c0c045402f82e20b34037820505f21eec40880fd011651740784027800e05b4067827480330344727400f800e05b40678434800f0064003800f0292012c06a802f007a538c01396d8805f001c0078149009603540fd837906f604c411981708033001c0078149009603540fd837906f6008409d8e40800f011c0078149009610bc01b842d01a2001c03a80772512506c0f780191c2e019447a4007801e008400381c300bd00aea6980ba800f014400781490096035402381fb06e60dec2178037004210b437d80070a6e4bfc0b18e17005600bc00781250442003c0a4804b01aa07ec1b980210e7e00fa015c00f0292012c06883ff00422f2c3ea956301ed001e028800f0292012c023842f006e10b400381631c2e2e540078149009603540fd8373005600be04580fd29a6040a015c00f004204941108c9e800f003c97c80510292012c06a81fb06f20dcc1bd802101a20494063819f00aa03840d9802f02620d3c01e800722f63d0c0189489138201c40cc82e100ca397c03e4007801e05240258047036a1bec2178037085a385c015809b0cb2003c0a4804b008e00840d980d5085e00dca058007241a08ec74990191c1a3d6c394901e8137003c0a4804b01aa07ec1a580d107fe2b1c91b80f8805f011c0078149009610bc01b842d01aa0344016802f220a009c0cc810d0c9a062c70b8071039501560078149009603540cf804703f60dec1bc80c725f210bc01080d101d6034c02a9105004e1934038805e80ab003c0a4804b01aa067c023842f03f60dec1bc80c701d6034c13692f900a20dcc01b8427085a04c401e809b013e19649ed940b0d661e6c1dd918100aa04247ef803e813f003c0a4804b01aa011c0fd837b026210bc07580d301a245ec7a189c100e2027a028c00f0292012c06a804703f60dec010842f085a0494242816304be4bfc97c819f0c9614cc01180e1013d00d601a95ba8097011c0078049804213ea01fc00f00422f2c6668d9f182100f60078149151a0ada014c34f030d009e0168125144a556417f400f82e2003c023812b0155003e00780c90435003e11485a9004e00a40079105278a538a007c027056e00a41178125045a011c1148197085e109c01b800f1aea3e347bb8f8f007a16c41ce94bd013e538c0b08cd12db2377423692a90e8e45fc3ef8b4b1f7e0e0a007c047045a049411780270052065c2178037084e0adc09b8f111e1e027ca71816119a25b640078db8805304940f580270052038415b8235281600b401882e9063e1af40df83630411009e1178125045a011c01381eb027605f48ef81a1005a00bc0118195080a10d43d68171046a) (ReplayFast.packedGroup 6 0xb433585cf0e06007c670812513c605ac1058117219653bc0e087d3105e15bc018c705226100b60b880ab024a05ac03780c3011603f4a5c94d3022600b440480bb01e20d2c88c808c805b2c149c98133271d00a650d85311821001e0af8006804b0fcc00340239dce001a00dc307000d003e18080068013033c00340058606001a001c0070036000c06780d5000a036400783db02da17cc7fb800902e208ec8114009800e000c06a800f01b20f6c004801b019e41b4002816d0be63fdc2e782bf01a642e40f781a71e0e403c13680252b62418c32081188037000c06c80d5001e006a00ecbdb010e2f42002c00301aa00142c284c880371a4c65283ed19a5001600180d50a5e06ea001c01b000607b4299801b0006161c0de4003805203840e186fb000a00742998cf1036a00041ff802d0166000c9e0853d09b2503c01181f2805b001c00e8029000a07ac9fa80e1043205dc17383430602151a011c0012cd600fc0eb812d00a205c2010c0fd002659aa002c02901c20604003802901c20014173818300020554299813b03d600740e1817700be52c49b9830106063c1c0d1835713823eec0b888a300423f8402c40218e7e19d429e92d6800b00a40708533005200740da80210007000400180fd199a0ffc0188171000a2ffc1059672804300a400e80e103660ffc0da8023005a1bdc01880331b7e00841008040806700040b88005043e582c1e4820b0d52499a018cbcb0faa2a1c5da402d800205c45f1811705ee352a011c001004605c46508b99192e055c083402380461f5402e8dbe80471bdc43f90930e4a018200ec007003600a409d80230b2a06d4000802d0062107c1eb83d1003a0d2418092a120c2259c10083bd0002070c0b7803317fe00d607e8ba52ce633a2019c33d1e3500c6a2d802d803613ec014c5310047006c2c180e080430a645e5401b823e049a00bc13d088a0542009c0fd012a2cda007c5330a5e0382004c0d50bd601b4013400399d2000601080030282003c00080d903ba00240098e4701c2072407385330af5004e0038001000605040928303179252542f180228013001c0018001028204940f285eb07660beca4a4001802e0724073802103660024001801302e2000401081410c1e3eac6be851f040205e40ac87d501da2f42000c5330001004e0b88017004206cc00980090006049400d873f022e03f47d5810b0402037a00dc017004206cc00780090006006674a823b1d0d005e000800f0012000c7239497002e190c00383032b7604945e48003028247843d680228003001c000830300350006add8167292a000415a80190051000600080192b7600a68f0801b80060084070800f1c8d00660038009024a0bac93a8324800352540b3802101c2003c00480030282049435c81d9064a00ccb7181cd00361eb40178019147a1a0c12f821301a627bc0e980991cc2397472d82250001006600181410042049406885bd0b2e46f4312816c80270024169400f8242063c001800f02b20774010801302e202cc00c8b0b17ae2f4441f806e8033004c0108003001e0564059817103c60424a7787d30032064c97881c100aa0e1a00cd0d71a2a304c351807e8027048429980132b12000c00781590bf60614148812503ba42fc6128135055605b2009c003001e05642fd81dd2b12518400481250b4e49040e78d592db2273c009828b034e083c09a819f03ce05b2009c003001e056406980090bf6190a007d5890042000c0a08125009e003c01389f70991003e0018141024a07941554009800e0c0409280030282525439c91452b7617b415c91bd03f207d4018802d06c60cec32c4003800e033c0b880090032000c83080130042069c0cd8175001d000e00380cf02e2000c0048019006a00a402495890a6642fa01ac007004204940d9819d126a0c0401a4049800e033c0b8800300120064014818f024a012401a819b035624d4b4982fd244614cc1f14049800e0c041bc89350a6606c49278fe2805300840708121005100ce003812506062f2401a4019800e000c010800902e2033c00c81b30066019421b81c3015100ce01081b3131e070c014c2cd00e239c41228e5a8033001c0678171001224d41808065066256ea009c93502ea0742007d2ff033d0026001802109f6107c00986b7075a002400c91050429002600380090006008427d841f002600a44c783ad019e3eec026807b0066003c00bc0210366083c0d88186801f001c001802109f6107c0098009002e0ef406783ad1f7600a4026816f001e00cc4c78171024a01240ce8183006a0d2c18088a3022e03f4085829d17fd01260038003004213ec20f80130012033c1d68fbb00521adc48a9275131e2eb40b84033800e000c01084fb083e004c00480cf075a3eec0148365009900a60f794468027001c029812521aa019410e801d0b820f4435e811d05f602da007c0070012033c00183ad1f7659544c786bb0d6e135401084fb083e0ef40b88125174a1394409880b0fb220bc00785252de609ec0cc804d122a076493a80350696025c97c810d256e4f6c5d681b5070a5b94045400f800e13540679603281e01349508b74801308040018021024a01e44db82192652509426a86bb131e004c0ec81cd09f6073c098834b07aa001c067800301a605c44518021077a04945d6873f036a))) (q (ReplayFast.packedGroup 6 0x1b14023803c801b0034055400b801602442998007001605c4105861326ba0332005c007022e001c0b880010016184c10594ef0b1a003c5e783c1079651d417c87bb102252e427384db1a1a224442380050e0e17742ef84970446035c1bb400f9086211440887bd2bc1002e309858d04b60c62003c171000e02ac0068bd0800f001c06985a9043201bc09680030012078c7e04007800e16a40078669000a2f5c00d801316ee2e94001800903ba096c037860f1e522f6cb9993170a66092421e806300162832009c003001200145eb81dd174a183c009801c80372e940018009000a2f5c0ee825b00de1bdc30785a90faa3ca45ed801300862dda007cba5000e1c0c37b80030012183c36085a90036003c00f81dd04b600843ea8a0880432e9412d80210a5e2f2a010cba514262ed200fc00700362ddc5d2806f0dee000c3078bd70d9e28141728b950a5e027a00dcba50dee000c307801b17ae28145ca85330a5e097c506846f1795006e5d286f70006002430781dd04b60214001800903ba183c2d4825d11e216742f5814f0cb2080457090db004e11dc25a40138cd200144788bd680230354001400d81a2000a005c4d9027d000e016801b0dee0034001811701fa1b1439f81c102e200440098b3700425bb415893992da61f5c6698189001620cc9bf401180060b34006811701fa1cfc0e0801b0dee000400f8cd30a6600445ff8035046e08048308ed0803f05c437b80fd0d8a082cb398bff05ce007c91b834b068601cc09e853d00cd007e299935c8037008c006400f80b62f8a006c003059a01bc000800d005a2f2c007834b0382005c5f181650019005e1738226801f0d2c5dc808b17360d440e08b6f002e52c2006c003000200b45e58be3174a2ed458281332725001e0008be28007001c0b8800316ee02ac0008be300de04940b58bcb07622ed2001c125000e2e940008be300060a9c0b58bcb271e2ed2001c125069621ac1a582e7001a4d0c1a094b1000e01bc0b8801b004a000c0078c732c6e07a41c08d9a801f000c173800d2686001c0008be30dee04945d2817102ea2f44a55800f057e007c00a85311795007e0378aa90a8a2832007c00700de00045f1800d001e048478f8a0c801f0b9c9a18bdb29622e940a89173002a13645ca8bcb012614fa006c007000200345e58be3174a01bc0e089cb176900360038b0b0a6200ba003c171001a003c092816b01fa022c26b8023003e03bc0158125024e05ac29782e7040e16042ba82b3097e1524003401f81fa082c12d827c80174a4c005859727050056173807326be0232007c00d01fa05c400780ef041600da007c00d01fa00540078023003e056c079853301e2044c045401fa5c241841de82012d9d0056061800d805a00cc01880230dee00fc01c802d006600c401186f70002007c014809d00164b8483092930312003499488ff09f6005200fccf70da20a54a6981fd04023044448801f008205d49da4041824a010201cc125005a00cc01880230dee000401c8b51007e36fc67b86d1052a534c0fe82011822224400f8175008306348659566807f1cac14f899104025b7456a403993da05c4102872a80670284018c0230062159c0e0802300022b5c0fe8ccf0fa65bb489882bf069605cc173807302e204840708d9a806307046f180310f6a207c17a82e119862ffc048939301064db2018c82f0ade15046614029950a416468a4023800233a40118001005200b609280e9024d00a6686822b1a79008e00080bc801f090c35286a72859002e0319292800f001c1ba80bf20e1001e841824d20f500160028007005a00242e78669054e03440b880d30432078c7d5800f2816006c7e586570b463bec01181eb0a6205fa002c02d02e202ac0688669000e00140058b77017630140188bff199e00a2018c0bb16ee011460986f702c20444a77882f2cca012c608400b805a05c405580d10cd2001c0028033001603bc67e83510e42299c1d885311a5d002e055802d0c1e19bc367858d0416468c3dc87b30f6a2104424909321fa1f4c2db8031237e55041d08351047606dc005912b0bc245fc276837680671bdc0378bd1176a0ec45e58531059a012c506403181fa534c0454005a1c600245088fb726920dbc12e801f000a1fa487981531c8d007e12e8202800f00b4153866b0dee183c5ed817101ba1c0c2e780d1003e13a45af820b000e53bc17c87d30f7221040728de10a66338453680311d0a00e48654007805a0a9c3358bdb02e2037438185cf01a2007c1058033027259cc0038c16806719ac016817106962f6c30785cf0e061bdc06e80ab01a2007c1058ce1022e2814a7780af0fa614cc2978191070900b60b880ab006600b43358669041a012401f8bdb17962ed408a859720c20ec4abd91d7011207c40208b76809300cc106802d0b9e1c0c33490dd199a330c08a859720c20ec4abd91d7011207c45ff8041a1c2085a01fc033041a00b401985cf0e0600fc8658cf715860a52018c03103fd00ce019802d19a604945e8816b1a5e00fe0e081ff03fa1c149db4033814e05c40198bcb041601aa019c171005a1bdc34380330cd200fc58581c113062adc1a583512c5e2dda01fc171005a1bdc3438703041602040e09673007e07fc59b809117fe28441a5814c807f1c142a0913119860d343e9403382e2) (q (ReplayFast.packedGroup 3 0x4ac0568e47025205ea001c005000234040048003001a34b4004800700d22b8a001c00d0a82001c0ff8002801303f402b8ccd03820ec49c98bfb0696005a000c00500023542001c00701de00240b8800b000603f430780d504b612e429980f08017001406d400981de03f400380f302e2045c17b40058016001400680ee800b001c0b8800b000200340078009000a334c698815719fd00166698117000a07f444893e906960d44697801518250026007800d00020024003800b14be023c5348ccf14a1003e0068009001614c4533400d801a05c2004c161000600240b8800b001a0844005800702e20584006803b0236) (ReplayFast.packedGroup 1 0x2a70022001466d80051a02000c29882a7000e045c00181710256048400080a302fe3a5400c824127fa39f2000c2a70242001c00086d10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39041 : (runProg 6 (evenMask 217) (s39041,get4 s39041 0) p39041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h106 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s39041 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7633 u28 28),(R u1 Z4 1)⟩,⟨Z864,(R Z4941 u90 90),Z864,Z864⟩,⟨(R Z1815 u107 107),(R Z5550 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2659,Z6976,Z2659,Z2659⟩⟩,⟨⟨Z270,Z3874,(R Z7844 u44 44),Z270⟩,⟨Z1103,(R (R Z5063 u84 84) u106 106),Z1103,Z1103⟩,⟨(R u110 Z1965 110),Z5707,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2865,Z7096,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),(R Z4259 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),(R (R Z5198 u90 90) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7222,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u110 Z691 110),(R Z4559 u106 106),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1614,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1614,Z1614⟩,⟨(R u110 Z2491 110),(R Z6519 u44 44),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3458,Z7416,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7695 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4982 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1847,(R Z5598 u106 106),Z1847,Z1847⟩,⟨Z2686,Z7002,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),(R Z4059 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z5737,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z7134 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4291 u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1391 91),(R Z5258 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,(R (R Z5832 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),(R (R Z5377 u90 90) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),(R Z6891 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R Z7483 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R Z7752 u28 28),(R u1 Z41 1)⟩,⟨(R u4 Z982 4),(R Z5013 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1893,(R (R Z5635 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2735,(R Z7043 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4111 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R (R Z5138 u84 84) u106 106),Z1183,Z1183⟩,⟨Z2057,(R (R Z5757 u106 106) u107 107),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7164,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z615,(R Z4387 u107 107),Z615,Z615⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5283 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2407,(R (R Z5854 u56 56) u120 120),Z2407,Z2407⟩,⟨Z3359,Z7301,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4684 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1720,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1720,Z1720⟩,⟨Z2596,Z6911,Z2596,Z2596⟩,⟨Z3591,(R Z7518 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3825,Z7801,(R u12 (R u4 Z159 4) 12)⟩,⟨Z1067,Z5038,Z1067,Z1067⟩,⟨Z1925,(R Z5671 u106 106),Z1925,Z1925⟩,⟨(R u62 Z2781 62),Z7071,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4167 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5172 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R (R (R Z5783 u56 56) u106 106) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7192 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z652,Z4443,Z652,Z652⟩,⟨Z1582,Z5308,Z1582,Z1582⟩,⟨Z2451,Z6051,Z2451,Z2451⟩,⟨Z3427,(R Z7356 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4911 u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2637,(R Z6942 u44 44),Z2637,Z2637⟩,⟨Z3641,Z7585,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R Z7647 u28 28),(R u1 Z12 1)⟩,⟨Z878,(R Z4946 u90 90),Z878,Z878⟩,⟨Z1819,Z5560,Z1819,Z1819⟩,⟨Z2663,Z6980,Z2663,Z2663⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2872 u120 120),Z7104,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z440,(R Z4264 u90 90),Z440,Z440⟩,⟨(R u91 Z1376 91),(R Z5204 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2313,(R Z5813 u107 107),Z2313,Z2313⟩,⟨(R Z3233 u64 64),Z7231,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,(R (R (R Z4578 u56 56) u106 106) u120 120),Z705,Z705⟩,⟨Z1637,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R Z2505 u128 128),(R (R Z6555 u28 28) u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3491,(R Z7440 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R Z7733 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z941 u3 3) u27 27),Z4989,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1855,Z5607,Z1855,Z1855⟩,⟨Z2695,Z7016,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4070,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7147,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R (R (R Z4304 u56 56) u90 90) u120 120),Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5265 u56 56) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5836 u56 56) u120 120),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3326,(R Z7274 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z745 71),Z4623,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R Z5381 u90 90) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,⟨Z3545,Z7494,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R Z7757 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5018 u56 56) u106 106) u120 120),Z1023,Z1023⟩,⟨Z1900,(R (R Z5647 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2745,Z7050,Z2745,Z2745⟩⟩,⟨⟨Z334,(R (R Z4126 u84 84) u90 90),Z334,Z334⟩,⟨Z1203,(R Z5146 u84 84),Z1203,Z1203⟩,⟨(R Z2077 u120 120),(R Z5764 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3019 57),(R Z7168 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z625,Z4399,Z625,Z625⟩,⟨(R Z1499 u125 125),Z5290,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2413,(R (R Z5860 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3376,(R Z7322 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z794,(R (R Z4711 u56 56) u120 120),Z794,Z794⟩,⟨Z1729,(R Z5399 u90 90),Z1729,Z1729⟩,⟨(R Z2610 u122 122),Z6920,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3608,(R (R Z7527 u28 28) u44 44),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R Z7812 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z5046,Z1074,Z1074⟩,⟨Z1931,(R Z5679 u107 107),Z1931,Z1931⟩,⟨Z2825,Z7076,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5176 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2161 u46 46),(R (R (R Z5787 u56 56) u106 106) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7197,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z663,(R Z4478 u107 107),Z663,Z663⟩,⟨(R u91 Z1586 91),Z5312,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2463,Z6107,Z2463,Z2463⟩,⟨Z3439,(R Z7360 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,(R (R Z5518 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2644,(R Z6955 u44 44),Z2644,Z2644⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R Z7683 u44 44),(R u1 Z16 1)⟩,⟨Z887,(R Z4951 u90 90),Z887,Z887⟩,⟨(R u4 Z1825 4),(R (R Z5569 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6987,Z2668,Z2668⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5076 u84 84) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5721 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u120 120),(R Z7114 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4274 u90 90) u106 106),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1381 91),(R Z5225 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2320 u46 46),Z5817,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3255,(R Z7250 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z714 7),(R Z4586 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5367 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6675 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z7448 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7741 u28 28),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),Z5001,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1865,(R Z5616 u106 106),Z1865,Z1865⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7023 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4083 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5114 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,(R (R Z5747 u56 56) u120 120),Z2024,Z2024⟩,⟨(R u121 Z2955 121),Z7153,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4370,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R Z5271 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5842,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3333,(R Z7283 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),Z4647,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,Z6899,Z2579,Z2579⟩,⟨Z3551,Z7501,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R (R Z7763 u28 28) u44 44),(R u65 Z70 65)⟩,⟨Z1049,(R Z5023 u107 107),Z1049,Z1049⟩,⟨Z1911,(R Z5653 u106 106),Z1911,Z1911⟩,⟨Z2764,Z7055,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),(R Z4139 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1208 u56 56),(R (R Z5156 u84 84) u106 106),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2081 u120 120),(R Z5775 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3030 57),Z7176,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z635,Z4422,Z635,Z635⟩,⟨Z1557,(R (R Z5295 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2430,(R (R Z5867 u56 56) u120 120),Z2430,Z2430⟩,⟨Z3384,Z7334,Z3384,Z3384⟩⟩,⟨⟨Z804,(R (R Z4723 u56 56) u120 120),Z804,Z804⟩,⟨Z1741,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1741,Z1741⟩,⟨Z2619,(R Z6928 u44 44),Z2619,Z2619⟩,⟨Z3614,(R Z7561 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,Z7824,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5053,Z1079,Z1079⟩,⟨(R Z1946 u46 46),(R (R Z5690 u56 56) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2847 u56 56),Z7080,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4186 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,(R Z5186 u84 84),Z1296,Z1296⟩,⟨Z2207,(R Z5794 u107 107),Z2207,Z2207⟩,⟨(R (R Z3119 u122 122) u128 128),Z7201,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4519 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1591 91),(R Z5332 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6173,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3446,(R Z7384 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),Z4924,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u3 3),(R (R Z5539 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2648,Z6964,Z2648,Z2648⟩,⟨Z3663,(R Z7594 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7691 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4975,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u4 Z1834 4),Z5583,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2676,(R Z6995 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z298,(R Z3903 u84 84),Z298,Z298⟩,⟨(R u7 Z1137 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),(R Z7129 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z457,(R (R Z4280 u90 90) u107 107),Z457,Z457⟩,⟨(R u91 Z1387 91),Z5240,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2325 110),(R (R Z5825 u56 56) u120 120),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7255 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4594 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5372 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6887,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7470 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3774,(R Z7745 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5009 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1869 u68 68),(R (R Z5629 u56 56) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2719,(R Z7032 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),Z4091,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5123 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),(R (R Z5751 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4380,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1484,(R Z5276 u106 106),Z1484,Z1484⟩,⟨Z2402,Z5849,Z2402,Z2402⟩,⟨Z3352,Z7293,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4663 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1704 65),(R (R Z5389 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R Z6907 u28 28),Z2585,Z2585⟩,⟨Z3568,(R Z7512 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,(R Z7778 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5029,Z1054,Z1054⟩,⟨Z1921,(R Z5665 u106 106),Z1921,Z1921⟩,⟨(R (R Z2770 u118 118) u125 125),Z7066,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4154 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5161 u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5779 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7183,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z647,(R Z4435 u107 107),Z647,Z647⟩,⟨(R Z1578 u27 27),Z5301,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2443,Z5871,Z2443,Z2443⟩,⟨Z3390,Z7338,Z3390,Z3390⟩⟩,⟨⟨Z808,Z4730,Z808,Z808⟩,⟨Z1757,(R Z5410 u90 90),Z1757,Z1757⟩,⟨Z2629,Z6933,Z2629,Z2629⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z3864,(R Z7829 u44 44),Z247⟩,⟨(R Z1097 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1954,(R (R Z5699 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2851,(R Z7085 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z421 65),Z4223,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5800 u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7210,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z683,(R (R Z4544 u56 56) u120 120),Z683,Z683⟩,⟨(R u91 Z1597 91),(R Z5339 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u110 Z2484 110),(R Z6363 u28 28),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3452,(R Z7407 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z853 65),(R Z4928 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z5545 u106 106),Z1797,Z1797⟩,⟨Z2655,Z6970,Z2655,Z2655⟩,⟨Z3672,(R Z7614 u44 44),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7639 u44 44),(R u1 Z5 1)⟩,⟨Z866,(R (R Z4942 u90 90) u106 106),Z866,Z866⟩,⟨(R Z1816 u107 107),(R Z5553 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2660,Z6977,Z2660,Z2660⟩⟩,⟨⟨Z285,Z3875,Z7846,Z285⟩,⟨Z1105,(R (R Z5064 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u110 Z1968 110),(R Z5711 u106 106),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2866,(R Z7097 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z430 65),(R Z4260 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5810 u107 107),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3211,(R Z7223 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u110 Z693 110),(R Z4562 u106 106),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5350 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2493 110),(R Z6539 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3469,(R Z7419 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7708 u44 44),(R u65 Z26 65)⟩,⟨Z921,Z4985,Z921,Z921⟩,⟨Z1849,(R Z5599 u107 107),Z1849,Z1849⟩,⟨(R Z2689 u56 56),Z7003,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4060 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5739,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),(R Z7135 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4300 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1392 91),Z5261,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,⟨Z3319,(R Z7268 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R Z4614 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R (R Z5378 u90 90) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6892,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3530,(R Z7484 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨Z983,(R Z5015 u106 106),Z983,Z983⟩,⟨Z1894,(R (R Z5640 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2740,Z7046,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,(R Z5142 u84 84),Z1187,Z1187⟩,⟨Z2061,(R (R (R (R Z5758 u56 56) u106 106) u107 107) u120 120),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7165,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z620,(R Z4388 u107 107),Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5284 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2408,(R (R Z5857 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3372,(R Z7303 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z778,Z4690,Z778,Z778⟩,⟨Z1723,(R Z5395 u90 90),Z1723,Z1723⟩,⟨Z2602,Z6912,Z2602,Z2602⟩,⟨Z3593,Z7520,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3830,(R Z7804 u44 44),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1070,(R (R Z5039 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1927,(R Z5672 u107 107),Z1927,Z1927⟩,⟨(R u62 Z2789 62),(R Z7072 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4170 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5173 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5784 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7193,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4459 u56 56) u120 120),Z653,Z653⟩,⟨Z1583,Z5309,Z1583,Z1583⟩,⟨(R Z2452 u107 107),Z6059,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3428,(R Z7357 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4912 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2640,Z6948,Z2640,Z2640⟩,⟨Z3642,Z7586,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R Z7649 u28 28),(R u1 Z13 1)⟩,⟨Z879,(R Z4947 u90 90),Z879,Z879⟩,⟨Z1821,Z5562,Z1821,Z1821⟩,⟨Z2664,Z6981,Z2664,Z2664⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨(R Z1125 u118 118),(R Z5071 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5715 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2873 u120 120),Z7105,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4266 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u91 Z1377 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2316 u46 46),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),Z7241,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4579 u56 56) u106 106) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5361 u90 90),Z1638,Z1638⟩,⟨Z2507,(R Z6559 u28 28),Z2507,Z2507⟩,⟨Z3495,Z7442,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7736 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z942 u3 3) u27 27),Z4994,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1856,(R Z5611 u106 106),Z1856,Z1856⟩,⟨Z2700,Z7020,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z318 71),Z4071,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5107 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5743,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z7148 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4306 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5837,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3327,Z7275,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z746 71),Z4627,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2572,Z6896,Z2572,Z2572⟩,⟨Z3546,(R Z7497 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R (R Z7759 u28 28) u44 44),(R u65 Z67 65)⟩,⟨Z1032,(R Z5020 u106 106),Z1032,Z1032⟩,⟨Z1903,Z5649,Z1903,Z1903⟩,⟨Z2757,Z7051,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1205 u56 56),(R (R Z5153 u84 84) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2078,(R (R (R Z5765 u56 56) u106 106) u120 120),Z2078,Z2078⟩,⟨(R u57 Z3020 57),(R Z7169 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,Z4408,Z628,Z628⟩,⟨Z1553,Z5291,Z1553,Z1553⟩,⟨Z2418,(R (R Z5861 u56 56) u120 120),Z2418,Z2418⟩,⟨Z3378,Z7326,Z3378,Z3378⟩⟩,⟨⟨Z798,Z4718,Z798,Z798⟩,⟨Z1732,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1732,Z1732⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6922 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3610,(R Z7535 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7813 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R (R Z5048 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1936,Z5680,Z1936,Z1936⟩,⟨Z2836,Z7077,Z2836,Z2836⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5788 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3105,(R Z7198 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4486,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1588,(R Z5329 u90 90),Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6111,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3441,Z7364,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z827 1),(R Z4919 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1779,(R (R Z5529 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2645,Z6957,Z2645,Z2645⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R Z7688 u28 28),(R u1 Z17 1)⟩,⟨Z897,Z4968,Z897,Z897⟩,⟨(R u4 Z1828 4),(R (R Z5574 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,(R Z6988 u44 44),Z2670,Z2670⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨Z1129,(R (R Z5077 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2877,(R Z7118 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4275 u90 90) u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1384 91),Z5231,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2321,(R (R Z5820 u56 56) u120 120),Z2321,Z2321⟩,⟨Z3257,(R Z7252 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z716 7),(R Z4587 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5369 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2530,Z6884,Z2530,Z2530⟩,⟨Z3503,(R (R Z7449 u28 28) u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7742 u28 28),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z5002 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1866 u68 68),(R Z5621 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7024,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4084 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5116 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z5748,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7154 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4371,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1470 u30 30),(R Z5272 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z5844 u56 56) u120 120),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩,⟨⟨Z754,Z4651,Z754,Z754⟩,⟨(R u65 Z1700 65),(R (R Z5386 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6900,Z2581,Z2581⟩,⟨Z3563,(R Z7502 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R (R Z7764 u28 28) u44 44),(R u65 Z71 65)⟩,⟨Z1050,(R Z5024 u107 107),Z1050,Z1050⟩,⟨Z1914,(R (R Z5660 u56 56) u120 120),Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),Z7056,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4144 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1210,(R (R Z5157 u84 84) u107 107),Z1210,Z1210⟩,⟨(R Z2082 u120 120),(R (R (R Z5776 u56 56) u106 106) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3032 57),(R Z7178 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z637,(R Z4430 u106 106),Z637,Z637⟩,⟨Z1563,Z5297,Z1563,Z1563⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨Z3385,Z7335,Z3385,Z3385⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4724 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨Z2620,Z6929,Z2620,Z2620⟩,⟨Z3615,(R Z7562 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,Z7825,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5054 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z1949 u46 46),Z5692,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2848 u56 56),Z7081,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4191 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2210 u44 44),(R Z5795 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7204,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z679,Z4523,Z679,Z679⟩,⟨(R u91 Z1592 91),(R Z5334 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6175,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3447,Z7386,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),Z4925,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u3 3),Z5541,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2649,Z6965,Z2649,Z2649⟩,⟨Z3665,(R Z7595 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7692 u28 28),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z4976 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1837 4),(R (R Z5584 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R Z6996 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z302 7),(R Z3911 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5730,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),(R Z7130 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z459,(R Z4283 u90 90),Z459,Z459⟩,⟨(R u91 Z1388 91),Z5243,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2326 110),Z5827,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7258,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4595 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6888,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7472,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R Z7746 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z5010,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1870 u68 68),Z5631,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2722,Z7036,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z327 71),Z4095,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),Z5752,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),Z7161,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4382 u106 106),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1485,(R Z5279 u107 107),Z1485,Z1485⟩,⟨Z2403,(R (R Z5850 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3353,Z7294,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z771 12),Z4670,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1706,(R Z5390 u90 90),Z1706,Z1706⟩,⟨Z2586,Z6908,Z2586,Z2586⟩,⟨Z3569,Z7513,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3822,(R Z7792 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R (R Z5033 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1922,(R Z5666 u106 106),Z1922,Z1922⟩,⟨(R Z2771 u125 125),Z7068,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4155 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3055 121),Z7188,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z649,(R Z4436 u107 107),Z649,Z649⟩,⟨(R Z1579 u27 27),Z5302,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2448 u107 107),(R (R Z5872 u56 56) u120 120),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3422,(R Z7343 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z809 u76 76),(R Z4908 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1759 u106 106),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2632,Z6934,Z2632,Z2632⟩,⟨Z3620,(R Z7578 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z267,Z3866,Z7830,Z267⟩,⟨(R Z1098 u30 30),(R Z5059 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u110 Z1955 110),(R (R Z5702 u56 56) u120 120),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2862,Z7090,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5803 u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7211 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u110 Z685 110),Z4551,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u91 Z1598 91),(R Z5341 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2485,(R Z6411 u28 28),Z2485,Z2485⟩,⟨Z3454,Z7409,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z854 65),Z4930,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R Z5546 u106 106),Z1803,Z1803⟩,⟨Z2656,(R Z6972 u28 28),Z2656,Z2656⟩,⟨Z3675,(R Z7623 u44 44),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,Z7641,(R u1 Z6 1)⟩,⟨Z875,(R (R Z4943 u90 90) u107 107),Z875,Z875⟩,⟨(R Z1817 u107 107),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,(R Z6978 u44 44),Z2661,Z2661⟩⟩,⟨⟨Z287,Z3876,(R Z7851 u44 44),Z287⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨(R Z1973 u118 118),(R Z5712 u106 106),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2868,Z7102,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z431 65),(R Z4262 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),(R Z5200 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2295,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2295,Z2295⟩,⟨Z3231,Z7224,Z3231,Z3231⟩⟩,⟨⟨(R u110 Z696 110),(R Z4564 u106 106),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5351 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2495 110),(R Z6547 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3472,Z7421,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7723 u44 44),(R u65 Z27 65)⟩,⟨(R (R Z938 u3 3) u27 27),Z4987,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1850,Z5604,Z1850,Z1850⟩,⟨(R Z2691 u56 56),Z7006,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4066,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5102 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R Z5740 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),(R Z7136 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1393 91),Z5262,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,Z5834,Z2336,Z2336⟩,⟨Z3321,Z7272,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),(R Z4618 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),Z6893,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,Z7490,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R Z7754 u28 28),(R u1 Z44 1)⟩,⟨(R u4 Z986 4),(R Z5016 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1895,Z5642,Z1895,Z1895⟩,⟨Z2741,Z7048,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z332 71),(R Z4123 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R Z5144 u84 84),Z1193,Z1193⟩,⟨Z2069,(R (R Z5759 u106 106) u107 107),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7166,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z621,Z4391,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z5288,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2411,Z5858,Z2411,Z2411⟩,⟨Z3373,Z7309,Z3373,Z3373⟩⟩,⟨⟨Z782,Z4691,Z782,Z782⟩,⟨Z1724,(R Z5396 u90 90),Z1724,Z1724⟩,⟨(R (R Z2607 u118 118) u122 122),Z6918,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3595,(R Z7522 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3833,(R Z7808 u44 44),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1072,Z5041,Z1072,Z1072⟩,⟨Z1928,(R Z5673 u107 107),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z7074,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4172 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R Z5174 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5785 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7194,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z654,Z4466,Z654,Z654⟩,⟨(R u91 Z1584 91),(R (R Z5310 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2453 u107 107),(R Z6063 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3430,(R (R Z7358 u28 28) u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z821 1),(R Z4913 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1764 u106 106),(R Z5417 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2642,(R Z6949 u28 28),Z2642,Z2642⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R Z7650 u28 28),(R u1 Z14 1)⟩,⟨Z882,(R (R (R Z4949 u56 56) u90 90) u120 120),Z882,Z882⟩,⟨(R u4 Z1822 4),(R (R Z5563 u56 56) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z6982 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5072 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),(R Z5716 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2874 u120 120),Z7106,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z446,(R Z4267 u90 90),Z446,Z446⟩,⟨(R u91 Z1378 91),(R Z5206 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2318 u46 46),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),Z7246,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4580 u56 56) u106 106) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R (R Z5363 u90 90) u106 106),Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z6563 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z7445 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R (R Z7737 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R (R Z943 u3 3) u27 27),Z4995,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1858,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1858,Z1858⟩,⟨Z2706,Z7021,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z319 71),Z4079,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5111 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7150,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4310 u90 90),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1461,Z5267,Z1461,Z1461⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5838,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3328,Z7276,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4639 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2573,(R Z6897 u44 44),Z2573,Z2573⟩,⟨Z3547,Z7499,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R Z7760 u28 28),(R u65 Z68 65)⟩,⟨Z1044,(R Z5021 u107 107),Z1044,Z1044⟩,⟨Z1905,(R (R Z5650 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2758,Z7053,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),(R Z4134 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2079 u120 120),(R (R (R Z5771 u56 56) u106 106) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3021 57),Z7170,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,(R (R Z4411 u56 56) u120 120),Z631,Z631⟩,⟨Z1555,Z5292,Z1555,Z1555⟩,⟨Z2425,(R (R Z5863 u56 56) u120 120),Z2425,Z2425⟩,⟨Z3380,Z7332,Z3380,Z3380⟩⟩,⟨⟨Z799,Z4719,Z799,Z799⟩,⟨Z1734,(R Z5401 u90 90),Z1734,Z1734⟩,⟨(R (R Z2612 u118 118) u122 122),Z6923,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3611,(R Z7548 u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7814 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5051 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1937,(R (R Z5684 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2837,(R Z7078 u44 44),Z2837,Z2837⟩⟩,⟨⟨Z387,(R (R (R Z4180 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5181 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z5790 u107 107),Z2200,Z2200⟩,⟨Z3117,Z7199,Z3117,Z3117⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4502 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1589,(R (R Z5330 u90 90) u106 106),Z1589,Z1589⟩,⟨(R (R Z2476 u44 44) u46 46),Z6127,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3443,Z7377,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R Z4920 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z5532 u106 106),Z1782,Z1782⟩,⟨Z2646,Z6959,Z2646,Z2646⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3716,(R Z7689 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z909,(R Z4970 u107 107),Z909,Z909⟩,⟨Z1830,Z5576,Z1830,Z1830⟩,⟨Z2674,Z6990,Z2674,Z2674⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨(R u7 Z1132 7),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5723 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2933 57),(R Z7124 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4276 u90 90) u106 106),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u91 Z1385 91),(R (R Z5232 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2322 110),Z5821,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7253 u28 28) u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4590 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,(R Z7450 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7743 u28 28),Z35⟩,⟨(R Z966 u84 84),(R Z5003 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u68 68),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7025,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4086 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5117 u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z5749,Z2041,Z2041⟩,⟨(R u121 Z2957 121),Z7155,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4372,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R Z1471 u30 30),(R Z5273 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u110 (R Z2396 u106 106) 110),Z5846,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3341,(R Z7287 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z758,Z4659,Z758,Z758⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,Z6902,Z2582,Z2582⟩,⟨Z3564,(R Z7508 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3806,(R (R Z7765 u28 28) u44 44),(R Z87 u68 68)⟩,⟨Z1051,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1051,Z1051⟩,⟨Z1919,Z5661,Z1919,Z1919⟩,⟨(R (R Z2767 u118 118) u125 125),Z7062,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4150 u84 84) u106 106),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1222,(R (R Z5158 u84 84) u107 107),Z1222,Z1222⟩,⟨Z2083,(R Z5777 u106 106),Z2083,Z2083⟩,⟨(R u121 Z3045 121),Z7181,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z644,(R Z4432 u106 106),Z644,Z644⟩,⟨Z1569,Z5299,Z1569,Z1569⟩,⟨Z2437,(R (R Z5869 u56 56) u120 120),Z2437,Z2437⟩,⟨Z3386,Z7336,Z3386,Z3386⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4726 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1750,(R Z5407 u90 90),Z1750,Z1750⟩,⟨Z2623,Z6931,Z2623,Z2623⟩,⟨Z3616,(R Z7563 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R Z7827 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5055 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1951,(R (R Z5695 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2849 u56 56),Z7082,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4212,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5188 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2212 u44 44),(R Z5796 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7205 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z680,Z4527,Z680,Z680⟩,⟨Z1594,(R Z5336 u90 90),Z1594,Z1594⟩,⟨(R u110 Z2481 110),(R Z6311 u28 28),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3449,Z7398,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u3 3),(R (R Z5542 u106 106) u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2651,Z6966,Z2651,Z2651⟩,⟨Z3666,(R Z7596 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7693 u28 28) u44 44),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4978,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,(R (R Z5585 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2681,(R (R Z6997 u28 28) u44 44),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z304 7),Z4055,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5734,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),(R Z7132 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4286 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1389 91),(R (R Z5244 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2328 110),(R (R Z5829 u56 56) u120 120),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3263 u125 125),Z7265,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4596 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5374 u90 90) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6889,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,(R Z7479 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R Z7749 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z977,Z5011,Z977,Z977⟩,⟨Z1871,Z5632,Z1871,Z1871⟩,⟨Z2723,Z7040,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z328 71),Z4099,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R Z5134 u84 84),Z1177,Z1177⟩,⟨(R Z2055 u56 56),(R (R Z5755 u106 106) u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7162,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z599,(R Z4383 u106 106),Z599,Z599⟩,⟨Z1487,(R Z5281 u107 107),Z1487,Z1487⟩,⟨Z2404,(R (R Z5851 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3355,Z7295,Z3355,Z3355⟩⟩,⟨⟨Z773,Z4671,Z773,Z773⟩,⟨Z1712,(R Z5391 u90 90),Z1712,Z1712⟩,⟨Z2589,Z6909,Z2589,Z2589⟩,⟨Z3570,Z7515,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3823,Z7798,(R u12 (R u4 Z155 4) 12)⟩,⟨Z1058,Z5035,Z1058,Z1058⟩,⟨Z1923,(R (R (R Z5669 u56 56) u106 106) u120 120),Z1923,Z1923⟩,⟨(R u62 Z2777 62),Z7069,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4162 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),(R Z5781 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7189,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z650,Z4438,Z650,Z650⟩,⟨(R u91 Z1580 91),(R (R Z5304 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2449 u107 107),Z6029,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,Z7347,Z3424,Z3424⟩⟩,⟨⟨(R Z810 u76 76),(R Z4909 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1760 u106 106),(R Z5413 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,(R Z6936 u28 28),Z2634,Z2634⟩,⟨Z3633,Z7581,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z268,Z3868,(R Z7838 u44 44),Z268⟩,⟨(R Z1101 u30 30),(R Z5061 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1957,(R (R Z5705 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2863,(R Z7091 u44 44),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4243 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1369 91),(R Z5192 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u110 Z687 110),(R (R Z4554 u106 106) u107 107),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1603,(R (R Z5343 u90 90) u107 107),Z1603,Z1603⟩,⟨Z2487,(R Z6435 u44 44),Z2487,Z2487⟩,⟨Z3455,Z7412,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z856 65),Z4933,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z5547 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2657,Z6973,Z2657,Z2657⟩,⟨Z3677,(R Z7628 u44 44),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R Z7646 u28 28),(R u1 Z7 1)⟩,⟨Z877,(R Z4944 u90 90),Z877,Z877⟩,⟨Z1818,(R Z5558 u107 107),Z1818,Z1818⟩,⟨Z2662,Z6979,Z2662,Z2662⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z1114,(R Z5067 u84 84),Z1114,Z1114⟩,⟨Z1977,(R Z5713 u106 106),Z1977,Z1977⟩,⟨Z2869,(R Z7103 u44 44),Z2869,Z2869⟩⟩,⟨⟨Z436,(R Z4263 u90 90),Z436,Z436⟩,⟨(R u91 Z1375 91),(R Z5201 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2310,(R Z5812 u107 107),Z2310,Z2310⟩,⟨(R Z3232 u64 64),Z7225,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4567 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2498,(R Z6551 u28 28),Z2498,Z2498⟩,⟨Z3475,(R Z7424 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7728 u44 44),(R u65 Z28 65)⟩,⟨(R Z940 u3 3),(R (R Z4988 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1852,(R (R Z5605 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2694,Z7010,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z316 7),Z4068,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5105 u84 84) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),Z7146,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1427 91),Z5264,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,(R (R Z5835 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3322,Z7273,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),(R Z4619 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R (R Z5380 u90 90) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,Z6894,Z2556,Z2556⟩,⟨Z3534,(R Z7491 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R (R Z7755 u28 28) u44 44),(R u1 Z45 1)⟩,⟨(R u4 Z989 4),(R Z5017 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1897,(R (R Z5644 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2744,(R Z7049 u44 44),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z333 71),(R Z4124 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1199,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1199,Z1199⟩,⟨Z2074,(R (R Z5760 u106 106) u107 107),Z2074,Z2074⟩,⟨Z3018,(R Z7167 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z623,Z4396,Z623,Z623⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5289 u56 56) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2412,Z5859,Z2412,Z2412⟩,⟨Z3375,Z7314,Z3375,Z3375⟩⟩,⟨⟨Z787,(R (R Z4699 u56 56) u120 120),Z787,Z787⟩,⟨Z1726,(R Z5397 u90 90),Z1726,Z1726⟩,⟨(R (R Z2608 u118 118) u122 122),Z6919,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3596,(R Z7526 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z7810,Z194⟩,⟨Z1073,(R (R Z5044 u56 56) u120 120),Z1073,Z1073⟩,⟨Z1930,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1930,Z1930⟩,⟨(R u62 Z2792 62),Z7075,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4176 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z5786 u56 56) u106 106) u120 120),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7195,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z657,(R Z4474 u106 106),Z657,Z657⟩,⟨(R u91 Z1585 91),(R (R Z5311 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2454,Z6095,Z2454,Z2454⟩,⟨Z3434,(R Z7359 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z823 1),(R Z4917 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨Z2643,Z6953,Z2643,Z2643⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R Z7663 u44 44),(R u1 Z15 1)⟩,⟨Z885,(R Z4950 u90 90),Z885,Z885⟩,⟨Z1824,Z5565,Z1824,Z1824⟩,⟨Z2666,Z6986,Z2666,Z2666⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5075 u84 84) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R Z5719 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2875 u120 120),(R Z7108 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z450,(R Z4271 u90 90),Z450,Z450⟩,⟨(R u91 Z1379 91),(R Z5207 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2319 u46 46),(R Z5816 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3254,(R Z7249 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z713 7),(R Z4582 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,(R (R Z5364 u90 90) u107 107),Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z6639 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z7446 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7739 u28 28),(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R (R Z4999 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1861,(R Z5615 u106 106),Z1861,Z1861⟩,⟨(R Z2713 u120 120),Z7022,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4082 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),Z7151,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4311 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1464,(R Z5269 u106 106),Z1464,Z1464⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z5840 u56 56) u120 120),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3331,Z7278,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z749 71),Z4646,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6898,Z2576,Z2576⟩,⟨Z3550,Z7500,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R Z7761 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R Z5022 u107 107),Z1046,Z1046⟩,⟨Z1909,(R (R Z5651 u56 56) u120 120),Z1909,Z1909⟩,⟨Z2761,Z7054,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R Z4138 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R Z5155 u84 84) u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2080 u120 120),(R Z5772 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3029 57),Z7172,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z632,Z4414,Z632,Z632⟩,⟨Z1556,Z5294,Z1556,Z1556⟩,⟨Z2429,(R (R Z5866 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3382,(R Z7333 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z800,(R (R Z4722 u56 56) u120 120),Z800,Z800⟩,⟨Z1735,(R Z5402 u90 90),Z1735,Z1735⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,⟨Z3613,(R Z7557 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7823 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5052,Z1077,Z1077⟩,⟨(R Z1945 u46 46),Z5686,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2842,Z7079,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2206,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2206,Z2206⟩,⟨(R (R Z3118 u122 122) u128 128),Z7200,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4515 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R (R Z5331 u90 90) u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6163,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3445,Z7383,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),(R Z4921 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u3 3),Z5538,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2647,(R Z6961 u28 28),Z2647,Z2647⟩,⟨Z3661,(R (R Z7593 u28 28) u44 44),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R Z7690 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4971,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1831 4),(R (R Z5581 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R Z6993 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z297,Z3886,Z297,Z297⟩,⟨(R u7 Z1135 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5724 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2935 57),Z7126,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4278 u90 90) u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1386 91),Z5236,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u110 Z2323 110),Z5824,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7254 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4591 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1657 u128 128),(R Z5371 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2538 121),Z6886,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,Z7461,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3764,(R (R Z7744 u28 28) u44 44),(R u4 (R u1 Z36 1) 4)⟩,⟨Z971,Z5008,Z971,Z971⟩,⟨(R Z1868 u68 68),(R Z5624 u107 107),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7026,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4088 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5119 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R (R Z5750 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7156,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4379,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1472 u30 30),(R (R (R Z5274 u56 56) u106 106) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R (R Z5847 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3351,(R Z7288 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4662 u56 56) u120 120),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1703 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2584,Z6905,Z2584,Z2584⟩,⟨Z3566,Z7510,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R Z7772 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R Z5028 u107 107),Z1053,Z1053⟩,⟨Z1920,(R Z5664 u106 106),Z1920,Z1920⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7064 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4151 u84 84) u106 106),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5160 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5778 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7182,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,(R Z4434 u107 107),Z646,Z646⟩,⟨(R Z1574 u27 27),(R (R Z5300 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2441,(R (R Z5870 u56 56) u120 120),Z2441,Z2441⟩,⟨Z3388,Z7337,Z3388,Z3388⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4727 u56 56) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1754,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1754,Z1754⟩,⟨Z2625,Z6932,Z2625,Z2625⟩,⟨Z3618,Z7566,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R Z7828 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1089,Z5056,Z1089,Z1089⟩,⟨(R u110 Z1952 110),Z5696,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2850 u56 56),Z7084,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4215 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5189 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2285,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2285,Z2285⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7208,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4543 u56 56) u120 120),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1595,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1595,Z1595⟩,⟨(R u110 Z2482 110),Z6359,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3451,(R Z7401 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),(R Z4927 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R Z5543 u106 106),Z1794,Z1794⟩,⟨Z2652,Z6969,Z2652,Z2652⟩,⟨Z3670,(R Z7608 u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7694 u28 28),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),Z4980,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,(R (R Z5595 u56 56) u120 120),Z1846,Z1846⟩,⟨Z2682,(R Z6999 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z305 7),(R Z4058 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R (R Z5735 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),(R (R Z7133 u28 28) u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4288 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1390 91),(R (R Z5255 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2330 110),Z5831,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5376 u90 90) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6890,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7481,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R (R Z7750 u28 28) u44 44),(R u1 Z40 1)⟩,⟨(R u4 Z980 4),(R (R Z5012 u106 106) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1879,Z5634,Z1879,Z1879⟩,⟨Z2729,Z7042,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4110 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨(R Z2056 u56 56),(R (R Z5756 u106 106) u107 107),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7163 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z609,(R Z4384 u106 106),Z609,Z609⟩,⟨Z1490,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1490,Z1490⟩,⟨Z2406,Z5852,Z2406,Z2406⟩,⟨Z3357,(R Z7297 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z774,(R (R Z4683 u56 56) u120 120),Z774,Z774⟩,⟨Z1717,(R Z5393 u90 90),Z1717,Z1717⟩,⟨Z2590,Z6910,Z2590,Z2590⟩,⟨Z3589,Z7516,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3824,(R Z7799 u44 44),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1064,Z5036,Z1064,Z1064⟩,⟨Z1924,(R Z5670 u106 106),Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z7070,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4163 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5171 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5782 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7191,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z651,Z4439,Z651,Z651⟩,⟨Z1581,(R (R Z5307 u56 56) u120 120),Z1581,Z1581⟩,⟨(R Z2450 u107 107),Z6031,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3425,(R Z7354 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z811,(R Z4910 u84 84),Z811,Z811⟩,⟨Z1761,(R Z5414 u90 90),Z1761,Z1761⟩,⟨Z2635,Z6940,Z2635,Z2635⟩,⟨Z3635,(R Z7584 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z269,Z3873,Z7842,Z269⟩,⟨(R Z1102 u30 30),(R Z5062 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u110 Z1961 110),(R (R Z5706 u56 56) u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2864,Z7093,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z427 65),(R Z4258 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R Z5197 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5806 u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u62 Z3181 62),Z7220,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z689,(R (R Z4555 u106 106) u107 107),Z689,Z689⟩,⟨Z1606,(R Z5348 u90 90),Z1606,Z1606⟩,⟨Z2489,(R Z6495 u28 28),Z2489,Z2489⟩,⟨Z3456,(R Z7413 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z859,(R (R Z4934 u56 56) u120 120),Z859,Z859⟩,⟨Z1814,(R (R (R Z5548 u56 56) u106 106) u120 120),Z1814,Z1814⟩,⟨Z2658,Z6975,Z2658,Z2658⟩,⟨Z3689,Z7632,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39041 ok39041)
