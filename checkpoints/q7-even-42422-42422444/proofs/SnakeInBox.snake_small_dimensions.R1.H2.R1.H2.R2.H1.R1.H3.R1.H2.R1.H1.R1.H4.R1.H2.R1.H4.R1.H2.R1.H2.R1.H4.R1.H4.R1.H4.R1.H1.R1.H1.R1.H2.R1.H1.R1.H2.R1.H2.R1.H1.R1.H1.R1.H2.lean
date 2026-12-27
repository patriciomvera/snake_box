import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33663 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 9150539929242110165056) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 936845484885409812) (lf 1663051) (lf 1663051)) (lf 128108608413863)) (node (node (lf 1302673) (lf 136351925076026) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 136354743648356) (lf 135802505339063) (lf 135802505339063)) (node (lf 16040714443) (lf 6125057710773940551712) (lf 16040714443) (lf 16040714443)) (lf 15906676909)) (node (node (lf 12550627475) (lf 8265042150715703230492) (lf 12550627475) (lf 12550627475)) (node (lf 105015844192414) (lf 855785093397463048) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709622493385) (lf 7969786164642314584102) (lf 123709622493385) (lf 123709622493385)) (lf 17248821441)) (node (node (lf 2886000675) (lf 7527109351664846848054) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 7231844329804901122060) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441489) (lf 972885284000301124) (lf 141302345441489) (lf 141302345441489)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693858444) (lf 8412670170690432434248) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921925) (lf 936857579513495572) (lf 44535388921925) (lf 44535388921925)) (lf 57731273498697)) (node (node (lf 10805715085) (lf 1671244) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 675614712372822024) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556881) (lf 936849888300892192) (lf 123709085556881) (lf 123709085556881)) (lf 811059)) (node (node (lf 120957017759898) (lf 8634085118581622439964) (lf 120957017759898) (lf 120957017759898)) (node (lf 141300197695649) (lf 7969876220142187741192) (lf 141300197695649) (lf 141300197695649)) (node (lf 122060556353690) (lf 7969885243834116915238) (lf 122060556353690) (lf 122060556353690)) (lf 3195149)) (node (node (lf 15369281699) (lf 8633995060882726027318) (lf 15369281699) (lf 15369281699)) (node (lf 126457663258823) (lf 7010555458514021908492) (lf 126457663258823) (lf 126457663258823)) (node (lf 15772459235) (lf 1071971072872398928) (lf 15772459235) (lf 15772459235)) (lf 3178821))) (node (node (node (lf 1188989885118226436) (lf 109961632350236) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11215908654132681342992) (lf 8634031101774372962380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849485) (lf 936849887629803542) (lf 121509793849485) (lf 121509793849485)) (lf 1117020816129425608)) (node (node (lf 10403111059) (lf 2031736) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 7969687068957837836296) (lf 105015911276699) (lf 105015911276699)) (node (lf 1744981) (lf 8560262115688654241824) (lf 1744981) (lf 1744981)) (lf 136356019617974)) (node (node (lf 10805829783) (lf 8264979109117012951084) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 675616911396077580) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 855785096081817648) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 3288653861) (lf 9150449853951027707962) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745221) (lf 738672804676943892) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474425541) (lf 8781560010671462629438) (lf 128108474425541) (lf 128108474425541)) (lf 3391821))) (node (node (node (lf 112711552868493) (lf 1409068) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 8634085149367948017748) (lf 12550824099) (lf 12550824099)) (node (lf 5436465227) (lf 8560226081394077073430) (lf 5436465227) (lf 5436465227)) (lf 1071986469458690250)) (node (node (lf 10604437650) (lf 7527109337371195686940) (lf 10604437650) (lf 10604437650)) (node (lf 4362592315) (lf 8560027915313891016712) (lf 4362592315) (lf 4362592315)) (node (lf 6376022039) (lf 855785095276511268) (lf 6376022039) (lf 6376022039)) (lf 1121531562716496056)) (node (node (lf 106113677910173) (lf 9150503889449974857772) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943860034904068) (lf 1071933684510261260) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 8560181059691454447664) (lf 53332689952801) (lf 53332689952801)) (lf 3326241)) (node (node (lf 10994736881380318609451) (lf 128655343566906) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128106595147913) (lf 738678302235164692) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273252903) (lf 8191291226307494019142) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 123158187999296) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486246156383641666) (lf 1071953475719790612) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 135805726941383)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 76973665845260) (lf 105015642841255) (lf 105015642841255)) (node (lf 1712209) (lf 828753601639006240) (lf 1712209) (lf 1712209)) (lf 7449960551)) (node (node (lf 18143888236557) (lf 8412634117704157593628) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 972878683709308936) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117015867454554312) (lf 891813892429758502) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227907)) (node (node (lf 12013838499) (lf 8486340043499488362550) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 8560009903114404757516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 936857586492899398) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 9150593976835685220424) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 972891874627551252) (lf 44535388872717) (lf 44535388872717)) (lf 7047274569)) (node (node (lf 11879456905) (lf 128657088397396) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 792708304429285384) (lf 136352328261814) (lf 136352328261814)) (node (lf 941365585509941392) (lf 7969849211738563002400) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023635)) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 8191246156226359771144) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1810525) (lf 8560262118987189125158) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 15369281669) (lf 123157516910646) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 936849886958714892) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007363) (lf 1044957171689521246) (lf 15504007363) (lf 15504007363)) (lf 3162439))) (node (node (node (lf 13422895236) (lf 126454307012636) (lf 13422895236) (lf 13422895236)) (node (lf 11879678096) (lf 8486511192379956658252) (lf 11879678096) (lf 11879678096)) (node (lf 114912724033677) (lf 1071957876451164182) (lf 114912724033677) (lf 114912724033677)) (lf 61030211084331)) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454618) (lf 7010483398720960593928) (lf 104466155454618) (lf 104466155454618)) (node (lf 102762974726248130400632852) (lf 828753601907441700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 206716307144792)) (node (node (lf 12819095707) (lf 7527136367765052981292) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 747674506507747340) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 936849889374634032) (lf 14832738461) (lf 14832738461)) (lf 3293463)) (node (node (lf 7046832167) (lf 8265060181606887161914) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852041) (lf 1044917583901540372) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307766132933) (lf 8560262132181328658494) (lf 130307766132933) (lf 130307766132933)) (lf 3211601))) (node (node (node (lf 112711552966797) (lf 112162400469046) (lf 112711552966797) (lf 112711552966797)) (node (lf 1507506) (lf 9150611997831264501844) (lf 1507506) (lf 1507506)) (node (lf 5302214727) (lf 8781695096670051434518) (lf 5302214727) (lf 5302214727)) (lf 1071985919098699946)) (node (node (lf 1269787) (lf 8486340029205837201436) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 7010510420318724866056) (lf 34638576148527) (lf 34638576148527)) (node (lf 1777753) (lf 8781505953182282924068) (lf 1777753) (lf 1777753)) (lf 761917)) (node (node (lf 123705863938193) (lf 9150539918246993887276) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 8191029985643268849676) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517664) (lf 8560289146082511536176) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309863)) (node (node (lf 129205167038635) (lf 7822320312737077985344) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 891800691847462932) (lf 128107668906181) (lf 128107668906181)) (node (lf 13208364209916567371846) (lf 8560289158177139441734) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 128655746220096) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 127555697704980) (lf 13758980291) (lf 13758980291)) (lf 9076870068535266394310)) (node (node (lf 5435957261) (lf 116561655005256) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 630578715964833800) (lf 135802505322647) (lf 135802505322647)) (node (lf 12396644407632502292496) (lf 7010555469509138186272) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13503516619794991923246)) (node (node (lf 33537319477269) (lf 9150503880653881835548) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115691389105) (lf 7231979435594699227144) (lf 106115691389105) (lf 106115691389105)) (node (lf 136354476007624) (lf 999900283486847014) (lf 136354476007624) (lf 136354476007624)) (lf 3547567)) (node (node (lf 15235080355) (lf 7527136373262611120182) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347394) (lf 828753600296828940) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9445746397715736690848) (lf 1071965575314260038) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162431))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 9150611991234194735176) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939107644646129676) (lf 1044953867785797652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121032777)) (node (node (lf 14027202705) (lf 126458870415456) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 1044909887320129544) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728595) (lf 8560172043696106668064) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 6375612447) (lf 7084369473998944649260) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8191291192222633558024) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 7010555475006696325162) (lf 6241820749) (lf 6241820749)) (lf 3260687)) (node (node (lf 6912598055) (lf 136351656640566) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874311) (lf 8560145011103226118156) (lf 57729796874311) (lf 57729796874311)) (node (lf 8634112179769926238370) (lf 7674728344649111994430) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293511))) (node (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 125358016593996) (lf 3959873587) (lf 3959873587)) (node (lf 130305886822541) (lf 7453367393773962166294) (lf 130305886822541) (lf 130305886822541)) (lf 58830516477995)) (node (node (lf 1243039678052057092) (lf 8633850931400998748188) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4094124077) (lf 8560009900915381501960) (lf 4094124077) (lf 4094124077)) (node (lf 120960776315090) (lf 8560036937906308562980) (lf 120960776315090) (lf 120960776315090)) (lf 136905775325369)) (node (node (lf 14966841503) (lf 8486367059599694495788) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 855760899175251980) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 7674701315354766327856) (lf 6510338079) (lf 6510338079)) (lf 3244315)) (node (node (lf 7046733833) (lf 8412670162993851039802) (lf 7046733833) (lf 7046733833)) (node (lf 119310502125765) (lf 792718200033984532) (lf 119310502125765) (lf 119310502125765)) (node (lf 1062977070778040516) (lf 7969885260326791331908) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342673))) (node (node (node (lf 918828892453732493) (lf 1490998) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (node (lf 7449731143) (lf 7231844337501482516506) (lf 7449731143) (lf 7449731143)) (lf 7315742765)) (node (node (lf 1270046982769172498) (lf 7822284264148849655836) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 96111964126363120197550110) (lf 8191102041038283653128) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288969) (lf 8560262117887677497380) (lf 6510288969) (lf 6510288969)) (lf 1941725)) (node (node (lf 1008894837821505680) (lf 125355869110316) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 7231817308207136849932) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490649) (lf 909831590682116158) (lf 141302345490649) (lf 141302345490649)) (lf 3195179)) (node (node (lf 1053944578930204834) (lf 8265060184905422045248) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311039013001) (lf 891802890870751252) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407277777123) (lf 8560262142076933308496) (lf 131407277777123) (lf 131407277777123)) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 8265060189303468556360) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772278987) (lf 936853181466918932) (lf 15772278987) (lf 15772278987)) (lf 9076870068535266164902)) (node (node (lf 3288604689) (lf 136352864600136) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 6493884492663606050824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085573325) (lf 7674638256163890004000) (lf 123709085573325) (lf 123709085573325)) (lf 16040935630)) (node (node (lf 33537050976269) (lf 8634031075386093895708) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197744817) (lf 8560145008904202862600) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967005339) (lf 8560145025396877279270) (lf 14967005339) (lf 14967005339)) (lf 3227913)) (node (node (lf 1351717) (lf 8486367065097252634678) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 6494019602851450667020) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181475939) (lf 1071967774337515594) (lf 7181475939) (lf 7181475939)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 136352864600136) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 828753600967917590) (lf 130306155323595) (lf 130306155323595)) (lf 136904835899593)) (node (node (lf 1812111379) (lf 1867876) (lf 1812111379) (lf 1812111379)) (node (lf 11584834534455803985946) (lf 7969669054559328321544) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14295916739) (lf 8560199065293870940192) (lf 14295916739) (lf 14295916739)) (lf 958549)) (node (node (lf 4228112407) (lf 100067101294636) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8560262102494514708488) (lf 13356277955) (lf 13356277955)) (node (lf 1810645) (lf 999900283755282474) (lf 1810645) (lf 1810645)) (lf 3195157)) (node (node (lf 12215181474) (lf 8265006138411358617658) (lf 12215181474) (lf 12215181474)) (node (lf 57729259986953) (lf 8560262104693537964044) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304280612) (lf 7674737351848366751806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244363))) (node (node (node (lf 9887797121271134814221) (lf 123156845821996) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1466515) (lf 9150639015030982262860) (lf 1466515) (lf 1466515)) (node (lf 8707854109071898132620) (lf 8560172038198548529174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 131407546245291)) (node (node (lf 3691175955) (lf 7084369465202851627036) (lf 3691175955) (lf 3691175955)) (node (lf 4094009373) (lf 7010501413119470108680) (lf 4094009373) (lf 4094009373)) (node (lf 6376071239) (lf 828759099465662500) (lf 6376071239) (lf 6376071239)) (lf 136904835801273)) (node (node (lf 10625756950164884652048) (lf 7822338316140471222316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021381) (lf 936825693675880460) (lf 55531042021381) (lf 55531042021381)) (node (lf 123160269275294) (lf 7305793455477668479024) (lf 123160269275294) (lf 123160269275294)) (lf 3178785)) (node (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 936833390257324052) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062977070777794724) (lf 8560262135479863541828) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490135))) (node (node (node (lf 385055) (lf 112162668904506) (lf 385055) (lf 385055)) (node (lf 105015777091763) (lf 128657893703776) (lf 105015777091763) (lf 105015777091763)) (node (lf 14966989007) (lf 828753601236353050) (lf 14966989007) (lf 14966989007)) (lf 15906726117)) (node (node (lf 102814874558611) (lf 8633941003393546321948) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327646) (lf 7010555456314998652936) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66526963769429) (lf 8560054953404329705510) (lf 66526963769429) (lf 66526963769429)) (lf 25636487230)) (node (node (lf 1008911880453062800) (lf 9150638997438796218412) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 6051252709085342334988) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490593) (lf 1044939579503476798) (lf 141302345490593) (lf 141302345490593)) (lf 3326251)) (node (node (lf 33538393350187) (lf 9150503900445091135552) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 972868784883023892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407277777095) (lf 8781695132953935151192) (lf 131407277777095) (lf 131407277777095)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 90673421238057828838834188) (lf 8412724209487914467392) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1486230763086635074) (lf 972874282441244692) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 131407143526599)) (node (node (lf 1695889) (lf 109964048269376) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966972615) (lf 6493992592248802672672) (lf 14966972615) (lf 14966972615)) (lf 15906480301)) (node (node (lf 837756402579759250) (lf 109961632350236) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1581121) (lf 882806691161735176) (lf 1581121) (lf 1581121)) (node (lf 136904298930389) (lf 8560081975002093977638) (lf 136904298930389) (lf 136904298930389)) (lf 141303889002688)) (node (node (lf 6644129827) (lf 7822257256844736544822) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167502018) (lf 7305631306099873546252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 1044942878038360132) (lf 123709622460577) (lf 123709622460577)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 999907975236206612) (lf 44535388921869) (lf 44535388921869)) (lf 7047274597)) (node (node (lf 11879456909) (lf 136353133035596) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 693629111150739464) (lf 16711622839) (lf 16711622839)) (node (lf 123709085524113) (lf 972878685319921696) (lf 123709085524113) (lf 123709085524113)) (lf 679987)) (node (node (lf 990879889489084556) (lf 123155772080156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197630113) (lf 8560172030501967134728) (lf 141300197630113) (lf 141300197630113)) (node (lf 122060556288154) (lf 8560181054193896308774) (lf 122060556288154) (lf 122060556288154)) (lf 3244301)) (node (node (lf 11611185285) (lf 112162400469046) (lf 11611185285) (lf 11611185285)) (node (lf 126457663250626) (lf 7674638245168773726220) (lf 126457663250626) (lf 126457663250626)) (node (lf 15369789635) (lf 999917876880851032) (lf 15369789635) (lf 15369789635)) (lf 3195205))) (node (node (node (lf 9664798852) (lf 116558702215196) (lf 9664798852) (lf 9664798852)) (node (lf 106114751766673) (lf 116561923440716) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 972878684648833046) (lf 130305886871693) (lf 130305886871693)) (lf 136355080093896)) (node (node (lf 12013723795) (lf 6862963500321660567580) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 6051252706886319079432) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133264076869) (lf 8560289137286418513952) (lf 51133264076869) (lf 51133264076869)) (lf 2039929)) (node (node (lf 12819112095) (lf 8412553061706957799468) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 693631310173995020) (lf 14161600707) (lf 14161600707)) (node (lf 15101304989) (lf 882806693846089776) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 2617548809) (lf 8486403096093294919738) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 792716001010696212) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474425509) (lf 7969930293024530235454) (lf 128108474425509) (lf 128108474425509)) (lf 3457357))) (node (node (node (lf 95118293049477) (lf 136350985551916) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (node (lf 5436465223) (lf 8191327228716233981974) (lf 5436465223) (lf 5436465223)) (lf 1071986469458690218)) (node (node (lf 12215050386) (lf 7822257242551085383708) (lf 12215050386) (lf 12215050386)) (node (lf 35738356211759) (lf 8781388844198808289288) (lf 35738356211759) (lf 35738356211759)) (node (lf 6375923735) (lf 1044936279626416164) (lf 6375923735) (lf 6375923735)) (lf 1153058409375531192)) (node (node (lf 123705863954589) (lf 8412670155297269645356) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 7231799293808627335180) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332555735073) (lf 7969930285327948841008) (lf 53332555735073) (lf 53332555735073)) (lf 3211559)) (node (node (lf 10994736881380318601250) (lf 9150639005135377612858) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311039013061) (lf 747685501624123412) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029808365639) (lf 8560226107782356140102) (lf 61029808365639) (lf 61029808365639)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 125357211287616) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813212455107) (lf 108863999754260) (lf 113813212455107) (lf 113813212455107)) (lf 135805726941351)) (node (node (lf 1140957193) (lf 126456722931776) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 101166210785318) (lf 105015642841239) (lf 105015642841239)) (node (lf 53331750395977) (lf 7010510433512864399392) (lf 53331750395977) (lf 53331750395977)) (lf 61030076833839)) (node (node (lf 51129505521691) (lf 8486421093999130017820) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187619047702576) (lf 999900281473581064) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123159866671304) (lf 909828290939273254) (lf 123159866671304) (lf 123159866671304)) (lf 3318163)) (node (node (lf 15235063971) (lf 102266795671606) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 7010501415318493364236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 972886383511928902) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8486529204579442917448) (lf 3154468903) (lf 3154468903)) (node (lf 51132727140365) (lf 1044949469739221012) (lf 51132727140365) (lf 51132727140365)) (lf 66527500738633)) (node (node (lf 14026940553) (lf 1736788) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 891787497707831304) (lf 1531963) (lf 1531963)) (node (lf 1008921229322190992) (lf 8560145022098342395936) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023603)) (node (node (lf 2214846491) (lf 128653330300956) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 8560181037701221892104) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510321749) (lf 8560289140584953397286) (lf 6510321749) (lf 6510321749)) (lf 3162383)) (node (node (lf 1026915284114751620) (lf 125356540198966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 972878683977744396) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007331) (lf 1071978769453793374) (lf 15504007331) (lf 15504007331)) (lf 3211591))) (node (node (node (lf 13422952585) (lf 1277980) (lf 13422952585) (lf 13422952585)) (node (lf 105564995944592) (lf 8634085144969901506636) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510062301325) (lf 7969849206241004863510) (lf 121510062301325) (lf 121510062301325)) (lf 59930564976683)) (node (node (lf 945853788618670227) (lf 8264916049926136627228) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 104466155389082) (lf 7305631303900850290696) (lf 104466155389082) (lf 104466155389082)) (node (lf 119311307530437) (lf 7674593222366639472676) (lf 119311307530437) (lf 119311307530437)) (lf 141303956299961)) (node (node (lf 14966579355) (lf 7822284272944942678060) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 765688905285664780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 972878686393663536) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 7046750217) (lf 8412634134196832010298) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 720660604922314772) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307766132901) (lf 8781623061066245931070) (lf 130307766132901) (lf 130307766132901)) (lf 3244369))) (node (node (node (lf 774704907479523460) (lf 116560447045686) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1458340) (lf 126458065109076) (lf 1458340) (lf 1458340)) (node (lf 6375989323) (lf 6051252716781923729434) (lf 6375989323) (lf 6375989323)) (lf 1941613)) (node (node (lf 10404224882845128286226) (lf 102265050841116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228341815) (lf 7231871349203642138632) (lf 4228341815) (lf 4228341815)) (node (lf 6510288981) (lf 7969885242734605287460) (lf 6510288981) (lf 6510288981)) (lf 1711431637323710524)) (node (node (lf 123708011454621) (lf 8412724198492798189612) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 6051225687487578062860) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944727638820388896) (lf 8781695110963702595632) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457321)) (node (node (lf 129205167022243) (lf 8486403099391829803072) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502109321) (lf 936836688792256532) (lf 119310502109321) (lf 119310502109321)) (node (lf 13208364209916567371814) (lf 8781695123058330501190) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 9150639008433912496192) (lf 130304007577765) (lf 130304007577765)) (node (lf 129206375243971) (lf 882809985133166612) (lf 129206375243971) (lf 129206375243971)) (lf 9076870068535266394278)) (node (node (lf 2214731785) (lf 123158724870216) (lf 2214731785) (lf 2214731785)) (node (lf 135801968320663) (lf 5682227753418909384712) (lf 135801968320663) (lf 135801968320663)) (node (lf 12396644407632502259728) (lf 7231916398394055458848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 131407411994831)) (node (node (lf 51129505521685) (lf 8265096193911231774748) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691389089) (lf 7305766411889671651336) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967087259) (lf 1044936279760633894) (lf 14967087259) (lf 14967087259)) (lf 3383707)) (node (node (lf 12013887651) (lf 7822284278442500816950) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 7010510422517748121612) (lf 113812943986883) (lf 113812943986883)) (node (lf 9445746396616225063072) (lf 936859785516154954) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3309887))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 8634112164368642523208) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114897932) (lf 1044957166320730132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136904835916005)) (node (node (lf 7674638256168252833928) (lf 128657893703776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 32439015923739) (lf 5682272789415183171592) (lf 32439015923739) (lf 32439015923739)) (node (lf 696403) (lf 7674737335355692335136) (lf 696403) (lf 696403)) (lf 135255098540210)) (node (node (lf 2080595991) (lf 7527091331768779194412) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8560226073697495678984) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 7969786166841337839658) (lf 6241820701) (lf 6241820701)) (lf 3293455)) (node (node (lf 6912663591) (lf 7379562422871689527354) (lf 6912663591) (lf 6912663591)) (node (lf 44535120453641) (lf 8781505939988143390732) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 7969876249829001691198) (lf 1876069) (lf 1876069)) (lf 3342663))) (node (node (node (lf 9887652997286160605188) (lf 109962706092076) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1499315) (lf 9150611993433217990732) (lf 1499315) (lf 1499315)) (node (lf 8707854109071898132676) (lf 7674728322658879438870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13355938164705535475786)) (node (node (lf 1243039678521843716) (lf 94568469331996) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 4094124061) (lf 6125057697579801018376) (lf 4094124061) (lf 4094124061)) (node (lf 118761551708356) (lf 8781397866791225835556) (lf 118761551708356) (lf 118761551708356)) (lf 141303956185305)) (node (node (lf 1318945) (lf 8633941012189639344172) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 882782497342128140) (lf 55530505183301) (lf 55530505183301)) (node (lf 778319) (lf 7969849220534656024624) (lf 778319) (lf 778319)) (lf 3277083)) (node (node (lf 7046832137) (lf 116560715481146) (lf 7046832137) (lf 7046832137)) (node (lf 128106595147973) (lf 855768595756695572) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070778040484) (lf 8560181070686570725444) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391829))) (node (node (node (lf 918828892453707908) (lf 136351656640566) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1396149973036711974) (lf 8634103170363527299168) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 7449862223) (lf 7305631313796454940698) (lf 7449862223) (lf 7449862223)) (lf 7315693645)) (node (node (lf 87421711769747) (lf 8265006121918684200988) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405495) (lf 8560036922513145774088) (lf 106115691405495) (lf 106115691405495)) (node (lf 8120967257) (lf 8560289139485441769508) (lf 8120967257) (lf 8120967257)) (lf 17181802716)) (node (node (lf 1008911880453079196) (lf 9150611975841031946284) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713432342661) (lf 7305604284502109274124) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025179297) (lf 936853188446388286) (lf 123710025179297) (lf 123710025179297)) (lf 3244331)) (node (node (lf 128655344099490) (lf 8412634137495366893632) (lf 128655344099490) (lf 128655344099490)) (node (lf 128107132035209) (lf 999889283538255892) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643271) (lf 8560289163674697580624) (lf 128108608643271) (lf 128108608643271)) (lf 3408231)))) (node (node (node (node (lf 106663500726404) (lf 3187075) (lf 106663500726404) (lf 106663500726404)) (node (lf 1062946280693907620) (lf 8412634141893413404744) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772246211) (lf 1044939574134423572) (lf 15772246211) (lf 15772246211)) (lf 9076870067985174806694)) (node (node (lf 5436088337) (lf 116561923440716) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 7010393326728413020168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573321) (lf 8560081971703559094304) (lf 123709085573321) (lf 123709085573321)) (lf 16040902862)) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 8781505937789120135176) (lf 141300197744801) (lf 141300197744801)) (node (lf 14966939803) (lf 8781505954281794551846) (lf 14966939803) (lf 14966939803)) (lf 3260681)) (node (node (lf 6778363941) (lf 105565330604086) (lf 6778363941) (lf 6778363941)) (node (lf 113263121064130) (lf 7010528436916257636364) (lf 113263121064130) (lf 113263121064130)) (node (lf 6778806307) (lf 972891881070067792) (lf 6778806307) (lf 6778806307)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 8265096220299510841420) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082829) (lf 828759098526138390) (lf 114912724082829) (lf 114912724082829)) (lf 1117020816129425608)) (node (node (lf 3422724115) (lf 136354743648356) (lf 3422724115) (lf 3422724115)) (node (lf 11584825526706189451290) (lf 8191029983444245594120) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14295916691) (lf 7969930276531855818784) (lf 14295916691) (lf 14295916691)) (lf 16712130791)) (node (node (lf 6375596055) (lf 7084387488397454164012) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8781623031379431981064) (lf 13624713411) (lf 13624713411)) (node (lf 1810637) (lf 1044936280029069354) (lf 1810637) (lf 1810637)) (lf 3227925)) (node (node (lf 15436406946) (lf 8412580091001303466042) (lf 15436406946) (lf 15436406946)) (node (lf 48933703852101) (lf 8781695091172493295628) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678058756990325784612) (lf 7969885257028256448574) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260747))) (node (node (node (lf 112709673787525) (lf 125355869110316) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550856883) (lf 136353133035596) (lf 12550856883) (lf 12550856883)) (node (lf 8707854107422429315212) (lf 8191246163922941165590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407411962027)) (node (node (lf 3691241495) (lf 8412535038512355262492) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 7674584199774221926408) (lf 1564735) (lf 1564735)) (node (lf 6376071191) (lf 7010555471708161441828) (lf 6376071191) (lf 6376071191)) (lf 1153058410315186392)) (node (node (lf 87046201075363972919820304) (lf 8265060173910305767468) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 972854491231715340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 7969876242132420296752) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 972862187813158932) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 8781695121958818873412) (lf 1892455) (lf 1892455)) (lf 3211609))) (node (node (node (lf 647199) (lf 123157785346106) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040730831) (lf 936849887898239002) (lf 16040730831) (lf 16040730831)) (lf 15906726093)) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 105565935583414) (lf 7305703361494888349704) (lf 105565935583414) (lf 105565935583414)) (node (lf 66526426865737) (lf 828759099599880230) (lf 66526426865737) (lf 66526426865737)) (lf 25636356158)) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 6125039685380314759180) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961617) (lf 1071961177267748926) (lf 123709890961617) (lf 123709890961617)) (lf 3391789)) (node (node (lf 26941055131661) (lf 8265096213702441074752) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 1044926379994693652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131407277777063) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 90673421238059478307602444) (lf 8486511185782886891584) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12175328513094859710530) (lf 999895880608120852) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 131407143526567)) (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040714439) (lf 8560027928508030550048) (lf 16040714439) (lf 16040714439)) (lf 1067481769849749676)) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 35738356260913) (lf 891813890416492552) (lf 35738356260913) (lf 35738356260913)) (node (lf 136903762026697) (lf 855785095410728998) (lf 136903762026697) (lf 136903762026697)) (lf 3162371)) (node (node (lf 11208532131) (lf 8264979114614571089974) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 7674566187574735667212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441441) (lf 1071964475802632260) (lf 141302345441441) (lf 141302345441441)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 9150539933640156676168) (lf 3288719399) (lf 3288719399)) (node (lf 51132458688581) (lf 1044943972181000212) (lf 51132458688581) (lf 51132458688581)) (lf 66527500755017)) (node (node (lf 14026940557) (lf 123159530176596) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 720650709317615624) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008921229322191048) (lf 1044936279357980704) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1666395640378834994)) (node (node (lf 120956816408716) (lf 9150593952646429409308) (lf 120956816408716) (lf 120956816408716)) (node (lf 869299194036617376) (lf 7674737322161552801800) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 120960373571738) (lf 7969930279830390702118) (lf 120960373571738) (lf 120960373571738)) (lf 3260685)) (node (node (lf 15369347237) (lf 8265096208204882935862) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 7969786150348663422988) (lf 1646665) (lf 1646665)) (node (lf 15369789603) (lf 1044953873154637912) (lf 15369789603) (lf 15369789603)) (lf 3227973))) (node (node (node (lf 109960827576452) (lf 123155772080156) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995944592) (lf 9150539935839179931724) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510062301381) (lf 999900282413105174) (lf 121510062301381) (lf 121510062301381)) (lf 136355080077512)) (node (node (lf 14161207443) (lf 7084324429206577840156) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 6125039683181291503624) (lf 102816351084699) (lf 102816351084699)) (node (lf 48933972254741) (lf 8781695102167609573408) (lf 48933972254741) (lf 48933972254741)) (lf 1693419988130267224)) (node (node (lf 14966595743) (lf 102266124582956) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 720652908340871180) (lf 15235342531) (lf 15235342531)) (node (lf 14832804045) (lf 891813893100847152) (lf 14832804045) (lf 14832804045)) (lf 3227927)) (node (node (lf 7046750245) (lf 8633977048683239768122) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 891795194289242132) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497681061) (lf 8560226103384309628990) (lf 130307497681061) (lf 130307497681061)) (lf 3490125))) (node (node (node (lf 112710479093893) (lf 105565330604086) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416606373) (lf 9150593983432754987092) (lf 12416606373) (lf 12416606373)) (node (lf 6376005711) (lf 8560262110191096102934) (lf 6376005711) (lf 6376005711)) (lf 1071986469458493610)) (node (node (lf 12215107735) (lf 8264979100320919928860) (lf 12215107735) (lf 12215107735)) (node (lf 4362592311) (lf 6494001586253917896712) (lf 4362592311) (lf 4362592311)) (node (lf 1540282755513466950) (lf 7969849213937586257956) (lf 1540282755513466950) (lf 1540282755513466950)) (lf 893021)) (node (node (lf 123708011454623) (lf 8634031084182186917932) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 7453160222693544607756) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 8560226095687728234544) (lf 53332287299617) (lf 53332287299617)) (lf 3227943)) (node (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035269) (lf 855771894291628052) (lf 128107132035269) (lf 128107132035269)) (node (lf 56631493189671) (lf 8781587036667273412678) (lf 56631493189671) (lf 56631493189671)) (lf 3490145)))) (node (node (node (node (lf 1161964990027153412) (lf 3375481) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 9150611986836148224064) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 114361557975060) (lf 13893214411) (lf 13893214411)) (lf 131407143297191)) (node (node (lf 2214731789) (lf 1572928) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 1071950177655177258) (lf 100617327796375) (lf 100617327796375)) (node (lf 101553310987325458780586000) (lf 7674593220167616217120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7449927759)) (node (node (lf 15944730714125) (lf 8633995046589074866204) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047702560) (lf 1044936277747367944) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136354476007636) (lf 936849888703545382) (lf 136354476007636) (lf 136354476007636)) (lf 3350935)) (node (node (lf 11476983971) (lf 9150422830154240180278) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 7969732107153134878732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9445746397716005191840) (lf 999907981276201030) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 8634103157169387765832) (lf 4228243499) (lf 4228243499)) (node (lf 59928820162573) (lf 1071971067906097172) (lf 59928820162573) (lf 59928820162573)) (lf 8121032805)) (node (node (lf 11879587985) (lf 136353669906516) (lf 11879587985) (lf 11879587985)) (node (lf 34638710399019) (lf 972852292208459784) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008921229322158224) (lf 7674728328156437577760) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1859795)) (node (node (lf 2214846487) (lf 136349911810076) (lf 2214846487) (lf 2214846487)) (node (lf 1153027619828400288) (lf 8781541966586139164680) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510321741) (lf 8781695105466144456742) (lf 6510321741) (lf 6510321741)) (lf 3211535)) (node (node (lf 1368103) (lf 126456051843126) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1044936278015803404) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 1071984267011932264) (lf 15772442819) (lf 15772442819)) (lf 3227975))) (node (node (node (lf 109960827576452) (lf 136349911810076) (lf 109960827576452) (lf 109960827576452)) (node (lf 12886352016) (lf 123158993305676) (lf 12886352016) (lf 12886352016)) (node (lf 130306155323533) (lf 8560145016600784257046) (lf 130306155323533) (lf 130306155323533)) (lf 61030076801067)) (node (node (lf 1243008891726479364) (lf 8412490002516081475612) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102816283967642) (lf 7674566185375712411656) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510599237829) (lf 7969741127546529169444) (lf 121510599237829) (lf 121510599237829)) (lf 136905775456473)) (node (node (lf 12819095703) (lf 8265006130714777223212) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 792710503452540940) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1044936280431722544) (lf 794719) (lf 794719)) (lf 3162395)) (node (node (lf 3288637449) (lf 112162668904506) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 738675003700232212) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474179749) (lf 8781695118660283990078) (lf 128108474179749) (lf 128108474179749)) (lf 3260753))) (node (node (node (lf 918820095555379332) (lf 123157516910646) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1507492) (lf 128657088397396) (lf 1507492) (lf 1507492)) (node (lf 7449731147) (lf 6125039693076896153626) (lf 7449731147) (lf 7449731147)) (lf 7315742821)) (node (node (lf 1270031589472165906) (lf 9150422815860589019164) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4228309039) (lf 7674593206973476683784) (lf 4228309039) (lf 4228309039)) (node (lf 5973385289) (lf 7969930278730879074340) (lf 5973385289) (lf 5973385289)) (lf 2105581)) (node (node (lf 123708011454609) (lf 8486511174787770613804) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 6125012663782550487052) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 882809992917844030) (lf 123710025212113) (lf 123710025212113)) (lf 3522857)) (node (node (lf 102266125508770) (lf 109964048269376) (lf 102266125508770) (lf 102266125508770)) (node (lf 128106595131529) (lf 972865486348091412) (lf 128106595131529) (lf 128106595131529)) (node (lf 13208337187768711561254) (lf 8560262138778398425162) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 136352327729216) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 891817184522125332) (lf 15772262603) (lf 15772262603)) (lf 8781695141208057757862)) (node (node (lf 3288473609) (lf 125357748158536) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 5903588682303826657288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12396644407632368042000) (lf 7305703374689027883040) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16040935654)) (node (node (lf 33537319477261) (lf 8412670146501176623132) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197744825) (lf 7674701293364533772296) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832722075) (lf 1071957877524906022) (lf 14832722075) (lf 14832722075)) (lf 3178761)) (node (node (lf 15235113123) (lf 8265006136212335362102) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 7969741114352389636108) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859683) (lf 972888582535184458) (lf 1859683) (lf 1859683)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 1071984262045827092) (lf 114912724082885) (lf 114912724082885)) (lf 128108608659657)) (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051498) (lf 5903633718300100444168) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 679955) (lf 7969885240535582031904) (lf 679955) (lf 679955)) (lf 991349)) (node (node (lf 4228112411) (lf 7822239236948668891180) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8781587002582412951560) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 8560081977201117233194) (lf 6241755165) (lf 6241755165)) (lf 3326223)) (node (node (lf 10847144912193109418018) (lf 7527136375461634375738) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745223) (lf 7674737324360576057356) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139018789) (lf 8560172060188781084734) (lf 57731139018789) (lf 57731139018789)) (lf 3162443))) (node (node (node (lf 9887797112474236461060) (lf 112161729380396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1532083) (lf 126457528238156) (lf 1532083) (lf 1532083)) (node (lf 8117504253868195217548) (lf 7969876227838769135638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13355938164705535475754)) (node (node (lf 1237015) (lf 9150359765465805717532) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 6493992579054663139336) (lf 4362575917) (lf 4362575917)) (node (lf 120960574963908) (lf 7010528450110397169700) (lf 120960574963908) (lf 120960574963908)) (lf 141303956185273)) (node (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 891789696731086860) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321423) (lf 8560145030894435418160) (lf 15101321423) (lf 15101321423)) (lf 3293467)) (node (node (lf 1333122667527847972) (lf 9150539925943575281722) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 110514274869385) (lf 882790193923571732) (lf 110514274869385) (lf 110514274869385)) (node (lf 1044961022799544484) (lf 7969930296323065118788) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490133))) (node (node (node (lf 385041) (lf 105565599039546) (lf 385041) (lf 385041)) (node (lf 1396149973036711958) (lf 125359358771296) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 14027448523) (lf 7674566195271317061658) (lf 14027448523) (lf 14027448523)) (lf 7315693613)) (node (node (lf 102815008792731) (lf 8412580074508629049372) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 8781397851398063046664) (lf 106115691405471) (lf 106115691405471)) (node (lf 8120901705) (lf 8781695104366632828964) (lf 8120901705) (lf 8120901705)) (lf 7449862207)) (node (node (lf 8265006124671624773776) (lf 126455380754476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 7674539165976971395084) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490641) (lf 972881985465417790) (lf 141302345490641) (lf 141302345490641)) (lf 3260715)) (node (node (lf 1417261) (lf 8486421113790339317824) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 792724797103849492) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608643239) (lf 8781695128555888640080) (lf 128108608643239) (lf 128108608643239)) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 112163608428616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1053955576194228418) (lf 1071961172301299732) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1908841)) (node (node (lf 5436219409) (lf 123158993305676) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 7969624018563054534664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085556937) (lf 855785095008075808) (lf 123709085556937) (lf 123709085556937)) (lf 131407344877774)) (node (node (lf 121506840682637) (lf 9150539909450900865052) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 7305793433487435923464) (lf 106115288670369) (lf 106115288670369)) (node (lf 14161633435) (lf 7674728331454972461094) (lf 14161633435) (lf 14161633435)) (lf 3326217)) (node (node (lf 11611185315) (lf 9150449851752004452406) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177416278210) (lf 7969759128750899150860) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7181492323) (lf 999913478834339920) (lf 7181492323) (lf 7181492323)) (lf 3522881))) (node (node (node (lf 882795696314450053) (lf 102265050841116) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 4362477613) (lf 8412670172889455689804) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871749) (lf 855785094336987158) (lf 130305886871749) (lf 130305886871749)) (lf 136355080093924)) (node (node (lf 5570207763) (lf 1884262) (lf 5570207763) (lf 5570207763)) (node (lf 11584834533905444192282) (lf 8559964864919107715080) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1728707) (lf 8560226086891635212320) (lf 1728707) (lf 1728707)) (lf 16712130743)) (node (node (lf 6375858207) (lf 7527109346167288709164) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8560289124092278980616) (lf 14161584323) (lf 14161584323)) (node (lf 1810589) (lf 7969849217236121141290) (lf 1810589) (lf 1810589)) (lf 3277077)) (node (node (lf 126456052375714) (lf 8486367067296275890234) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729796874309) (lf 693636807732150292) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076771388835266596) (lf 8560181067388035842110) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 8412724220483030745172) (lf 12282388643) (lf 12282388643)) (node (lf 8707854109071898083468) (lf 7674755344256643710998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407411765419)) (node (node (lf 1252030385236402194) (lf 100066027552796) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 35738356244535) (lf 7969732104954111623176) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973270551) (lf 7969786163542802956324) (lf 5973270551) (lf 5973270551)) (lf 1153058410315186360)) (node (node (lf 10625756967207516225552) (lf 8412634126500250615852) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681079912863791333380) (lf 999876089398591500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 8560172052492199690288) (lf 53332690018385) (lf 53332690018385)) (lf 3244321)) (node (node (lf 10994520702001000833058) (lf 9150611983537613340730) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 128107668906183) (lf 999883785980035092) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029942616135) (lf 8781560015069509140550) (lf 61029942616135) (lf 61029942616135)) (lf 3227993))) (node (node (node (lf 647215) (lf 125356808634426) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 126459138850916) (lf 105015777091751) (lf 105015777091751)) (node (lf 13893198023) (lf 972878684917268506) (lf 13893198023) (lf 13893198023)) (lf 15906726061)) (node (node (lf 12550643867) (lf 7527172387765978988572) (lf 12550643867) (lf 12550643867)) (node (lf 105565935583390) (lf 7969786148149640167432) (lf 105565935583390) (lf 105565935583390)) (node (lf 66526963769417) (lf 7010555472807673069606) (lf 66526963769417) (lf 66526963769417)) (lf 17249018081)) (node (node (lf 2617548835) (lf 7084387493895012302902) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 6493974566855176880140) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 891820490707484740) (lf 123709890961569) (lf 123709890961569)) (lf 3457325)) (node (node (lf 24741897609229) (lf 8412670166292385923136) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 882802288551657492) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 135805324288199) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 8634085138372831739968) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246156383649867) (lf 1044931877552914452) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 127008828350631)) (node (node (lf 13825720464) (lf 123158187999296) (lf 13825720464) (lf 13825720464)) (node (lf 135802102669463) (lf 136355146301546) (lf 135802102669463) (lf 135802102669463)) (node (lf 16040845519) (lf 6494001599448057430048) (lf 16040845519) (lf 16040845519)) (lf 1957999)) (node (node (lf 18143888236565) (lf 8265060165114212745244) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356260897) (lf 936849886690279432) (lf 35738356260897) (lf 35738356260897)) (node (lf 136904298930377) (lf 882806693175001126) (lf 136904298930377) (lf 136904298930377)) (lf 3195139)) (node (node (lf 11476967587) (lf 8412553067204515938358) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 7969714092754625363980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 909835988728627270) (lf 141302345375905) (lf 141302345375905)) (lf 3473719))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 123158724870216) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 936859778536783892) (lf 42336231399437) (lf 42336231399437)) (lf 8121032807)) (node (node (lf 10805715081) (lf 125358553464916) (lf 10805715081) (lf 10805715081)) (node (lf 16711688377) (lf 747672307484491784) (lf 16711688377) (lf 16711688377)) (node (lf 8265082710607389065360) (lf 7674701306558673305632) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023651)) (node (node (lf 120957017759884) (lf 125354795368476) (lf 120957017759884) (lf 120957017759884)) (node (lf 1153027620231119024) (lf 7969885227341442498568) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122059885199514) (lf 8560226090190170095654) (lf 122059885199514) (lf 122059885199514)) (lf 3293453)) (node (node (lf 125905692565637) (lf 116560447045686) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 8560081960708442816524) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772475619) (lf 1071975470918910040) (lf 15772475619) (lf 15772475619)) (lf 3342661))) (node (node (node (lf 109960827576452) (lf 125354795368476) (lf 109960827576452) (lf 109960827576452)) (node (lf 12886352044) (lf 8412724216084984234060) (lf 12886352044) (lf 12886352044)) (node (lf 130306155323589) (lf 1044936278686892054) (lf 130306155323589) (lf 130306155323589)) (lf 1925227)) (node (node (lf 12013756563) (lf 7527046286976412385308) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454634) (lf 6493974564656153624584) (lf 104466155454634) (lf 104466155454634)) (node (lf 102762974726248130400632900) (lf 6494001601647080685604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 206716307144808)) (node (node (lf 10671579287) (lf 9150422824656682041388) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 738667307118788620) (lf 14161633475) (lf 14161633475)) (node (lf 14832803997) (lf 909828291610361904) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 3288653833) (lf 7822338323837052616762) (lf 3288653833) (lf 3288653833)) (node (lf 57730333810761) (lf 999881586956746772) (lf 57730333810761) (lf 57730333810761)) (node (lf 125909316706469) (lf 8781587032269226901566) (lf 125909316706469) (lf 125909316706469)) (lf 3178833))) (node (node (node (lf 112711552835717) (lf 109963377180726) (lf 112711552835717) (lf 112711552835717)) (node (lf 12349489316) (lf 125358553464916) (lf 12349489316) (lf 12349489316)) (node (lf 7449747535) (lf 8781623039076013375510) (lf 7449747535) (lf 7449747535)) (lf 1062978719843958954)) (node (node (lf 100066162565266) (lf 8412553052910864777244) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592303) (lf 828753600028393480) (lf 4362592303) (lf 4362592303)) (node (lf 1540282755513466902) (lf 8560145024297365651492) (lf 1540282755513466902) (lf 1540282755513466902)) (lf 892989)) (node (node (lf 106113677893777) (lf 116559775957036) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 7674521151578461880332) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517712) (lf 8560262124484747264048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260711)) (node (node (lf 129204227498147) (lf 7527172407557188288576) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 882793492458504212) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 8560262136579375169606) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 126456722931776) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206509478091) (lf 118759604551700) (lf 129206509478091) (lf 129206509478091)) (lf 135805189808295)) (node (node (lf 3288473613) (lf 112163608428616) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 114361558278224) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396576851988690042896) (lf 8560036935707285307424) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7449927727)) (node (node (lf 18143888187405) (lf 112160655638556) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187618913386528) (lf 1071957875511640072) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136354006204616) (lf 972878685722574886) (lf 136354006204616) (lf 136354006204616)) (lf 3514795)) (node (node (lf 12013854883) (lf 7379562420672666271798) (lf 12013854883) (lf 12013854883)) (node (lf 6912811079) (lf 6494001588452941152268) (lf 6912811079) (lf 6912811079)) (node (lf 9445746397716005126304) (lf 1044943977549987910) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (node (lf 51132458639373) (lf 999917870841004052) (lf 51132458639373) (lf 51132458639373)) (lf 7047258185)) (node (node (lf 14027071633) (lf 125359358771296) (lf 14027071633) (lf 14027071633)) (node (lf 33539064422427) (lf 999873890375335944) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008921229187940496) (lf 7969876233336327274528) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1859763)) (node (node (lf 4228128799) (lf 6863008545114027376684) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 7969930263337716285448) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 828759099868315690) (lf 6510321693) (lf 6510321693)) (lf 3244303)) (node (node (lf 3691307043) (lf 128655075131446) (lf 3691307043) (lf 3691307043)) (node (lf 48933703852103) (lf 7674701295563557027852) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442787) (lf 7305793463174249873470) (lf 15772442787) (lf 15772442787)) (lf 3260743))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9150593979034708475980) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 8781505945485701529622) (lf 121509793800333) (lf 121509793800333)) (lf 61030076604459)) (node (node (lf 10182981046450943836164) (lf 8486276978811053899804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575931) (lf 7969714090555602108424) (lf 4362575931) (lf 4362575931)) (node (lf 990910679573217476) (lf 8191102056431446442020) (lf 990910679573217476) (lf 990910679573217476)) (lf 136905775456441)) (node (node (lf 14966579351) (lf 8412580083304722071596) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 101164465160204) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338127) (lf 1071957878195994672) (lf 6510338127) (lf 6510338127)) (lf 3195163)) (node (node (lf 7046832165) (lf 9150503897146556252218) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614661) (lf 747682203089190932) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497435301) (lf 7674737355146901635140) (lf 130307497435301) (lf 130307497435301)) (lf 3293521))) (node (node (node (lf 918828891648401540) (lf 125356540198966) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 9150639019429028773972) (lf 1499191) (lf 1499191)) (node (lf 6375989319) (lf 7010483408616565243930) (lf 6375989319) (lf 6375989319)) (lf 7315742797)) (node (node (lf 1270046982769180699) (lf 7527136358968959959068) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228309023) (lf 7969741112153366380552) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 8560226089090658467876) (lf 8120901717) (lf 8120901717)) (lf 2105565)) (node (node (lf 864779649745649808) (lf 123156845821996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747322053) (lf 7010456379322219577356) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025179345) (lf 891817192172601406) (lf 123710025179345) (lf 123710025179345)) (lf 3162411)) (node (node (lf 128654404575394) (lf 7822338327135587500096) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668971721) (lf 1044923081459761172) (lf 128107668971721) (lf 128107668971721)) (node (lf 13208364209916567142438) (lf 8781695125257353756746) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 7822338331533634011208) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 909831583300042772) (lf 13893198019) (lf 13893198019)) (lf 9076843046387410583718)) (node (node (lf 5435957257) (lf 1638472) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 6124949611188743929864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858317001) (lf 7453277327278972731424) (lf 114912858317001) (lf 114912858317001)) (lf 131407344877774)) (node (node (lf 51129505521677) (lf 8486457122796149047324) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691323553) (lf 7969849198544423469064) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967005387) (lf 7969849215037097885734) (lf 14967005387) (lf 14967005387)) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 8412580088802280210486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 8560036924712169029644) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913040483) (lf 1044946176573243466) (lf 6913040483) (lf 6913040483)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 8191048005539336503318) (lf 121510062301387) (lf 121510062301387)) (lf 136904835915977)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455804051482) (lf 828744803935240200) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1745107) (lf 8560181050895361425440) (lf 1745107) (lf 1745107)) (lf 958565)) (node (node (lf 6375596059) (lf 8264961094718503436332) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 8191327221019652587528) (lf 6644359235) (lf 6644359235)) (node (lf 1843421) (lf 936849888971980842) (lf 1843421) (lf 1843421)) (lf 3178773)) (node (node (lf 127005875298467) (lf 7822284280641524072506) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 8560226075896518934540) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304280644) (lf 8781532989073698357310) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195211))) (node (node (node (lf 9887797121270329483268) (lf 116559775957036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466531) (lf 128656551526476) (lf 1466531) (lf 1466531)) (node (lf 8707800064226900869260) (lf 8191237156723686408214) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13355929156955920744490)) (node (node (lf 2080563219) (lf 6863008536317934354460) (lf 2080563219) (lf 2080563219)) (node (lf 4362575901) (lf 828752500516749320) (lf 4362575901) (lf 4362575901)) (node (lf 120960776315076) (lf 7969759141945038684196) (lf 120960776315076) (lf 120960776315076)) (lf 141303956054201)) (node (node (lf 10625612834976808796176) (lf 109962706092076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 909804095509004300) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 8781505959779352690736) (lf 15101321375) (lf 15101321375)) (lf 3326235)) (node (node (lf 1333122667527831560) (lf 8634085135074296856634) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 119311039013063) (lf 891797393312530452) (lf 119311039013063) (lf 119311039013063)) (node (lf 1062975421309026468) (lf 8560226106682844512324) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359063))) (node (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (node (lf 1396149973036613654) (lf 126458870415456) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14027448519) (lf 7969714100451206758426) (lf 14027448519) (lf 14027448519)) (lf 7315497005)) (node (node (lf 10671595675) (lf 8486367050803601473564) (lf 10671595675) (lf 10671595675)) (node (lf 105015911309471) (lf 828759097586614280) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287332425) (lf 828755801064947750) (lf 53332287332425) (lf 53332287332425)) (lf 25636487262)) (node (node (lf 1008911880453079184) (lf 128654404042796) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 7969687071156861091852) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025113761) (lf 999903583229689918) (lf 123710025113761) (lf 123710025113761)) (lf 3309867)) (node (node (lf 26941055131685) (lf 112163071557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 101166210138132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805726957799) (lf 8560289168072744091736) (lf 135805726957799) (lf 135805726957799)) (lf 3457383)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 8265096218100487585864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 936856480001851412) (lf 1679437) (lf 1679437)) (lf 66527500755045)) (node (node (lf 9731940489) (lf 125358016593996) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 8559919828922833928200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 891813892027105312) (lf 114912724066449) (lf 114912724066449)) (lf 811091)) (node (node (lf 87971467575436) (lf 8412724189696705167388) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197695665) (lf 7674728314962298044424) (lf 141300197695665) (lf 141300197695665)) (node (lf 122060556353738) (lf 7969876236634862157862) (lf 122060556353738) (lf 122060556353738)) (lf 3178765)) (node (node (lf 125905692565667) (lf 8265060179407863906358) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457260597442) (lf 828759097855049740) (lf 126457260597442) (lf 126457260597442)) (node (lf 15504023779) (lf 1044949475108126800) (lf 15504023779) (lf 15504023779)) (lf 3547567))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 8486457149184428113996) (lf 4362477585) (lf 4362477585)) (node (lf 112713566560397) (lf 891813891356016662) (lf 112713566560397) (lf 112713566560397)) (lf 128108541542600)) (node (node (lf 1812127763) (lf 1917034) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 5903651732698609958920) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728659) (lf 8781587015776552484896) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 10805829787) (lf 7822257251347178405932) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 8781695088973470040072) (lf 15235326147) (lf 15235326147)) (node (lf 15101305045) (lf 8560262121186212380714) (lf 15101305045) (lf 15101305045)) (lf 3326229)) (node (node (lf 15436529831) (lf 105565599039546) (lf 15436529831) (lf 15436529831)) (node (lf 44535120437257) (lf 720658405899026452) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304034852) (lf 7969903271426765963326) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375437))) (node (node (node (lf 112710479126669) (lf 128654404042796) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 8486511196778003169364) (lf 12282388627) (lf 12282388627)) (node (lf 1695823) (lf 7969930271034297679894) (lf 1695823) (lf 1695823)) (lf 129207851638955)) (node (node (lf 100066162565266) (lf 7084387479601361141788) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356244527) (lf 8191093033839028895752) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376022087) (lf 8560081973902582349860) (lf 6376022087) (lf 6376022087)) (lf 1153058410315055288)) (node (node (lf 10625756967207516209168) (lf 112161729380396) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926681115941660810297348) (lf 1044912086343385100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 7969885249331675054128) (lf 53332690018337) (lf 53332690018337)) (lf 3277089)) (node (node (lf 10994736874783114616866) (lf 126456320278586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 119310502125705) (lf 1044919782924828692) (lf 119310502125705) (lf 119310502125705)) (node (lf 61029942616103) (lf 7969930297422576746566) (lf 61029942616103) (lf 61029942616103)) (lf 3277145))) (node (node (node (lf 1216014783430770704) (lf 1523770) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015777091735) (lf 128658162139236) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966972619) (lf 1044936278955327514) (lf 14966972619) (lf 14966972619)) (lf 15906676941)) (node (node (lf 12550660251) (lf 7822320292945868685340) (lf 12550660251) (lf 12550660251)) (node (lf 105565935550622) (lf 8560081958509419560968) (lf 105565935550622) (lf 105565935550622)) (node (lf 12691900407449987481672) (lf 7305703377987562766374) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 17249018049)) (node (node (lf 2885984291) (lf 7379535399074901999670) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 7010483400919983849484) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 936856486981271620) (lf 123709890896033) (lf 123709890896033)) (lf 3309873)) (node (node (lf 33538124898317) (lf 116561118134336) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 891809487940616212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 135805324288167) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p33663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef63ca87bc8e9b206c3a64fa9816e03727d3c01707153e960a58f8c9f470f7c3084fa1815a09227cfc141010d3e760c281aa9f3700d40214f998066011a398c2e1131501fe398807e808b0e940224f978062390a7cac0331c8539960198e649f270f840234f9181623e3e23b80869f1b02c47b24f8b8022010a7c4c8d705ca237a7c3c0a9010d3e0e7c180de9f0b03847c1c00f1c853e06022800f01c1013601a804c9dc300c47704f7f819a1cf63fe873c9efb18041cf47458612055a397c07f03721cbc13787449ef709c475e4f4f9e9e0e427aac27101b91cae03f872b10363d527bcc7a90e293dde7668f589eeb02940384f73883e12a2788cf1102b93dc619a8f449edf1ad47094e1f8a6a387a7b6c7ab0f6f20743db4f6b815a05c27b4c03900d93d9e05680869ecb11e40434f63877e12327b0c03700e53d7e041824c9ebb02c40434f5b803e015a7acc461066a3d5e1d983909eab1f1c2474f538142021a7a8c58309593d3e00280409e9b0e9402047358e6a01fa7a5c0bf01d53d2601c806a9e8f02041244f458c9e1022796cf2d07213d0e13781b89e8315847174f3f8e321f2a79ec36b0bad1d1640587449e771cac03f4f3985063a4a403c823100e1a9279bc01f00a53cd61e8839a9e670ce41cd4f318bb61a72797c025078a0102796c5db03753cae2b084929e53020412647778fc21dda793c14f01c11e9640587a48f671e543d94ed39da601fa758c2b100fe3ac40754e2f80fe124c717872a9e4b008404981071e470104790c73901993aee0c28eba9e3f022c02980411e3b1c643914f1b817e037278cc2b103b91b1e35a86c69e2f0b5411e830e9e2b0b3c170830a9e2707cc10f478d90461e32788cebf0eb93c3e3fe87749e1b052417e4f0b815a0932784c7d10f2a1ca2783c7770fc21c9a76dc0a304223b6a782c7d30f351c3638687d09e0706641354f018d8e3bfe375880f104620823b5c8030ed53bf60a780e48e1f1c3c3ea44af895e15a2408c3d909511f4e40988108e671ccc03f478b90461f4a389c30b0e261e2a77dc16b06553be62a686fa9def05241804ef58c3e386a779c25105d60ada778c47b0d311ce639c881d0e2d3bbe24386989ddb11ec0434ed1813e3b42775c0830d313a760a68e9c9dd3021434c47718626029c0b747678e621d9c03f868d03691cb60ef807f0e5a1dc23b7c81b0edd398e0198e629dcf06042f381b48ecb202c3b24ee5829a09fc0724ee38eba1c6640587189dc3027c0214edf905e1e2a76ec08506011c8640e87209c3f1a943758e1f100920b637d86eb1c3e20b276dc03700d51d8e3b18ed9903a1dc276bc16b06593b56095810900fe0154769c72b10361c7a768c03100d53b3e01881249d9b1ecc386c07f0e1a1cd2765c72f00fd3b2603f83910e5e1eb640587ac8ed31da43f087b09d8f22f4762c689117d1d163a280dc9d8700cc71f4ec188ea021a75ecebd00fd3afe40587449d7b1cc43a380dc8eff01fc39982410e171c2c3bf474190361d0274bc07f1d2e1c5275dc27d03713ae63fe87529d6f06340f94eb5826603723a7c81d0e9d3ace0c381f28f53206c3d44eb18e9e1cb640e872c9d5f1cb403f4ead862e0bf2755c75902b13aa63a0881b0e293a9e0ab80cd1d4b1d6c751c81d0e713a8601980429d3f1c2c3b447fb90461fea74ec27f01bd3a6e05182489d330fac0244e9790361caa74ac08106013a4e0c281b89d2306140dd4e8f8df2383c3624e29806a38a2746c08505f91e261b78545099d1c4638887889d17063c0c886b29d1318dc36d470f8e1e205a743c05f08b939fe73f880c9cef39dc3c54e8584a609a2741c6bd05461b7a740c6bd0dfe0a9436f47979c9e006a389c7130f2d39fe389882d0df539f60c3803703551e0641787809cf714ec3794e79818e1aca73bc82f101939d60b585928faf20bc3eb4e73832a07ba738c5030dfa1b6a3f1c67b0a76105422944af9022204c3f144a5894a020c2574e6f85ca09ca736c6b909da12cc2634e6b801e005c1c24e69859a399e0c381ee9ccb02a40214e6387ea0122730ce61165e0ec45934e619cb62ccc1da8b249cbf1bf4322479190361e4272ec083010a05c272dc3c7075e2caa72cc0a700891d1e3fe87469caf0e7472ac5f30bfa1aca729c25504cd394637587ed10262092727c18903161aca726c47d0735392e053814102dd30be24380869847150422c4bc7985e2f1c26e8c228dc71bfc3714e498d761b82723c46109213916053814102e1390e05380429c83029c1f5804482f3150422e417382f202040b94e3f87e6011a71ec6830de538ee23c84ac9c73191431f86bb0d6538de05480469c6b0fb40234e33815a38c618e824c9c5f206c3e345878b0e15fc37945758aea15b43794e2d86720e72715c47707b60e72714c0ab07ce0112713c47707b60e6a712c6eb0616208441187989c4706a40d0801a9c4315243794e1f905e207a70ec18d03d9386e35a86c70b72386640787eb90461faa3bec6eb0efa200c4134e178d0638562a086f28937126c25180869c271b1c708c6f91c1f2034706c82f1059382e35686a90372185a704c4f309de298a364c6b50d91381e16782d711d538164ff82d512cd380e16b82d912a9380647d82d511a537fe25c84bb003537f612882dd1bf70b3c15a41d583660752362c6b50d89) (ReplayFast.packedGroup 6 0xefc62a4f0780a63c1c0ee4f4b82663d2a884c7e510493f760168fdca20f19ec33147398786131439c8040a20b02dc05f8b428e731ce40675103889a12aa880c339007211440378681071543fe01d801aa1fb16a487dc6bf0d6543e6111817f03ee077a87bc4710bba0e4287ac0830376004402350f3828e0304073438d88fa0e32878c2c303d943be32a82db03b20b1a876c21521d7028c03750e985e6096c16350e79cfe1b22872c54900d2049a80bd0170659438e70686f6a02f405c2c950e191c60b5c4db50df8b2e16e241ac7e51069437637f86f2a1b714fc84450d98a7e133a86bc4b70f11435625b84cea1a7140c86342b9859e0ae21c6c34107390e0e1c1801307194346052806ea19f00e421f90cd86760e12865c6af0bad432637e86f2a18f14e425b84d09fb303f47ec50c58f161fac2db869f098d430e25b84d485730b8415c50c1834a09aa85fc25504d542de29d85a1082a147c85b8660a17b15342798568a1770dd426b50b98e02162285bc6870a961bda85ac6ad0ba6174401d833d070942ce0f482cca163152c29050af8b421982856c70102d60ca2855c53b082a147a854c53d01fa1482853c5a5003542963ea90a3902e1b22850c80f0d913f1629d8fc4a13f16942d1801aa13b12dc28f509b9e0a0c3284cc16902c6021a84bc66b0de53bfe77f86c4a12b07a4163509383d2424612a82c6a11f054c195508d8fa61b22845c5990cad422638086f2a10f0b0c77b508588da1ed2841c53b0a493cd619c8f34a10305140578f64a0ff009c046907d1007200c3a0871ea0fb043c029507b844e0c2417850798b4e198283bc22706121ccc3c982f09ef3150c0934d5f804a0eb41c88f790081356683b8d5f0786356283bc3ad076e356a83ac03100d941ce06080dea0e3051c06081028b231774348458b8b221bbc2c5506f80a640240ac506d818e09540814e35815200d471a4f5582723d52835c5cd070e0e2c1f4853909a141a60d5825704d1419e19c8ff6a00319e480050658206032428f5063828605da830c3f10095417e0a680e0a0bb05442ac505b816209227e0c5af1f81416623c85588c07180c30486b2a0af16c43594345868a0d0c3594eb1845a3ac282ac58702e5414e1889042a0a30cfc1c2504f823a0934826c3230de5412e1eb83a09fa308547e85049863e1bca7d4c0311db608447d45047815a0c5c122504584a6099a821c0b10499410618b824ca07f120c1d1503d87a60e7281dc4650f6940e60a68086a06f15dc0bb5035803e0efc214804120673c7402a5031829e039a817c67b0ccd40b674e902b801e010a814c5a10ba1409e0a6831104fe0be23b9c7731d7e3c6a812c3171e15408e1178ecaa0431bcc18c824aa03f1514379501d856204d4075501b85fa0bfc12d82cca0331abc134501782a23e3280ac151185d404e34d86990b4e199a808c5650919403e33e821ea01b0534776500b82b20154804c7210eb5401e19f8388a00b121c34d500389060e82800c5a10ccd3ffe39d87229ffb169c30b4ffb9e7e12327fccee302b13fde241839a9c071c6439d8e0300813fd621480549c7f02ac71f4ff38a8a13427f8c47707353fbe2b281589fdb0f4c1cd4feb84ca1aca14ec0a105393fa62e686d90c893f9e04082fc9fcb085c3794fe386720e127f0c019070d3f7e72781aa9d571ed47554fdd898a033a7edc33907453f6612a82cc9c5b12147164fd7812a0f244144fd58bc23f4e19883909fa311340374fcf8cfa086a7e6c79d0dd53ea6037854902413dde19c83d307113d8e3e3848c9eaf19ec37946a58fb21a9279dc14d01c93cae0298f258e461cec0664ed586720e1a730c0a5089201ba72dc77703bd380e27680ce9c0302bc0b8433f867e0cf4359482f806e085c228806e905704dc3da482988ce123a413c0af094d0a762568fbd09510a5614a86ab05391da63b483908ecf08cc3b34823811a3b52410c4691eed207604b8f6290371194795481381723c92405c61d1cc1200e0968fa89003118c7ab47ff8792396a2ddc6b70b7516f635b85bc89931ae426444c78d72131a3fece031c0116fe35b85be8b6f1adc2db45b98d6e16e23fac8130fe91e1640987848fdb204c3f647e7904620823e0c8230f811dee411877a801b202c00647dd90161f7239dc80b0e751ed640d8f3a8e0b206c382479f90361ed23cec79f0f391e3e3cf878e8edb1e7c3b647e58fce1f923ecc7e70fb11f563f387d48f8b1f9c3e247f790061fda3e1c8030f851c2641787088ff320bc3fc47958f2a20023e8c7950fa11e9e3ca87a68fc31f843ff47df8ffa1f7a3afc7fd0ebd1c1e40e87068f4720743d146eb90561baa412c8290dd5208641086ea903f207c3754809904e1baa402c8250dd51a9640486a48e132014352400d8e120032383c70700191c16382800c9f970ac409a822d05e13f2605f8eb49f8704ac7e1477182861dc2726c3411c9938de0198e369d8702ac7614e41806a39027e3c75d02ad3f1633f86f29f8702e408380ea9f8316b400d4fbf8e061bca7dec44d0b0d3eee3808e1481bf050406f4fb98d06086a7c1c1411f053ede3808e169f6b1a0c2294f1b826a09c478d4fb38afa16143794fb1828a15cc0b84241844e09027d7c57302e53eb6078875303c53c3e33e821c8ea73c3c3a94fab815e12a23c9c7e10f25)) (q (ReplayFast.packedGroup 6 0x5ac8bf52638a02498625b90d8a4bf188c0cd867521bd497626280d0a4b709ec0de5259830a06f292bc6af0c2d49562d086790ba5494e12a82c8a30b120432e8696a1c306048c24d3ba1c20b3c16988f098ef365c6d6864f1a7516f61ab85bc970f2e1c53f867314ad2e1e337866d14a12dde5bb8b8718ed494629f84d0a49f22e445083571155493635f839ea4970ecc85151198d7e167c308480ba232202a8f4c0a90499478616682071cd11ffe88c8b330ffe2ce288cd1e923c128c651891191455492604f8c2ea30700c41f99182a48f0fc48ce5075813e41d2922c1870355490e25b8520a4831acc19f923f8b56006a91ec3391fe148ee1998421080548e61668300a46f17e48c95235831a07ba369c5cd007606ac322820f0da6482c3798445094948ce2fd81bea46300bc1de85b506b93a760608e9ca45f19ec2d684130cc10a4e149828d1d161acc1a4801aa45b053417f522b83d2086a717c227013a38ba914c171211205ba8d5c0a92355489e025804901064896009839aa44719cc70d52218a92049a902c10f2409487e2e6921d84a609aa90dc54509a9486608d806ca42f1bdc90ace0f0d9147f601391fc95c32bcc57f81c115c1484e2b78558a28b07743bb9144a4230c4417f4b77821e041c5bb520f8cfe3882906c4350951482e2c0857b0de5482621a9207a18e0e12902c20100a5428e85183bf078a378a851cdcf0796374a3ecc53b08b1139627287d9214548060879200a40706043835201811a01528ffc73b0ea147f6087900a9707009c0468b82a3f7174435684d4a3bb0ec48ee51f98402015a8fbc59f0ba147d60e38b4c8e1b1c3424851f3a3e62c141e18d7ca3e70edc1d48b02a3e3071c6a551ef876a0f0458e51eda3da37441e68dd2a3db0f0c1e28de6a3d70eb41dc83b71bb147a61db83b3077237c28f3ce7f0d8d479659583a91645478e096815ca1c71b14871880ca3c347841e483cb1bcd47866ef83cd1bc5477e2b784ac8e131b14384880c8e1f1c3c36251dd87562c7a8edc5990cda16e28ecc59f0ba5475e32286430b3e175a8eacd250c33070c67646158c321a9c30a4fff876e363a639c3ad1afd2e0e0878ffe96e72dcc639810d17052dce087810716e5474e20a8660a3a31a0c034845c9edb3db420151cf85c21bea284c4cb0a1147362a384d4954b0cd42014a958a721bca549ca93154a2a440848aa295272a4c54a810d157d2a4e087810715253ffe02a8fff019d472e8e38b04a39314ac2b44b678cea2d9a8e3c3b3077e35f28e2c3b307622cf28e1c6810de5470625984c69abf0cc46af51bf8382070c57e51bd8f460d6a6c6cd8d0bce36aa8ddc2e50df60c2c41bc79d106d46e629e80fd02412b1e56281c9158d46de0e581d3190d46d61038244999714f43794aa9980e2aa40e58bf495b7332c0e58adaa3672ccc69381c319dd33660e381c319b146c68658266a35f070c59951ad8b3e185a8d5c3f5009546a602180110371469e32e865f0c2141ee097907aa34b1ab43588196a34707cc12d82c8a343051c070519f8a7a049a8cec03123053a6601a8e98a337004c00c8dff09a546662308421232f100c1ad91958f4a1ee28c9c485073946463008e90a31f326c0e38c8ea31b02140418176a3171a4c2d386108d3b020c34e4f078172043407647559d1606e2001c2b103f6000c0758001000e3c1a001c7551d721ddc3928f190006014a783c2231e0d462609d8732a30f0d243595185845606d28c1c09f008d1de60ef87790f2a1a428c0c3550b6f16642db517f8a86163a77dc6ed1df545f620a845aa2cb167c8b250cd8ba6174401d90cca2f7096413551798d0601a410e517786ce0de400d4fa7801e3e9a8bac67505aa066c11e8204a22b0b9488a5173807201ca8b8cae71a0e0eb4684516f8d1217aa8b6c6bb22d71bfc36e4c3b987633ec1388d40a2d334ec5d681fb1a99459e2a087011ead459631a85d098a7174c357826696cf066c2df4b6398a62d9c2108b6298a7108c2138c52a21344242b451638d6209a28b0c7d5098d457e2a48458a2bb1a1c37c515b901e1b125f2c68117c9133e28084cea2b31bc410e515789de42328aac7e10e65454e5f08109168d384e35a82eb1c252e860fe81f717414546358826a97172e2c0fd8cdaa29f16642dc508da11a20125dfcbbd168204245df514d8de2048a63ec5f10d6531be0cd90de97cb069410f4b7f8d5e09aa5b7cb6f18fa2f940868b7e96df2dbc637427584ea1b24388c7111031452e0c087049e3b007c0208f1d1eb52dd6087810716e93bfe35a8efe96df2f4c0878b6e98fb041c0848b50970f04345c34c0f981e31f40868baaa29306340dd4ea99e5e3aa406e5147807201ba418c7e710621be20cac193032a1aca8a2c2230e65450e2ac8081095545062b98558a27f02c4255503d867240f289ec0ad063a091289dc46b0f6944e60e98d12a26f08c409e8ecaa26b0a2c073513381460824037513182920b0c081512f815a44b60a18086a25702b4894c145010d449e6c083bf1b35449624283a0a24711dc2545121840e447e0c381eca23b050c17c511b8c5628d288cc6250c3e28ba88bce190d8d445616a830c8b7b16642de51138076401a888c42308422d4a887c1c716912fe60e38bf8a21b02bc0508b58a217007c21180549e0f07ec7834c558792) (q (ReplayFast.packedGroup 6 0x263617282e113194e2e3c28832a193150c864538984be0a5a9c3c1450ab14e168f68cfb03962bda9c1c53d0a3d4e06128937f836639ba93bc05d024549a625f8520a3db07240e98ae6a03707a48f680fd0a7a49a4165815120351bde93b86f6a6fb150c84451ed83d2069412a909104ce0c448f64885910a13b4441537b806e01ba9bcc2f7010d4dde24e937589de13d4511537389de215a4f4c4f513d14dc621c86f2a6df22b42768898a5470ff49518042a6db03f4292536b81020bfa9b4c339073d194e2cc86528c43188454253679a52359c0e38b38a6cb09549a053638d7e184a9b0c19926b94d7e7848490a6bb0aa4133535b854e0ca2744c7b70f91128635d86fd0a0e3a2224cc4a10932021a925c6b524954d6635684b925c148fe2d4923ea6af4b4c00d535581fa0b229a9c36909a94d4601d8387269f00640d5514f8cda066c8a752bd8b3219b495e534d81361caa9a5d2ad0b71485690a8ef8a6230b549884e198cda38629a4c03b1fbd4d1e0cc90bea57b18b495e534384aa03f49a153459e1212329a1ce6904d545161119144a29f18b470c45bd8d6e16f270cc6c51c32453a9a0c2a904d14cfe1548e52a67b0d5c1aa8a1ca6770d5c1aa8a18a6730b94185533784c64b42183cef9060e15a299ac2d510c13f3616a8fcd222929fe53f86710cda25c2999c5990ca94be605381268bd706cc2f5449f892e127a2dec5bd10091fbe07e92f889ef13dc3f75331868a0e8a728c6b71ca14cbe2788890a65b13b44494e119c221b22995c0c501c54ca60578177264f0214255532583b24242991c7991e2d4c8612a82a704d14c7e1518e84a63b06a4135531b8072049298cd1770ba14c5e17f82c8a62b0de42ea53138a622932988c23d23754c3e0c286169cdb11fc20e470f8e1e39b2986c4890a96159a985c59f0ba94c260908125014201ba983c01100320e1287dc59f21f54c1611e830aa60311e420684529bef11fc2ac4a27944e13ac279930094cb37c466085611bed28a697882c6944f29945138a2894cb299427a8a1ea6070e6c30a4a2989da28a28f8cd0f23e22c22980c4f114494bfe25d8e22a5fb151c26a92fb8d6212e425d8e2304d54be697782c925ef050c09052f5a5e20b22979c4f511254bc6130826300354bbe0908125014205da739c2c71ce61aca976c33b08394b6e96d92eb8cde19c44af50ef8b3a1a2487786f8a5d31bb436d46e18c661b82973c67112714b960b3832aa5c719c44b752e18c2e184c96fc48507354a4633f9290a1c7153427990e2a5bb3b441fc52db94ae19dc4bb52d98a5e14b44864a7f94fe19d44bb52d78a8a0dec26a52d585ca3be2969c6bf0b561aca967c6ad0d524b3a968c1ef05994b3e0db861aa59b0f1c1e083b51b9d12be25786c8a11b0d3426a4a4f8d6a4232492ca4f122214b44924a4f8a6a14bc52752cba59614b42978908a597291c29a891ea59314e425b92c780761352962c25b0d7a1aca961c66d222e16da8bec6750fcd1fbe1aa87ef0b6d45861aa917d0fdf45843f74e878a923a1a960c03b07114afe34486f6a18b0d5c86252bd8336386a95dcb552573138c5ae52b783822d2295ac54d0ded3bd62cb8ef4a50f16743449286a14f17642e9837f214d49ae35f829a906b153441a518789f61b22539c53d24d528ee1a391868fdb167434486528b7b1fb42de491384b60bcc16449078ac229ca101c77d04051f1602888250f8a10c2482c907147624142968912947714bc29a8a3a920f14c42958533120d291601b806c923b247429a8a4493df27bc29a88f0a5670b9418652b1846e086a957c4750b114ab670c86c48b6343148ad4349869216c2955c4bf02021482954c25b21f94a9e1a0847d08394a966e18dbb074e36ca951c3f7006a0ff2728c5990cda39442dc52a1868e032400d529f89ea225294ec6bb0c354a6e0aa88aea533021417f52978a8a0df426a449f893e021a845c66d21154a5617286f8a5270d2419d85d0a4ef49dc4194a2789f6289a948c37122c94a3e05784aca3ef18cc8fb528d8d76184251ac6891469202e3448a6a8fff202c3ff528b813a1caa944c841224f449c5845287871e17a28e4c54d0ad120d677c883523914a1630d86130c6e0e6a941c6370c254a061b885d6a4ff00ec22e527d893e49ee1b9845ca4f30dfc0d385d6a4ef1f4c3635275827e021a92ec80f0d8d222e1c7888a82eb04fc0ba524b89e64232001c227000541ae01d906aa0df023483750b78cf642da758c1351d613ea60518fa8a40b00b492e51fd813248128dbc08d23f94666053804aa31f0ccc8cc4ba1a36e463a5c5cba1171548ae0498158a28711e48a1459188e21642410c097104116f633685bca3f3122492551ed8cfa48aa014c02923f147761dc91dca3d747ac8f65181826e03c28bec66d2301446e29d917ca2070294881461f8c3e446a7fac0911fe945060a29140a0fb009c83e5035812240d278cc22d1e31206e04d881a9e8b11b47a24f7188d23dc2773c22f1dcd3c7e00f8f1e899f14fc267526d8a7a49b292dc18f24b548ee230923aa403009c90051d18a924742939c14101c1468606091a0a4e30b9437d526f82a20bfa7e8c0a51fa140b6054902c9f2702a47c94f5b81163d6a857c679215d39ce32d8e72a4db03f4291526b81fa49a629086b10599499e2418f34a4cb) (ReplayFast.packedGroup 6 0x23408792012012057a5cbc1c7172d2f160118040978706fc0dd82851d152f0605f80ec977f1f442484bbd82920b0c8324aaf8eba1cec0694aab98560ecc61244998932013c9f2884a95471f442494aa1825a502a2e0c18d0bf606ea24cc1530e0204240879097177e0e9491e8aa1093251dc5ed83b717ad12665509097177e0e9491e908f0212043c380853f099615bc5518bd717ba0ee45ef849909c62ef224cc14d1e76038413f828f05160a440078017276e12642e083869547043c8d083a5247a2a8c5558aaf0772074c605831117fd2aae28f843508ea0ceca3a906b15552abe61984e318492aae55584e317fe07345f84aab980a07345f94aa3874a2f141dc8bc90a3e10d423a833b28ea41ac5e181cd17812a8684b8bbf074a48f40a994630212043c3808aab1546468455094770ade138c55754778a7e51daa3dc19503d951e63618644a8ef163428c84d0a11f2efc1d2909702a61c0429f94770b1a132c847947508ea147a847c701211d51de38081530a7e425c5df83a508f20caca3ac6f3088e02c42545473879e48f2a38c33508d20e42a36c01f00812efe380853f0de62efc928850109d251b43358115022e293aa37c081010a12a25dfc153011a518c0878109009e1c04181853f0ab6132c25d858d0a322a8c00f80410e361d7c8f1815d177e04a4070546da12e043c08481530e0214fc51c85031d0216342688efd067a14647f88bd7177a13745ed52ed88ea4bb2a35c4010a3d425e0a987010a7e164c2819097118151960079464a8d3005c007867b0cf20e1a15bc251056d425e0a987010a7e164c2748115022e425c52754678296040aa31c1530e0214fc01a94630156164c2808048976b119c2388bb4a8cb005c1c34f11825a3c4406e546382a61c0429f80351c52011c1f58592a0c302ac83054618d021742a2fc67d2191517637e85929fdf026c7f7545b8b3e18cc2e95459831a06e2977d2ef02820482a2bc0a702ed515623e83410745514e7af869aa0230ebc808545188e6119c2b3541d8cf25072a27c41521054abe2aa92af0a3d5136380913ea8971184247521589e64852959c2d72565512642c944789f2215aa22c41b0a3d510e1508e84a8830b4c3f3543f8d6a0b4c29a8f00a87b0a84822543b80764f3aa1cc6fd0a0e1b6a9ffc4ef27fe1b22a1bc5e70bbe363aa1ac13f020550ce3418246a86302742474ead82863ab2a17ce8b037950b6300903ca46310849185331a4b60e8c9988019050a06f2a15c3cf20cd50a605c812b01d9509e2af813124551ce6010873886370c6c379542586620ea4a11c4c506b5200e4019200a8430fc4055856f2755507e32e8698a83b168433152438a72490aa0dcd0f04e235d2a0cc6ab0591505e61e84e31add505629687e6896b02dc25a84e6a82735ec2f38d6e8fdf14f43f754118cba1072a07c25104e550363439216a817024c0ab8ee3008150261d68dd6a80f14ac27c84aea80b2b9c2f38b04a807094416e8272a803096c84a53ff901e1e2c8e053fd86ea41da9fdc37522c94db630681baa3fb009c8fe46538cda194a999c53d26d949e63369332a4cb1c0493252698d0649e22dbc66d0b6d49260a892488053023c014511b8cf6446a83ec08d20f9435629e9268833f1a040cf50778a724352369c3e50da5098613082c6a09f04bc83b4457814a413a22ac4570de211529fcc3bf004a01023cbc0330f2d45f635b917ca7ef1adc3f353f5833216fa84dd09b0d8d4fce0aa852f0ad139fe73f86c4a7e3198c70e861aa78347ac59093c116714fbe35486ab01954fb604f806ea7d7168c1b685d08007023c00153e98d5e1a9c14c53e78c161aca9f2c16b1ef14f8e35f8616a75b0e049d6524b8a5a492a0cfc5a5033e174a87ecd0503862c02699c01b01f24bd2698ccf11672070c6944cd783524eea66ad25302864c5a5cec25321f90ae60ed82b897370a1c35949e989de27a25c6c36d097213525c5cb8b1a622e6c1008cd483fb054416441f783ee34cc5d281fd19b907de5c681f704022e725c6cb8d03f6335a9f0c2e505c224ba2b5c52b0ad54f7e0568176a7bb1aa497053db9c9a1852934c0fb24d14f6601a8048a7af00ec2e8424b9fce092a9eac08304893fd60158ff4a7a7061c0f853d184aa09a2189c31324a54f3e19d801aa79b347c59081c71ab54f2e32781dea60b0b5498253c98926033475187c881e703cc090814101954f1e16782e106194f161678ef2a7870b4477953c187562c9a9dfc53d277d368e6ba8da30dea369a9dfc4bf01f64efc7368524a77f14f429080fb00354ef607b8520a7774ebc134499d8d7e4e84359498d931a26724bfc2e112fd4ee60108040a7230ce49d74cd9a7222b5c66c8cc8a5e713cc97953b785364ed606286b29bd337a48e28df2a7670ec41e58b04a7632dfc2e953af84ae096400d53ad86da4e8a9d0c25d2759398601c8e60a7234e849c853ad84be006a9d5c479094d4ea66aa8b19038e34629d3c52d274d26764e082eb13394e9e245856aa74b152c9c153a3a2f609ac12b801aa74307340e08ae6a73f2c346a681c71a254e762a3939b9bfe13429ccc54b0ded4e5e136826b04a60aa29cac1a50441457e034915ea7271ac414b4ca39aea352c1848ca29bf70b846fd532f89d64cba9c8ccfb19b22bda9c7c6c10d654e364db82eb1325)))) (q (q (ReplayFast.packedGroup 6 0x3abc9cf8b42a9bb119c5b054db831a06148f48218a9b32d1ca6bc1cf1699535604180a9169a53541f094d2a9ab00641ce860129a7073c5af54d183822d1aa67cb5907e6012aa66cf0b29970c745a74f85a9962d040a08f84a997029c26e84e316b62d7472083f50ae63ec428585472185528e5a780a71c614bb601a8e42a28b02742495073825e04e409a8b4516822d0c1419072a05b0a0c5a74779845e1de2761c27d169d3a7619a833316aa2d4c404c3d5009907e60e481c1038e2d7c5a38a9103f23b0c5ac41f98bce11c404e859116be071c5488e631f2a2d6c5a294bd075e1f2c3d68391066a07e426c8b57086310c45ae47cf886a4bb23e1c691083e191c20e47bf8fc21f3a3cace9d169d1cae5a280b3025e40545a844318256146c5a141f9866a2d5c1988b53065e16445af8229013a118c39a87330e561f443ca8777083e124c0fc86910bb6179c5a4843116ba145c8358b4721f2195e8a48b4a88630274249855d10362d6c5a28e41066f2a4474881cd168d07e6296833506620cdc005809d08c62a2433784310f7e1f0c3fc88090cae07e43bf82cf22891646114809d08c60ec40e981c9039e2a445a78b49168e3e5475d8b4516a204bc81690f7065e0cd439a8e2f0e562d5c3ca8561083e16445ae86471cd940b60e78b4703a62a445a78f95168a07245a48ebb16a204bc04e822908c63b327c1c30916a13b9e09480e48ed31da45af8bb5838a39945a34769a9660e9471a8b5307c20fcc5aa8bb50bce0cc43b48e3516a602a411985e71dce11c4198826f1f062d145a7902d16a2012c1d283f30722528c5ac54c98dea2d7263ec5f718f9531e1e99236909b01740934845908a2c841d98dd4908b0e9c1d68b2e9087210c42284f910994f8642d8677113d280e339885493fb280c27c89fc9333074c0e68cf0930f261c4cb82eb1375261e17282e1130d26264cc82e505c226224dcd3e112620bac49d4995932a0bac4dc54c58126055aa61d44910c54ef629e93bca3c715242294c27a3c6309c2138b58a3c710a42108b569ad310846b442e3813615941e384930f961f1c3e68ebf0f6a1d7c7e482e323c5530619890f6a97f12149b6860d00320e8aa5ec4630aca0ebc24954bb80260e72a5cc0b71d794eae2338b96a73f3b6478c517580760e2a78ec08b1e39338e2478bf58f921edc2024bd784de3b9a5d0c42128952e5e04b83c9171f124c79f804095cb3c242474ae3a2923a4410f4ad79532338c68981c316192a6654c81cb038a2b5a54cccc903a22b9a54bcae315ca2a640e48a9695cb072c0e98b8e95c72e9c5cb8a9e95c34e149cf48658e622192563cba1158e2b42225c0a508964eaa562c1c503962b8a561cc8103962b0a554c1d1038a2b124c2c2e105ca2612553caa9154e2ac40e38bfa95ab031c0814aa797ea07245534ad395c22b945eb8ad315c22b945eb8ad4944316d4510497f85ca25fa572cae1039e07440e28ae495a707245694117822e45d2a5bc3b3074e2c8aa5ac3bd1bbd52ce054804aa96343341c14de1802200641c44b3196620ee46f04e778a6614d451f44c9896613bc2644bdb8d9239dc6fe4b7796ee2f6a85dc53f0a0242eaa57c50124a1454e1168ebc97eb072c0e98bf4a14714dc3794cc78d063882635c6ab0d5e18425f0c61d0772428a5e6d15317992de65bc8c6b021a2f825ebc1cb03a607446634b7b821a2dea5b9cb7317ad495e3559256a95b2d1c2da8b52a9571564a54c5370a493db619a84690756109c7b68390a94f04240ac54a58f5a0e42a51c7b317e5429e33f90a6a9431aac133549f8cfe1742a4ec66f0a6a1f9a841c017097a420ca33d4670a3d526e95685b6a93314bc2958914a92f4bd40f28a28a5eb006c08092f491cb14b429a88e4a92b028c036549385b214bc3f3549186ae16daa47c0fd1225523621d80a508ea12a2a45c16b0b195216390920087f70fec1fe9485291311247b45487812e4fe2a42c0a5013e0ff2a12c02d2849520e35f829e8577076c15d54818cfa51fe2d38662a8fb07a40f581aaa5274a4c20e52b1827e3daa16ec2cf05ba37f418581d9256151de1678e24a8eb06e40c78266a8c7066c8ed540f852e0a6c0a693b701c13a2e359861b1d16503a7f0c0111fc1503e14481b8a7db095c13353938d0206948ec526d8d02174a6adc3bf1ab5465620a926c8e230bac3138cd10e221b1a88ac3510a6219cc31585b099bf121c23f907883fb052c0fe4cd18366503a570cae119a2071c0e18cde99a333440e68d02956b04cc0958ab4a12f15840ad4ffd821e009c04680530cee4802557c4c1021e156c0138aaf0ab6043c013808d01a61cec3ae815902623ff4847d0e7201313a48634ffd821e434c4264aaf811a04bc55781589ad30ccc202919506b931c601893ec986700dc8684c258c7a2f746b44c0b85d6094415a4c058cfe17625b6c10f020e2db24dec6a9272526664de82eb13312fce097809b0e692fc623b83a08e2737f416e871297db151426b4837a52a20dc88a4be98b1202bc2c64b818d7214cc3f34b7196e204340838b8096e32dc40878c7097af2f5c5aa4bcf979e2d225f3c6991ffa1a6a5f1cff117bf004c0234bdb96b62f6c0848bec97ab2f540848be697af2fa40848bd6979f2f3c0848be297bb2f74313862d14f92f76540862315092f263178a8082bf) (ReplayFast.packedGroup 6 0x2d5a3a4d23916be0b8c5a48129010a020411887491682053c0a08b5d168a024ca868b4d2a6254ec3ac94eeaa7704a489d87b516ae11cc2378b6116aa0f64a9cc341246d54c61819042aa1b0b8c88754ef82ba156c2af84ad07de2d6a3a4c2e31692021404087491e362d0c0a581c716ba070c5a684db09c62d1c82d8b5b16aa084c1eb8767a41612b23a4c2e3169209c409480850e921d1c74f81c3038e2d1c5a68b4f20b638cc1038b451696024c0c090e10ece176c34d8b60a99f081c82d523985c6072c5a44713859e1c4a0cac19503e5489604c809523532d147c28a909f1718040dd4707810a020418fc3df244a011a171c081063e46a4a77870705c60c7a383c1b900220204021831e85c71c1c04082e30bf618045b08b55010209bc7c28b45299e026ca9c8b5102a24ae2171c1b701aa2d7c1718b4d039e3a845a3470781023e2a34bc47116c10c7e0948a910e0e3a448a481bf168e1a5c5a5826f039a53cc5b0822f169a2d045a7953d04fa410c18f8b59168a543404b813f2a611c1e3838b5f0bf62d8491c870716be18047188b5d02a20514a9d553d95222d3c0e68b4d063a0c44a9dc31f168938c62718b548e0f2a4404081d103a62d1c5a78b4d1d260a0c13e8b410e0e38c45a24697968e07440e68b5f0d2e2d3291ccb41029a2d440a794c8a01f14fc26a431f8e0e2d7c548809316a204a40428081201e09bc74981b928b206fc5a78b47002200640c8818f1696176c30085ff0bf607343598b5516c22d3423894f51abe1c645a98bc5074a0edc1d98b5b16b2132c8218385063e092470b84aca01f1c1c5af8a9101262d440429239168e07345a68b4f0d2e2d84a9c8b550c024cc234bc085010217ec12486972292403aa9cc129046a11c42718b5d029654c68828ebca4731c1c5af8a9101262d440c291911d222d542fd8b61046a11c491c95388e0f2a4404981290e0e2d840e88b47169e06147498e912a620a1413d826f0c0a2d5435984e316ba052c8828ea916a612fc87f47079522024c5a887072a732d0c0a594c8aa6318347485517840e0922383c7071522545c5aa84712a6248e2a8bca912a2e54c60c29530aa2f02fc3838a912472119c2368b5916ae54c41a08129010a2a44749826f1d522d4c1e7839aa47302fc094872e8e0f2a44117823504522d2c5a88b4d2a623a4c17b912081af06145a38b412a2e138c5ae815102f6176c383923916ae035ca9bcb59016207345a65239836e06340c781510a3648e2383cb471682138c5ae817b0022021c23c847f16b22d5c06b80431521035e19a80231eb220843d580d70e0d545e0c68b4b030a2d1c00c822f16c2545c80a8b5d09c62d543069535890a0e8aa8bc22f16c2088c5a695172a1d54ce0a680e6aa6307445a3552f831a516481682e2aa5b089c11a8b4d16c23bb60588eeca9db11fc5ae42e3815206ec02186bf16823e145a2828f16be004c00e8033006a52b49858b4f04fa2d44a968b5316be2d641de8f85168a026c054804b05c60f7c5aa8463066253b43d587ad0f4653d41ae8b4b083e309c8d38e6d25710b8e5ac8b4516be2d6c1fb85650c1a0e5c4578b61010e162c233814b05c62d0aa96c0a920c22d6c02583db2a5713745aa55298372005407155279d2206fca798b46aa4b02b47cf552388c20ccc2025521805e0cc404d84630f961f443d684dd07222d0426c85db16ba45240a78b4b02fe08bc0068735016a0a3c0734f859f0a2d7c0538b4f1f2a2d1c0e78e31169938ae1ed8bdf1c55547e37a8b50976b2ed45a6551d838a2d1aa8dc1c916993e16a8d8f8516a9546e1f09198aa330c243da87590e661e4c137828320f63f2c5a082ab16863af4a6280b529f10a3e096812f16820a3c5a855178bf62d7c04180812a2e2a447c394d6aa2f17eca8ac1d116bd544e06193b4aa1f02c45ac950d01522a440e18b492a262d54a8781baaa2702b45a280a9152204b40588b5901120ecc2718bc516ba1c543da822f2a2340145b0550f8032020c1d1550d88c2118ca85cb5728aa2d52a84c31124dd3d062328f40aa0f2d6405583d9152254160e98b5e8f7f1efc34854ab82a21974a55550381522d341f08b5f0392073c5a48b4f1d762d1aa80c64703e553fe2ed869aa9fb0ecc1db8b590ade2d6aa7dc2ab29f3041408154f7825e089c3da54f5845a3b2a7aec2251eba2d32909c47b2425389e1a08e26a9e7070ca78cb4f05062d2287fc33f21fd53be5a78283168153b61c885db0bc22d247c5cf8b037553ae04e83a70f962e82a72d4eb29ca2d32a75d4eb16ba02a48d5804316b6003c26e8f27168153ae26c91ab16b55396a72812d02562d04a74d1a1168553962e0846101363abc3db87b50f8e539404d94bd16b5539e041869aa9cb3a6491d8b52a56f400c30092b68b83088c112822916962d242e08b60a9c70e9c5a98035074a0122a70c3910bc22d7aa6dc1cd152141ce0c7818d030a08641639025031a061410c81b7002a41cc5ac8f8d16ba039c9cfc4e3168141ce0c68015168a07d45a581b7055605ec2448463013641cc5b0822f273d41ce0c28b47036e48cc5af9073294707445485073831a061410c8b5908c607d4a518b450136536c10f86ed0de2049c83994df86222d3a9cfc1dd1db23abc09680e7168141ce0c68b4b031e05ec00a8b51058e0ca4839822d0206)) (q (ReplayFast.packedGroup 6 0x120c5ab8b6116ba10145a4818d03222d2c334864f120e0f741f083d316b62a445a991110aba0ccc5fa881c920f06145a3819116be528c5af8b5d09123e141ea83df168a162c2ea94ad120d10162418b5d074a117c1ce8233080a2d7c0e58a911f0a2d147a0c1311e8110161ee83e107a62d6c5488b5322221574199881d0f92070c3db8b47080a061c3278b4aa99f0f647f852d38c7a2f745af52cf84ba4b3c96954bf88ce11c45ac86579f222d52004c139073a534c7be87150e321ea43a080dd0012533c5b094bf16aa118c40094f50bb6195a7bec39d27f22d4c19f8041074a0ecc1e58b551efa2d7aa69c139073a0014000802301ba2d1c3a58ebf1d221ecc2ed880116aa18345b094cf88ce08d476554cd96a204e45a0813529d1480e0d880e083bb1c5c82983d907ca2d445aa8b5304620cc4a678b4b0302480c05a94cf1696414c5a8871b0ebe1c543b781b12086416c719830303ea2d140ee8f19025e0aac5a194f902ad3e0e5aa83a51f06176c2ee85e716be2d241fa8e9116b62d1ca90881a9f072d541988463074a0e443d687cb10350a4e0d8847f1f0e11fc7c18b6116aa2d4c0d88a91299a176c2f38b491d22021c5a3803d229206fc0dd8b4b002a543c28b829316815336231839d1abd3e0e5aa8f8316a54eaea668b449f0706c423f8f871522118c1ce90050bb6357a395c39d0e5652f45aa4b9b84be03145cd472b874a1cac40d8b5c8e572d4c2b28f8307c21cac5488b61004a4eaa7c1c341074a1594274848907fe45142338b6129a6145c5a380332a6a4ebc301472b8aca054c1ce8489090a08dc1f085f9207a2a440598b5327f21c6c3af872b202a3e0c0ae54db873a12245ab8c2708c21232a69d4d307c2536a9e5c485256f06c47c35231836248428fac3f30162012a7fbc1f916992f5e04980408017002c09e813116a22d14a6f8f0a801708bc238800b073a1ccc74f81b109c62d04a938b4917ae0392005c39d0e663a7c39a87b30362176c40084e300162d04072826f036a53c27b8c249049a11fc1528b571eb21eac3db8ff71ee22d2a7fbc1f508fe2d5c7ac87ab1db23fdc1039459031a082c5a38cdf1e260bcc5a894f3046a2d0409c88209fef45240dd8b4b02f63e4e11793ca854b176c7c98b49037e09341248ae30d0218f41528b4e9f27176c2f39510976b02ac02547499fee004c3a48b5f1c7e004c7c98b4d1f0a2d1404c834116ae0ce45a98b59184e11845da8b5b0aca0eec24691a98f9246163db923a976b4adc7318b468e933fdc1a0833916a61d245ac8455184e0ef444747499fee02ac5ef4707836208a47c38b4c85c707140e48b471c6e2d320d8c2e3152206c41d291f485c706c43a48b59176a2d5404283c9077e2d6c79a8b5283631d245ac839d176a2d541718b490362119c232846116c22d745ab814f02a2052c1a08b4116a22d0c138870715223f240e5874716be1c6ca638ffba7f22d4a383c74916b206c42308b57176a2d543838b5b1fd30f7c726470785c62d243a48b59036211945ae815116a2053c5a08271028a2d140a59105073a15948c28f10836306c45a8814d02a22d045ae870709b62d6a383cfe915222ed43838b5483631d245ac839d036246a45a282e3169204a4118807f0ebe3fec5a0814f16ba15840ae918581020c0c184824d16993fee1718b490e922d641ce812904623b2c3b28271036a001c75e4fe985c62d247a791a9168a1d245ac839d176a2d541718b49010a48c45b085f9207a2d4c7f4823104562d445a58151230a2d749fc8c270ac23fea7f4c085176a2d549188b610bf240f45a9874916b20e747f452318e922d641ce8bb516aa0b8c5a48129010a08cc765871927f22d4c7f6c3391fd946a63a48b59073a0b8c5a48129028204fc0a194ef16810e7604b809b235106c62ed8bb516aa1d245ac81b115223e145a2839d07c20f541ef8b5f16a62d6c2b28bb516aa51543a48b5905c62d240948b57184e0ccc24687cb0f921f1c3d287b70f6a48c4202822b044a2d1c3238b4b169a061c10381ee873b2ed45aa808501022f7c1ce41b1a9fe0b8c0d88b48a9ff176c5da8b5505c62d2404294ff16a640f47a754ff8e922d647f4c1291fab3a5c9fc4f4f83962d7a5dac74916b20b8c5a48129010a118c5da8b41029a053c0a08b5116ba2d14118809b1d961eb47ea8a9107663fa426c8b5b1e9e2d84a7f839103960cc45af83e916a53d3e3a48b591faa2a441d982e316922ed45a08141168a026c2318129029a2d441188ecb0e321eb42f38f4e9fd30b8c5a48bb5168205345a8823102521d245ac8141168a026c7ea8a910766118c76587ad2a723fa42f3953b16c13fa61c881c303960cc45a38b4f16be3fa45a9553b810a53fa7eacfd523e954e63a48b59176a2d040a08b45029e2d742b08b5b0b160ebc4494fd58e922d642318bb5168204a41718b4902822d1404d814d16a208c476587ad029e2d747ea84d916b52ed63a48b5908c60b8c5a48129176a2d1404d84e316ba05440a594ef96a244141188f7a9fab0e941fa83eb16be3f545a94bb5828a4ae23a4c2e316921d2454894ef16be2ed4a778b5f05c654c60e48b48aa1b0fcc04280810492410c2568fb728dd48e6237923916a953be3a48a9107e647d6040804a8e930b8c5a4874916a22d3c82991f4a47311cc2358b612a72) (q (ReplayFast.packedGroup 6 0x3e340dc91ab16b2097c4ce8299152237fc36c8f590a1e2d5c1f4829281d72d442f28b5f0bf62d840be807716aa11c400a82b1169603ac15581ed03ea01dc5aa8471008a2d04099824305c21dfa075c07716aa01145a08133016a090c26e8b5b09c62d7439987931d5e1d3c82782f101d62d1418181051f5d0ac603b8b55008a2d0409980b5048613745ad84e316ba1ccc3c98eaf0e9e40741588fcb020a413c1818faf16891796022807701d218742f28605002e003c00a84bf133a06e22f2d3ef18d6184435680ca856711dc5ac41e3818e0324a514077808a2d0403b82b316922d3c1388b5104de06c40f18407a4222d320f1c1e329a50ace0be807683c701dc1378045168200540f18b5104e20abe0dc8b4883c70abc0f181b1072e540c04342af801e01220f1c017074611dc5ac839d008a2d0422f848316ba04ec12187b50e2a005c26d839f16b60f441ef8b5327f22a4203bc07709062d740228b4108be04ec23b8b59073a01ee05a82431d7901de00b839b00f61d1c38d8407152201dc5a481e3169a48941578b59244a4fe40e98b53285a2d7a157c3d9079e2d7c7978b5283c700540d881e3056501de2038a9100f61d1c38d81c7055e2d3403b82b2880f01ec3a587d1074a3e141ed83d507be2d145ac8b5316b61594a6d872b169a0acc9e594dc855f072c5af83d907a63fec5ac407b808a2d04203807b025a0acc5a28b4d1f0a2a44157910e880f01145a080b501b90ace0228b41048602d40d88087011202b45a2812d1d790abe0228b41002a04ec0998b5d1686146406394a30375078ea5f936d16c105f600a8f42808b06c4022808702fa2d448168b49018a030c00b94ef16be078c5aa8e5707c22a440e382ae83c706c4022808702fa2d448168b4903c62d840fc82af969a2d3c13f831126d5078e8168b49008a53bc5af80c5018631f434d404582fa2d448168b4901822d0c0618243016a003c544808308be101c0f18b4b1c3e2d5474e8b61201a121c2408b5916ba2d5c09b833500fe3b2c39a8eb90f5a1ef48c080ed008a102420182af056617943254e9d83f22d345a782cd204d387e8168b49080e078c5a5818108be020c0be8b5101822d0c12180b5090611f42428b5d16ae2d8409b864f0e6a3eb43de82ab1e8a3a7454881c7169e409c5a6464b89be192c70f440782fa2d448168b49073a1dd45ac8b6108ee2d540fc8b4d20a62d3a0f1c17d16a2078c5a7827f1dcd078e22f808302fa2d448168b4901822d0c121807f0e6a3ae43de81e316c2101c23e8b5503f22d34a6f824c808b117c041839110020112203c0c11686090c22f902d169201fc75c87350f7a078c5b08ecb0f5a020c05a800f002a2d5c20381f3055646045ae848308f22d545ac85e7066a3d641c88045808a2a42203cb5708be090c39a87bd0c8e42bc22f8017001e102420383350666107c5aa8b53070e0f541e98f4f1521078e22f80b5002a1214243848116aa2d745ab9181066a47820bec0c11686030c12180b5002a0b6c09a817d0eea468c75c94e908be121424384810e6a2d545ae8b570f7a460419a82b103c61022a74c17d205a2d2406280c329d231f45af94ef836207240e58b4d1f0e2a42a74c69b02f9468e0be877501822d0c09a80c50186090c03f91a308c611845aa8b570c0651528d1c017018603140be80c1168604d4121902d16921dd403f81b108be021c8d18b5d16b23e3405594e1969a534e0e38a90a34711942378b5916aa02c430191932a0e2d323bac1b101120e7424fc08708f62d620bec1b116c205f4044839d010e2d6423c94c883c7191c8978b4a82fb2d840f194c9093e005c81f8b55169e3bf48168b490bce03045a18243026a1ccc74f82db018a030c007801504de0a1c87081b50d662d2c0be81f923462d1c5a685a128fa448224fc47108da542a0f1c1b103c61afc07241e396c203045a1813505b640b45a480c50186090c05a80150d66169c8978b4b03020ac43ba81e30c9e2d5c24f94d300fd127e00b81b108be119c238841d16b22d5424f8ff08eeb02d43ba94d39d7203c2897c2c903e540b6816912ea947181c30786b2a3c3102415595008487005412181b923c22d84121825f294612fc61354a384864f9e00a81baa3c3090c00a81b9046a2d447618242a25f00540dc4f5d8376309e30293e684872d241198b61184e1a645a4822b169608c45a882430586309c1198b611eba2d7425f94aa9ebb2d241158b4b04662d8432e8b570c8e08c45a8824305862d0c1558225169a06c46138f87152244bc5a2807d016a005c8c087510eae1c643de8409000a0cd45aa92df074a2f5a121cb49044a2d340d88c2704622d44043822b169600540f6824305f9309e5a48c2716b208ac5a58225169a08c45a8823316c201d405a80150362121c5ae8f5d06023ab417e81f304de097c5a283030622196c2b093b705223c445a04f5d84662d842408b57090a2d5419a848716ba309c5ac822b169608945a6823116a201f405a8017001e0aac97882c3168646043a887570f5a1ef4204923b0c8e2d4c8f08b4702fa00340118a911c6a538ca704c2784662d840d8847b1eb92fd609e8ee704fe2d423cac13b026e04f45a08b430f2a2d42483c465073a3f52202c0e116810646233848916ae309ca6d864f06662fd20c6c01907465154a9a839f08be) (ReplayFast.packedGroup 6 0x1ec5af829316921784a8d859183f22d540238b6100f62d7c7c28b4503623bb47738b59010e2d5c1ce84630762121c19a8b5d072215843d687cb091a3e6c888429383763a440088b47008601ec5af80a929ad07e603d8b5f008e2d849e58b4d0f7a07e403d8b5f008e2d849e58b4d1d2254c20fcc07b16be011c5b093cb169a1834a98404780f62d7c0fc85db0bbe2d2402381919d222d1a023c07b16be07e42ee8b550bbe2d242ed804729aa06ea023c07b16be07e42ed85dd16aa0a4c5ac85df169245245a58f85168a06c402383a507aa0f7c5a98b5b0aca0644171c47d010d011e02390f529750a4e0558e2a83f301ec5af8591169254741498b5905c62d54238807b16be38a45a983ab06620e443d88e9f0b222d2439a80ab03f22d34a8b8b4b0ed22d3c5a0827116a20c448f44735815601ec5af90e1039207145a58707969a545c5a345918e0e452474885908e0f0b8c03d8687008a18543838033030a006c2d486110d7e3a4a383c68700f60b8c30a8b5f168e1644a9794d68b8308a4765459180f62d7c1498b591c522d1c1718b5508e22d4c1d5833107221eac76c80ab03622d2ca6c817f010e11d45ab8431849207d47c9429385c62d5403d8b5f0b222d34a59843116b60b8c5aa807b16be16445a683b1073a3e145a283eb16a61f847c187ad16ba1f2c14985c088630b8c5aa807b16be0ec41ce84711f0a2d14a5e87cb0fa21eb41c8833509b22d5c5ae843108fe1c1c39a4749a9da2d5a2e0cba116ad0b8e03d8b5f0b82020c23b847d16b22d5c3a48b4d05c60e5c71b804d16a61154888930b295a0ef450d42e38b8201ec5af847716b23e145a2848316ba158453b858b07be0b8c87a8b488e93170411b808300f62d7c0e481cf16922d1c54483971f31170603d8b5f008a4adc5a681c9039e2d245a38b4f0066061400d834304ca528c998407b80f62d842e08b5507c248dc00980488b833e145a28e9d16823cb45ac839d1c6a2d342e084dd16b60fd4231812d1d961eb47188e6329a22d2203dce35169a3a745a0874916aa01ec26e8b5a80f72d547968b590f8601ea3a4c3e11e8a1d245ae4f459e5a2d641ce84671d3a2d0471a8b4d0b823e145a2812d07c215843868f451c9a2d5a7a2cf2d16b24f648884f4387c2180487a83a09c6b3d0c71a8b609e873cb45ac8f85168a06c49e58ee716aa53945ab4e35a96638d45a98f2d16b23e145a283e116aa3e0ca728b5d05262d5a796c3f317693b9e2408f869d3b01149014431968a04c42184e5782062d0a3f0c463074e3f4a3e1c3f51f0a2d14a728b5708c646ac0258e99009238c45a6808316a6004400987b10f5a08a41d381bb0fc21f2ca1885db0f8538c62318e9900922d4c00883a706623cb270fcf85168a118c2438b5d29c615848a24a89969a06ec0c287bd839e2d1a3c9ce91168e5454147c18d1f15007624183a3003206ea004cb4f003a2d34147809304de06c4141800916822d643c99153220a3e947c892ba8f2702c40d8879188be021a00ec22d051e024c13780450362074c0e68b4f16be2d1ca8c818508be1e4400e80410f7a2d4c01d8792803b117c022801d004a2d4c3c9d3cf285a2d5c2348b548f230c2438a87930f220aac83d47bd874a0eb491c8b5516ba18048014793808a06c438a871b0f221d7c7e594c529f22d0a3bfc1bf01622d643bacb4f001309bc141827d050a09ec5a0800916a11d2e2d085d683bb1d2c0558a9103ba2d345af847b221e17ec34d474b88f61cbe0d880868e570ce4a6341dd96be11ec058840703ba12a41788b4f0162410c8248683049107762fd8b4923ea2a441d283e516a600945a78e33168a024c5eb81dd0bcb070c5a3440788f61a6a178c4a90a8212b2121cb41244a2d341ce8b5903623e445aa8093168a022412190372571090e9128b4d0126532c5a2417d8cfa0882075c131227501de0d88f8d169a2a440e38b4908be06c42ac856f16b64014306952a808b01dc5aa80eb16860114237846916ba146c5ab407b83f22d22022c5e516ba1cac03b8b55008a2d0426e8b5b02fa2d242f28b5d00f604b409c8b4516a23e142b98a91038e2d348958317231901ee0228b4102fa2d2403d8b4f04de090c5a8807716aa13745ad81b1080e07040e381c905e22d1a121c045168205f45a48243016a3dea03dc04500f62d020bec045168217945ae872b048602d400a872f02722d4400a817c8e5706c4044839d010e11e45ac45e5808a2d0403b8e30856319740f940eb81d62d240228b4105622d340e08b4700ee2d5426e81c703922d6c178ca911cc62d7a158c2b116c203ac5a48045168204cc03b8b55048602d40d8877505e2021c0588b5908c62d3c2718ebd16ba09bc138950916a10bc61588b61008a2d0403b8b55090e4ae2158c2b100ee2d540758b491fee01145a080eb169217945a7827116a20bc4918464b9eb22d5a2f2c07716aa11c40228b41026601ea178c07716aa11c40228b410266090c05a826f1d7a0ac603b8b55008a2d040d88089073a021c5ac8479257103ae9f3801501d605f676181b881d7011407493ef002a17945af80eb073a48945ac8b4d037247d4821825f05322a4418e8093168903ae2ed85e516be17d42fd807716aa2d84238804501d24fbc5a081330486005c007801503621cd43d984e309ba2d745ad80eb169a))))) (q (q (q (ReplayFast.packedGroup 6 0x3de354944f215603dc1ce43e589660d5c29884c6866f42a419b9332873b337c2ac433783fa37da178c62b0b7d0ace0079308855f19f40f4866685271054817428f834609aa146c06b014a1f8c0f742258cf61a0c9a1420b8dde1bb4229845b014a01aa0eec68322bd06d6232813d0f6906c604c85c0831f219417282eb10e9035e377812680fb026c81d40779d26510c12240479462187c51c40458d2a1a6c2408666803b103c004c67b20f1001689890f10a7a2132000c001008e2a440028b49044a08c411581c3169a2d445a58b47169e0c440c84005800201f40238a91036200145a882272a5a2d345ac8775031d0006022800100ee2d540048083036202c4a5f8b5916c200745a494ef16be17e434d4045800201145a4804729c101160048047152201145a39537003b01dc5aa846508ce2d745b0860d003901de74e8b41008e118c238846f16b22d8403b8b5c808b06140238a91037601145a681d316be46442fd869716a9011600481b1016252fc5ac8b6108c618345aa4001808a00045a480059d863a740238a91037206fc7498b4703a22d7c30080d716a9000674e8b410012022404180471522071ca778b4d16be02c40568b59168a04b43da8ecb0e2a1eb49fc81b516a600140008ebd036620047f68b54836b00240448083008e2a449fc804116a60f241d98b5b1e6a2d52022ce9d168200240448083008e2a445a8813903ba2d340588b59008a2d2413881cb036a2d7a022c1dd169a01145a8818f808e2a447498b47004600243bf8e9d168202c45ac8139011207440dc945916be063c5a585ff29ea1c647be41dd808a011c54881cd038e07745a38185169107760238a91038e0aba022cb5103ba2d241378e9d168204e400480890f6a3b2c3ac8ebf04163a745a08139001202240238a91008a06c45ac910d01622d145a68fc90612413c5a194fb2989090e0c290fe8417011c3ba8a9083bb09bc74e8b4116a204e400480890106011c54881cb038e2d7c5a680b116b206d63da8ecb1d7a1c543b28001000e4fe402081b516a60ecc2ed903d16a906461038246801711d4005407b88f24502004c00900f62d2402394d2831b099487f407b801248940238a91036201ec5ac8ec116ae06345aa8469066a074c0e68b5f03ba2d1c5a78b611d223aec749828304f60a1411485db0bea2d445a086b302723b2c3d6839109c60e941db83ad16ba2d6c5a994fd0db214220c6c07b16b206c47c7407b8012011c54895050012011c54881b100f62d540c685db0bf62d8411481cd168e2d3c75d8e9305062d445a086f502722d744108b5708fe021a0c6c009008e0cda03dc601051d00260238a91169a01ec5af8009031a2d640c88b490c021e4a0c8c72f03222d2c0c0822b169e06345ac839d169a002422f848308fa12145ae8b5716c2082c5fa813b1681082e3998777086106460238a9103861c1a0c6cb4d03623e3c004417f89520bc425686832111002e1f2920c80131cbc5aa8009049a092422f818d00f6011c548817f1692532c5a2809304162d640058b61090e06445ae87ad226e537c5a8400b808e2a4411981c3168e2d3c10383111696533400588210e91082e02281b11f1a2d7427184048323011c54881dd0902192c5ac417f84921bc403d818d08be2d7c57185fb16c205fc5ac8191275507e6a2c8e93043d06460238a910126357c5a983e5088a14dc252417f80f62d7c0238a911ee22d740058b4b0eea5162004cb550492117c0238a91008a06c40fa8191049a082c1098b4b168e05fc0e18b49169e38cc1888b45024e2d44049812f001208b439981bf03721ddc8398f191cad06461269049169d0636126824903222d242ed807b16be06c40fc8b5904860a345aa818d169608ac1498b5d054b120c043429387a62d4c0238a910f2a241a0c6c07b16be0f4c02380450362081c043803d0726063400d428d80f606445a481f916b207d42ed8b5f008e2a442f38463054a2d841468b4b040e1792146cb5d073a08ac0c094df16a204f434a87330c8e396a121c07b03222d242ed8b5f008e2a4431f824316aa179c5b081c3168e081c34d869509024002121c1b1010e120c121848516c1090e5ae94df2a3d07e60d881dd16c2179c32b41918bb601ec5af8e91229206fc0c88b592086092410f86810c7e4b4c1f78e808323176c03d8b5f22922d2c0d8819116c2021c0fc8b55008e2a4400582a516b906461248ae30cfa1a5203dc07b0bb606420fcc04715221e4c159407b808e2a4402281b100f6072c0e88b49168e2d3c0438e93030a0a141418ebb08be09ec12190ff16a607e46af8b5483f32d445b08483299101ee0d8808700f606460238a91039607440c88b4880f706c47768b59008e2a442408b57090a2d547ac87b30e3a121c5ae83cb073a01ec5a4860b0082011c5488045004a008c5a98b471d26061487f828d273d01ee02381cb1521011e14985db0e6a011c2c88b4c808f1cd40238b610362127c39a82930bb607e45aa804716c201ec5af81b108c60ec404384811c3e2d5c3e5833529491cd614985db03f22d540238b6100f62d7c02280a901562d345ac846307621cd45a4860b039e2d1c5a780331d26061413d801b184e43fc197834716a60e445ab87ad29d51cd603d876916bd0a4e03d8b5f05262d2439a8769810653ba39ac1f916aa) (ReplayFast.packedGroup 6 0x186a4cbc9970ce626425e9c62b0ce63bfa5e8c2e121352f2e5e98bd106122f2a827c9cd0ce6276a7bbc03b0b9a3dda7c4cf8917d30b8417588d88b1b2fa40b7858ca077032c91f503785c220b24e4c9c90a5e2382816c52d0a6a248a12fc6af04be4c625afcb5f0d9108c645c866d117d08b6118822d19ed40a645a888d02aa212a813cb0119c2070c0df8d0484f309e417d5017934e1c445354ffb88e61de27fbc2e121cd3fb605385529fd7030ca994fd38d561ac40ca4fcba8ce149274ec2eb1df1377e0958e9c980719cc6014b61815e2d82593cb271bbd286e0128a1a9f8f05449094faf813652f27d6c3b1296d3e9620890829f3704b4a624f99828a40da7c7c537255d3e3623394309e0300547804ee78d5a3b9a001c13500053e2e0e39138954b11a45524f878842548a667c53f199d3e160588b5697eb1c045fa4e7b8d0639ea74dc2091d3539f61068e7c9f0700cc7ce444b8ada112a122c0b104893dfe2a293529efb022ca364f7b8902507a7b8c10728513d6629c909c9e9f19e48144f45814a5222369c1870da53cde35c91569c0702dc7014f1984be4eda27bc52b09ed16f633985bc9e0b1aec9424f01801e4efa773c4bd27b93b8e9ba936e9d9b14ec980405b80b649f2761c3390686135275fce4d247a1162752c0a11ed13a7e05092189d3b0234a534e8984223a6a73ac46b0842158491d8e891039396e0fd8f369caf00e419d843f070d38d623a920c9b9f19747334845875653022a9c553108a0edc1d783a9163d154e2a98dcf07860eec5924dcf9b9e0f2458e45538aa63742719d1cb1b1138c62a0867f093a0dc42294e2b87e60fb48e84e1f9e0616fa6fbc52d06ae13e42d84ddf998e4d0a695c78504e5349e35d87d7a35a3a4c8ec44e7896613e429586c9280e203c40688170f161f5c3f284c92382139c25a8567005a04b4066809b0e763f1a67ac3ff1fb60ff2679c63722d933be04085588b8305142e04cdf9efe01fa0cbc1b7032d334e3508272999f140c2684cb18e02150c80b90ac98a3150c73a4c038a6243125fcc6b51e012fd62a1948a96c311ec8964b5f9e0a4f1a5aec6290366348a5adc4fb2229154e2a98dde96b312dc9648fde950f2a143448a8696af11ec2564b558b3a45ba5a9c131025e39fa3bec2d900a214d43be820496a314f407e9308969f169c2d581f2969b06949cb4b4b8d361982452d32f265a2292413c583104d2d2607e92d0968f3a541244b45a8b22d0e8488b41859a052417f4b3d8546411259dc5c90c7d2cde13386ab0dbd2c9e33d8e208e9719e43a545eb8fea17aa57ac463091d20d6275883495e316548ae866294474cf45118ae386a6290a56fc12d02b10a362d082930cfe1d2c88d8187006e08341464adb8dfe4d6a462c3711809230e56288c5059e230a562c2d505a2237a4a3c2d905a6251a561cc0317f22ab2554cb6318a12a461a2839a9513005400c9307214e0e22540c0a100e128c6053912c94370f0ca138ee317ad275e7f78ea51fb9241e05c8738916711ac201489d806e04923b9c1810ee63c6244dc67d21b921ee1298875973a4d5a3f0d09f034a03da3e2cb89084e32c23e1c2691882096407147bd868a0e7a3d9c1a50f631bc49d690cb04d51eae7f586dc8c4b12fc25e8e228c434ebc3594047808e1884315862514f918863108a808f2b19ec8e942f185e218ac9564793803207b23bfc5af05251dd6a6084711d991da600a800f03551d9601980488ea70b4c5274749835242fa39ac7351a5a33d40e18b3e8e6b2b1457a81d119a51cce399873515861d242b08ada8e93333c0e58ade8e6b2aa40e881c515e2158457647338e663214679856119dd1cce39987350386323c2b08d2a8e6b2b442b08b3c8e6746bc693472f96fe1752383c6b126391a5e2cf86352629195e0d190be8c9b11fc894464b8dda0c9a30fc49d02f1179644d889d09f2228a2e0ce5d0ab1166e59b8b3b0dea2c5a2a9c845077e2c9a284c5a70b4218ea270d1a10531101634184a8873b120c82e43598d7e43cc79d941884eb0b6433b87c484070b6433b80510a6a080a0c1c25b066d03de34085d681b31aa4355833713b2101417580d9211e036480480d90a96490c07486a90a8e154c20282eb04a21ad42ed86c904ea384440784e10f1a201c2f282bd030619343bc40d9914a1aa43558405066e13bc364880d1c1a036407b86fa81b31aa43558405066e152c06c80f785d6276206cc53d0d52148407486ab080a036419b88af10f613bc70886870d92203c3c684b30d6a094440382bd03b21934a0e88b281b719e40f591772051036606c880f0c5a1b1a06cc405020a1ad43c6878b01ee22941ce825105d613bc25986c904ea3844403880d01b603642cc859b0f0209cc11985090dd213249ff8359019a1cdc3b7874d03be03b415e450998163bcc0ef875301d90e7635586a9066e276207bc0f7114908960ed825105d60b4415a40f78a121e3420286a909de03dc8be8529044a0e742f289c8873b142407b917d044a14a4277878d080a1aa41ce85c10bcb4f0c17580e92162439a112c6ab0d520cda07bc4ef0d560b4416a826901ee27c44e480fd062646e207bc1f50bca4d0c11280f68bcb0e742e0d14f13ad14263c585091149164617293048a1313bc1f2449f84d610c61a693f4880b1afc4d4439d8cf6)) (q (ReplayFast.packedGroup 6 0x9ec4888b6515520d1e0c281e30d7e0d1c6ee8f1b25223e74341821c868f0d1c5ce4f1b803610740648ecf8b4e1aca554c033008602ac7708c6b1552115445041e3872a078c00d4c678d7e0fdc3088b690a1a2d3c7ce8f7922b2419262ec60d184e0fdc064850d1ef2040a5b2ce931d5a09ec0198e91030a2d946138c5d18c712f400d4c5d9d263ab413d8a3096cb00cc0218e911d263ab413d8c4b12221afc0558c6b030a3e8c5b24c4b8d5a40ea5b2c3f7072a312a488ce931d5a09ec75d803300863a4435f80ab010602047708e651f2a06147318f430c6a17d42fd8f9d16ca1acc6ff8c5d0dda1bc42c9811f0ab2244262ec6bf0d6608748979079068e312e518801a9223312c421891116e5312e6338c630dea312a5b2c6bf16c6005c064862096c7006c25e8b9c95532d8c5548c5d16c93ab67428e9298bb10a462e4e258d06187a635ce9300663a4435f83ed04a60f54732833f1dc20fac712859f0c0a3e741348ebb18d6525c5a74e259d223a4c12986bf048612fc3594e0f8c5a29d26eed1a7246a44bc9509497032931ae35f8c6b223218441218f9d0d5a4564268821d0d063e9a6cec46308ce11846ee4d93830a3ce474281b89a93119c2494d378272454a677c593028a1622650c44f1ed129ee7048a7194f613ac5384c7b8a9a29d2620c1810456077a55fc571156b020c6774ab3956a2afc0968ab2986f19f42d781e70cc530360f48f0e978f13bc4554ba9a05a243c2978a4c96d318d488c4ad589025042562c101146312fc065491d88c2026c0758f62858305241608ad482ff02c4124847b02fe0932488c4d909ba2f1c61b810d16d121ae040808509591f0e3f1930d21551eee3648e0f25291dce3b98cbd0aba29923b9c55f14c91dc629a853111fd18ee023863b1b491d0e6d694371a25106648e85330a622442006c419001901de03b87711b390d3e16c893e862f21ac277887281bf119c945407781d201da068c2fb25e24c5a03bc53d014e28c420c85230a4a405435687950cc219f47679308801b14dc2aa85228007303406f93d100ee41c463d80b91d0a09b413482590006352476d91211d262ea469b8d0d030200347a380e6801b009c12c81f503464ebc197800d0e4641f484e400384d2096403b8e85000654cc6b9400384da303406f93d100ee41c463d80d1069e2ea40868003223e34da068c26904b209b474280df27a201dc8388c7b181a068c06880e7010205040218ca110262c1a03bc077062e352474287bb04d90c5e03b80df03f33b6c136407784da30345d48027062e310405b80df27a201dc0fa826904b250d463d810d03f235240478f2a83f30c5c06f93d100ee09a412c943518f63a140fa8c410426081c0fc8d371a1a3ab43b98d7280ef30345d48027062e310405b80df27a21f0c6a480ad00ee34347568d731eaa1d0c75180cd021a31ec09f8a8e8f874f4488f87c2951f41b413447c39752303418b80df27a234dc3e1810d18f650d406382688f8707ec0478c0d004e310405b8f2a869f037c01b834f00d50c5e6068c411942037c9e88e8504da09a435886ab062e2ea476d8d490f773b848478b06862f04b405b8a8f004e043c04680cd1d4e364c39d83030e461d7402980551ffa05640fa8ac50a5a1eec71240df81be0c5c770919e81bf09b47428105181a2c1c01080df1ae6364c3e18c409b2702dc06687370e823d5484140df862e09b48cf80df11674f4474282fa862f367418b40df9d123a149e880df065a1bbc39ecef702410d3e051809f1a922c1c74282690d621aac3aa81c71a190c5e3e18c0d160e00841368e85020a4f4462080b7062e037c0668c7b0e6e1d047498d0d1e3644746b94317981a008408280b7019a1cf438d873b0e461cdc13486ab0d6209b474293d102362ea40458f7d00a601540fa87bb1b2635246bf91211d260d3c69b914b1a19037e134825904da1ac47428105181a05ac0b080e7188202dc18b8c7b02362ea401380cd0e761cf4391871b1b3a2c1c06f808b1efa014c45981f51b36364c8e6850a9b3b3e54136431784da0c5c7ca8b06862f303405b826d1d0a041401080cd0e6e1d043a683171ae63c6c80e8d0d28b234da18bc31721351f0e74280d50f85364e0c4803b272206ac6c485cd0772367a459c3c3216200ec6bf40df97522c1c0458c0d004e04141d288b321e6037c08f48b3960e303462080b71e451eee05b808f004e033439d872300a607eca3d8d3681a309b41d281a301a2012458340d184d209b40d18e8527a24ebc1978259074a067406884c1034a303401087bb1b120eb46bf93cf0706364c20f81dd20e231ec84e8c0d0172041c81880cd1b3a1cdc3cf88b28f7700849d7832f04b24e44879834101ce49cc6bf8c7b1b26053c65083510172367408388b3019a1cf43dd50b1876e0f0c6c493911afd03460688c0ca13b039c0a08ca081a30e940248b070042427406980d1020a02dc05c8c4120e231ea84ec1f5074a012458380210e761c8c8588ca1213a2ea40458053020a0434a1a8c7aa13b0e94024909d160d42c639d872303ea0e940248b0720fa2ea484ec21121373524847c1c721073a4c686507b84463b2a7a4c0b10959294e979889892e71aac357861288b311647a4845292c32584529867712e5258633a867312c1280e33a8a02a0e7105400450539522) (q (ReplayFast.packedGroup 6 0xb2289cc2d7118544de23b8a90a2530b444ef511d8c5a22e2273c54d09cd445627988b488a70d8c229477d8cee1df2888c501218d443e11e8f14a21b13bc45351098d5a184a882c1b727c543d607d8a30a1cf14b42958a3c9c230b8470850dd830e2aa2865c36f206143161cb8698a18715141b790c2943f15342799216923f5264299891e942f0b5c5c0490185b62bc247fc1b91a6123f64808a1f11fd1dc647e8771142d42c69ed86c0a15303f412a8beb1bba054498b50a582860c0284ec5372111287e480852f143d426e2a08592a11f0b448be4edf883619823b6c76d24a10ade1758e0d1dbe1bec2a582b7210703a4921507f8eda1342832c7031c4132c60b58cb117e926ce1548d78931f1a4c043497f92fe263c4bf82eb1365414e349918b08fa41e279ccf3920f140ee2418a908ff300ec6ff47e98fd21fe493c503781964a5c00d503189aa31ac25d84b9205b068c0ce801aa03b2bfc1848ad0a00b2da41344ffda8ca43fa2f8c5fb0be2503a7d6c14101c93e9e041808502dd3e8e3228f83922236927b6d0f325dd3d8e661829e9eab1ab435890528fe3052497b476d8d624d020eac19b24be08f43f8876d03a93d0e1ab888e9e73393430d48fd8a6614c447e4f2b8332476a480c5330a562402791d0650a453c46601915a9e13169c9f84ed783b2198a75dc06902493ace759821c9d6f07ac1634ead9c5e0b0ca274e71890e1562717c67b082a0a4c33285a7200937de85591950d5a37da6f3c53d1bcd37de29d841505262ef42914df39552511400d4de7a17e095407e9195113a42cc9844ddd8cae29cc85481e51551367635f83a29a6f06dc9b14cc3aa26038265fc2a704d932e637f8cad8dbe329e355826898a706943408c52993319fc7dd4c979b16343c2f38da6992b1c0476b4c938c8a2b4a635cc1504d5319e13586b12399317625b921a988709ac35884d08e6715643994c2d862a1bca615c26b0d624942610c5392185307e73885030d52494260bcac7021e2a5a60ac6b109a9047e037811e982719f43794c0989c631a2257c4f3095d30060348683044120d6172883497ff19cc6fb4b9989de42942998b9897fb506c6214beb84aa4d525e6d16323992f2e35d86de9793055441a4bb7a8fa4242384c4b30e112ebe29f858897471e5435690aa973313bc8e04b85839a2bba165c1e921660b2c12d926e96f31acc162947a96d714bc77f48d585a20b4c46a4a2f945e2ccca048de296d31abc35586b10eaa185a5a7c03b20d129a6a3d8666945f47e47d68b2a942719fc1bd854523f528361b8949e83ab188c0ea4a018a8e135a2d2c5a5030a174a4fcc4231eb527a66d48d8f09c6311a4e0c9c11799278e4f1810d02122faa4f1c001020e2e124e7d0751da215047da49c196f2043c0838b6a925b32f45db907f185524765d6810f19492446488862d0c6228ba488cbc914711f1666185651be51dd606a87648c1f0eaca5a46079bb2379c1d38df089231dd4248460593d213b450045ff821e41ba2dec561123903560c281bb01aa510c74940d59d5a06142ff82651d7600cc06a9091059251640f186bf0b7a44643088f9d0b52525a2dec6bf175d0d1e3e28cb881ab3a4c35f8ead030a00cc13280d516c90c1611e897a81ab3ab463585ff1f2a244406a8ebb1dc20a8c5d184890c0e0fdc35f8033008639945b4850d1ef2020c040830504ca06642d3859f0c0a312c5a78f9d068e319c10e860f0a9619ac20c892d139e28044e089f9141a284c16985bc939f277416b9037139d277635b86b914d1273e4e789d513ba16f44f14b699d5a06146358e6504ca00cc6ff8c190d662d3c600460780663ab40c286bf04ca3c6a182c3050bfe2e8c244803316d23e74303860f8d0631ac7328e931dc2087435f8455234e3ada182c03316d22234756818504ca244406a8c1f0c1e3a4c35f830518962d925bec461084612343bacf0900ad0c16019818518d624447568f951d7617fc1328ba309121b0c1ef8e651d263b8402180811f3a2f2c04480830d7e09bc0fa86b50bb60e941a38b650b4e18145a78c01170e213460c90650a960c148738d9d17fa1dd41848d3717311dd609c8b7d0eea38ba5fec1391b3a41fc3ba8e2f192a325c64d8f6d19251dd62ad850c860b36740008bff02722ff43ba855b060a0c24482910897ff305460d8c131eda305a5fec1391c5e1dd66048bff180e2ff411a877497971afc05a80b7017e48fc00d887b1796184425c8c5c983f13a43074b69974612247568c6b0bfe09945b483f70c4a528a5b4cc6b0bfe3d3c01983df1d26010c7758b688c1f31ac2ff8ba309120fdc303c6070c1e0614756826500662d9260ccdff09a9300663586f122b245947c14331866237725d1c033008602ac0448ead030a31ac2ff8e9305461afc7708e6504ca3aec7ca89111e460f7c5d1850d1bfe14e426a4ba38d7e06142ad8ba3175f18145b24ba38d7e09bc1d2861116d248fc7ce80b503ea2ebc0968ba3180230ac60f8c19184230b41138774975f32f46568cbf194e32cc64c822902721dd25d1d07f1e222ebc1848ba29e470fdc78dc60716c917fe7568033030a17fc2fa8ec984ca2d926eec4711d91364e21b937086bf1314016835e98c7136461f4b658d662aa625f8c629223364c749931f1dc200cc0218e651d26020c7488ead1d76) (ReplayFast.packedGroup 6 0x2746a44e5b8116396a808c09b2021335e04d8cd6a14f168c8534feba75a4bf2628c70118a134de2d58d369887151c6214fa58a763e927ccc0af1f313c0600b8f008b47168c91c49dd8d6a277215fc2bf1fa53dfe1458fea897312e47bf42758a6a09d29d5c4872955037e11480de9c0700847014d278c66349a544c0111511425e04c94f680fb04c403e501188c6404266bc131212d13de33684f692cb335c13648e385b225921a7c8e305a60d3a471c8e305a223229cfd39f12960b444db539f85aa0b3c49f497d92fa0b4c46c495385aa0b5c41c48f992960b6447848ef91f223bc16c894891f30b5416b88c691a323444a982d911f1234616a82d711a1238647089b505a623ba9cac9d3059e27fa7aac6a91ea9238616b82cf11c14dd66de8b19075a36d29b8ca7b1b494dbe84c812095c70d54571536d85ca35e29b1d11d099d4d6e032803c886310c45e6466f8cde269a9abc96f14f226a411289d8a5b326a429589a6a55f319c98e826aa11b066484685bea52f1ac47bf91f9a52e4eba8fac4e90b2629ea490d2d9124214d4525511d86ee3bee6ff94ae98333bfc06cd11d01b21a0430e81a50ba61abc86046278392352a06cd1f5239618c488e8697255e4d5c30e91f91df647e48e58631223a1a5c9578c1901b2068413540d99c12472c313934313161b24407878d020a44742cf935706062d9406c84e70cdd47e6430862705b2212a60cc69706ea4fec8fc86f1034230629abd11d2396187436182a918a6189c8e586c305524f44969535585b62faa9a9c92b05b225da9a0c90f05b2257a4a1c91b05b2259a473d34111ce0b644a1534185a20b4c4665211a422239c16b89baa67b4d0c9695337a63223ac16888d2a6330b4c925c2d91289484616782d311e922be27988ae9c1f0684987466f94da259c11289d28c4f4cdc33786270a8e18c47078b87219629fa707c6310c4e484499b8e0f2496430c98c53378cde189c318933186ea4bf2908c6270cde18c48e586c30edb14042a3876d1886498c380816b27ca4adc379884d105d189e88e863123ea4a443138e0924224cc2997d23121d708448754627a39618c48fa92910c3a189c9c9932f178e1b2452788190f3a4cdc29889a713fe16444b353379346257c2c889f6a65f19bc30e91cb0c6247d434b92af1df709ac2a1908902d61a5c9c985432522048477d8f378192382c7114efb82d6150c7bc812100de0294876808124ca3bec28d93330601382e00c83431c1519be88e866f0c620dd48fc81a1035237fc9978f3709d24cc63138a4ea65f14a426a4f3786ea134a337c66f109523165e3918b149d19be88e8627115614cc79b46278c621874997866f0c4e0694462532fa5224e4c96d53198c5a2942977c0e51e76050419452dd8c5a299a957c61d1ced1a5e0d486969cef2da41ca93ae922f26a427c89a69217245c73b890a921b4abc48c853112194abe29985351481462e957918aa5434a8448d852f14c54a8629585331245227e4238535113d462e5218535123545be35886ab0eaa25ca636c6c305512f3e0c78d7487170ff41ff8395071503fe07f8bcf0a461ac40fe4bcf81fe14925bdc1fd262d2db65e78b6d16f631b24e8c9d10a62272a8afd2a12315245698c8914a1cf439c8af8a46922b45bc48a49179cee245a8c8d19125de23d24a8d45525b9233e4a888cf05aa23da4a8c2d705b22542562c101266d098e1318ac4a65b0b041345325979a09a498ec37706ca4eba884c615254e147c3549108926324c416a82cf125d24c64be82d1126127be4f785330a6223ba98cc5330a6224222abc1650aad4c3e12b826a94bb4c3c7054921a5b2248248fd499123e297298ac50121ad270e99289c2a627055478b530d83724b8297fc547171a310c97f84d092af255c16c8902a3bb1a0c80f4be1934614d446e4b25876a2c4a58ecbe123ba2c741de8b24a6034ecc58383b91b114bde6c583b916114bbe16c894e8c6318c444b52d3a5a60b3c16a8944a5a7255416889be931724e4168898aa57724e416c88dca57328dc3388956a56f314473093e4a55f14cc298890ea55b14dc7e552a1859e0b544a15285888e0e0a93ed23f0c2549be60c923d8a7e14428d3c5c7234d48e61b5949e8c4f189c2ea5231806e049a912c59f235a2a0e19c92e08cdf189c541866f14a9474e1b691d2a4330deca4f521393ee19dc4aa5071a70641c252fc8b50a5622aa524c8bf0ce2218251fca3f149214c452f5211a422298c2968a42a42314ac989520d8fda152ca355203835206842cf86bf04a62d928fdc681272947e630e872ea397472c8fac627117947861238ad2a3b31a049d845d5950619c44ba40d581aa17528e5c2530d8644742cf86bf23b206848e551d9a87a4e5a8e9c59f070245628e8c6992231472e0d48b64a35f11dc23d911896af3bac5ab51aba09a163a2abc5570b1d27ee27984ef13f5469e26586b2a3471d949ec85d89d9b3b342ac519185aa0b5c466490b8a62242a8c5c94f05a226ea51fc52b0a5a28fa89cc673282924ee55485269187230c89c82d305b224ea8c0c019002606aa8b7c5351479457e2988a5ca2b712dc35951599bfe267206ac0d507f140e611a82291aa50a5e14b90390535455e8d09252a2a7094c13f8268a29f0ce496f514b8ab2052c292513b8d5a1342270c25b09c2)))) (q (q (ReplayFast.packedGroup 6 0x465c18e8a8123161b0c771850f03ee20e43a9884ea32f1c042c9905b28de0c0419547898d0242721a7c319217e08943618ee302ca0364362880f0f161f4c3c4834d28f2190c18c91970d6a4a2496d890523820d3a944d4790d86227e1bf889e869f0d3c4024789844a1b0c18c94790f12475c335864302ca465c85f86c31dc6036448293371dfd465e2cf845d01ed29867898039089e5254530905088bb1a0422e9049043642fc70781f288bb1a0470790bf1e2600e42278ca1219e39ac0408ab5020624ea18cc22528f2172c84e822528f217340b282650d86190c28783191cba465c88e889686330c641129479035217340b282650d86190c2cf8e0f08ba1b0c321850f112e154c2fe8b64a23b154c607c5fd152121de06c930288bb06940d482a1044a1b0c2878ee3094a21ac22e832b04162d5c72684750ab23a4c73390910b36292454788fd10821d4c43b4a8f9ab2071c68f83ad1a41117625283151f890c661129479034a06a42e585cd02ca099436186430b3e383c2878ee301b24124943852916ca17f42a9930282cb09b40b2822528f2383c361850f1dc6510c0dc91f082cb0894a3c85cb0b9a44749e886c30a1e3b8c06c8edb250e1174380831902ca2a3c607928886330c64194445d9f421b0c2878ee325120c6419486ef08ba241497593191dfd0c66a218319168d4d8644784a4a65b09545b25303a572255c77f53018356092400c80831dd64c0a94fc34500354a1e32281a520b549e6a21826904aa3b748964b1d8042007c000415d81260572517cb1d145d479601d826ca38f47ac8f25161a172419c3ff4fff9ffe2c3252ec6ad0d5229724cccb391332359a761cb6904d512665638499152d38ce1128adb118137d626a8ec30d521ab41cf8e9325c136061d98df4953f2b4424c8a9e9aff1d949ec8c6a98e70db41c085cd27452c0e6bf8c7307960ef45814c73961a0efc6c14b07a602360245bce33238e31cc58344f586d213d2278c4f1116d407e3b293d91d1709ac35884d299734f043ff84a5088e407a56dce8b197105c615393d11dd63ba40b88adb28860c0286cc4e31b213a2e28190d89b032c346cf83b31b1d32e665c86ff054e2b6c19385c1015a05c409f924299730a9c9e89443054e32e2653cca722d532e69968e8b248525a6357834a844b25a4380822509d23b8c1538cac961313b440547f396123602112c8c1112e510c45584b3054e212c438853324f2458465c88b90fe644743c693d110c2089443f52798c3a18a48b688bc997312cc8b09287117222f4319916c92d325a415388c092d323042858cb883b7076c4b451c7a38e0e9c5814e8b82a20c026c5ceef1d152c2658483ad1b1549a61538cb8a3f319fc84451979cba4a3a6bfcd9f160e0f146bf511d834a09b286cc2a70dfe1b7c35d86a90dc614fc86c8b3b0de52d1e1968b4706512326464853512b141fe2ce8689257e13642f44ffba11649e4199846d232d1fb637287ed257e10049d249ad833216ea4bec689135923664c8853511b1235e46b897c94832904298852b14953cf608082cc980b13bc7884bdba33a2b9a5c6c1a50d0609ac5c686af1e792e360d2826b27461abc93446499c26192460540d19a66034400d4a17971a31ac1c093a292a706749d147b38f6606943f090c1171a0e049d7489f8cfe09ac8eb836b275d223e2d18e23214d1eee931911d033a30aa3c4c67f23ae301227ad1f904d112c61bd92fc835f22fc4388ffb096206bc3c487bb09ea0364363880f12a613a435a889f27025274447837b17d9227e1ba84e920ed13d63c481af09d213d49fe88828f771e240d784e925fd1e260d780d9253e06bc25887bb0ffa0364363880f0fd613a450b867117f2227c3c4819923b622e23c4c1af09d21e2435886c326b9227e9ed889e942f1b1c40786b51072527486b88548f7706bc27486c30f7512c606c86c309621a040d2888d0d8e203c40c878d0f3a0b745ed887e896312c483f80d9111a4d8411880d90d8e203c50b88aaa6c31b1c40788470cda4f72258c1af09d24fe49b081af01b212c494fd29f09d24f6a258c8b90b3219b49fc80d90d8612c29fcc6c327f206943f0836d07024ebc9ae53f9835e036427488af27b74b0c1a69076a6c3069461544b18962386c1279360911f13d4447538189ea210283fc6c3035e13a43dd8ffb978e06ba5edc1a5267d1eee2a3907e89631b1c40786b50b324b0c403834d096106be9ed89af01b21b1440c879d27b64fe40d782e5260a25da0d7d3db0d860aa49fc81f527a20364362880d0f0238344f0940317b64e0493887bb035e3fea9ffd3e727654fe69ed8a10886310c413653db90e24f6c06c86c510321e7436182a9111a4fe42c88860a7f3223436288190f3a203c3c68681034a394c16e887ea7eb06649cb53f18eca4e5a600d0e51e1630029f3cbcd06da25929eec8ab142e212a9edc8b901b21b1440787eb23b6066436182a904d912c625884cea7971d9413652f98096467497c53c38c7a36925aac1b316a94efe1b693ae81a303e43f880d0a76f071c6a053b384da2d3c5e64a619fa6086a520ca410a5a29829d6c2cf05aa24f294dc94905a226d291cc2d705aa232208fc0e521e602040a0811e91af0b5c16788d68fc345ec3f080f70d5e0a3a444c847253622228fcc6b123f1155e29b85569a93) (ReplayFast.packedGroup 6 0x2e141938e5d02863d4c10e93d103e517860ce80730426178486d8789288609a40dc86ab0d5e2a0c5b4478980e645b43c444f1a5e613c23c4c51120ed17de8b184d28bc30694a3c857d9c6622fa195d1f30fe50a3614685df0bc23642146cd090bba345207bc0f715da0f0c68e40f787920eec575407380e603dc3b293cb27b2489c025943d261e0a9c3a580a90156143c77188970c8a24440dc8cf1051a07046b3428d9a42347c1d38d2482ff49142be407381ee01cca1e930f051a143c771817f24aa0c4e48888fe82ff0a34771850f00e603dc32286430cf21d2c560826d217e05fc18e826b0d560cac5c68ea523f505fe07b828d0c8a190c56080730e9619e4771850f02fe433c189822104d61aac195cf090bf62982189c07301ee0a34322874b219e09b433c8ee30a1e412428a831082ff01cc07b828d0c8a190c771850f215e17ec0bf8a6086232ddc425417f80e603dc146864520023a6c857817f0a1e190c77185fb1582225c3c489571096070c5568acf021e2a72146c073197d05b668483b31a1901ce07b816d04aa0a34039944326423a4c2878ee327a20c4c18e83111e9e0cac7269369215e3cdc301432b82da01cc14693d101ee510c9908e930a1e3b8c18e83110cf20c4c09f891f15ed0c46488936680e70a340b6825501ee4c8444b83111c9a01cc7a7914f215d01ce771850f1222212c6608c31021e2ee401b8e7d19ba40bc1578072862303dc0b68255051a4c842fb850f1dc60c443ff93c11e8a00ec606822501ee19e43ff8ab3185a0cac380826326c130b69e087ff185a111429b815e8623143c18882c7188a545a022c0450cc50c8e0418b4a851b05b407b83230b9a172c2fb82a70c86143c560828d062604fc48f8b56851b03dc19185f7054e190c560828d112d2b0672685f9215d0a360b685f715660a9c771850f05423a4c19185cb0b9a03dc2a9928705192ace7729156851b154c1818ab315820cac380828d09492b0661682c30a2a4002559d3cd151e2acc55c8aad15fa2b3c56080b7005a02640838ea68bef4f440b6432382da4c84322416d81ee05b4191850f19d605b419185f71dc6333418e82a10a1e244459c8d67038e3a4c6944ccd82da0c8c07b85f704ca143c6668ceb834206940f68f4f0cf216848008e4d296210d457b4ccd9dc6143c4888897198230c4425810f177200dc73e8ccd19ba199c817867d00e5337635385a7200e0592666ce4d1cae4f022fbc16d01ee17dc62981a10b4219e47a781ed20020a4ca584c4581622bde3ff88968bef17dc0b683231dc63e0a2fbc16d0646143a2becfc10cc50c8e1538ca682db03dc0b686450c8614240d081a50bee2bdc0b6850f0c8a172c0d281a101ee142432183231dc615f40f686628afb17ec8f8416d95ee0c8c15386ff064e050c0b68e81060105b657b86ff06460a9c193850b02da49e2191c0f7063a02b41918c450c8a18fc35d857d0dbd31160d282488afb02b4285857d1136092257bc0f715ee2e1432286430a12383c0d29443188a17de13281ed035250742fb8b64988b2e14771850f1d2647c25c2c2a70dfe0cb257bc0f722422bdc2878645250e17348008e4d16af154c44b4af7854e1bfc57b8e810dbe1aa435586a7168e069471c4af7854e1bfc07b850b15de510c5a34aef8cfa427256ecdd91baa0f2c5904a6194c246fc56e81c719b929866808b851999255e56e8ced076633aa48fc5871c0123f66ad8d6290ef2bbc68f83bf1a49213e51391268f132bbc69083b31a491dc66a28d43075a2bda328cd77188a09c4688445d854e1b8a07bc0f7117d08969a7838881ef03dc8ce82250d863b8c28787650092012c85f930f001e020405380a903e6040c5bb8219069f07dc46941659bb22ce49e083bf17e237c20afc385094a0ce43ff40f7869e383c11286c31dc6036428781651672057ca1e8cf104da117464c826b217e1aac35780f70ba61bc48cb81cd063a359a22ec15f044a0364361850f1dc605941a78e0f287a1dc4136845d217e07c444b86511a7d1dc698581bd1a61057e1a78e0f044a05940d2815f0b9e42743618ee30a1e03640f78d3f0ca223f443b46518ca21ffc7268ded0c9e0ce496f8df88ca31f3c5ab8ded0c9e37e20afc34f034a06a411286c31dc603642878165060619442ad8c9925b601cc5dc815f0ee23bfc61881191081057e6ec8b3927820efc7268df11bda11dc21384a9015e30c40af8cc08ca308941a781a50d863b8c06c850f02ca1ad4362880f0ca223f495c89570fcd19466ec8b3927820efc6f884a50b463fc21a7c34f02ca0894361850f112e19441c18fbb0a82111c8b0465182ca08943618ee30a1e03643c488970d6a4f047268ded04d642fc1278fd30d8a34fc4078651100e12cc4554789869e1c043c4803b07060e2470b934e8f130894361850f01b23b8c0b28dd9069e1c0459c889727820efc6f88ff10032004c0d58e17249d0d3e11286c31dc603642878165069e225c42790bf0f11213e362880f0f160d34a4d891f2382229a3c4cb391bb24f041df8df1094a3e947f8434f833208943618ee301b2386445c4319877e3fc46f840f781ee1a04530908882cb0c6485f822501b21b0c771816505421b143e99479069e326438083191c1e1ad43c492db03e2213c2e486f30a524cdc402484fa5b61b0c28791d70de2)) (q (ReplayFast.packedGroup 6 0x8c180831901a6483c447832101f60482069c4f10076244411280d3112d0c662a490e5064238f2069cb391862008401d8549020a0c0c260836909a2034c9ce86a90d5a12ec39d818525c2038c3ae936918ca3e6c65c832119810c4e011815f062619fc9d8431380e6310c771830100462a24a1e831282bf01cc180831525fe008c18c803b0b9e4df40af8896863301cc180831500464764a1e831902d6150c6288e610af90c660398301062a4bfca1e802324aa4c1c77184a50b364da43ff83188b3701cc180831525fe50f4983802304d61aac0dc9224863328e406c88fe862b05c41c18fe118861fe4268402380460c0432285cd04d9008e18086450b9a227c44b80730542191497f83011cd6038c2e48ee326fa12942e68105060607cc5978c5f19da30a401180b7019a1cec3ae8f9b039a32ec18e8d62860301cc18c830114023b8c44b807306da4f045f88ff127264c2c00b85a318664f949b04301a886225c0398301062a2804628884e860301cc500831518a20c64082830306021bb419091d7034a06a413280d70b36478c72685530bed166e321806f112e020c88e430180e60c6490788970632190c0398a01062a314451385530c0221dc18086f30b9607cc30c8b2e8603280451386430aa6180443b8ac10bfa17e437891d7034a09949a18a910106021424182490602166c0e388fc862b0c64039831502d6150c3808cb117ea0a8423c8c99238612a4052857d8246150c0b580fd232d0c56a21807314020c6408283030afa0c542fbc8991122139c449457d80e6129433f8549123e46c44b285c30bee458c1a5431580e6280451384a50a920c6433f86f3123e412418a832123ae068406b805f095a38ec23d81b9151e166a18cc64500e6280418c8701144e15f40398a0106321c0451386450dda1bbc48f93c1112d247e2528e4d08ee116c02f84ac8bef1044252431980e617dc710831918a211349f2431980e6280477186450afa247c32280730bee280477185491c7a24448c08319112d247e0398a011dc6191444b93c108ee3d2448889988bef01cc2fb8bf518a211e425480a527c917de0398a011dc61294322857d912e0db656e836d077a0efc59c436d965e0f146f841718a8e15241c1407380e605c4153836d203e48f46bf4499810611621b6c89700e605c41b68019054e15f40d0818b030a191448885f71fc2151424c84d10d524b849b487ff088e3eec82484f126cd1266039836d0afa06842fb8fe102e20a9c0ce82a10a22132c51a91671c9e10f422886c10a2219140c2801112ae12642b98f588afb4c3c1b643199bb24f0418c8b3886db225c03981710bee247c153836d14a600ec6ff857d24a2134427886ef0a8a3b5465c457d80e6294c0b885f7007637fc26682a706da244451a866b035613a433e857d0d8a203c3f5908d1171294e03981710bee247c8bd915114a62a0c9b487ff153e006c928837d09492a7e529807302e217dc48f8a8326d21ffc8a8836924a21292541c07302e217dc48f82a1153e004c541826a953f01cc0b8917b0bee247c150801b06723b0a529c07302e20a842fb891f054e0db44888511099a28d4380826b252e294c0098039150606f4569831d153e212c4e0906d28de155a541c6af0d564c32529c26b252e42fc150917b22a24f3c9c8946716d206f4569831d21da2a7c42589c19382070c5b6436d80e605c42fb891f07020db41bd8dff2746173c5298a83146a494425287ff1c9a4b7c8574a8381b215f2529c5f700e605c41b683812746173c6ff837b123e0a9c51a925109e212940f98df0946b05c415380730a221334844491f854e31cc3224913837a2b4a3c4d151243518ee63083bf18b117de610807282e34f2c0b845099ffe369226ad1e506764eea196c91305e6468414a41f3923e22d20b8c26d00e6135401d8171146a2d3a0b8c073065a05c433e90db03e6431a26ac0730a12135428885f68a13329c196d44302e201cc19685cd0c8a18fc3c4863b099a226a196c07302e20cb432285090c864bec33c81a915824eec1a5841321b619143218ac10a2212945ab4a37a8b248cca0e432da8860cb431d47f3916e225a31dc6ff27a22d1c8528fa1064d0cb603981710cfa069432286ff152905c60b8826c82db05b4573417180e60cb401d8a3502e22d3c196c073065a135629f84d4865b0cb4136445d80760e1a196c45d00e60cb43f985f7007628d4278863a8fe701cc22e878909e21fcc01d8a350f123e8a278c4f114a528d61b693ba92af19147ce93008fe701cc22e85f682e305c4136445d8a220cb656d807282e301cc1968171034a18fc86d82131d222b82196c17103460694039863f03e6117483b804726d21fcc3ff832d09491fce52986951bf2178651a8a36865b0da49dd41f3994e14420b8c5e1034606740d280730fe607cc37686830c960cb4a3283871bfe21ec19c8e9302e2255c3c486450c2a2d847778bae92af140c322900482e317843f981f300e6068c0d2868328ca06746ff887b1d2605c43c4864515c105c62f087f303e61a0c03981a3034a51940ce8dff10f63a4c1c38339203214440b8929c923f122c45041f380e6436c0d1819d034a07cc3c48645288609a49c88b688fe701cc3f986f109ab458c26a47f380e6436c2f0819d00e607cc2fb47898dfe2f2a0f9c5110dfe) (q (ReplayFast.packedGroup 6 0x8c8bb874b1a422f3e357825904ae008c8bb85d70de230525aec25904ae0bec0d782a90e962d748bb850f1dc62f3a695d18b109e4cdc5e38a4e93930bec15482471a55239647289c89a570c144c68d409a53492c41e4cb999722512692d0fd19c1348696d80d923164cdc5fc4d1f81024c9a68ec33f19e134067688ad2988319fc68085d294b7296c431421d9dc2399410e4905867e24123b1c76318812a065408f750b250e361c691930cc928562d38f38860b0c1450a4d01a502190a67cd45519f11fa63f491da99f354d43324cf19c9e415a677c89d261133b629e80fb056533ae0ce81a31d910d96818837706ca254c00d485d99a22172666c06f228e333266ec03721d526964d28f11133d333601b8c6699831da48bd4c6f928a276c63789de997f1db40114cbd948619dc4b34cb98cee273265bcfeb27ce4bfc97e8265234d0c4e1548312920b45d41354753994e241477f87531926243c48d8bff124d32c652a867314f9329e4ec89cd13b62ffc4e94c95927219dc4d14c9393b20b4c49146978d2e18d473b4c4b8d5e312a639c8a111563c4445c4c65a3e209945304c5f83da447c9874c5b8d5a18942eb4ac18c6a2b0262cc753211e20e262bc1bd24b24fb262ac673148521f643e8c0310f1311633989a2985b19cc4e64c29851e4eea5aec3810e9528de33c81bd146e169252dc4f310b10e3e1c78b5c82ff1da40bf497b94b625ea60bcaed14e92f56135867b0d621aac357841514d12e9633f86af275e0dfc2eb4a8d802201aa0edc6b903b62a32529ca5300352dc65b88bd500012e565f884b094b719dc52d41f383e6225a54ecba5153a071c5ca4bcd8b4219e44b2826706760cf43558a68979714349b84a539552294a3c9cfc10f26006a5d7cfc11dbe006a5d1c48716952e664058e1113a52e1642789050fcd2dee5768675288d2db64ed8675128926ee4e6853113a5265e4aa86751415153ea28854f242d26564cb8c0b137619cc4da4985930a26525b0c6730cea256a555caab15612d5e339867512912d3e298898094a314c45284b478a961a1c5d142c981fa2dec6f3414da1e64c5c0a682c8967f399c5a14b3980c605f259acf8913062e644c64b33871a38b43304b318a7e40c2596cb191b6a0efc6e24b299cc2161c7bc4b238906162a55dcc5715760eb462d4b1f89a21aa49ac4b09995e32ec1df8ace87574dd41d58b11077236ba1d5c3c507562c4a44ac8911e862252576c67512dd2bae677816f0b2523b65768aeb11d92bb66d78b11076e36ca1c0c381277d2bae1e183a916252b762d3911f0ccd2b6e15b89b49303260455ec2eb05ca26d24c0c98105c2264255cd2a5157236c41d78dae95730ea41dd8db8955b2aa42904a6f878a0f2c6d84a4186c619ec209849d23c5275607e853d097a106c29241db94de076c4ea480b901629b251fca3f0fda290254fc6a90d4e0d2a4b4c6b112d126664bf85e11b95255e4cc89571b5e0ef46dc49999b7a26646e248778b5a1e4e3c9887695274eb494d46f98df234ac4194a8f961213b45364a85950a0ebc1e48b2c950b2cd41db8de48c1f183c5984a838b2e16ea307c3cb238a2ca2303c607259a2a0c6eb83af1ba5181e307860692c7258c339867512b1183e3078dd507623742541c3bb0752378a529c41b069528f658c8dc5076636f251ac34107262d2a4b1c9630cee28f2513c0171135260e9c682e105ca260a50bc6ef0dbd280e29b92aa91f348e447c49c19b92354c0e48d1693330e9c6da495787620eac6d849479b7e34f43278dca923f36cc58b83c51b9123fe4508673117123f66e18b17076636ea2bec57d162d235612a93af0f262352476cb17075a36ea46ac6af10ee4eba44fc1ed0089226e20d92ac9133121423e866890ef104c817412398e2048a435c5ad0cd103d607a82f4909f280c9f042f585ea494a3fcc7f910c1102e205834a8ff319d445c41958432088433e81948ef309b40d193ba8e7b23544a388ec8e6b173432046cd9bd6360459f40f781ee21da31dc6291509186634c89728bef178434a87348b9343040d286af24d9166e4e08a928afb370c1df8db289eb32f41d98cb689ab34d40e38cf886db1ffc7f1816782ce0db41e683c1078e2c7a258d3c123d647bc8e343698c762af218ccc17154d0c060c0877882cf0db40b383c307762cca0b3cb230792375a0afc017071101ce3d88a168047008c039804b233a059c8cf402380e6008c0af82a706021524189850b02d642b4a2193d10e790c4e27a8bcc860301cc0af82a7060232542a1816b04da4cbc9f2430180e6057c15380230a162f3465384cb0d9a13547ac85470dfe0a9c13486f3179a47949c886af27ce09b465393b30c7e226c1098d8b064d057e011807302be14440b58543192a143c5e6812723ca4df427a90ec82bf008c039850f02be12c403980230a1e057c94b826b0a22151c9f282a10c8a4df4228844d1bea28bc44b415f80e6008c28785110e02151c0af92fd142e173c54a415f80e6008c28785470a224f9438082a126fa308401c8fe121da06e46498fe526a1008e934802281a7317c62a8ab880470c040af80d300460dac4b2402386020c4c01d807302be034c27a838906760ce419e8cb10046225c3ff886b20b24e0a069c15f060201cc069816b0e02439495b40d386260a84039815f0a92) (ReplayFast.packedGroup 6 0x1b1c40786b512862e1243ec1a305b621f44c048798332199e43485be85bb2284316887905ba042c0d1819d0ce606643338efb112e0d4c88b85be8ccf06bc08581a30ce60664363880f0fd616fc1ab918b17f234ec12a81e9168221f216ec10b10f20b7433981990d8e203c3f585bf069a0d4c33342dd8ce6042c0cc86c7101e1fac2df835711f20b7243cc62d004619cc085819924461b1c2cc880f0fd616fc1a6835711b221e45fc88d7033a068c77d88a891b3042c0cc86730d8e203c3f585bf069a008c931810b033219cc363880f0fd616fc46c8bf906ae2bbc4a148d9869a008c1d286672315235e011926311c6246243cd2631219199e9318896898710040ec86668217130c90e810a90d30d3461042dda316232215ed1cb17f1076e29a8bf8821703d408581db217e23820edc10b01ea1b0c0ed933f1c0d076e07a86c3267e03d40d7810b118618b40ed86c7101e1e3415b8d3b05ba0b4c1288be91c261c4447b91e70d0e152ca4081d921060af216ec0f5137d0ade3168c0483b742fc46b410b8c5a03d436182b711b20b7443486c7101e20643c6879d267e0b940ed830d02163bcc4e642dd91b20adc31680f50d862fe44d1933f0c5a1b1c40c879d101e1e3433582bb109e0b7443c48d9856e18b407a86c313221b1c46c880d13de4cfc56d48d981ea0adc4c8862d035e0aec3638bf9101e2d5c3c690bf136a2654709871103b21a1ca4089f4856f243c29a82b70c5a2f84363880f10321e343ce81db81ea06bc0ed867d217e0b7447542b78c5a03d436188d9121e14d44f786c7267e203415b88de921f19cc3168bf891b319cc31680f511b22fe2473c1d91bf523263398bf8917713f45e948af948e19dc4b5470f86aa1c3a44acae31129228e46485310a66231a43ec1a5176d21ce29e8aac802300444a941978b56065a3f0c1a50fc1155e380855690b71c048d547d5897240da2f8c6bf0be11dce2a1936e8e13026c7a04605a2a63cea29ccead1bed0dde1d2860484bf152c3b9425d84ba097a198cbc3053d0ab604d833084371ad4277870881eb130c31684c301ea086c01192af05761b1c40787eb117e493c2db421b8576130c07a8b8706ee42fc10d917b0d8e203c3fd8ba917f212dc29c8c931f96100445f908b0a9a479c156887e83fb07f42ac475394f2295c5ff8a6c86ef008c85f88730576086e5c386c7101e1fac35a918b10ee086ca1f89e12922274a10dc92b2922246a07ac4c3004650f415d887d06ee1a1c07a92af217e329c7048e13134a269c5ff89a281eb0ddc343887d01ea19f4a1e82bb217e086c13690490a721d4c6538e131889086e34386f70a9619f40be821b20ea3dec7ac87d486ef21f41bb82bb00464abc7048c728cc7005c9d1437781ea19f41bb8b7f0cc50dde15d80f510fa30dca1e90bf0cfa008c0ec885b22f60dda42dc6c7101e1e3442d875286ef14e45d7837718d51f56a2c86c314f61f523a9ce090ea521f657780f490ef243ca2089cc90b71b9c6228c0b209d03d6a1e80f50c5a130e15d88b881eb008c07a92af03b503d607a84c30d8e203c42d87eb16ce0aec92748638d86179242dc9670d86530c7888854898703d442d82bb21ce130c4278bf905a242fc4e544c3857619dc5fc82d1217e276a07ac87711560aec45180f50d8e203c3f58b6710c6130c63948638d8e203c3f58b6706ae423c85f89cc81eb0aec45382bb14a21b1c407886303b60aec5fc82d101ea13a485f887c81eb008c6288bf508f2128c4ed80f5010d228e42d896710aa4dcc788485b8576216a440c3570b7d21de01188738a0230aa431c2bb109d076e36190bf03b51c3e27d870e903f12dc4ce478f81222df20cbc25d032d1cf6983889e8d2f02a4110449181221242157c4150f2a14ec1578b4b090e02147914459882a1e545a594e708f6116215dc2bb0fc221cc40f42bba17e487415d441992ce443c4e942bb8576218c3a5930b035e18d401142bb8d8622043a586971fd6106415d943d0f1e2f1c36288190f3a21dc39e853113ee26ec42ed10f12bd1cf696d92d31dfd0aee34b8feb0d862dfc6208bc711021d2c34b8feb0832175c378826b0e7a1ac4362880f101a1e343fd8e0d147e1ba412781af02d619bc090853101d221744dd82bb14ad21764998ef312791cf696d86c5102a20343fb87811dfe262c39e82d105d6217239ec73d13bd220690e886290ef2e644ff486390c621ce011837906ce4e8a431c6c3035e0aa45e6482da5b63062412d18b25b62fe234bc697287a207e36193968d2f42fc34b47d58a1a298234bc6c303b61a5c01192910f1f2dfc620473d96aa278234bc6c303b606bc43b8ba504d5106630e925501b1076e45781db0d2e09ac44086b10e7a27744b08419104a1f54375878f115a21cc1758ef3105a22ec074854b1146207c53d83e4903f14dc290469783b622bc13582570d621a5c011936312c21cf440f86b71175207e492881f11020adc439469783b622bc4c682fb0552338445d819b10c5076e45788e708321cf4135825904ae2724011869722ee1d2c4bd81f1150e1a540ed89e513620bac41848e7915e09ac5e789c8915f2d74695826b16ba4e5c01186b104ae4d8c98e8c6b09a61bbc29484e9152a22bc4738d290d92316440748af8a522fe4527862d115d2a563358a9496bb09ac12c825716ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c189416385da03d49bb86c300de0aa40d7867b00b609b40b1854900ca49fa0b1c6c300b601bc0d782a901ea09b416e8f9502d2058c2d982470cf63e740bf898f0c7a2b8216ec5b30d86016c03781af055203d413682ed09d219ec2a4858b246205fc31682dc86cb1524032927a85db03d403781af00b61b0c1768365055214ac520877886cb016c03781af05da03d433d8fb321c90bb6361806f0552091c07a81af00b616cc176852b074a12741b2816302d2103c5ee93c2881f366c6a5841f0c8e176c4c780091b4e103c896903908ce1efc7c6436581ea1b0c03782a905da14ac24e805b0b66162c1b2826c8a571b0c2d986450c5a36921b2c54b035e19ec2a49231281a05fa176c0f500de06bc33d805b05da161471042ed80de06bc36182a900b615242d9826d0ed248c47e092450525017e33d8c230cc2017c61742b59746198207ac06f035e19ec02d86c320c903ce3c486ad0e6101be316805b056a03d403780f302d6150c3808fe5233d03ce15a80f500de068c0ce802300b60bb4992854706ca09946ff80f301ca43d2176c6c314f60bb2190c53d21aa37ca037c2b501ea016c2d9832100de46042a1816b24624ebc92280fd059901be2a1816b24621c049f2806f19ba22a2190d115056a16cc42780f503321b1440787eb0b7e0d3461082ed856a016c362880f0606041445584e70ccd0ad6361805b056a3edc011832114f63edc01182ed0643152486542ed8d061524011850d05da38ac37990e5209a0c848bc945923e10bb634185491b4a1bcc19090e4856b016c2a480230d860ad4380916702d632fc24e91f50d8a203c3f582ed28c622fa176c2b500b6008c24e92650a961c0459391e712720bac4a242b5804619bc1b78e090cde0bb433a82b50a561cc402d452b8b2a4d1c9a542b585da19bc363880f00b60c0c08285390b4e0ad446b908f05a24b64295887691af139c4ec42b5934e274c16882b48a730bb433a86c7101e1fac2d9853924be31bc46b8a768a73405c4e942ed8cde1b1c40b87e500b60bb429c85a70e6114e64b3853912da2bb446e45398046016c29585390e610bb6337805b0606041447088e305da139c49b48e389ce2502470c935127e0bb617582ec91bb4d1c77a466f80b61b1c40787eb004619bc46cd2af0332476c45f461b8c360f74309466f80b64d0c363880f0f1a0c0c082866f09ce4d5a46bc52b211d22a674a92e48f870e5451a4789882a4cca398c549082a1e548ca80ff1ce1199e5268c0314c513962728d328a9f1ab480742ed9d1e2d1c73f405b8c5a1b0c02d93650d8e2034706805b035e153c2d386c3055a1e541768687096e3dbc4c18b3506aa0d3495a88970fc612744c2454f80b61b0c9b2866700b61b0c17d85b30c7a153c02d8a0f0e2226fa333c05b0d860bec2d9863d13361cc44d9454f85524db21b7d0d70a020dba272c1eb1451016e316805a843700dc135405b855a1b1c40787eb00b6476c9618199069a1e2415684e500b61b1c40787eb23b60664341821b217e1b1c407866d0d6e4274950944110fd086e02d86c7101e1fac8ed81990b32237410d90bf11d5086e48d82510435016e02d88be89cb218495e86c7101e16cc02d8a7f09ca1adca498a7909ca1b1c40785b300b629fc16c8b8100460ab498a8a6c89cb234c02d92bd1255016e156805b0dce008c27286c7101e1fac43e8fa500ce4ebc33385950a9d199e14982ed03ce2aa2033c06706e6446a2a7cf030b71139601182ad22ce016c37486c7102e1f9440787eb0d860dbc27282d912de199c8b394c30a9d13968b3802306de1b1c40b87e5101e1fac491866722ce1b0c421854e80b71394011805b055a4a841b7c4150cf612dc1b78f59289e052c766405b8046139402d43018b661fe202dc2ad00b61f0c43e887721861b1c407917d0c8e22a470982eb060211cc8f348a98d8e205c3f2880f0fd6274c27c854f0ccd21de43b89d890fb07a48498e2f1bed21de15a87110b4e29da3e1c2ad0d8e205c3f2880f0fd626a4333854f09d2431c48b46678f2a1a1c50f454f8d5a165435787c304d60d344d6405b855a2fe4363880f22fa16cc3338aed00b613a486b8b7a80b714ec20a8bf90cf6191c36388170fca153c1808b6d01fe14e422c829305da1e540f58aa900b6263a29cc6ad0b5a16bc3e1853906e64bd2180c6c7101a1e04407878d1c260bac60582510e220c0413946678d8e203c8be893889cb459c15642ef896e0bb63ca90ab05bb1a1c9cc42b58d8e203c3c68e1318161a1c0ec9106855b18b446c82ad035e19f42d982dd02160664333887d0d8e203c406878d1c1a238c70d86a115e2235c0ec88e1056a23945fc42ad90ee042c0cc88a90dce3bd437485b300460e9433382dd0d8e386c40788170d3e16643f587e5149626842df9215143e153427982ed05de159c2b482ad09c921de35b85b30cce22a4363880f11b2042c0cc86e71c36203470688d70dd221da454c2dd1152238e2d988fe91bf0d3454148d98c5a16cc33393410b66213c16e88a997522fe2333c62d0ccd1d4e0f48b428ccf1d4c08581990ce61b1c40787eb0ccd1d4e085819905ba488c2cc87530ce6042c0cc86c7101e1fac2df8357101a383491188a911ae246ca1f89d291af19f412a909503d22402454c10b033219cc363880f0fd616fc16e835710f2) (ReplayFast.packedGroup 6 0x1cc31f90bf03e24184770804b244e012404080a7001e0be408181a70d0118be314862f14f91a064bf890e83e301cc1bd8c21217e142c01182a90da21b5c31f81f10d021b3c92d87bd07551a0685f863f0046385c13586b107560e841cf808300260934036819487570bec0c783aa83e306fc011850b0e7a1a040f8473d8c7e4782367c63f0d2f008c8f046818cfa428a303cf0b15a5069e4ab81a71f110dee0398023055218fc1bd876504ca166c44b44d389a6135c35486ef0db50dee31f8023055242fc745837b04d61aac36d86ed0dfa22943038ee10d2e012a303c2fb043e0e3e0c7891e86f73a2c85f863f00460aa4123838f114a0dec36d86ed04d64c3c357925b18ca012c91380ab0c0e227c3e7459b972a24021c7c63f0dfa1b6c1bdc6ab04d5087e17d897f1b9233940e88b1683e318fc2fb414d86320e3c41d411f90a6219c988888280e7047c9ec8023055201cc0a686d90dae1b442e4920f196e091c9838e6b037a0634569414d80e6008c154814d0cf207c403980230552053433c85a125fe047c10f925503520684132837b0dde1b2c19f80d1113d0dee33c8cca843f19e42d086d50b9a483c85f873c829b01cc01182a9029a1a040f8c5c90daa332a0a6c07325fe047c9b493d900460aa4123814d03e2173c8649343114a1f3c3ff8e61094a48840fbd18d251d07c65bf826b0ba61aac974414da5fe4f6401182a916761734864826b114a496c632407380460aa403986d90b92047c039802305521b5c36886d9048e053428581f1035209943d8905083e3008c12393d90d9d05369ec83810996469c4714073823e4f6401182a903e2168433c8a37029a069493686d5238601cc86081f702fa3c2c126821f0647020483641f79942433c191414d83e228dc33c85a1023e4da401182a903ee06a40d085cd04ca0dec2cd889f004605cc123814d0e96098c447474ba7b245cc252836d0621166e33c873886f7091c51b93d906f6307c8b984a502e61ffc188c319108107de0f890bf0cf216841358257113d07c608f936927b2008c0f890c1034a1a043d98b8d261e09547898f45007252542cd88e083e3047c9b493d900460aa40f881f7035206842e685cf04ca171c3a587bf0f9e1ffc18884450de61b2c5b243119e8a39ac252946f0b0e040c18847cf85f61a544cc47bf80462cfa3a5c8a50e731bf485146cf9512244a0fbc11f00464f649b482a903e242fc12388e10b361f3c7a286950d9e298401190bf05f651640fb89b9128e217a367c02327b242fc12388e1151e1a5417d818f1091166e17d859b0baf063c47e459b8d2a2a3c54241f1a6d24f641c0837b04d6173460f84a515ed047e01182a903e24bf408f86d90da2142c39790c90352068413288f6823f008c154811f0b423d3c3a586cf03520684764411f83e24bf43f0802305521a542cd876504ca047c5f885d70dfa1b549a188a509620bec4cc45d78eca1a543f08023241e129461990c90a86049c2e58fab09624a6423a85e1167e25fc50e8db71766109c6e0411f84ca1d9434a80230fc2091c97e82a91202178408f86fd11c9047e3b281a9020a1f84011920f023e2cfc17d897f1b8e372c60e8d571b6e2c6c627809d016e1ce22cdc0230fc2091c0f890bf16fe0bec2eb86f125f223842cd8bf11079166e97c82470f7e154c47041f180460aa40f886d90dae1b4439782650b3523de2e28b648b373084285872f034206a45b285c5214507c60f881a9034209943b28023055223dc4808bf10b3612c247bc1f1035206841328023055223dc2d08f4f0d9e2d92487cb6f108124060b385530d9e1ef247bc69500461f8412381f104ca1d942f088f7167e0bec4bf8dcd1aae074c58d48f7804609940d081a90552166e36785c316c907c63f080230e961cbc85f859b05f6091c0f88f2d17e220f4470c69505f617844bf88499aae33a40e68b1a83e3008c3f082a9048e42fc17d88e10e9609ac98786af24b607c42eb86f10cfe23dc48088a510923b8491381f713722ae2480c58928ba2bac8018fec91ef1a5417d85e112fe355c67481c11a3523969a188a505f625fc6e548e3a85e2b4a470c6ed0daa176246ec2fb107b063c47647b18cfe38522cdc7b109ad13b627688aa843f42fc01191fb043e166c11b81d9107620fc389883c909307cc8ea8b2e871f0e3c424452b8d5214aa46bcc1319e111be684846f1a2122a68e58f6e8f8718cc36e472d847a25c22c7c4830b1d035677880d48ad71f0c529422b82aa15aa0c0c18104561cb20d3cb7116e60e9c4f18c7513c62dd45ec419f833e006c0d390a6881724b463043998732102a44ac13f27bd21de35e86fd0db91efe8019455073e0d0c28f4179a5221274718867f06e225440bc460f8c1e37a23cad3a1234d1cc62d0879486d70dac1bf93a08cdf2f7431e8305048e1a545438d6a8ccf1adc89c4539802a003c00b91590a150dce2a3931b239901961b98065223514ae35686b1281d0df69ce837d09ad125e7f9838709a5116e7268ebf08b5103e33d90ab082a0ad2149d11b1cfa0a4a189c67b082a1f8c24b8b4b0d5a513c855814b20b10bb60f3832085bb3bac93e426183ca09820b4c4a50b660e0c44a81f31ba9058e33e898f142903d603781af0cf6016c36180f502c605a42c390e482d3077420982a90ef1058e0b1806f00b6)) (q (ReplayFast.packedGroup 6 0x22940dc8a6081ef13b40de40d380460aa436c86d50092187401e826b04b2038c12b86af034e42fc0818e4d0c0217e40f888a502c6070c07b827901a503de23b84a5251e3884226922081a703dc069857d04e226144c38983096613dc4d741c3838641e20f8c023007a42fc0d3826b00920aa436a86d92192225c2a181030bf2095c35786b104f207c49ad93af073242647bc844d0b2507c62a181f10d0a085c23b8fab109a12a210bc18f09da15f20f8ce4d038719f40f6866882c725fc13c8ce5162e06e40e18d168207008c15486d9007a09ac0d390bf112e09e441e403d80460aa402486bb007a1b6436b8103030a1ab42cf85a902c607c401d838723ba3f7a0f8c023055200f436c8049020606142cf8c2102c5061613286bb1d2617fa0b1c10304ca008c15480490d76444c01e850b0206099401182a90dae012435d818515223e9c29b8162830b012401182a90d7600f436c810304ca297435985a70a161d940c28e930c2a3bac774816f05fe42447398e7d040e083c9058a2f0621061644b876500460eaa081c10300460aa401e86d900921aec13586b10d5e2da4610817d86721d549704163952244dc2c7414d8d761cbc9128a890371040e01e802305521b64024826b217e096428586b10c5e2da201ec0230552012435d803d04ca040c36d86ef029a2c7c26984d1030a00ec52e84bb253d053601182a900921aec08186db0dfa1bbc376803d04ca1d940b1814d222605a60b391370961058e13286bb0b9247dc69381a920a2393454891370931040e863802302060aa436a8049007a09940a688a50c661d9435d816323024b04011817302d244dc814822482d305cc8148b0882c7229401186330eca1aec0d190071cf605cc252816911122c220a6c02306f9040e863802305521b540248633007a09943b286bb029a2acc0819181258205f494c936b152207c40b1417da3024b04011876524a605f40f8c5411eae2cfa0bec023112e05f41a7946f0a6e163485185191d9e1a12081c6330d76008c0f8810325324dac254853715d5040e01185d70346401c749855b0c3a1d940cc92532122081c10786f30a52225c081834f226e15b44768217027204f455d434f8aa6162c28c8e54829b008c15486d5009218cc01e82650eca1aec2bf876923024b041a785410de6225c0a68589286a3e6421c85228aff008c15486d5009218cc01e82650eca1aec0d181f1200e0d3e0118897029a05f67d381031f5616220a6c2fb031e23b454891371645040e7d3857f1522154a01ec0230552012435d90bf007a1b6c377826b0d6209645b48e4d1f9500f685f80230552012435d826b0d62096401e8173029a3b8402593d9010202a474581950206229462f8b77069d0536011803d04d60aa436a80490c6642fc13c90c7114a05340c782470bed05360118173114a063c6548e7b02d2222201ec0230552053413586b100460aa402486bb0eaa00f20b1c8970952154a01ec023055209ac61590bf04b2095c35786b10daa012431986bb04f2058c44b803d21461bc4342817d08724ab20bed09b15d63e9c7758fa51e0900f60be86f10cf62a041c1803d1136006a0bec6f314d21504726838311b9058e615825904ae1ac431990bf0d76008c0f88383112e1a04a37816302fa1bc47e5818f1c9a23b20becf13014a063c254847711d9058e011904302fa02940b146818d62154c317ce4d2559181e0e781d315b117fe3598e0b25c116262a9903b0b1117de6a98ce5039a2c5a2ebce7d16850df644988411122219c44182e51791085e47681f5181a0df4442821705ca0b5c41d437d95862a7401385ff044b32bc65a83ad159d085e44288bf05ca3944437421587960ec458941bd85f6175a0a6c04b1e5a029c039c53728b901260398023055218fc024814d27b24da410a803b06f6460411281ab112e062c0de8171042e1aa424b437b84ca00ec0ce837b0dae1b446638ffc86f705c418a837d198e1b2c8034215809201cc0a6817127b218fc01182a904d6496c1bd8c0107060c5460f86d70de62b4c10a859b824e2254092437b8c7e4f64135925b0d2d085e3ff86db1cc21bf40fb8126829b0124039863f00460aa40a6876504ca225c2cd86d10f7a28bc1bd8165a192160c0b282171ef10dee2858c5d0949059686485831ef21134619414d8c7e008c1548c67034e053431781650dfa42fc135925b0756400c5f8860722fd0596452850b02c905360d38c670c7e008c154814d217e09ac92d837b043f2294285821e86f718fca2f85f6834f14f497c414d8046091c31f826b24b62b4a024c0730c7e008c154804927b24da444b81a7007609940a68383044a401c34186cb0da21bcc22287fe829b069c1328049007601cc44b936927b218fc01182a9183e0dec0ce8dff029a1ffc7f984a486f7008c154803b0356062c86381bd8dae1b4426587aa834f01cc44b862f00924f6431f80230552069c1c18a89037a2b4c12381f1114a142c69841f18dfa385a0afc00f02bd069e317863f00460aa460f826b252e496c25281f32365053636b86d1099a0cfc46b404980e6008c154837b0dae1b44610804904ca1ef444b850b0eca18fc517920b0af6160c92c80230756069c7f282130299069e3b292590c7e008c12381a7212239f40a641a7848e4a649b584a9089a0532024c37b0046) (q (ReplayFast.packedGroup 6 0xf54a368ae68163015c6868083074a02c468783bb075e341c7998d088163015c68680830bd202c468983bd0c6502c62f483a5030a17a40418d15016218ce79a8d068c0f1bd468240b18c0e344402b8d0d08ce02241df8ae70152027c0538cfb1722322421480b10ac24d7a303c0571a1a119c2f483a50112020c04092671c9a341c685839b077e108400b801315ce3964054809f01c2322467d8b91187202c4114812d1da517a61d280571a1a05b468483a70bc34f64683456d8cba0afc28b8c7d0d3902c60148e631991029605b8f2480af022405880a5015e02ac67d8b9119122b9c00f80571a2a181c0e6804119920e942f4862f1f1647c43198d0922e217842e686d30e42191467b856d0446342c2348eae8c67015c68a80b119f602ac57380a51722181c7c5801f011201041d281848c5f0f0c1e683b71a0e344c3958d088bd304c42f48d111a1e0f0c1db86331a0d181e0578c890c0e18ba319d42b1a1118be38d875f0e2e1c8438a874d01562b9c0578c89014a2e440588cfb01122fdc08791fd20fa055c72d8cc903ea0c2467b911f030e341415590f11f8631e230ecf1d005207d40fd8cc90c33373c67b45e9826204bc6888fc71a09015e02b8d0f0bd202c467d8229014a2e440578c89011211cc0988eaf0f6a1c843ac8bf7021e41f411e815688e33df4573405788e2341c0588cfb045202ac57380a51722007c0578c8901120f0c5eb871500ae344423981310f69015e04480ab014a2e440578c8908e2341c573801f07862f5c02b8c790212241c5fb40578e2e1c8438a84711a0e02c467d822901562b9c0528b91003e02bc64480890c32425c3da8d05025a30e40608057084e17da02bc05700aa07ec082913119ed186623685f78a36342a238c0b119f608a40558ae7014a2e4400f80af19120224a398d0908e217dc68783b717ae1c543da8607825604b42ffcc790bf7468461c45f7a8e6342423880b119f608a40558ae7014a2e440578c8901120f8c2fb8eaf0e4233642f0c03b1f1617342f0918103ea41f45fb45f7815e322409885e99a2215bc55a45e1870e175e20f85a5a4022fda2cec5a5037116663ce910e86d718cc1b54593a88601ba1a4c8750691163e3c981870efd16361538cf300450b2e07e81e9059503ee07d84bf289d03ce079934285db19f41108fcf00c60bb22c4ce230575082e7118411041515fe29486e5241a4afa1bfcaa913390dae33f86bd23ee4a442cf837f06d61acc5b285a51dcd0b2e1658a728afb0404447456d886a129486983828a33024c75544f79b56436462444f5a5224a4a276cd771ade13646ba44e184aa2d0a269c01f004e2ac21d8c0311fa215d2065c6ad0d5e032a1c4c4cb07110dee1bd84d307720ec456644d399660f2c56544d1a492467a196d09f293d0bce87481eb05e606ec19642b5856a147a179c6bf05e60a84270432d85420cb225dc6bb0dc112cea2c941c89334c7c01e93d088b31aec3e1445584e64e2c37d443d834a0aea217c6951472190402385e11b5a008c36388a90dee203c40a880d0ff61fdc706842f087a0b844f6443d887a28b44e28597156630242f4443d8a9641fc2ce8df90bd2143c2718c692342490a217c2db004627ac5158a3305c2166433689c30ca90eae1758cd087334dac126437d87660df21c7c72d14150df658e804086f713d456843318d4e1abc19893e8869f2c0468281cb1af10c5656481cb19150c460c78d78855f008c15441d3a7520abc0e981cb19f90abe57c81c915d109ee5e18c270bf609ec5b4427188d23b2a12ccd1919ce07046aa425799220724645421f92d605544a7421780de06ba102cb61115d017e02f80f283e314ec33d82af08b103fe35088e715e1017e29e867b082a1e248ca80ff0d5a15d402f41c3a23e40020dec6b70cee1fac3bd87e716ce10bc10241a78c46165c2f641858bf244920bec461084220720b2c0ab013e11520b1c3a715e905363cf923a823f0094020948701263232021c0e301ca003c040804280930124428823d10c1034e4b3823d13fd034643682e5110d012611e888c807b008c15480490d7600f40688cb70b3e18cc0c286330299034601182a9007a012406880d3023e034c35d826502c600ec1bd81ab1f3a062c2ff4163a39a1ab40c2411f84d6319c6218b6924ce39347ac40d38db2431a068c023055200f402486bb01a60994889811f02c6059428586db0dde03420b2c6bb0a86034674985ff0b4e16ac2d4802301a2195c59f416380460aa402486bb01a60994889811f0eca058c2858169112d058e01182fb0552012435d80d304ca444c08f8765007a1bf436d8165112e063c0b8411f80460aa436c86d50092034c132803d023e008c3f780230a862fac94c936b0fe2021a08fc6bb0eca047c452889700460bec0c7857d226e23b208fc54300460bec3b288970b1244dc41e40f78426091a069c0230552012435d826b0d621abc0698b6902fa00f401182a9009242fc0d3826b01a603dc285825704f2047c0b14171965a29bc58a83bd1621058e0c78102823f091c7af81b928be1862081c10319ce35540e68b188207181c57c81d119b503de15486bb0db609e437e88a5071e087a069c03d04d6095c35881a7217e008c15486d50db2034c0b883150de6331ca198447087a147c2a5811f02063e3c79980f68207) (ReplayFast.packedGroup 6 0x3c7438a871d03ea08040fd879f0fa2332467b8fd71cce3454323865d1f0e342a215c35d010601641618c89225633ec0778ae701623c740fa820103f6332467b803b248a17347c543bd88c2342a1aec41f00b2015c68684231a1610a4683833b0a2e020c1618c89225633ec0778ae71f1641ac66c42c381de2b9c00f80611a1e016405880571a1a15945eb87170e361c843af8ddf18f2169421185f681df027c0538b91191203bc0ffc10f17ed03be04f8b9100ae34340778d070852018468780a71912159405880891fea1ca43e8849481df03bc3368d0881df027c5c880a719120184687805900ae343407784231a16146c63c8109025607fc07680b5017e3c9c61c41ff8eae1f447d740ef80ae34340538c89013e2e440308d0f03fe4042030c05900c234241618b9101de0ef468380571a1a10a41ae43bd9d3203ba1aec0a71912015c68684630162022455a855b03fe1232077c2c300c2342402c80830166450464440b397222b9c02b8d0d08c602c40448153077a02cc39187510eba1f2c11b8f7d0e2a03bc2468ddf084617dc63c40ef80ae343423180891516158c2d28423085a342c28d8c79021204ac0ab80ef0f6a0b7ca3b42c380b2018404f80df1a0e028c57080b107d2225a06fc09f15ce34240588089004a037c02087150e3a1c643e880571a1a028464480a319f6118c05880891742342c28d8c790256425c0d8907b1a0a34542b68cf681bf027c1a6805701620fe444b406180b2020c03080df1722027c111c0a315c1037e041805924ce341c05880571a1a022421480df19f602b411188291a2a1a6c68380571a1a10a402c80b10112180c28b8d0b08c21234158c55b1569088e64481ff8f921c842d240df80b2020c03080b1046e225c1ef8ae080c30f74607900280b3015c68680831a2201642b0855d1912343c05380ad15ce33ec0308d091f160f740c283a11eaa3952030c0810106015c6868d110ac232247a98b91014e2b9c0568cfb0aba343c0308d0b01be107c2148d0706763e2c66c85cd07d2117206fc0611a16020404180571a1a15846448f53172202b467d80b103fe07d410081fb199233dc6e78d150aa2037a0ffc0810106015c686856119123d4c5c880a715ce1194058808915ca3d6a0efc7d1091d018602b8d0d0ac232240568cfb0102020c7a98b91014e2b9c2328335084601844fc81b58e3e01e63cf840280c3015c6868423016202240fa820103f6332467b8e670c8e338a02cc0571a1a344405880791a1201845c880591912029c0568ae719f6007c0ef8d0b036a08e43c741df814e2b9c0568cfb06ba015c6868465016202240ef848d0f9233643908f5b03ea07ec30c41df815a33ec0538ae700ae343423280890106020420f84290856341c67b833b0446107432381df1db21ddc7579189026e30e463c80c101c1077e0fd82230676077c87c817b199250ec25f906b1f15016602b8d0d01621c241ae80571a1a11940ff8ae7015233ec11382231a0a33dc32087c90f6e1c8402c8d0b066a108c201405980ae3434044865d085600a466481871cce0ac40fa82c30d020162215c41f08522b5419d8d0683ff0d7434380571a1a119405880891516007c1de87230f96123420f8423085610b42148d0b1a0e0cec56a8cf7045a20c40ff811500a50d7668a835d19f602a457380ad191202c402b8d0d10361f2c1dec0b10e323df21aec0571a1a11940588089045235243e387b5105604ec2ff406180f2342468880b100ae343405180a119f63224030835d1a2a08a4384435d9a160cd40508c89014633ec04f8ae700ae343468880b10d0e0d741de8d0686bb00940be84210f961f242de91ed039a1e943db822306ba1fa47c343bd9a1602846448131014633ec04f8ae700ae34342388cf704460ef441044718072028c04f8cd9041a49142e68ae080c3028c67d80571a1a1194058806122890ef62ed94e680c3028464480571a1a1f2c3d68655014633ec04f8ae700ae343404182290446345467b865d00c210741978f31100101860518cfb044633dc1148d15013e018203ccd11077a19a4685834100f22e4404f80a319f608a41118d1519ee2b54030c0611b9e336203ccd1100ae343423280b100f21c8c39487190fa2190467d80a908e101e668883bd0cd2342c1a0807915ce02a40538cfb191208a41118d1519ee175c56a40798cd2342c03c80b101121a5467d80ad19122fdc0878ff91ef91a561a082290446345467b8ad5083e08e47ad468595461c72340c10918f119a602b8d0d08ca19a43e487b70e421a0467d80a3015a2e4464484230b491a0602b8d0d0452345491d8d070e563e2c573866d81060ce41ea839a8cd302c402b8d0d011212342118b910146451467d43bd80ae34346888465077a2e4405180a119f6190464480571a1a195603e87c68c8302c402b91451a190ef602b8d0d1a221194058808901060ef461c813b0f6a1f1c24684291a0e136c2f4cf351a1d0ef602b8d0d1a2211940448083077a3224053952515ce33ec2f486339056468463c45e98162015c68680890f8e12346a48f8b085234543958d06836b2b9c00f8cfb00ae343423280b10112108c3c7848d03ea07ec3e38cd919ee20ac0da911f18f20b0c68243bd80ae3434688846500fa02c402b8d0d01121c543e3848d0852108c6838d0b1c9a)))) (q (q (ReplayFast.packedGroup 6 0x5620fdcd0d15ce521c38e87d10ab60efc8a281fb19f50a2e0428005063d09061008d070ab6343400282410ae63444232828b15ce0ac61ef804a85170efca4380970d0909061008d070ab634340028c8904822b9c0be82e31a1509061ef8e4d048230e48d080528483341c6868d0b0842118404d855b17ee04b48db8b91139e041456f8bbf0ec108e68ce8b9082fb521c79f817c84472b9ca4387171d464812100cd071a1e2fdc26288aa83ff00945eb41fb8aae3ca2058c3d507a6344c0589384836338a457341939fa2482a0c4c41f087e0ef42464177879e448a099c1330e821d343da8fc91e960ba413782ab05f234120aece291a0d056e7be808b2065047e23c80251a120014049812d15423cbc6af8715051a1d343da8fc71a0a021c16f814b1e9631e2084cae71efa2b8456b8edb172103be098809b0f961f3432a87190ebe3df45e2815d172208ec6648edb19f5030e00281b1044e345480a8d04817f2b9c38c8f7d17222b84058ce8915ad0286a43842106660282054c1f31a1902868de8716813f2b9c04b809f063641346828eb119ee2b8466c85cd1cf9027e01c8005105e11448768cd881130f2c44b40818dea3452030c1771c121b8c538405d81222b9402a405982823a140724057a4e630e2029c00520563a646838c7917ee041c7938d11003e0e941f883df1a1a11bc04d8561013e00a67708b90803f012c002c005003e31e401483ff172100a600f8c79000a028405f8c88803f016400281050645001602b8d0d000a34442328059011200a45c8805d1912029c0568ae719f602040308c39003e2f040548c78803f007c75c872500fe08e402940a9815a33ec0538ae70162088c78f4081800a344402c8137027604f463c8c391a0a0a2c8794061818649ca02ec0291722015c68680051a22119402c80b1011202042b080611a0a017461c809f1a0e0014688808309c6136c2f48d08813f10a49a28ff480c30014688813100ae34342b08029172202240ac80051a2204c402b8d0d0ac2119405880890eb21d843e8848d0dea108c68a8eeb1a16197411687b48053015c68680051a22119402c80890102028c0508cfb191200a402e8d050612089c66b86330eb1017606191348053015c68680051a2202846448561014633ec04f8ae7016202240418c3915be1d743b0871909c61f4408f80ef1a123524683903d0bf23452002c0590162015c68680291912037c0028d0700ba2b9c08f80250e2a1c5c3a68721015231e40848ff5281601845c84109805232240548c79017f041c5fb40a9800a341c058805700520174573811f0e2a1e7c686851b0585017602e802919120164040809f172204240028d0700ae343404f8b9100ba01640148c8901be3fd438f874d01523dfc1608c39178231e2054c0571a1a027c5c880051a0e3fd4392875f015233ec02c80291912037c04487451a0901760028d0700b200a464480df0162015c6868089020a017463c80bf0152027c67d8b91229a00ac2148ff51d0e1c94394875f0fa23e3468a84d11a0a0c94184822702b6279c411856508c6343c1ef8d08817f017463c8105000a341c02c80291912037c05880571a1a2b9c08f8025206a1c54a058b910e9a01860518cfb061234147bf80ed017e30e202ec105000a341c02c80291912037c35786ab0d6202c402b8d0d01120184573811f206a1c645c880a300ba33ec5bc851b19ee342c230907a80c304140028d070052322405880571a1a0224054809f19f62e442148ff504461c9c394870b0fa23e3468a84d11a0a0c24120400580520014573809f233e00a4644800515ce027c5c880611a1e06241f580b11205062602c8081020a0426084906d18f101860028ae7013e2e440148c8903fe0014573806100ae34340148c8900b2037c7f7875b0e4215940028ae7013e2e440548cfb011241bc02a818908460cec68540df825e04b46828f7f1871018604f8b91004e2fda002c0291912015c6868083007e07ec61c812d000a343c2b284dd1a120ce41cd83d301de1c6c3af922b03fe0182059c81318f1001602c803f005232249338d090166028c67d81fb187204b402b8d0d08c6022406f871920f633dc0c986b1040234140d88d15057e4eac063800481bf02c404480df0081080601f80291912499c68480b3014633ec02b8d0d08c607ec61c812d0612425c3ac82b102b907ee02c80810186094c073402986ba341c041912b19f602047a98b91014e2b9c05880571a1a00a42118d0b0676146c63c818907fe3c7a0c4c05903ea08040fd8cc919ee062401d92f103d900a60588f7d0e2e1c8402c8f1d005207d40fd8cc919ee062412a81ec86bb020c0408f531722029c57380571a1a0d7463c903507ff04345fb435d8102020c7a98b9100ae3434214912b19f6029c57380b11e3a088e02c86af0d561ac40fa81fb04450b0e91d8d0a84472de467b40ef95ce02c47be806184462e4202cc0611a1e03bc57382c31722028464480571a1a159402c8d0908c62e5c06fc02117ed016602c8d0701de0b0c5c880a301060ce41cd83d315c101660308d0f01de2b9c1618b910142322402b8d0d0aca028c67d805901620d3406f811f0e3a1f446a4817d1a2a342c1a08e4d207e17e41ff42c38856341c1ae808300b20b0c644912b19f603bc57380611a1e02c402b8d0d1efa) (ReplayFast.packedGroup 6 0xf5402e405580da041402a8c7900d6344409b8bf70172343c7ee87370e9a03b2036c09d00ee2e44005803100d6344402a8c791a1e2fdc002806d087610fc5f68d0d1a0e0eec2ae84c5011613fc26d86c303f630e44218e45020e3222045cbf701721f6c7518fdd020e022a04ec06b1a2201860308d0e801701ac68880771722343c200800b026a3434066806081173e5c644406b811601dc5c8806b00d22fdc221844100aa31e4002809d020e32240a29228813b01dc5c8808b00d601a45fb81751a1d01ae5fb8d0f00ee2e44045843f1a0e1314016843b1a1a0eec20f805518f202e4002809d00d604147ee873f0f4e0d842d9906904d902765fb8d0f0062088a045cbf7013a341c02a8c7900ee2e446878005011600c457383c310261934644408b813a341c02a80771722001403681050116322408e81f881172fdc687805518f202e409589d7011634320fcc0050c9a048204ec07708562e4202ac05505bd02563d287cb2021015604a8d0d00ee2e44687855d013a07e408d8c890262026c0ac87610fa2015440d41f9813a01dc5c88401012a343409a8d0f17ee41d40bac43f1a0e2fb4262891a813b01dc5c88401012a343409a80311a1e15742328bf7000a041483a841f087e341c01684c50776027424687cb0f4a1f7426c835b06c213fc684832f00b611f46ce93a1052d027604a8d0d00ee2e44082809d03f233ea09acae7012e002a04ac0771722100400284750876146c6888515026a041483a806d1eea2b9c0058013012a024c20e8cfb191219f4826858702e904d628e80771722146c688843b1a1e0c949de813f20ea3d146448ae71436341a03bc077191204d468882c10a3631e2160c077191204d46888bf7021e00d4687808b863e053c1924077880201dc0458d11000a193203bc0770582007e1ed801e8583343c5fb8035020a043463c82c11872136c16f4323800a202203bcd091a1e01dc19184dd18710c8e00281411f0101de6848d0f17ee0cec19183f31a0e344c2628341187201dc2bb8f991c8a1b8c50088ad239603640378f4f114d0d0626e8d08867734245fb8035020a043463c82c1063730e427182df8a363442160c51b1c96391429b90b8826b10040458bf7004e343c002808d0262043c2af900b006a107c26c8d0907b604d2045cae70116002a09ac47d0951033621d948d07b20f6c6898ae7012a33ec66e8a9881230f5c726400b9a1e342c5fb8ae70042002c686855d08ca2e5a040cbf70282051c0598c888017343c573800508ea002c2558bf70042001420f843b086e10d421c8b911a0e0f0c020815b0e2e0414087810d0e42322463c8175209a0c6c67d8d050c3a0202005cd0f17ee2b9c005849d086a2fb468383c3098a2242005cae7000a02440058e3515c22b5c1e78cdd1a122e4416f82c118f102462ad8d0f17ee0084683926107861314020871b0fbe136427f8d09254e0d04a678d131e9e4b72030c4d91a11013622284a70a7e0e0a01acbf708ba34345fb802706fa343c0268055006a2b9c7908f7c806b033400288090069017619d9206806b03341be8d0f009a2fdc0138d0900ba107c01a80cf0e6e1d34030807789b23442030c33b17ee146c7368c791ee23c1c644813500ee341201acd0d06fa0134066833b00ba107c01a84c1070a0fb40308d0d1a12118c1be8d0f009a01540488bf7004e4f22030c4c11a1e00142ad85650aba3224688814500c101766868d0908c60df4687804d00aa2fdc013805c80ab0ebc1e58d08809b0df468780cd1a1a02445fb8027000a342c21180550e461cec067846f15ce11c41d2804c88e32fdc0138d0d1a1e342c211809100aa1ca43e8846109d61232237c3c902b50df6686809117ee009c2378ae706fa342c792910a86fb11bc57380cd1a1a02445fb8027009e10b46848f2106f911be74c80cd9a1a341c7fa87230e762fdc01380cd17ee117605b80b90bfd10a62318429074e0172216c3d11c9910ae002843f06761de48a343ff886a09344138c8887a7001402643cb874a39321decbf718f20434573808b000a341c81a89071a1a343c23a82c38b0612aa126c24d1a12001428d82c31a2109365fb8c790172041c095824d02a634241de8ae701262fdc63c812b020e11d400281590ab6129c1d28812877b31e423a800507e250842538d110af60b045c88031024201b21aed20117210c960028ec086470cec01a83e724110c7e0958bf7017230e418f8ae70126380c3a880ec863f30e426e8e271a110be604c874485c7136468742df800a0b0e760814709c630e2160cbf70ab602e409b810d09b2343c2c18c891bbe09363ad874f01d9090627185fa83f700140fd880903f60ce42ad8d0d17ee2b9c010809704820e6c22f824d1a260f2c5c7424d9a1a07ec19c82411c9a342c145839b0906344496f8d1508be2b9c04b8bf70042156c0028f770dea391c68287c90e423364160824d17210b065fb8491240207d48238c88849b0ce401c9101070a150442d824c8517107c211838500722e42120cd0d15ce025c5fb80210ab600141d283d100821c6c38e875f0fa209043c884928483343c2ad82011a22162c26d8141187108065fb814f028a052c61c8c8918f2041c56f41fb8ab634345fb8d0704020904094828b15ce521c04b871b0ebe07ec2328d110ae6052c6448c79020e)) (q (ReplayFast.packedGroup 6 0x2ec6834027825e2fdc08780a920fa0be40ab81f519f60c0c122400780aa34140978bf7046a001c68380b31722009c04680a901ba037c0d840dd800e341c0148d0f1a220e9406e8ae7076e419c68440dd874a001c2f040b3800e341c0148d0f01ba02cc00283c9076e3434684844902ed037602a8d05046a04bc5fb80dd15ce008404980df9d2e2f5a06ec0071a0e015468282350052343c688800501ba343423c8e6108920f9c2028575094d03760978005013615945f98eab0fa2033608281891ed1030e1ea919c817b109c5c140078016342c0148d0f00aa34140978235012a2b9c5fb8007013a2e440468427290a3aba003c0291a1e0154682812f046a02545738bf7098a0d3468880070136023404c8d0d172233ec01891831fa2344c05d87a10f52211468483db1c6e112c66485d909ae288205dc00b1a160ccc5fb84c5005a0d7c1ad85b5083e337466440078016342c0978235012a2b9c1998bf7098a00b47658eaf210a1cec3d28ed90eb20d6c20f8427172200c483a8c71020a07d417c8fdd19f6001c8998f9319ed02561e180931d2e07fa045c0b918f101dea398d0880ab344402a8151000a3d9202ac0291a1e2fdc686856500aa2b9c0108b9680ab00a46878d0d1a22002c6858bf700aa342403b8d070842025405d40778052343c68680051a2202a45c890151a2a027402a8d090016342c19a80771a260fb404540bb8842509203bc07721ed022e054823880ef1eb43e58fae80ab00140a882a480533444014805500ee022c054823902d9022e6888055000a11e48ef40779a2201545fb80050116033457380210126010438b872100ee11e42b784a7083e11241ae407797ee34440668ae70042024c020871d0fa21c543a687410e32022c0058d0b005234242348d0d01522e4401c80bb187202dc09680dd0f6a01dc0a5815118f234141748fc28177344404580a9172200e468680291a12002c6858469066a2fdc0668ae70042024c02087150f520e4438e87d10e3213a40028a8b029e01dc09580df025e31e468280c121e640541488d15067e178c00d817b0e0a02ec05e86a5096901de0058d0b08d200143da80c3010e33ec2438d15204633dc03b848e819b022c02a83d281532fdc0878034812302340498bdb1721022e002808b08f2015404884ac8117002c68580291a1211a419a80551a0e024404587c91a1a026c5d040919a0e01540058d0b005234242348bf70ab615bc686809b084205f42468ae70f921c84900823881171edc0058d0b000a46146868479094e107c201405580aa0e940058d0b0052342419a846917ee00141f183eb07d234345738d130136008402080bf0e2a1d443d4874107220a3480a8d05025e425ca7a8c2f0296053c63c8c390172041c7e18aa10e26037202ac3a50016342c0148d0908d22fdc0028d0700aa11e41f883ef15ce344c043814b029e31e461c8107023d0156014805480db2b9c035d487029a1c5202acd070016342c6868421013634248d481628053002c685800524ce341c0148d0d013601541d283df15ce0176a43871d0fa22e8202ac0050052499c241839b0686015480781fa80ab0154002802901510156241839b000a00a425c81fb0a1500a6241856f07ae12b2005cbf7001600a4644805d1722043c01a809100ba2e440148c8917ee043c01a80551a0e00b4005824d083e4184573917102b501760148c8901163444098805d08763434045806d020a01aa059cae7013b0e948ce406b80ba10ec68680291912022c688856108ca0274684809b083e002c0358e4d091a0f7c0778ae68117027468480291912002c5fb8e4d0a360e94045406d8052322404d8d1100da15840ac409d8052322402e843b1a1a2fdc02a8d07019a31e405c812b020e03b407880b3013a001404381511a0a08d411682271a2a33ec32e8209151a07ba078c029019a0174220812081db118c04d802d19bd033628d80b380ba10ec68680291912026c5fb8d1100da04c42b08159020e090463c409d881a0172045c3df18f2204c573405d80ba2b9c83a808b0052146c29e812080bb0174686806b011600a46448bf70a3602ca045c02919120174686809b00aa341c68881310ac201b40ac810520ea2b9c1df80ef103501b602a8d0700161d7438c948715ce01b47f48d0880db0154683875d0e32521c5738d1100523224005824109c6014e0298c3880d7015468383a5074e3934684405d80523224005824d07ae5232014c00b000a01ac5c8802908ea10ec161402980aa341c00580051a1a00a45738097290e1c543a6805700ba342423e8e4d07ba344c7cf8c39010e193493a81290286344463c8ea91a0a119441582e901e1017602a8d0700522b9ca43871d0fa21c6404b806b1722002c0368c3924e601740a0800f18f2022c09b8d1108fe4502045c46300aa341c0028ecb010e120468a9023045233dc0b18cfb00ef107c899406d800a138c3268d1080af2fdc05a80b700ad00a6014806b80aa002c5fb806b18f2043401a906100da0e94726917080db002c02a8bf700d631e4086803520c22b9c683802d02b6107c1de406b80ba30e428d8d11000a138c684847d24e901560058bf708562e442168d0900aa00d4087810d191231e418d805d818249ca02ac00b085a11d41f183fe801701dc5c8800b0062027402a8d07087e) (q (ReplayFast.packedGroup 6 0x32240058057005246847d6852b0a4d00a600484831a22007c57394731a1a025c68a845f187204ec0148cfb04521bd475e8d0504de00b69e88edc8053345400484831a22001c64480052082181a00fc009064600a4687801f1a1a002c6858bf71a0e00b41dd84c5231d00a600480050561007e00f8009800e322402c8d09000e32240028c390012138c26e8d111a1e3ec40828ee11722418401a400995ce002461c8d09000e322427184dd1a22343c0a28573005241640b6402997ee00840058d0b1a1211a40148d0d012e01040ef871c8053001c03d8c88801330e468480071912002468684e3004f42046884009883e002c6858d09000e322421184211722341c01c8ea51d3e041408e8c790012025c5738e4109ba343a004c48917ee02dc0058d0b1a1211a40038c8909c613746888d0f028a3904573816d0042010404f81330e29001e00280070262002468680a9013615845c880291a0e00c420f8f69020a05643ae8053000e002468680291a0e00c4013854b0016342c19c8f59051500c600380091a1a158404d800b1a1611ac098870d0052341c013805500a6453c68a8229006233ea029c027001202a45c88d0900a646740b640538e320024686809b17ee014c9dc8ae680ab00240038d0d0ac2026c0058d0b0f96391a018c00901522e440148d070072001411a822f1a0a33dc899820908a2113c8104029804e00240548b91000e34342b0800b1a1605f45ed4027800e002468685610136002c685846b17ee0e940138d090052341c0168333084205f42468ae70f960f7c3d294231a1d00a60138d09001202a40588b90804f001c0148d07004e0b8a014c00b1a16001c0048d0d0ac205f403f4027874a00240548b91000e34342b0809b026200141f583e9017e1d743e580cd02b1002600381310016342c5fb80271a0e00b4004802900620e941f883d715ce342404980410e3209c2018c031005200240058d0b004e341c1998bf7005a001c235813100ea2e440308d09012209c402a87190f6e100c1a8804100ff014c5734061800a018203ac333084e06d490040619fe2004c23b8767089a101486840558012002c685800708d604c40488eae806300a40138d07000e04c40058d0b17ee01542ad807517220184049809915ce33ec018819280c32fdc0058d0b000e04c40138d0700aa156c03a8b910052491c0304075884e46da030c0290af600245fb80271a0e00b40058d0b000e11ac098854b15ce3b2c38c80410a3e45c425e8ff080ab00a4004800b1a16009c683833317ee00b4003846b0262001425284ad083e11dc0488ecb1d5e1e94390835b240245c49238b908053002c68580271a0e001c23581310012343c04a8ae70052343c5fb800b1a16001c0138d0700c231e4235813100120254573807500a901de23b8f7280eb152c00584d921e6342423b8ff107420d0c954907080c302e40838fdd23fe3dc2004c007000a0024573802900a62f8c6844053800e136412084e300a6343a014c3db07e20182004c075004e341c0058d0b000e11ac00483a500ee34246af84d909c6343c61c83ef005202046898cfb1dda0a3203bc3a5000a0f5c23b8d0f09b630e40408086801300fc0138d070016001444b83c522e2344c23b83a10bf220442fe8d1500122a4411a822f1a0a0afc67b4029800a089c1148d05201a3452013c00700ee51cc6848e2900fe31e40a9809d0016342c0148e2915ce024c1d28027000e11ac09885191d5e156c3db8aa5083e129204ec0c1028e0014043847b1a2a08a411a822f19f6341467b91311d36467a03fcae701262fdc013800b1a16001c23581311ee23ae43a6807f0eb2055c181823b208633ea014c02918f202740a381b10016342c003846b17ee0014010809300821c543d4879f01d6021c23d84771a2a342419a94710d16102204ec00700ef30e4271807680532fdc40981b0804f2fdc082810f1e8a2e42003cd110052002c685800708d234242308d0d08da34540138bf7013a2b9c22f8005102602ea04ecd110052002c685800708d234242308d0d08da34540138d0f17ee0f6c7148d07098a01540a790031fe2061472480172336344c51291cb01cd01565fb8d0f098a002c6858c39016e467405e8b90804f343c00283a50c5e2b9c7148d070782344c5ef9236800f00a468780071a2a009c3178ae700aa02a404e8b9080ab001c68a80291a1e009c3178ae702ba001c68a80291a1e009c1d283a9078234240c28d12804f001c68a80551a0a04bc0148d0f1a222fdc00280b315ce00840498bd701be1c5c38d8227045a1c843af8cfb185e009c100814b1722159463c82091a1a041c4838e611a0d02ce0038d1500aa34140148d0f1a22002c6858bf7000a0374059822719f630bc732814b199231e405c8107018654347148d131a0e16d41998fdd06be1e9c39f40c397ee34440038d15000a01546828c2f029631e408380b9029e30e409780291a1e343405489d71722137468380c31a11037668884870052343c0a98bf70136023404c8d0d172233ec0188eed23063f440a58d131f5238a41d88cc90bb24674683913f0b6a435c26288a6816734440038d15090e015468280291a1e2fdc00280b3020e02ee63c814b010d02ce0978eaf0e421ed43ac802717223b2c3d28eab05f23fbc2ad8cfb1a1a3e148c183e71a26) (ReplayFast.packedGroup 6 0x1b1c407880d102e38343f2811f02da298c0ba815b13063be20bad2d51269047e167811f12b6056c4ec411f859e05d40ad811f138d05d608f895882db19cc1ab8bff023a27620b1c53d05da48c4190415d84aa2d120adc2550ea5045e315870e816f164c08b815b016e07d436182a927fd027e04f90c682b7016c08bc0cf101e1fac8e580b710d22d9a079c4b713aa03f419b837325e102de2c980b703ea045c16a82d102b603cc4ec84e7273d056e47984e711e103ce2c9811705aa27ec364880f0f1607d40ad8a6307ca03cc4f8415ba6aa485208bc1172396297c33a8bf8822f01bc52f867503ea18b407a8bf905aa38145048bff13ed02de0cd810500b607d42d98117288602da08bc05b23960b6433a8bf90a5e297ca1e810b0d8e203c40c87eb0f3a476c2dc8595022e0bbc50340b785b219d402d91cb17f23bd48c086c70a5e297c33a880f10321fac3ce85b90b2a045c05b8a04822f045c78b40b7a592207a028c05100b619cc8e5815b016e0b640ed40b782b602dc0cc805100b6472c0ae88f305aa08f406781bd101d057605b81990ce63bd402d91cb0a5a2ffc15e88f9119e1afc5ac415b80a2016c361815b1196033c29688170fca04d42a68a5b0ad1056e02d86730a6a0af416b885080a3107c8c892cb00a223344a7821f071e107c35a830f0f32213c3f340518cee107c9659191016e066435a86eb0fce1e74407815b00a21df411b815d047a27f4527415d82163d849648f9d096e460461090c726a20fac8358a9682b723d42c880cf11b502663818c128127024c04c8afe82b345247ae866482af35146b78309193d05461309342829f22f431188b8829b1734889401f803e1a6a0a3cee11d4208820a2d009178d050e1519439007905060d28266826f04dc0a08c87039e323a0a0c1c50382326a09bcc83190207246424135907221440aa8858822f0b5433a877b022e4fda099c1c3057504be33987eb06ae387a017c02f0a2104b621e886082434abc9928a0104ca127a08fc6e90a9a13ac183411d8fd64d1c2df410d89f616c2084c6c5102e1f948e490e30a9a2d4c347868d269a159a048c6fd0121015e02f8056820f48cc2ce40ff867a0e22038cccd00e103c625e8a2681df09bc07a40ed8b56441200ec693003903ae85f8bd4805700ac21440e78a0e008a06fc6dd0546128401e40dd85c203fa067d1cb0d8d033604c81808187080c2618274817f0d9c8b240bd8b3a489205dc1c7000902e620a867b15ba14ec83981a911aa189463e857d0a4902ce12a8269055e42fc32286430b9a172c62d90fa81474f4401182471ebe3ca412a82af2086021c05180b9058e0a0413f8be5217e03dc05981a3033a095455487d910fa33ac13183488167008c12381f504aa3ca47af82af010e028c05c8be50c8a244405682c704fe09bc82190bf081652cc0d1819d04fa0a040f980bb1662098c00d80b3068a28ec5b18be710d610ba004cc35177633146348009100502eea32818c8173008c1238207217d02ce009850f06d902c62d1819e80ff0b6403f40a185461af412991e5200d024637f8984805f00bc28288c0805f00bc05488b8805f13a405986c5101e1fec3f580b1074a1304050809105e643a445f81d90b6e476c01781991ff6523c05bc41f02150246274809101661b1440b87e50a0202dc42590290a5e472205bc0b10142096c28087ee8167472c05040b189d202c445c80b3214102c699880b081671fac058887f012202dc33388a101ea472c05988d8816f0b3c2c9888c81670244333836f114102c643f809109d2212c16980a91172016c8e58b6b218623fa054c3751841028607a82ad00de027e282809d85524c92048c5011169023e1ba86351e9d023625b90b48117008c9cb4081a7ae174a03fc5350cee201203dc07b079a0edc6de407b964a2c6203cd3b7160101de00a8ac480eb0a343a1406d9ac2348c0e38b2a80d7169c76b40618a021eea02eca3d042a36e41dc8b1480b302340478c9a80af2e349a14055a36a1382029d405161d010662b800480730b844544035a1e63bf4995852080634b8c53c4029933a1d52013c25f0f8a299200fc48508f60fda005c1a5048d00266ed8bbb084e37ba003c257195500160038c890062107c0028d070012009c1e78d0d0016342c2118b911d4a00e400f8ae7074a2fdc010809700821c5c75181051d3e31e405c80cf0e3a1f4423080291a1e13ac2494031803e2b9c01383a517ee008400480051a0e0f3c686809700821c743e8800b2896342a002c0291a1e009c1d28bf7003e2b9c0108009000e32240058d0b098a0284686847707b2344c0e88cc9000a1c5c7be810917222b8422b8cdd1f7a440a002cbf70052343c262801f15ce002c68583330012009c01083a5014234341ec8d1303a233240038c89000a1e8c751835b083e109c5c88a45020a046c0458fdc8053009c1d2801f15ce00240058d0b07ae0f446868d07012e0172013c007191200d4686802900a6009a014c0351a1a00c40148d07003e2b9c0038c89000a0f0c7a88d0e80a700d46868031003e2b9c0038c8900a63df414e8b9080a7002c685846b00a600a4683833300f21c52029c0351a1a00240028076806b002c68580291a0e007c03640318052341c00f8ae70012002c685847700d63432014c00906720e6c24192df000e))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc39a828527b20024011824729ce101c3ff850f099a144450980710de6161406b837b117a18a45558aaf152d003e0d285cf00220a8c00986bf0e6a0a1414093d90012008c123800f0ffe006459490650949003e00882a300261afc39a828127b2002428784cd0a221bcc90585710c1e003c00a40198012008c3ff9055003201b2009c0130b8e00ec12981a116c900668e588c08027004415180130e6a00ec9ec800904a6008c19f9113070e006472b84350ffe132c7ef8e4f1a3a1acc3ea865f1e1e0cc40518f0c8033094c00980110546444c01d833f070e1514023873527b2002401180191f3a06ac9228fdf031603fc81787ff088e19bc053814526cd0066129911300760cfc1c38545008e06740bd91dd0d064e6c68e87d509d214440ac920b0ae20a7c0ee82db177a230400e8664802700ec1298013200e004c0088009003200ec15181ab0c8a03b200cc011002600ec9ec8253033a3ff4129817b0012006413e82db05463fcc28884e923ba397c4888615118200763438e8e80330a8c7f9851109721a0c0048253290600a48ee827b241617d42b889110c1e005602e86f50d99004e12985c722b6171c00485cd0c22068412990ff1cd6171c00485cd27c6004413e81a50b9e0a8c9ec825321f6143c06487ff24a646bc21a8e1d2025004612980110d7e49ac0db826704860054009815f029a171c25d88770a7100560db86bf27b20024129824300260534771850f25ee3692009c25323a60272008c25300220a6414a8e9129410046008864304a6004a008c2530022004e35e829b1d222cf2008c25304ce4f441298e9127b200240118fe71d1a00441258ae080234f645838141080a011c02686f31b1e2c341db8da50b021442007d1cb0c75002600480150032003c19c924d04a6008c94f803b0025003e19c8011249a094c011800f1e664da47468f1b053d00660048339249a094c00c93b5003900662ca86ad001200549ec8011067249341a6825300463ccc9b491a1003a3a342f994a30b3e169c897800f2712057ca328497054613a42888f5f1222330434191791f723ecc0cc80190d92203c3f585bb2422012c1188efe80972b1c5538113108d006615188c0802b002400a8019003b3ccc04280e080333ccc0088339249a094c0118e8d053e06dc1cf4011802200642d78f3303d6226200cc011067249340118019001e51a40258b3322b23ccc00e8fe2809751a400783390b4e16841c6947d22f5004619c924d0046004402580770031012e0258f33090a0ce469b839e80974c7c059401186724c7c92682530046012c1668269272e2d340088199007606340af80c9092e1acc274859512222304118934b1171012e98f8339249a07940118019001e0ce40119397169a39f403d815f070e151422d401984a643fc009cb3d272d00260048019002e094c1a1801310ea0e84041804b17e20d1435e805902ce49bc28740598012094c0c183448013061415181390166002402c818504fa0a8c926839f0a1e14442a792e0827300240118e8d0735016602c8085073501660c28ff10312002401182a301660bf2004d24d04a60e6c1cf9227010a00240b486010be63d8a004c39b010a0614151924d0a1e1444004854f198500260c282a30a1e0e6c22f808501063934913839f25be3fc49268253004609bc14f8601294606dc0b88dff02f61c1c9ea891106d2454401b800902de04140248d651aba2e9c81a8afe801304e402c8009009208d4a5c8c0683130a8c01193f102cd06167f881850096020c1cd4185873e2c0c92682531caa17cc3008f19137a417c93541838d7a17f432141819d2651d20bed29920b9015617d936b00a905460a88d3282f70a3c6ff4177833a06dc0f391a480830a9c2c68040814f4124123402ba44e012c05380ab1b3e46745d68d8f27b230446c1891d005505d653d86271795024e0d9887080f7083c922406da6ce01b444b807b076e40744454059812601645c4416d93aa388a0b1c25503d219f485990950a2a0b6c8ae8664824f3f6432b81e51552060a08fc2550591045e35d9282821b0f0c44b40e781ce49a204ec01718521da202fc05f2685026678191da809f1b0c0378217009e043404c805a809f02dc4b78117021a027402d88970a5a19cc2a3862b06a613f424586c7101e205c3e087e508664e9c0278153024d045e05b80f512be01bc02d8217021a1b0c04cc5470131043604e80f514be058c08b8a632676047c4cf8a19230e18ac27d810d101e203440c86e70fd61e2c3c0879d098e1a7c351933902da16ea08fc0f5022e298c04e933b14be19cc44b810d8c56043208bc09d112e047c52f811682db0704737411f823e03d4521411f82da18ac08f416d813a225a08fc16314be047c45d4163813a01bc0b689ff01ea01bc4fb8bff0c56225a04ec06f02c602744fd80f5016e1b244068e0d02ea05dc4a482b7129505de07a821700b601bc0bb899105963a744da4177842e016c03782b713263a7416589b682eb02740b1816d81ea01bc4f882b714c5027604e805a82c7016c0b1809d80de1b0c04e41638c5a1b1c52f811f101a383405b88c901ea05b402d806f042e056c0ba886310321e744c08ff716be3c547b7854b02a608dc3438c3702c505d607a806f13023be44ec416d92b64b54499411f81ea085c03780b7059e) (ReplayFast.packedGroup 6 0x316046808b05762b042e6809d018a225a063c08d017a027415d81a901161b0c44b84a500b217343218ac1018b1d9445b4059912e3d3c7f18058817b023404e843d01160aec0d488d504d102e611e895e81630aec31290b6813b1b0c157408d917203d4361864500b6225c31580230d8e203c3f5808d055210c49e888b30ce626046bc408d912e22e431580f50d86191402d8023035e0e0c04e8a4306aa047c17d808c813b18ac363880f0fd61b0c339835316b616fc6c1819926ba095413c89831b6902361c189811b6902069638fde806b142497b83b5079a2c12007c00f2726168433c8081011a00d49f593ba811b02e492a4035912e02c437785a10cf202047a79255011a43341c28fe3215e400428f852515ba2754954869302962de484382c51ec2263c30581fd157e00d4879909d0af21ffc71b809d06ee055c1da8058813b36545fe8ca31b362eac2118990806b15d48a1400f801e3d3c1b385a10dde19e40409255011e00d404e81871552006c05e897304d102f632e8603018e149204ecf4f001e023c01a8367283a18242d08679010249543128620811f19e4083809c806b003c5b492550cf23d3c1b385a1141a023c05880810c2a1a4c05e80c5000a1bbc7328ea1006a035c380817481af00149b580d501ae072418840d79a9630ec18b40d59d6e4bd2062c3fd15c2513482140bd801e1bbc7a783eb018a15c401a800513d202f40e58b0b09c62ada062c08f0162143205ecd8f03962c12058cf4f0cf202c405e86bb1c92003c1e887d6817b1bbc2d086790102495405e900121ba0ad205ed2550c4a49540d08f4f01620d9c33c87390b4202049e780c50b4219e4629889e816319e439c86ef1e9e168444b91a301622ccc06a8b068163168433c80811e9e495435d8e4901ae02c420d90cd0f2a02f206bc6bb0cf23924058808d20a6452c28f40b18d7619e48298f4f24aa02e4398836b0162041c5f384bf24ce42aa06ac4a5080e1cc2062c6ff0dde4bd495592c502f9030635d86fd01bd01ae363880f0f1a384c605868700d500f6004803c816b17bc2f686f519a502ce02888ee8147016c45c40a188e61a440989154813b5164a3f408b804600240d74071844e4a2a036c4f3021101760cc82ec80b300ac583404da4ae185424381fc8097040449d40478ec6438201dcbb11726072c54d40298b3e12cc309401d8552353200cc0fd16a214f444e4015a4060aea009c6b50fcd003e822859f0c6a004ca308f4f002a4f4c2e886ed08b21bc400791cb252200640db8029072e4a9c3068047003a00ec1448268808f0e5401b8f610036078c159403b8dda192c1948f471ecd00a631a8f4f0b3e035488c401d860a03dc6a18d2f1a8e353c5cf84270c9e296200cc6350b3e411435f8f19235a0e54711401584b609a2009c36706f24e84134400fa08a18d4009800f003211ec00a91d08033167c31a801327c61dd400a8d8f01da003c00c83f88027003c31a859f0d7e0e543068f190026388c92a4013a18a003e00786352522167c35f8613223234dc00e92a700260f5c1e78e492616518482d8c33246a45a463b8978803b0e542cf86350c2619e40408aa90051004e31a8d9f0b3e184c94892a7003a0f44009401d8c6a365c948859f28c217446c192350dda108463b845914b1004e31a8e491181003e00780130b3e0aec31a80ed27c6363c00a80d5003318d42e780191b2e120427a40198c6a0e942ed94710f5e1d1c12e863521f645dc13780b5018a03246238eb518fd005631a867904ba09a2009c00f0b3e0aec35f83950c1a3c64711400f8b3e0aec31a9291074a16cc35f8dad0c2644643ba8397072a003c5868d9f08ce05146d283d128c23d3c6c19235083a009463b8d691b2d003e1eb81451b49002644b8e85001e00241518c210a1d002674282a300464fc4742800f0546004c00a8009164249847714009801e00242588e8505461914007800900461f8412380491ab10056007800909623a141518023002a19143f082470092356457d401587520eb4007800909623a1415180230c8a1f84123804915f9004e74282a30046004c00c817309e240a400a40198026003c0048e85243a1d942a982a3094a12c401186450b96419200ac00f001208946578cb5176a0e9c65d40139d0a0a8c288400f8026005400486bf001e3a14141921f2359004e00a800900260064822801d0025006600c801d8546191200cc03b0d7e094c19f85f1013a4b3c00d4013802a006400486bf27b2003c129826905064f8c30a85a71dd6004c3ff847b009a44ec889808a80270054004800f04a6006435f833f04d20a0c9f186ad0026022c01d911324820e1c06091dd0a2215c492140138d5a094c00940198d7e094c15180a11c92132c80c86b2802b094c1358253002a003c7428287067e00ec889838716b206740bd91a1289e347200ad3d9002a003c98f8e850506008c5a682470032171c56940199d0a094c135800f17360a1c0d0818c802b190c2e68b3c80274d241354011826a02dc444400fa43a004415193d90012008c00986a90d7e0a041428735001e011c00a87ff0032410c0364019804607dc2c392512509005600882a300261aa435f800f0d4e0d3427480190332230400a840f046100662748199069a230447f801585e222e2007c00f034a173c00882a30026)) (q (ReplayFast.packedGroup 6 0x20647b791e70f1a1e043ce847302b627349e29403278e37f478a812b0199017601c800d042e01bc0ad803900de1b0c02e862d0d8e203c3f5806480bb21fc01c806f130618b401c806f13fe0b3c363880f101a20643c68e0d0f3a0c2c11b805b001a085c33e80dd239e488c2a5805c8073510c3618039019e203c3f591cb00ca019e00b88a080cb4fd40504039802e290c006803900ca523c03f406580ca510c9ca406584a600e4006828f002e3154067880f0ff61fac8e586b50fce01947808a6d0b6e476c21281992116194c0ec880b032e2d8a032c0cf101e094c00b8c550fd6472c0328f0321bd019600b8a6b04a6003414780650cc62d8c0bb887a80cb094c067880f0fd6472c0068199033a03145b286bf14d500e600b8c55019e203c3f591cb001a1ad4085819923b616e486f85950072068c0ce80650cce1f9c531890d121603c41bf40658072510c69d4039a396005c62a80cf101e1fac08581990b72165486f800d0346067445e86bf2659007e16b88190f3a205c3f284f902aa4fcc115830d061e119409e80708033055485e401781ea094c067880f0fd6472c04c88bf006a003407a80cf101e472c2d986c3002e18f40328019003e0d3420a800d0d0603d412980cf101e1fac8e586610b2a3c0c2dd401f8b6618f400f83130a8212747da401fa186515400f87030a1a364c1fb401f893a0fe47708e2480331a0c2d9863d0032430c3f594532a6a539c0a3801f1f7245e4787819907f6143424e83f9069a10fc2dd8595205d007e341945329ce051c86185b30c7a006402c81bb2a6a196c32e84072546143401c8ad28033430c91783630032143400f4065a1863edc02fc2a11795005e006803501ea094c35f85a70d6605dc00b40398d0640bc1068c22803312742a0841308a5005e0338b6480231a9c0f8400d8b2600e4067880f0fd6005c05b855b0022094c00c80350c5a01ac006805f28c601944f0406b802e02dc0358039019e203c3f5862d0032003401a825300ca518c508406581f601942c7826a80d7005c05b855b002100e600b80b70ab603d4008401792aa005c01c82e10c5a1b1c40c879d00920c2a01cc00d12890046008803900d6033c40c879d101e18b4129808113fe04bc4fb40818c5a0034040812f0831020642e89cc807318b436185b3011a1db492e8039002e1ad43f3800d05f616cc67680810d860aa40468d7923ce3dbc2a5868701c630f426d84e31b4602761ee8d6e81032d3c4c140398b66213c335800d0b6603d45b68a7f132e00d401c849d06ca1a1c0bf80ea80230064008405f819e166440c401180b6472c00680170b6602dc4a689d900222f42006c00d016e020404e8a5f013e02cc465853500be256a059c00d010202740798a5e813f297c296852f01e6017c463409d8602003402791cb002e2fe2040c00d009e472c2d98017010229fc5fc4081801a4d0c52f805f009e033c40787eb2396042c7958920801b00649a180fd001a1dca017c84f0579006600c802f00bf430c01a402f896e14fc02d85b30216066404086bf019e203c3f591cb006a22f446f84ce80330064017867500b6033c40780170d6a462c3f3402f80b6472c067880f002e16cc9b988a3005e300c42a402f92c63bfa00cc019005e215c29988d2805f016c8e580170b661fe45fc4019806a127402d80cf101e1fac8e58b6728c60d343f188be802f4b4c00c86e7002e472c067880f005e23e408e834d04a604bc47787eb04d61b9c2d9819923b616e4468859505250066361939700be006200bc6c305524f4400b8930805f1b9c2d986c3006a430c035804f2396033c40787eb016600bc090406ba22200d200bc62d0b6609bc077808d00de016c04e86c7101e20643f5879d002e027c42785bf00d602f41ab8a9313ee02e418540bda73e034c18589fe80d709bc4c183571579005e316826f00de013c2d986c7101e1fac046809d01de444405e862d01de09bc10b86c7101e1fac4068781013a19f40618273036601ac00b85be80d709bc10b86e7185a19cc0358a5481871a841288c2d0b71005e1a685b30d8618b4077826f011a01bc02782170d8e203c3f5809d0cfa4444061819d03460aa43bc80170b5a15aa062c5b30b2a169c65885b8818709bc17d80c305523382061c26f017b260c55e80a18ce6220204ec62d04de01bc0c786c304de06649ae824f0d8e20343c082fb04e606b40e08c6d1a8247a4692408b8d861ad442185e50186512203fc53d01fa2fac8548ddd024e155484c927726f101b60368a4c80b30674987403fa66200d6004801c80574afc474401d811a18c4015801d0116008c36188970c860aec56085db087a091c36185cd25fa191c3638815101a20643b58e0d0f3a00d401f823b047a08fc49c88d324e24a5405092b2807f17340cc81d7007e0aa43b840358d8e1f4c21e82bb035206846ff86b512aa23ec03f92d713ed0076318802b011a0aec0cc808b0cf2168421e80230d861ad47a7921927d60d3471186c7101a383400e89f712aa030c67688fa803b16840d481a11bfe3d3c1c086b30046091c01a823d003900d649c92950d0e50748579459216100ae05e809d011a0aec04586c3018e00ac0628642805706a433c88971e9e00ac02c8fe3241600d2062c08d0116031c04e82bb035219e444b85cd1582031471f920b0655) (q (ReplayFast.packedGroup 6 0x15c464d8c250136119424687c70f9a01f43af8cd705ce0c2a00bd1cb0d86422402f4015801e000415d80130cf216840d0889e8027000402d82bb0022406c02b803880230044009843d003a510c3fe80188023007c00e8001002619e42d0843d0022042c0d080152886005c01a8efb019e20643ce880f0f16094c3729213197a00ac98282db09de4704929834d01aa04042b5402b825a004a00fc01d002610f40089443019e20643ce801f242632e40248f14803f0074009843d2886230c00cc013002e004408581a1006a005477d88c4802b003c000801d002619e42d080110216068421e801505e6227a00ac0150022004c21e801d23962ea401b4015801e004c00e8011087a033c40b87e5239600d41d286e52426005433b806d14a90056469801912dd004e00a8011003a472c06788190f3a007c00692cb0002203470680130cfa1b0c38186f3005623fc5fc402b801a058c9084015803e003400e80cf101e1ad400a803f005646443f3402b801e007401586c30c7a00440858253006a000433e8061280207a417b804509361a9c2d68905043a33e41fc403f802223fa015c015003e0034008801d019e203c35a921111fe1f9a00ac011006a003400a401fa8860072009c00d00260144102895d12124c4c4f9401180de007c000867b1f76091c01a849d003a033c4068e0d04a6003c36181f10162105400887e30d5a16bc31e815918464d24680401f800200d4861841f003a033c4068e0d101e0e9400686b5016225c453a892714ce524c00f9443132d0076000800f01460aec21e80170b421b0c00e81330c4a106c9d7938e803b000400780a3057609540d080170d8616843608b64802b444448a4013801a4644032400f80b6005c0008679006a02fc15d81a100364ebc21e8635002a023c31280130c06007480092910b4e2d948b2834d27f61b0c015800f0a1a4fbc02180e51a3e0ff2007c6790c6a427485182a9001d00ae79e8ced03321b0c28a8ef704d2029c0159089055100ae00086c314be022c28689c1266e293c65c82eb192900760f6865d020252a4026804a802710f401a8001002e19e405f82bb0342006c2d393af16ca507488f810106b24fba000c03f00b60004054801c8003016c21e802b0002004c9a19352802701ac000c05b0026000401a81452522297c416402b806a000403893430056016c0098303252201fc06c86c7101e1e2c03b82d912ce01744b740779246139c48d4071807e000452f80d900d62fe4363880f0f1a19c44a2864925cd01ae0158303000201ac4ec931909ce274a035c2d101b21b1c4068e0d007e00044c58e9d12dd004e0008a5f01b2004c035806f0baa2fe4894897480d7004c01f800100b610f406c86c7102a20343fb878100d625dc03883ab127101ae06c806b13c21c444d7406b8d8e20543fb8a5f0ce201ac5fc407196aa24ba035cb551315004e02d843d007e000402d8013268600d415d801706e23f1403b820a80270364363880f2686297c96d801301b21b1c40a87f726a64aec5aa897505b224a201fd4430057000402d802b0cd619fc03580d917f2297c01f8ba8805700ac02d853b0a5210f40d792db057a01ae02d843d267a016c21e87fc805700043618fbe8003016c15d800100de01ac02d8071006a18d488887fd00fe00ac31287fd01b21b1c4068e0d101e1fec5248bf9170222fc2bf8a6a80ff03644124071800201bc035805b006a42ec06c817923164b6c01bc7fd17f1000602d82bb00de42742e585cf0b8a01ac01b807101b200d400b8c9925b62fe47b081a10d86051403f82a104ca2d9436080011cd24cda000c001022204645c48bb91f2a0c742c18081152d00060008c31022a2fbc7ca831d0b062a9c040c1e307f101fe5d68119182101c601a87011f8a44448c5406f887a016a035c05b087a041402d80d90576068401f806b12ee29b401592db14ae14c45fc82d113c209545a4406b80b600fc15d81a1002e0364363880d1c1a203c3fd878d00564b6c03581af04a600545a492d317f226ec037854b10e6189407487ed141e0ae44ba406fa57e473c507406b9e02016c00b82bb006a150c06c86c7101a38349be816b0b8a173c2e586251c4601ac932854b00de4afc1a58395117901be95383f90a36048a035d0d127c900de02d802b25b60aec29b806701b21b1c4068e0d101e1fec84e85c50b9e172c495918b17f24cdc01a80170342189412a932d00ee4b44877858912522e741ca8a9f1d26105c28d8699221100ae29b805b0cfe00ac84481ae805700d424e805b0cfe0dc430f92911c623b84a2a83f900b600d471884110cfe0dc430f806f006e4e84948853701b21b1c40c879d0b8647e4711802b0dee152c50190d511a623ec88788ea8057016c71180d90d8e20643ce880d1c1a01ac5cd807721ea00aa035c96500b500ae469892b00d623ec88786f5005501be15d805a80d723ec06c86c710321e7498288d280cf00d4054805a80cb4b2c5fc406180c200d202ec52f0a9a12bc08884c880b7003445c404f941600341678bf914a2299a01cd34319da05b200bc1a90575003600684b7001a16cc3618017011a013c3b6805a802f003403386732396033c40787eb006a00e400b8879021500e62a3908d255d0036316805d0072003410b864700de005c0fa89a313ee1b1c172880f101a) (ReplayFast.packedGroup 6 0x1740148031106a24e2018c23d061e1e648be8c7b00a100a637786ed00aa01bc2cf8097017e388c0488cee8023015402f805d005e297c0a98a630d7200444d4896f00aa017c02e88371f9a1a1c60b80290061004602a805f00ba00f2002c02f00aa017c02e8011251e11ec23b80050c290046017805500be4664020805d003a00dc024808900ca35540088d5081132bf46b180891acd025e01f8a0c80c7018c0ca4051812e26ac8dd8050803b01ac00e4091819239e2032c09109d60192025c83b05ca012a000c0c10001027608b8000801300242cd409b82860002048c09100010266004815a812f00241c7409580124ca2047c0091e1502360048f5e81170024068404980120122043c0091e5102160048cd48103002459f407f8012057203ec00909c101e6004929880ef00247d3407580123db2039c009031d01c600491e880df516c000406d8012515a035c00926d5019e004918c80cb00244c140618a0e000202fc6db0001017637e800080b71b4400040578d96000202ac6bb0001014e00482fa80a30024505404f801205ba026c00902e5012e004883e808b18dc00040418012091a01fc639000100f60048a08805b1b5c000402b80120e62012c0092051008e2728150803f3a8485f401d8012418a00cc009005e057200bc0090321005604988bc802701cc000400f807a000a006c0091119002e8be9322801300041538002800b00040df87550d5a4a32001c001263e09b4000800500163a4c001858d0c6e4dac02a802a800b0014001c00311790016000800b001218dc0c080410009002e0c08047001200fc5808023000a002c6b6807920863d7c6b98f330089002e0058047001200fc58080230032004c0078d6f1ae635e4821860101763502005c009008e00fc580800d001635ba006c1bf000a011c004803f1602008c00b8d73208601e2005d36917e200546b640038006011c01f80230bb606fc0028009001a35ec2ef8d790c7e34940058078801b176c00684850d350036004803f1602176c6b78017080e35ca001c0010bb60024006926900061a6c94c8487090a13b2001c001001a49a42ed81bf000a0024001801d28aa007c0be84830ab24e1c6bd8d751ae23f6c0948c9d0466177c2368d6d012a35e41f08b00803f00042ed800d003a515400f90f30a4e148c3548a16803f003400e85db0012007c6ba8c3d09b635da00fc00128aa49a494c82ff074605241a18526803b000493485db037e00140048003282648b40be804a801b176c0df8005000600b400f804d001a01d41fa83e907de014c027905d08be11fc0128d851b42366404b842124761e7c3e3801c804b179c6c48d7d1b0e025c012923b0f721c647a6404f8bb606fc0028d8d09ee11cc11985e7187e36246be813b012e3f52006c04d00060e74006404d800a00246bd94130bbe0134006402d8bb60024016869b010a121c24280e5282e35da016c5db005a1a6a00fc1bf000a00240218f3b1dfa35ec00f8d76809b0024001839d07ba35e2006c5db28aa001400483d107ba00341ef804d009e35ec2ef8d78809f001402785df194a4094570404f809e36b2026c04d0bbe013e0e58b0e809b36a46c18d97161a39d46cf404b800a325c6c684db18c5011e011803705f5011600b8d6e808335e40d681c503920d3c6708e651a81007e0048003003e0d3c2f3809c803f15344584015802635ca004c00100121bfc16d8329002a0c9c056864d0002002437f82db064e0ca40568041003e332a020c00100121bfc16d8327065202b4124826d0002002400186ff05b60ca41938f6b25620bd489080010012000c37f82db065239742c6869b03ea0054a2a802f25de06fc020804709ee19444be8044808f1bd427b40458ca234e46c68046802b000400486ff05b60c9c1948003002a170495891630a4d007e124821304d9005600080090dfe0b6c194816100460c9c0568087002a0e4c3bc8248802b000400486ff05b60ca419380ad04920004004802324d21de413486ab12d20fa48b54009805e4f440c74003a7a2000400a8009008a128492c8003003e262400281b310c90056001801f001200dc0c74003803e002400193d105f5000e0008009008a1bf40258e931cca013400a850316020d3c82180030026005c6b68f771add005600086df0d762c046ba8015021a35bc9b48d6c809b000437e85071959002600086fd1d06141c004404b808a01340d2804a809b000402586fd1c2e09a435886ab199e1b7c28383831ada288c45c404b80923502022c0010dfa01142838b36808b394c0118009031e000400486fd00961aec36f850301821164729802305f600fc69280450c0206e48218de10fe5012e00480231ca6063c011803f0012394c17d9026808b2c0467081cd1a8100fe01e93ca80733d3c2e49342806f12640004035826e3a84563402fa63e0002015cea115c1007e0738000803b0e942474019875a225a00bc3b3112d00561db889680270efc44b4011878e225a007c3c5112d003623b904a800323040378015000200344d58015001e003453e80150026003438889da8003510c00a8001109e019c8e58013001a457c017804f13a100060068015001e1b0c31e8067019e20643ce91cb002600440828001083e19ec2a480351c420e9400b915f048e0e3c832855b093a35948868d670b0a)))) (q (q (ReplayFast.packedGroup 5 0x448dc8024803f00bc00380790d36007c0a788bd005e024c0058d2c803f00bc003806b003e00b412a80370e9200c4166803906e204041964039a17e068401b85c900224dec18c80430072212a021c10122ed00c685f85c904aa00dc01790871cce28c406d4007805a42fc12a8037005e074c92990911d4200cc00394e7006200f62e480810202036a018d091029e51f47638dcc805b00bc0398053005a001e00081d31dc20044003919f004900b60178015005e014c0398d1919fa053c2e48048802300bc0028011003e3e5497690bf0e5e01cc0a78258802300bc008807300a6074a008cad3002200140178037010a04fc016804d009e01dc03084a319e900b60178ad3002203f4042402181ca010c043952903a5007e017801f00a5005e017801700f9007e035801e801700bc438800d00160b540fa82e50d12176c343823d008246ec18581d503661e6c3c287f50042177445c826f117e28dc857945519fd00860d982e504ee138c05a400b90c200c4311802d0d12002c33e88be801706cc172826f0d121a3c2ed81bf1a3200ac005805300d6340c1558147047e2bcc5fd80211d8a3d340f4871509aa1dbc0f04031805a22e434480310b9225da018d255034a2182016c02d007e003a016c8b90d6e165c016803104a209bc762887f01322182018c8070f064dfa016c2e50d4606cc9bf84550f0e1fdc26f81a68007026c0014029831a000a011c05b0005007602b800280230994001400b805e011a002c005008a003a002c001009a14f4017800503723a4c987400580060014000801d009a002c89e8023005204fc036801080533eb400080670052013434c805522de184c065923f04360492014c00f000a01542d3861700020134005802307be000c00e913d0021008e001802d00aa4d0c01b807d0de6169c32c861a80170004033804d00aa002c017807f0132095432b808524ea03e416e400b8002023c017801d00160a3c72180590372004603981d28017000c02680550d62099400593af011e018a005c02f00522da2002c05500be0174047802f009a001402c81b90016169c30b8023002200a61ca800e8047068c59c4011800a015402f805d009a002c2d3805927260044377939b1c86188400d800f01923aec1c5400b805e015402f805d000a01640dc808f009a002c00e80670dda1a6430a916f0c260a3c1a2826b1896008c08d8eb28023015402f805d009a019c00286ef012a02bc03492750249001686380048017017402686ef00e90016006805500be001402e804d0052297c0a9801112ce0b540058a668023015402f800500ba0134008802f14be054c99a805500be) (ReplayFast.packedGroup 3 0xac18a80250a7a0022008c001000a00bc043808d04d62da445a8f910e65001e2e48040800700b400382db24a6040401690bf000e0b6c848801f1cfa004400986ad0d4e006c0a791b9217e0b6c84881870052000c00f8e7d04aa004401883191d421e5c51d802502ca0d1c450401b8d4e1ab485f85a90b4e40b43cb9343063200c2009c02d002246e401690bf000e0b6c848801f1cfa061c9298255006e0044017803106323a840198083015601eca3e801b0d3212f404e86b3029e007401186f30026144c013808a806300bc025401fa17e0b6c848925304aa00dc017803c800f00b4003801f000200bc008806b006a)) (q (ReplayFast.packedGroup 2 0x14770877504322e2c4304005800200bc00c807300a6000c7498102800700bc0208059037100060178003000201cc00b90be8003000c0388003000e00bc0158001029e005468c4001800601040fa802f0056001400882110076000460d8c4d1956134c83e810f014900060018041002208440008005005e) (q (ReplayFast.packedGroup 1 0x3a001c00310e1001601f80008007002c0d982e5252a1be441986a10bd50006017800121e6181492980730041000601780010032516403980530006) (ReplayFast.packedGroup 0 0x1e000c0228000800722f4002802f00060032002c14f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33663 : (runProg 6 (evenMask 217) (s33663,get4 s33663 0) p33663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h74 h76 h84 h87 h90 h94 h107 h109 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33663 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z5615,Z1088,Z1088⟩,⟨Z1871,(R Z7123 u74 74),Z1871,Z1871⟩,Z2649⟩,⟨⟨(R u71 Z320 71),(R (R Z4824 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,(R (R Z5860 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u71 Z2019 71),Z7398,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u109 Z644 109),Z4995,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z6839 u28 28),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2279,Z7584,Z2279,Z2279⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z823 1),Z5420,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6938,Z1758,Z1758⟩,⟨Z2497,(R Z7744 u28 28),Z2497,Z2497⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1128 u94 94),Z5666,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1925,(R Z7153 u74 74),Z1925,Z1925⟩,Z2669⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1421 90),(R Z6731 u74 74),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2071,(R Z7448 u28 28),Z2071,Z2071⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5038,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1651,Z6859,Z1651,Z1651⟩,⟨(R (R u109 Z2344 109) u125 125),Z7614,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3373⟩,⟨⟨(R u90 Z899 90),Z5460,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6983,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u121 Z2538 121),(R Z7762 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4739 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1206 u56 56),Z5713,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1959,(R Z7252 u28 28),Z1959,Z1959⟩,(R Z2716 u84 84)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z6775,Z1485,Z1485⟩,⟨Z2136,Z7484,Z2136,Z2136⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z736 71),Z5228,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z6884 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2388 126),(R Z7688 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3422⟩,⟨⟨(R u20 Z971 20),Z5519,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1832,(R Z7039 u74 74),Z1832,Z1832⟩,⟨Z2589,Z7786,Z2589,Z2589⟩,Z3672⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),Z289,Z289⟩,⟨(R u121 Z1279 121),Z5770,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1981 7),Z7285,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2766 u125 125)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4968,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u63 Z1557 63),Z6804,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u43 Z2202 43),(R Z7522 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R Z3121 u122 122)⟩,⟨⟨Z787,Z5266,Z787,Z787⟩,⟨Z1738,(R Z6900 u74 74),Z1738,Z1738⟩,⟨Z2463,Z7716,Z2463,Z2463⟩,Z3475⟩,⟨⟨(R Z1047 u5 5),(R (R Z5581 u56 56) u120 120),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1854,(R Z7068 u74 74),Z1854,Z1854⟩,⟨Z2623,Z7824,Z2623,Z2623⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R Z5635 u56 56) u120 120),Z1105,Z1105⟩,⟨(R (R Z1897 u5 5) u45 45),(R Z7127 u74 74),(R (R Z1897 u5 5) u45 45),(R (R Z1897 u5 5) u45 45)⟩,Z2656⟩,⟨⟨Z334,(R (R Z4832 u12 12) u76 76),Z334,Z334⟩,⟨Z1378,(R Z6029 u74 74),Z1378,Z1378⟩,⟨Z2030,(R Z7413 u28 28),Z2030,Z2030⟩,(R u63 Z2836 63)⟩,⟨⟨Z654,Z5006,Z654,Z654⟩,⟨Z1614,(R Z6844 u28 28),Z1614,Z1614⟩,⟨(R Z2289 u107 107),(R Z7590 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3321⟩,⟨⟨(R u65 Z845 65),Z5426,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z6944,Z1762,Z1762⟩,⟨Z2501,(R Z7749 u28 28),Z2501,Z2501⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z5691,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,(R Z7163 u74 74),Z1937,Z1937⟩,(R u20 Z2676 20)⟩,⟨⟨(R u71 Z366 71),(R (R Z4864 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6737 u74 74),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2079 u120 120),Z7457,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2956 121)⟩,⟨⟨Z705,(R (R Z5048 u56 56) u120 120),Z705,Z705⟩,⟨(R Z1655 u94 94),Z6866,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2348,Z7628,Z2348,Z2348⟩,Z3380⟩,⟨⟨(R u90 Z910 90),(R (R Z5491 u56 56) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1820,(R Z6996 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2547 121),(R Z7766 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4746 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5733,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z1963,(R Z7256 u28 28),Z1963,Z1963⟩,Z2723⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6784,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2159,(R Z7491 u28 28),Z2159,Z2159⟩,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨(R u71 Z745 71),Z5236,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z6888 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),(R Z7692 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3428⟩,⟨⟨(R u20 Z977 20),Z5535,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1836,(R Z7051 u74 74),Z1836,Z1836⟩,⟨Z2598,Z7792,Z2598,Z2598⟩,Z3690⟩⟩,⟨⟨⟨Z293,(R (R Z4802 u12 12) u76 76),Z293,Z293⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5777,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u7 Z1990 7),Z7292,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2771 u125 125)⟩,⟨⟨Z599,Z4974,Z599,Z599⟩,⟨Z1564,Z6809,Z1564,Z1564⟩,⟨Z2242,Z7538,Z2242,Z2242⟩,(R u62 Z3193 62)⟩,⟨⟨Z799,Z5275,Z799,Z799⟩,⟨Z1743,Z6914,Z1743,Z1743⟩,⟨(R Z2477 u64 64),Z7730,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3505⟩,⟨⟨Z1058,Z5588,Z1058,Z1058⟩,⟨Z1858,(R Z7075 u74 74),Z1858,Z1858⟩,⟨(R Z2634 u59 59),Z7830,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5647 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u109 Z1902 109),(R (R Z7135 u28 28) u74 74),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2660⟩,⟨⟨(R u7 Z338 7),(R (R Z4839 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z6713 u74 74),Z1386,Z1386⟩,⟨(R Z2054 u56 56),Z7435,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z2848 u56 56)⟩,⟨⟨Z664,Z5010,Z664,Z664⟩,⟨Z1637,Z6848,Z1637,Z1637⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7594 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3339⟩,⟨⟨(R u65 Z853 65),Z5432,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u3 3),(R Z6961 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2505,(R Z7753 u28 28),Z2505,Z2505⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5696,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1949,(R Z7168 u74 74),Z1949,Z1949⟩,(R u20 Z2686 20)⟩,⟨⟨(R u71 Z370 71),(R (R Z4884 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,(R Z6746 u74 74),Z1461,Z1461⟩,⟨Z2083,Z7466,Z2083,Z2083⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z714 7),Z5209,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z6875,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),Z7634,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3386⟩,⟨⟨(R u20 Z924 20),(R (R Z5506 u56 56) u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1824,Z7007,Z1824,Z1824⟩,⟨Z2556,Z7771,Z2556,Z2556⟩,Z3649⟩⟩,⟨⟨⟨Z267,(R (R Z4771 u12 12) u76 76),Z267,Z267⟩,⟨(R u57 Z1248 57),(R (R Z5740 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1969,Z7266,Z1969,Z1969⟩,Z2738⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4933,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1509 62),Z6791,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2185 u74 74) u122 122),Z7499,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3107⟩,⟨⟨(R u71 Z751 71),Z5242,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z6892 u74 74),Z1723,Z1723⟩,⟨(R u63 Z2411 63),Z7700,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3445⟩,⟨⟨(R u20 Z986 20),Z5545,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1846,(R Z7057 u74 74),Z1846,Z1846⟩,⟨(R Z2607 u122 122),Z7799,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1358,(R (R Z5786 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u7 Z1996 7),Z7299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z2781 62)⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z4981,(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨Z1574,Z6815,Z1574,Z1574⟩,⟨(R u43 Z2247 43),Z7562,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z806 u76 76),(R (R Z5300 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1750,Z6924,Z1750,Z1750⟩,⟨Z2486,(R Z7735 u28 28),Z2486,Z2486⟩,Z3519⟩,⟨⟨(R Z1074 u69 69),Z5601,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1862,(R Z7088 u74 74),Z1862,Z1862⟩,⟨Z2640,Z7844,Z2640,Z2640⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),Z5656,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u109 Z1911 109),(R Z7140 u74 74),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2664⟩,⟨⟨(R u7 Z342 7),(R (R Z4847 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,Z6720,Z1390,Z1390⟩,⟨Z2058,Z7439,Z2058,Z2058⟩,(R (R (R Z2875 u87 87) u120 120) u127 127)⟩,⟨⟨Z669,Z5017,Z669,Z669⟩,⟨Z1641,Z6854,Z1641,Z1641⟩,⟨(R u109 Z2334 109),Z7603,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3353⟩,⟨⟨Z864,Z5438,Z864,Z864⟩,⟨Z1803,Z6971,Z1803,Z1803⟩,⟨(R u57 Z2512 57),(R Z7758 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4734 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1183 20),(R (R Z5705 u56 56) u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1953,(R Z7217 u28 28),Z1953,Z1953⟩,Z2706⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u61 61),Z6760,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u121 Z2117 121),Z7477,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z722 7),(R (R Z5219 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6879,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7649 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3413⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5514,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1828,Z7032,Z1828,Z1828⟩,⟨Z2582,Z7777,Z2582,Z2582⟩,Z3665⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4777 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5748,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1974,Z7270,Z1974,Z1974⟩,Z2749⟩,⟨⟨(R u43 Z509 43),Z4953,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u62 Z1520 62),Z6797,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u43 Z2194 43),(R Z7512 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3117⟩,⟨⟨(R Z780 u12 12),Z5258,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1732,(R Z6896 u74 74),Z1732,Z1732⟩,⟨(R (R Z2452 u107 107) u127 127),Z7705,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3469⟩,⟨⟨Z1023,(R (R Z5569 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1850,(R Z7063 u74 74),Z1850,Z1850⟩,⟨(R Z2612 u122 122),Z7813,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4815 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1368,(R (R Z5847 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u71 Z2012 71),(R Z7322 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2803 126)⟩,⟨⟨Z631,Z4987,Z631,Z631⟩,⟨(R Z1600 u87 87),Z6830,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2254,Z7576,Z2254,Z2254⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z810 u76 76),Z5308,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1754,Z6932,Z1754,Z1754⟩,⟨Z2490,(R Z7739 u28 28),Z2490,Z2490⟩,Z3525⟩,⟨⟨Z1078,Z5606,Z1078,Z1078⟩,⟨Z1867,(R Z7103 u74 74),Z1867,Z1867⟩,⟨Z2645,Z7851,Z2645,Z2645⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1101,Z5632,Z1101,Z1101⟩,⟨(R (R Z1893 u5 5) u45 45),(R Z7124 u74 74),(R (R Z1893 u5 5) u45 45),(R (R Z1893 u5 5) u45 45)⟩,Z2651⟩,⟨⟨(R u71 Z322 71),(R (R Z4826 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R (R Z5863 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u71 Z2021 71),Z7400,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z646 u69 69),(R (R Z4999 u56 56) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1606,(R Z6840 u28 28),Z1606,Z1606⟩,⟨Z2280,Z7586,Z2280,Z2280⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z830 1),Z5421,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1759,Z6939,Z1759,Z1759⟩,⟨Z2498,(R Z7746 u28 28),Z2498,Z2498⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,(R Z7155 u74 74),Z1928,Z1928⟩,(R u20 Z2670 20)⟩,⟨⟨(R u71 Z363 71),(R (R Z4857 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1424 90),(R Z6732 u74 74),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2074,(R Z7449 u28 28),Z2074,Z2074⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z702 u94 94),(R (R Z5039 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1652,Z6861,Z1652,Z1652⟩,⟨(R (R u109 Z2345 109) u125 125),Z7616,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3375⟩,⟨⟨(R u90 Z907 90),(R (R Z5461 u56 56) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6987,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u121 Z2541 121),(R Z7763 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4741 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1222,(R (R Z5714 u56 56) u120 120),Z1222,Z1222⟩,⟨Z1960,(R Z7253 u28 28),Z1960,Z1960⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨(R u65 Z427 65),Z4923,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,Z6779,Z1487,Z1487⟩,⟨Z2147,Z7486,Z2147,Z2147⟩,Z3071⟩,⟨⟨(R u71 Z739 71),Z5229,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z6885 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2390 126),(R Z7689 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3424⟩,⟨⟨(R u20 Z973 20),Z5527,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1833,(R Z7042 u74 74),Z1833,Z1833⟩,⟨Z2590,Z7787,Z2590,Z2590⟩,Z3675⟩⟩,⟨⟨⟨Z290,(R (R Z4782 u12 12) u76 76),Z290,Z290⟩,⟨(R u121 Z1280 121),(R (R Z5771 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1984 7),Z7287,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2767 u125 125)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4969,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1558,Z6805,Z1558,Z1558⟩,⟨(R u43 Z2207 43),(R Z7529 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R Z3123 u122 122)⟩,⟨⟨Z788,Z5271,Z788,Z788⟩,⟨Z1739,Z6909,Z1739,Z1739⟩,⟨Z2469,Z7723,Z2469,Z2469⟩,Z3500⟩,⟨⟨(R Z1049 u5 5),Z5582,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1855,(R Z7069 u74 74),Z1855,Z1855⟩,⟨Z2625,Z7825,Z2625,Z2625⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R (R Z5640 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1898,(R (R Z7130 u28 28) u74 74),Z1898,Z1898⟩,Z2657⟩,⟨⟨(R u7 Z335 7),(R (R Z4833 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z6409 u28 28),Z1379,Z1379⟩,⟨Z2041,Z7414,Z2041,Z2041⟩,Z2838⟩,⟨⟨Z656,Z5007,Z656,Z656⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6845 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7591 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3326⟩,⟨⟨(R u65 Z847 65),(R (R Z5428 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z6950,Z1763,Z1763⟩,⟨Z2502,(R Z7750 u28 28),Z2502,Z2502⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5693,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1939,(R Z7165 u74 74),Z1939,Z1939⟩,Z2680⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,(R Z6741 u74 74),Z1447,Z1447⟩,⟨(R Z2080 u120 120),Z7459,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z707 7),(R (R Z5051 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u94 94),Z6867,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2360 62),Z7630,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3382⟩,⟨⟨(R Z913 u84 84),(R (R Z5496 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,(R Z6997 u28 28),Z1821,Z1821⟩,⟨(R u121 Z2548 121),(R Z7767 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5734,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z1965,Z7261,Z1965,Z1965⟩,Z2729⟩,⟨⟨(R Z436 u74 74),Z4930,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6786,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2164,Z7496,Z2164,Z2164⟩,Z3104⟩,⟨⟨(R u71 Z746 71),Z5237,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z6889 u74 74),Z1706,Z1706⟩,⟨Z2401,(R Z7693 u28 28),Z2401,Z2401⟩,Z3430⟩,⟨⟨(R u20 Z980 20),Z5536,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1837,(R Z7053 u74 74),Z1837,Z1837⟩,⟨Z2599,Z7793,Z2599,Z2599⟩,Z3691⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4803 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5780 u56 56) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u7 Z1992 7),Z7293,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2772⟩,⟨⟨(R Z620 u5 5),(R (R Z4976 u56 56) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u63 Z1566 63),Z6810,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u43 Z2243 43),Z7548,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z800,Z5292,Z800,Z800⟩,⟨Z1744,Z6918,Z1744,Z1744⟩,⟨(R Z2480 u64 64),Z7732,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3512⟩,⟨⟨Z1067,Z5593,Z1067,Z1067⟩,⟨Z1859,(R Z7077 u74 74),Z1859,Z1859⟩,⟨(R Z2635 u59 59),Z7832,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,Z5648,Z1115,Z1115⟩,⟨Z1903,(R Z7137 u74 74),Z1903,Z1903⟩,Z2661⟩,⟨⟨(R u7 Z339 7),(R (R Z4842 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1387,Z6715,Z1387,Z1387⟩,⟨(R Z2055 u56 56),Z7436,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z2863⟩,⟨⟨Z665,Z5014,Z665,Z665⟩,⟨Z1638,Z6849,Z1638,Z1638⟩,⟨(R u109 Z2325 109),(R Z7595 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3341⟩,⟨⟨(R u65 Z854 65),Z5433,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,Z6962,Z1792,Z1792⟩,⟨Z2506,(R Z7754 u28 28),Z2506,Z2506⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z5698,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1950,(R Z7170 u74 74),Z1950,Z1950⟩,Z2694⟩,⟨⟨Z386,(R (R Z4885 u12 12) u76 76),Z386,Z386⟩,⟨Z1464,Z6748,Z1464,Z1464⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7469,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z716 7),Z5211,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6876,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),Z7639,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3388⟩,⟨⟨(R u20 Z926 20),Z5509,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1825,Z7008,Z1825,Z1825⟩,⟨Z2560,Z7772,Z2560,Z2560⟩,Z3651⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4772 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5741,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1971,Z7267,Z1971,Z1971⟩,(R Z2740 u61 61)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4934 u56 56) u120 120),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u62 Z1510 62),Z6793,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2186 u74 74) u122 122),Z7500,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3114⟩,⟨⟨Z758,Z5243,Z758,Z758⟩,⟨Z1724,(R Z6893 u74 74),Z1724,Z1724⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7701,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3446⟩,⟨⟨(R u20 Z989 20),(R (R Z5548 u56 56) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1847,(R Z7059 u74 74),Z1847,Z1847⟩,⟨(R Z2608 u122 122),Z7801,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4811 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5839,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u7 Z1997 7),Z7300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2789 62)⟩,⟨⟨Z626,Z4984,Z626,Z626⟩,⟨Z1580,Z6816,Z1580,Z1580⟩,⟨(R u43 Z2248 43),Z7564,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z807 u76 76),Z5301,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1751,Z6925,Z1751,Z1751⟩,⟨Z2487,(R Z7736 u28 28),Z2487,Z2487⟩,Z3521⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5602,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1863,(R Z7092 u74 74),Z1863,Z1863⟩,⟨Z2642,Z7846,Z2642,Z2642⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3866,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1124 u94 94),Z5657,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u109 Z1914 109),(R Z7143 u74 74),(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2665⟩,⟨⟨(R u7 Z343 7),(R (R Z4849 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,Z6722,Z1391,Z1391⟩,⟨Z2061,Z7442,Z2061,Z2061⟩,(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨⟨Z680,(R (R Z5018 u56 56) u120 120),Z680,Z680⟩,⟨Z1642,Z6855,Z1642,Z1642⟩,⟨(R u109 Z2336 109),Z7604,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3355⟩,⟨⟨(R u20 Z877 20),(R (R Z5440 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6973,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u57 Z2516 57),(R Z7759 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4736 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1187 20),Z5710,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1954,(R Z7238 u28 28),Z1954,Z1954⟩,(R Z2713 u120 120)⟩,⟨⟨(R u1 Z395 1),(R (R Z4892 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1472 u61 61),Z6761,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2119 121),Z7479,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z723 7),Z5222,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6880,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7650 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3415⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5515,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1829,Z7036,Z1829,Z1829⟩,⟨Z2584,Z7778,Z2584,Z2584⟩,Z3666⟩⟩,⟨⟨⟨Z286,(R (R Z4778 u12 12) u76 76),Z286,Z286⟩,⟨(R u121 Z1274 121),(R (R Z5750 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1975,Z7275,Z1975,Z1975⟩,Z2758⟩,⟨⟨(R u43 Z512 43),Z4960,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1553,Z6801,Z1553,Z1553⟩,⟨(R u43 Z2196 43),Z7513,(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R Z3118 u122 122)⟩,⟨⟨Z782,Z5261,Z782,Z782⟩,⟨Z1734,(R Z6897 u74 74),Z1734,Z1734⟩,⟨Z2454,Z7708,Z2454,Z2454⟩,Z3470⟩,⟨⟨Z1032,(R (R Z5574 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1851,(R Z7064 u74 74),Z1851,Z1851⟩,⟨Z2613,Z7817,Z2613,Z2613⟩,Z3726⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4819 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,(R (R Z5850 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u71 Z2013 71),(R Z7357 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u109 Z632 109),(R (R Z4988 u56 56) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1601 u87 87) u127 127),Z6832,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2256,(R Z7578 u28 28),Z2256,Z2256⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z811,(R (R Z5310 u56 56) u120 120),Z811,Z811⟩,⟨Z1755,Z6933,Z1755,Z1755⟩,⟨Z2491,(R Z7740 u28 28),Z2491,Z2491⟩,Z3528⟩,⟨⟨Z1079,Z5610,Z1079,Z1079⟩,⟨Z1868,(R Z7105 u74 74),Z1868,Z1868⟩,Z2646,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1102,Z5633,Z1102,Z1102⟩,⟨(R Z1894 u5 5),(R Z7125 u74 74),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2652⟩,⟨⟨(R u71 Z331 71),(R (R Z4828 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R (R Z5866 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u71 Z2022 71),Z7409,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2821 u120 120)⟩,⟨⟨Z652,Z5002,Z652,Z652⟩,⟨Z1608,(R Z6841 u28 28),Z1608,Z1608⟩,⟨Z2282,(R Z7588 u28 28),Z2282,Z2282⟩,Z3317⟩,⟨⟨(R u65 Z840 65),Z5424,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z6941,Z1760,Z1760⟩,⟨Z2499,(R Z7747 u28 28),Z2499,Z2499⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z5670,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1929,(R Z7156 u74 74),Z1929,Z1929⟩,Z2674⟩,⟨⟨(R u71 Z364 71),(R (R Z4861 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,(R Z6733 u74 74),Z1427,Z1427⟩,⟨(R Z2077 u120 120),(R Z7451 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5040,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1653 u94 94),Z6864,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7623,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3376⟩,⟨⟨(R u90 Z908 90),Z5466,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1818,Z6988,Z1818,Z1818⟩,⟨(R u121 Z2542 121),(R Z7764 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4744 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5715,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z1961,(R Z7254 u28 28),Z1961,Z1961⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨(R u65 Z428 65),Z4924,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,Z6780,Z1490,Z1490⟩,⟨Z2151,Z7488,Z2151,Z2151⟩,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u71 Z740 71),(R (R Z5232 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z6886 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2391 126),(R Z7690 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3425⟩,⟨⟨(R u20 Z974 20),Z5528,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1834,(R Z7046 u74 74),Z1834,Z1834⟩,⟨Z2593,Z7789,Z2593,Z2593⟩,Z3677⟩⟩,⟨⟨⟨Z291,(R (R Z4800 u12 12) u76 76),Z291,Z291⟩,⟨(R u90 Z1316 90),Z5772,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u7 Z1986 7),Z7288,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2769 u125 125)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4972,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u63 Z1560 63),Z6807,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R u43 Z2210 43) u59 59),Z7535,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,(R u62 Z3191 62)⟩,⟨⟨Z794,Z5273,Z794,Z794⟩,⟨Z1740,Z6911,Z1740,Z1740⟩,⟨Z2472,Z7725,Z2472,Z2472⟩,Z3501⟩,⟨⟨Z1054,(R (R Z5584 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1856,(R Z7073 u74 74),Z1856,Z1856⟩,⟨Z2629,Z7826,Z2629,Z2629⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3858,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,Z5641,Z1108,Z1108⟩,⟨(R u109 Z1899 109),(R (R Z7132 u28 28) u74 74),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2658⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z6489,Z1381,Z1381⟩,⟨Z2052,Z7418,Z2052,Z2052⟩,(R u63 Z2842 63)⟩,⟨⟨Z657,Z5008,Z657,Z657⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6846 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7592 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3328⟩,⟨⟨(R u65 Z849 65),Z5429,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,Z6955,Z1764,Z1764⟩,⟨Z2503,(R Z7751 u28 28),Z2503,Z2503⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5694,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1940,(R Z7166 u74 74),Z1940,Z1940⟩,(R u20 Z2681 20)⟩,⟨⟨(R u71 Z368 71),(R (R Z4866 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1449,(R Z6744 u74 74),Z1449,Z1449⟩,⟨(R Z2081 u120 120),Z7463,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z710 7),(R (R Z5054 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u94 94),Z6868,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2362 62),Z7632,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3384⟩,⟨⟨Z917,(R (R Z5500 u56 56) u120 120),Z917,Z917⟩,⟨Z1822,(R Z6999 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2550 121),(R Z7768 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4749 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5735 u56 56) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z1966,Z7263,Z1966,Z1966⟩,Z2732⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4931,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6788,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2173,Z7497,Z2173,Z2173⟩,Z3105⟩,⟨⟨(R u71 Z748 71),Z5240,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z6890 u74 74),Z1712,Z1712⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z7695 u28 28),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3441⟩,⟨⟨(R u20 Z982 20),(R (R Z5539 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1838,(R Z7054 u74 74),Z1838,Z1838⟩,⟨Z2602,Z7796,Z2602,Z2602⟩,Z3692⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4806 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5783 u56 56) u120 120),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u7 Z1993 7),Z7294,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z2777 62)⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z4977,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨(R u63 Z1571 63),Z6813,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u43 Z2244 43),Z7557,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3201 126)⟩,⟨⟨Z804,Z5293,Z804,Z804⟩,⟨Z1746,Z6919,Z1746,Z1746⟩,⟨Z2482,(R Z7733 u28 28),Z2482,Z2482⟩,Z3515⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5595 u56 56) u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1860,(R Z7078 u74 74),Z1860,Z1860⟩,⟨(R Z2637 u59 59),Z7838,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5650 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R Z7138 u74 74),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2662⟩,⟨⟨(R u7 Z340 7),(R (R Z4843 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,Z6716,Z1388,Z1388⟩,⟨(R Z2056 u56 56),Z7437,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,⟨⟨Z666,Z5015,Z666,Z666⟩,⟨Z1639,Z6851,Z1639,Z1639⟩,⟨(R u109 Z2330 109),(R Z7596 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3351⟩,⟨⟨(R u65 Z856 65),Z5436,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z6967,Z1794,Z1794⟩,⟨Z2507,(R Z7755 u28 28),Z2507,Z2507⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,(R Z7172 u74 74),Z1951,Z1951⟩,Z2695⟩,⟨⟨Z387,(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),Z387,Z387⟩,⟨(R Z1469 u61 61),Z6749,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7470,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z719 7),Z5212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6877,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),Z7641,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3390⟩,⟨⟨(R Z943 u3 3),Z5510,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1826,Z7017,Z1826,Z1826⟩,⟨Z2576,Z7774,Z2576,Z2576⟩,Z3661⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4773 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5744 u56 56) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1972,Z7268,Z1972,Z1972⟩,(R Z2741 u61 61)⟩,⟨⟨Z493,Z4935,Z493,Z493⟩,⟨(R u62 Z1515 62),Z6795,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2187 u74 74) u122 122),Z7503,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3115⟩,⟨⟨Z774,(R (R Z5244 u56 56) u120 120),Z774,Z774⟩,⟨Z1726,(R Z6894 u74 74),Z1726,Z1726⟩,⟨(R u109 Z2429 109),Z7703,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3447⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5549,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1848,(R Z7060 u74 74),Z1848,Z1848⟩,⟨(R Z2610 u122 122),Z7808,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4813 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z5840 u56 56) u120 120),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u71 Z2007 71),Z7302,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z2790 62)⟩,⟨⟨Z628,Z4985,Z628,Z628⟩,⟨Z1582,Z6817,Z1582,Z1582⟩,⟨(R u43 Z2250 43),Z7566,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u63 Z3231 63)⟩,⟨⟨Z808,(R (R Z5304 u56 56) u120 120),Z808,Z808⟩,⟨Z1752,Z6927,Z1752,Z1752⟩,⟨Z2488,(R Z7737 u28 28),Z2488,Z2488⟩,Z3522⟩,⟨⟨Z1076,Z5603,Z1076,Z1076⟩,⟨Z1864,(R Z7096 u74 74),Z1864,Z1864⟩,⟨Z2643,Z7848,Z2643,Z2643⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z1126 u94 94),(R (R Z5660 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1920 u69 69),(R Z7144 u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2666⟩,⟨⟨(R u7 Z344 7),(R (R Z4852 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,Z6727,Z1392,Z1392⟩,⟨Z2067,(R Z7444 u28 28),Z2067,Z2067⟩,(R (R Z2877 u87 87) u127 127)⟩,⟨⟨Z693,Z5019,Z693,Z693⟩,⟨Z1649,Z6856,Z1649,Z1649⟩,⟨(R u109 Z2339 109),Z7607,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3359⟩,⟨⟨(R u90 Z895 90),Z5441,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1814 u67 67),Z6978,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 Z2518 57),(R Z7760 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4737 u12 12) u76 76),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u20 Z1193 20),Z5711,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1956,(R Z7248 u28 28),Z1956,Z1956⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1473 u61 61),Z6762,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7481,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z725 7),Z5224,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z6881,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7656,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3417⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5516,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1830,(R Z7037 u74 74),Z1830,Z1830⟩,⟨Z2585,Z7780,Z2585,Z2585⟩,Z3670⟩⟩,⟨⟨⟨Z287,(R (R Z4779 u12 12) u76 76),Z287,Z287⟩,⟨(R u121 Z1276 121),Z5768,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1976,Z7278,Z1976,Z1976⟩,Z2761⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4963 u56 56) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1554,Z6802,Z1554,Z1554⟩,⟨(R u43 Z2198 43),Z7518,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R Z3119 u122 122)⟩,⟨⟨(R Z783 u12 12),Z5262,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1735,(R Z6898 u74 74),Z1735,Z1735⟩,⟨Z2459,Z7710,Z2459,Z2459⟩,Z3471⟩,⟨⟨(R Z1044 u5 5),Z5575,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1852,(R Z7065 u74 74),Z1852,Z1852⟩,⟨Z2619,Z7822,Z2619,Z2619⟩,Z3727⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4820 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,(R (R Z5854 u56 56) u120 120),Z1372,Z1372⟩,⟨(R u71 Z2016 71),(R Z7358 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u109 Z635 109),Z4991,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6835,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2259,Z7579,Z2259,Z2259⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z814 1),Z5418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6935,Z1756,Z1756⟩,⟨Z2493,(R Z7741 u28 28),Z2493,Z2493⟩,Z3531⟩,⟨⟨Z1082,Z5611,Z1082,Z1082⟩,⟨Z1869,(R Z7120 u74 74),Z1869,Z1869⟩,Z2647,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z5634,Z1103,Z1103⟩,⟨(R (R Z1895 u5 5) u45 45),(R Z7126 u74 74),(R (R Z1895 u5 5) u45 45),(R (R Z1895 u5 5) u45 45)⟩,Z2655⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z4831 u12 12) u76 76),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1377,(R (R Z5869 u56 56) u120 120),Z1377,Z1377⟩,⟨(R u71 Z2023 71),Z7412,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2825⟩,⟨⟨Z653,Z5005,Z653,Z653⟩,⟨Z1609,(R Z6843 u28 28),Z1609,Z1609⟩,⟨Z2285,(R Z7589 u28 28),Z2285,Z2285⟩,Z3319⟩,⟨⟨(R u65 Z843 65),Z5425,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z6942,Z1761,Z1761⟩,⟨Z2500,(R Z7748 u28 28),Z2500,Z2500⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,(R Z7158 u74 74),Z1931,Z1931⟩,(R u20 Z2675 20)⟩,⟨⟨(R u71 Z365 71),(R (R Z4862 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1433 90),(R Z6735 u74 74),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2078,Z7456,Z2078,Z2078⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5044 u56 56) u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1654 u94 94),Z6865,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7625,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3378⟩,⟨⟨Z909,(R (R Z5470 u56 56) u120 120),Z909,Z909⟩,⟨Z1819,Z6990,Z1819,Z1819⟩,⟨(R u121 Z2544 121),(R Z7765 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4745 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5732,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z1962,(R Z7255 u28 28),Z1962,Z1962⟩,Z2719⟩,⟨⟨(R u65 Z430 65),Z4926,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6782,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2157,Z7490,Z2157,Z2157⟩,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨(R u71 Z742 71),Z5233,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z6887 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2393 126),(R Z7691 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3427⟩,⟨⟨(R u20 Z976 20),Z5532,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1835,(R Z7050 u74 74),Z1835,Z1835⟩,⟨Z2596,Z7790,Z2596,Z2596⟩,Z3689⟩⟩,⟨⟨⟨Z292,(R (R Z4801 u12 12) u76 76),Z292,Z292⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5776 u56 56) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u7 Z1987 7),Z7289,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2770 u125 125)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4973,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u63 Z1562 63),(R Z6808 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R u43 Z2212 43) u59 59),Z7537,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,(R u62 Z3192 62)⟩,⟨⟨Z798,(R (R Z5274 u56 56) u120 120),Z798,Z798⟩,⟨Z1741,Z6912,Z1741,Z1741⟩,⟨(R Z2475 u64 64),Z7728,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3503⟩,⟨⟨Z1056,Z5587,Z1056,Z1056⟩,⟨Z1857,(R Z7074 u74 74),Z1857,Z1857⟩,⟨Z2632,Z7828,Z2632,Z2632⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,(R (R Z5644 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1900,(R (R Z7133 u28 28) u74 74),Z1900,Z1900⟩,Z2659⟩,⟨⟨(R u7 Z337 7),(R (R Z4838 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z6549 u28 28),Z1384,Z1384⟩,⟨(R Z2053 u56 56),Z7421,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u63 Z2843 63)⟩,⟨⟨Z663,(R (R Z5009 u56 56) u120 120),Z663,Z663⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6847 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7593 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3337⟩,⟨⟨(R u65 Z851 65),Z5431,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u43 Z1773 43),Z6960,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2504,(R Z7752 u28 28),Z2504,Z2504⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1942,(R Z7167 u74 74),Z1942,Z1942⟩,(R u20 Z2682 20)⟩,⟨⟨(R u71 Z369 71),(R (R Z4883 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1455,(R Z6745 u74 74),Z1455,Z1455⟩,⟨(R Z2082 u120 120),Z7464,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z713 7),Z5208,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6874,Z1659,Z1659⟩,⟨(R u62 Z2364 62),(R Z7633 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3385⟩,⟨⟨(R u20 Z919 20),(R (R Z5503 u56 56) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1823,Z7004,Z1823,Z1823⟩,⟨(R u121 Z2551 121),Z7769,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩⟩,⟨⟨⟨Z247,(R (R Z4770 u12 12) u76 76),Z247,Z247⟩,⟨Z1235,Z5736,Z1235,Z1235⟩,⟨Z1968,Z7264,Z1968,Z1968⟩,Z2735⟩,⟨⟨(R Z462 u12 12),Z4932,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 Z1504 62),Z6789,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2183 u122 122),Z7498,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3106⟩,⟨⟨(R u71 Z749 71),Z5241,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,(R (R Z6891 u28 28) u74 74),Z1713,Z1713⟩,⟨(R u63 Z2409 63),(R Z7696 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3443⟩,⟨⟨(R u20 Z983 20),Z5540,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1845,(R Z7055 u74 74),Z1845,Z1845⟩,⟨Z2605,Z7798,Z2605,Z2605⟩,Z3694⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4807 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1341,Z5784,Z1341,Z1341⟩,⟨(R u7 Z1995 7),Z7298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z2780 62)⟩,⟨⟨(R (R Z623 u5 5) u45 45),Z4980,(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,⟨(R u63 Z1572 63),Z6814,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u43 Z2245 43),Z7559,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z805 u76 76),(R (R Z5295 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1749,Z6923,Z1749,Z1749⟩,⟨Z2485,(R Z7734 u28 28),Z2485,Z2485⟩,Z3517⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5598,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1861,(R Z7080 u74 74),Z1861,Z1861⟩,⟨(R Z2638 u59 59),Z7842,(R Z2638 u59 59),(R Z2638 u59 59)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z5653,Z1121,Z1121⟩,⟨(R u109 Z1908 109),(R Z7139 u74 74),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2663⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z6718,Z1389,Z1389⟩,⟨Z2057,Z7438,Z2057,Z2057⟩,(R (R Z2874 u87 87) u120 120)⟩,⟨⟨Z667,Z5016,Z667,Z667⟩,⟨Z1640,Z6852,Z1640,Z1640⟩,⟨(R u109 Z2332 109),Z7601,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3352⟩,⟨⟨Z859,Z5437,Z859,Z859⟩,⟨Z1797,Z6969,Z1797,Z1797⟩,⟨(R u57 Z2509 57),(R Z7757 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z5702 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1952,Z7185,Z1952,Z1952⟩,Z2700⟩,⟨⟨(R u1 Z389 1),(R (R Z4887 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u61 61),(R Z6754 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7472,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z720 7),Z5215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z6878,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7647 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3412⟩,⟨⟨Z958,Z5511,Z958,Z958⟩,⟨Z1827,Z7029,Z1827,Z1827⟩,⟨Z2581,Z7775,Z2581,Z2581⟩,Z3663⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4774 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5747 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1973,Z7269,Z1973,Z1973⟩,(R Z2744 u61 61)⟩,⟨⟨(R u43 Z506 43),Z4952,(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R u62 Z1516 62),(R Z6796 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7508,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3116⟩,⟨⟨(R Z779 u12 12),(R (R Z5255 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,(R Z6895 u74 74),Z1729,Z1729⟩,⟨(R u109 Z2431 109),Z7704,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3449⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5568,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1849,(R Z7061 u74 74),Z1849,Z1849⟩,⟨(R Z2611 u122 122),Z7810,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4814 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z5844 u56 56) u120 120),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u71 Z2010 71),Z7303,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u109 Z629 109),Z4986,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1591,(R Z6829 u28 28),Z1591,Z1591⟩,⟨Z2253,(R Z7568 u28 28),Z2253,Z2253⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z809 u76 76),(R (R Z5307 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1753,Z6928,Z1753,Z1753⟩,⟨Z2489,(R Z7738 u28 28),Z2489,Z2489⟩,Z3524⟩,⟨⟨Z1077,(R (R Z5605 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1865,(R (R Z7097 u28 28) u74 74),Z1865,Z1865⟩,⟨Z2644,Z7849,Z2644,Z2644⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),Z5665,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1924,(R Z7147 u74 74),Z1924,Z1924⟩,Z2668⟩,⟨⟨(R u71 Z361 71),(R (R Z4853 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z6729,Z1393,Z1393⟩,⟨Z2069,(R Z7446 u28 28),Z2069,Z2069⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5036,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1650,Z6858,Z1650,Z1650⟩,⟨(R (R u109 Z2342 109) u125 125),Z7608,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3372⟩,⟨⟨Z897,Z5457,Z897,Z897⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6982 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2535 121),(R Z7761 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩⟩,⟨⟨⟨Z141,(R (R Z4738 u12 12) u76 76),Z141,Z141⟩,⟨(R u20 Z1199 20),Z5712,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1957,(R Z7250 u28 28),Z1957,Z1957⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,Z6764,Z1484,Z1484⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7482,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z733 71),Z5225,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z6883,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2386 126),Z7683,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3420⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5518 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1831,(R Z7038 u74 74),Z1831,Z1831⟩,⟨Z2586,Z7783,Z2586,Z2586⟩,Z3671⟩⟩,⟨⟨⟨Z288,(R (R Z4780 u12 12) u76 76),Z288,Z288⟩,⟨(R u121 Z1277 121),Z5769,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1977,Z7283,Z1977,Z1977⟩,Z2764⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4966,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1555,Z6803,Z1555,Z1555⟩,⟨(R u43 Z2200 43),Z7520,(R u43 Z2200 43),(R u43 Z2200 43)⟩,(R Z3120 u122 122)⟩,⟨⟨(R Z784 u12 12),(R (R Z5265 u56 56) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1736,(R Z6899 u74 74),Z1736,Z1736⟩,⟨Z2461,Z7714,Z2461,Z2461⟩,Z3472⟩,⟨⟨(R Z1046 u5 5),(R (R Z5578 u56 56) u120 120),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1853,(R Z7066 u74 74),Z1853,Z1853⟩,⟨Z2620,Z7823,Z2620,Z2620⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1373,(R (R Z5857 u56 56) u120 120),Z1373,Z1373⟩,⟨(R u71 Z2018 71),(R Z7360 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u109 Z641 109),Z4992,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6837,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2268 u12 12),Z7581,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z817 1),Z5419,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z6937,Z1757,Z1757⟩,⟨Z2495,(R Z7743 u28 28),Z2495,Z2495⟩,Z3550⟩,⟨⟨Z1084,(R (R Z5614 u56 56) u120 120),Z1084,Z1084⟩,⟨Z1870,(R Z7121 u74 74),Z1870,Z1870⟩,Z2648,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33663 ok33663)
