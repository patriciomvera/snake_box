import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s20100 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12080332852) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 7010438362724686807048) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 7674737355146901635140) (lf 1826911) (lf 1826911)) (lf 3457387)) (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (node (lf 35738356244535) (lf 8781532959386884407304) (lf 35738356244535) (lf 35738356244535)) (lf 7584161833) (lf 7527091322972686172188)) (node (node (lf 1319063) (lf 1117004865827717196) (lf 1319063) (lf 1319063)) (node (lf 7047094281) (lf 7010483405318030360596) (lf 7047094281) (lf 7047094281)) (lf 974947) (lf 864783493472190504)) (node (node (lf 7046766631) (lf 9150621011627589025888) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486623764) (lf 7674611236765148987428) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178801) (lf 8633941012189639344172))) (node (node (node (lf 2483134469) (lf 7896044233139708969014) (lf 2483134469) (lf 2483134469)) (node (lf 1532087) (lf 7305631303900850290696) (lf 1532087) (lf 1532087)) (node (lf 123710025179345) (lf 8781695128555888640080) (lf 123710025179345) (lf 123710025179345)) (lf 3449251)) (node (node (lf 117110136348821) (lf 9150539925943575281722) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953452704) (lf 8781695088973470040072) (lf 12953452704) (lf 12953452704)) (lf 13355992207350703931434) (lf 9150449837458353291292)) (node (node (lf 15100813469) (lf 136353133035596) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 7674566193072293806102) (lf 1679437) (lf 1679437)) (lf 13872496543863466164312) (lf 116559507521576)) (node (node (lf 128104447385737) (lf 16643981412) (lf 128104447385737) (lf 128104447385737)) (node (lf 103367511432038939215151126) (lf 8560081975002093977638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293511) (lf 1116987273641672748))) (node (node (node (lf 1122313) (lf 8265060179407863906358) (lf 1122313) (lf 1122313)) (node (lf 8120623157) (lf 6494001586253917896712) (lf 8120623157) (lf 8120623157)) (lf 13134604255219359170628) (lf 1080969471201902599)) (node (node (lf 729111) (lf 131953878499386) (lf 729111) (lf 729111)) (node (lf 117111747289221) (lf 8781316788803793485836) (lf 117111747289221) (lf 117111747289221)) (lf 1957999) (lf 6715389554328785485864)) (node (node (lf 55528894308389) (lf 8855473099850629562452) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132676) (lf 8560172038198548529174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3416479) (lf 128654135607336)) (node (node (lf 128655344099490) (lf 5460866824533992112136) (lf 128655344099490) (lf 128655344099490)) (node (lf 729175) (lf 7969849217236121141290) (lf 729175) (lf 729175)) (lf 3391829) (lf 136350985551916))) (node (node (node (lf 112711552835717) (lf 117659958689846) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638576050203) (lf 7231916385199915925512) (lf 34638576050203) (lf 34638576050203)) (lf 130857454854310) (lf 774704904525938716)) (node (node (lf 15944730714125) (lf 123158187999296) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047012421) (lf 7969759128750899150860) (lf 7047012421) (lf 7047012421)) (lf 1657386792662138928) (lf 8264952085320225423400)) (node (node (lf 88859811120685952419553286) (lf 136353804124246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7583965261) (lf 8781505950983259668512) (lf 7583965261) (lf 7583965261)) (lf 3326235) (lf 7084387488397454164012)) (node (node (lf 130303739076749) (lf 6272559592575707807752) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159866687700) (lf 7969876249829001691198) (lf 123159866687700) (lf 123159866687700)) (lf 3473761) (lf 918833286741590068)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926877187637300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91882494649641645491159056) (lf 7674521149379438624776) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101321431) (lf 8560199085085080240196) (lf 15101321431) (lf 15101321431)) (lf 3408241)) (node (node (lf 1220755) (lf 8265006138411358617658) (lf 1220755) (lf 1220755)) (node (lf 12953575611) (lf 8191246156226359771144) (lf 12953575611) (lf 12953575611)) (lf 132506789404841) (lf 100066027552796)) (node (node (lf 1564827) (lf 123158993305676) (lf 1564827) (lf 1564827)) (node (lf 12101532535098593296392) (lf 8191075026037589147668) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 811091) (lf 105564391079976)) (node (node (lf 7046766629) (lf 128657893703776) (lf 7046766629) (lf 7046766629)) (node (lf 121510599237829) (lf 7969786163542802956324) (lf 121510599237829) (lf 121510599237829)) (lf 3473717) (lf 918828888695078956))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 8191075019440519381000) (lf 1482805) (lf 1482805)) (lf 123709890896033) (lf 3219847)) (node (node (lf 954862087519248530) (lf 12482986042) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (lf 130857723322570) (lf 9150539909450900865052)) (node (node (lf 2617548835) (lf 1053958868151517268) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 8781370837496880168982) (lf 44535388872717) (lf 44535388872717)) (lf 16712007896) (lf 11275026472)) (node (node (lf 8560081976655523119240) (lf 131956831289446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122609976533143) (lf 7305793449980110340134) (lf 122609976533143) (lf 122609976533143)) (lf 3490121) (lf 8855446056262632734764))) (node (node (node (lf 11275411588) (lf 9150503894947532996662) (lf 11275411588) (lf 11275411588)) (node (lf 991287) (lf 7453232278088559411208) (lf 991287) (lf 991287)) (lf 13134604255219358924836) (lf 6641584557038233780252)) (node (node (lf 270345) (lf 9150503900445091135552) (lf 270345) (lf 270345)) (node (lf 116561454579844) (lf 6272586616372495335436) (lf 116561454579844) (lf 116561454579844)) (lf 132507192090855) (lf 7822194198753371848744)) (node (node (lf 88255274414891845003001860) (lf 128657088397396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854107422429315212) (lf 8560226081394077073430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3178765) (lf 6862999537914772619308)) (node (node (lf 26941055131661) (lf 6051162634893771505672) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288981) (lf 7674728333653995716650) (lf 6510288981) (lf 6510288981)) (lf 3408215) (lf 7896044232040197341236))) (node (node (node (lf 112161729912964) (lf 9150593966940080570422) (lf 112161729912964) (lf 112161729912964)) (node (lf 104466155389082) (lf 8560081958509419560968) (lf 104466155389082) (lf 104466155389082)) (lf 62129454243941) (lf 94568469331996)) (node (node (lf 10478020867438799962132) (lf 126456722931776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5436399625) (lf 8781505939988143390732) (lf 5436399625) (lf 5436399625)) (lf 132507192107217) (lf 98967321215016)) (node (node (lf 127005875314855) (lf 819290) (lf 127005875314855) (lf 127005875314855)) (node (lf 132506252353741) (lf 7969876233336327274528) (lf 132506252353741) (lf 132506252353741)) (lf 3195173) (lf 8264979109117012951084)) (node (node (lf 1062944631225090188) (lf 7305577260705321746440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354476007636) (lf 7674737351848366751806) (lf 136354476007636) (lf 136354476007636)) (lf 3391845) (lf 7896161325630509187124)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (node (lf 132504104607913) (lf 8781325793804024987656) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332690018337) (lf 8781695121958818873412) (lf 53332690018337) (lf 53332690018337)) (lf 3506545)) (node (node (lf 3557007381) (lf 8855301948771138011194) (lf 3557007381) (lf 3557007381)) (node (lf 4362592305) (lf 7969903241739952013320) (lf 4362592305) (lf 4362592305)) (lf 131957033582760) (lf 837755299309240348)) (node (node (lf 1827007) (lf 1117004865827799116) (lf 1827007) (lf 1827007)) (node (lf 99739700883462732043010058) (lf 8191291198819703324692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958549) (lf 8265060171711282511912)) (node (node (lf 97318121824421) (lf 1080990361923141732) (lf 97318121824421) (lf 97318121824421)) (node (lf 120960776315076) (lf 8781505953182282924068) (lf 120960776315076) (lf 120960776315076)) (lf 3440955) (lf 7896161321232462676012))) (node (node (node (lf 13221601413) (lf 8265006136212335362102) (lf 13221601413) (lf 13221601413)) (node (lf 12148056213) (lf 6493992579054663139336) (lf 12148056213) (lf 12148056213)) (lf 1013431976714698912) (lf 3441021)) (node (node (lf 5838921751) (lf 123157785346106) (lf 5838921751) (lf 5838921751)) (node (lf 5167947843) (lf 7010429357724455305228) (lf 5167947843) (lf 5167947843)) (lf 130857655943338) (lf 1008892085149630492)) (node (node (lf 11476967587) (lf 8634085149367948017748) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 7453223278585886048278) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1007675) (lf 123156577386536)) (node (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (node (lf 999917878962077846) (lf 8560199068592405823526) (lf 999917878962077846) (lf 999917878962077846)) (lf 3342667) (lf 11543543852))) (node (node (node (lf 352267) (lf 954863183272247350) (lf 352267) (lf 352267)) (node (lf 8120606761) (lf 8781397851398063046664) (lf 8120606761) (lf 8120606761)) (lf 61029808136231) (lf 7527028272577902870556)) (node (node (lf 50031738724379) (lf 8634031095177303195712) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 7010483400919983849484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16108085478) (lf 8486276985408123666472)) (node (node (lf 99517145063557) (lf 117654455795798) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449747535) (lf 7305631313796454940698) (lf 7449747535) (lf 7449747535)) (lf 3162383) (lf 8486313016404165951532)) (node (node (lf 26941055082509) (lf 7010393326728413020168) (lf 26941055082509) (lf 26941055082509)) (node (lf 794713) (lf 8560226092389193351210) (lf 794713) (lf 794713)) (lf 3391835) (lf 7822284277342989189172))) (node (node (node (lf 9961593105863934033926) (lf 1080963973644058678) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4094124061) (lf 7969849198544423469064) (lf 4094124061) (lf 4094124061)) (lf 7584161895) (lf 7896017197248293535772)) (node (node (lf 121506840682637) (lf 8265096220299510841420) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973352517) (lf 5903633724897170210836) (lf 5973352517) (lf 5973352517)) (lf 132507057856721) (lf 9150404808059149271080)) (node (node (lf 126456052375714) (lf 15704342618) (lf 126456052375714) (lf 126456052375714)) (node (lf 16107962577) (lf 6272640672762163413028) (lf 16107962577) (lf 16107962577)) (lf 3211559) (lf 8855274919476792344620)) (node (node (lf 4228259887) (lf 8191020976244990836744) (lf 4228259887) (lf 4228259887)) (node (lf 12765696388194831515674) (lf 8560199081786545356862) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3539301) (lf 8855392017465150701620)))) (node (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (node (lf 1499317) (lf 6051252706886319079432) (lf 1499317) (lf 1499317)) (node (lf 1585320401457315872) (lf 7969930299621600002122) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3252619)) (node (node (lf 117108525670547) (lf 112162668904506) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624206496) (lf 8560226073697495678984) (lf 106115624206496) (lf 106115624206496)) (lf 1925227) (lf 102265050841116)) (node (node (lf 6509830173) (lf 9150639015030982262860) (lf 6509830173) (lf 6509830173)) (node (lf 128656552321218) (lf 7010483406417541988374) (lf 128656552321218) (lf 128656552321218)) (lf 8121147447) (lf 9150503887250951602216)) (node (node (lf 128104984289447) (lf 1117021358502264932) (lf 128104984289447) (lf 128104984289447)) (node (lf 990910679573102740) (lf 7969930278730879074340) (lf 990910679573102740) (lf 990910679573102740)) (lf 3309887) (lf 8634031084182186917932))) (node (node (node (lf 73735) (lf 8855301946572114755638) (lf 73735) (lf 73735)) (node (lf 3691307031) (lf 7674584199774221926408) (lf 3691307031) (lf 3691307031)) (lf 7181492323) (lf 3383707)) (node (node (lf 188437) (lf 126456320278586) (lf 188437) (lf 188437)) (node (lf 6778691653) (lf 7674512144379207122956) (lf 6778691653) (lf 6778691653)) (lf 16175177933) (lf 128653330300956)) (node (node (lf 1400995) (lf 1080980466318475348) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 7969849206241004863510) (lf 121510062301381) (lf 121510062301381)) (lf 1941725) (lf 11275108392)) (node (node (lf 102266125508770) (lf 720652914447876108) (lf 102266125508770) (lf 102266125508770)) (node (lf 5973401685) (lf 8781695105466144456742) (lf 5973401685) (lf 5973401685)) (lf 3457357) (lf 9150638997438796218412))) (node (node (node (lf 81000833945388945089052676) (lf 963870382527004726) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 991297) (lf 7674611221371986198536) (lf 991297) (lf 991297)) (lf 131407277777063) (lf 6641602571436743295004)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 126458200121538) (lf 7674584201973245181964) (lf 126458200121538) (lf 126458200121538)) (lf 62129856913457) (lf 6862999535715749363752)) (node (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 7231979448788838760480) (lf 7449731143) (lf 7449731143)) (lf 3227927) (lf 7822239236948668891180)) (node (node (lf 95119232770189) (lf 7674476113383164837896) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762043093) (lf 7674737344151785357360) (lf 136903762043093) (lf 136903762043093)) (lf 3318163) (lf 8855301945472603127860))) (node (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (node (lf 4094074925) (lf 7674728314962298044424) (lf 4094074925) (lf 4094074925)) (lf 7584161893) (lf 9150395794262824747036)) (node (node (lf 990879889489084556) (lf 9150539935839179931724) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973254153) (lf 7969669061156398088212) (lf 5973254153) (lf 5973254153)) (lf 1085498367919587504) (lf 9150422822457658785832)) (node (node (lf 22542605918217) (lf 1080987063388242016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 7674593222366639472676) (lf 1744981) (lf 1744981)) (lf 3326247) (lf 7896071249239915102252)) (node (node (lf 7449468971) (lf 6051207670890045292552) (lf 7449468971) (lf 7449468971)) (node (lf 14832804045) (lf 8191327250706466537534) (lf 14832804045) (lf 14832804045)) (lf 3342697) (lf 963869283015376948))))) (node (node (node (node (node (lf 155659) (lf 1008905279289163828) (lf 155659) (lf 155659)) (node (lf 91880723694654925561987088) (lf 7231799291609604079624) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690034775) (lf 7969885260326791331908) (lf 53332690034775) (lf 53332690034775)) (lf 3260783)) (node (node (lf 1812127763) (lf 136351656640566) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893935570990) (lf 7453376393276635529224) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 8121032745) (lf 8264961085922410414108)) (node (node (lf 1564833) (lf 13690945612) (lf 1564833) (lf 1564833)) (node (lf 7047159817) (lf 7231844334202947633172) (lf 7047159817) (lf 7047159817)) (lf 974931) (lf 8633941009990616088616)) (node (node (lf 3288670245) (lf 126458870415456) (lf 3288670245) (lf 3288670245)) (node (lf 102762974708232082422267924) (lf 7969759141945038684196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3211569) (lf 8855301941074556616748))) (node (node (node (lf 4630618117) (lf 837769592960401462) (lf 4630618117) (lf 4630618117)) (node (lf 1499299) (lf 7453205256490795139080) (lf 1499299) (lf 1499299)) (lf 123710025179297) (lf 3473785)) (node (node (lf 117110136283269) (lf 116560715481146) (lf 117110136283269) (lf 117110136283269)) (node (lf 1597507) (lf 5534689831825006821388) (lf 1597507) (lf 1597507)) (lf 131407546245323) (lf 105563585773596)) (node (node (lf 15101075617) (lf 8265105231896812109908) (lf 15101075617) (lf 15101075617)) (node (lf 44535388921925) (lf 7969714098252183502870) (lf 44535388921925) (lf 44535388921925)) (lf 16712007896) (lf 9150548923247225389096)) (node (node (lf 128104984289417) (lf 8855491124144743727206) (lf 128104984289417) (lf 128104984289417)) (node (lf 103367511405016791359471638) (lf 7231979452087373643814) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408201) (lf 11543461932))) (node (node (node (lf 335881) (lf 918834386253217846) (lf 335881) (lf 335881)) (node (lf 532535) (lf 7010510420318724866056) (lf 532535) (lf 532535)) (lf 13134604255219359170596) (lf 15033171975)) (node (node (lf 270357) (lf 136351925076026) (lf 270357) (lf 270357)) (node (lf 116561924366530) (lf 7231799293808627335180) (lf 116561924366530) (lf 116561924366530)) (lf 62129856929895) (lf 6862963506918730334248)) (node (node (lf 55528894341157) (lf 9150621005030519259220) (lf 55528894341157) (lf 55528894341157)) (node (lf 8117504253868195217548) (lf 7674737329858134196246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3482023) (lf 9150666016837537234984)) (node (node (lf 1417261) (lf 5534653800828964536328) (lf 1417261) (lf 1417261)) (node (lf 8120901719) (lf 8560145027595900534826) (lf 8120901719) (lf 8120901719)) (lf 3424597) (lf 9150404814656219037748))) (node (node (node (lf 112711552966797) (lf 12214550582) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751533025091626) (lf 7305703361494888349704) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 127558852591782) (lf 8633850931400998748188)) (node (node (lf 33537051025421) (lf 1053947873035321408) (lf 33537051025421) (lf 33537051025421)) (node (lf 4765294601) (lf 8560054939110678544396) (lf 4765294601) (lf 4765294601)) (lf 1657386792661942320) (lf 8486313014205142695976)) (node (node (lf 88859811120685952352403462) (lf 123152013983834) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448785) (lf 7305793446681575456800) (lf 5436448785) (lf 5436448785)) (lf 3375389) (lf 7822257251347178405932)) (node (node (lf 792728653582860428) (lf 6493920521460625080328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1117015867454570708) (lf 8191237178713918963774) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490145) (lf 8855355988668131672116)))) (node (node (node (node (lf 1204357) (lf 1080962874132430900) (lf 1204357) (lf 1204357)) (node (lf 106114751766697) (lf 7969669054559328321544) (lf 106114751766697) (lf 106114751766697)) (node (lf 15034212566) (lf 7969930296323065118788) (lf 15034212566) (lf 15034212566)) (lf 3441009)) (node (node (lf 1237139) (lf 864793389747929146) (lf 1237139) (lf 1237139)) (node (lf 12953575607) (lf 8560181037701221892104) (lf 12953575607) (lf 12953575607)) (lf 136904835915945) (lf 7084387479601361141788)) (node (node (lf 1826971) (lf 1035940071327170636) (lf 1826971) (lf 1826971)) (node (lf 12101532535098593280008) (lf 7231979442191768993812) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 13651140118578578866258) (lf 7822338313941447966760)) (node (node (lf 3288670217) (lf 9150666047623862812768) (lf 3288670217) (lf 3288670217)) (node (lf 121510599237781) (lf 8560081973902582349860) (lf 121510599237781) (lf 121510599237781)) (lf 3227961) (lf 8633995055385167888428))) (node (node (node (lf 13221568645) (lf 7527136373262611120182) (lf 13221568645) (lf 13221568645)) (node (lf 4094074917) (lf 8560009900915381501960) (lf 4094074917) (lf 4094074917)) (lf 123709622460577) (lf 3375485)) (node (node (lf 954862087049461892) (lf 8634085135074296856634) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13624729795) (lf 6124985642184786214924) (lf 13624729795) (lf 13624729795)) (lf 130857723322538) (lf 116558702215196)) (node (node (lf 2885984291) (lf 1117009263874228308) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 6125057705276382412822) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16712007896) (lf 1008898682219397160)) (node (node (lf 1044928033423917192) (lf 136354877866086) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122060287959238) (lf 7674728331454972461094) (lf 122060287959238) (lf 122060287959238)) (lf 3195211) (lf 9150593961442522431532))) (node (node (node (lf 1376393) (lf 112162400469046) (lf 1376393) (lf 1376393)) (node (lf 532533) (lf 7674593206973476683784) (lf 532533) (lf 532533)) (lf 1892455) (lf 6715371533333206204444)) (node (node (lf 729121) (lf 112163071557696) (lf 729121) (lf 729121)) (node (lf 116561924366468) (lf 7010456379322219577356) (lf 116561924366468) (lf 116561924366468)) (lf 131957436268774) (lf 774711500924616744)) (node (node (lf 99517145063587) (lf 9150666041026793046100) (lf 99517145063587) (lf 99517145063587)) (node (lf 8707854109071898083468) (lf 8560262110191096102934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3195149) (lf 7084360466799689891884)) (node (node (lf 33538124898341) (lf 6124949611188743929864) (lf 33538124898341) (lf 33538124898341)) (node (lf 8120901717) (lf 8560172049193664806954) (lf 8120901717) (lf 8120901717)) (lf 3424599) (lf 837768492777685044))) (node (node (node (lf 112161730035853) (lf 123157516910646) (lf 112161730035853) (lf 112161730035853)) (node (lf 4362575931) (lf 7231979435594699227144) (lf 4362575931) (lf 4362575931)) (lf 66527500755045) (lf 6862999529118679597084)) (node (node (lf 10478020867438799912972) (lf 131954281152576) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7047159879) (lf 7453367388276404027404) (lf 7047159879) (lf 7047159879)) (lf 132507192107185) (lf 7084369471799921393704)) (node (node (lf 100066833784994) (lf 1117019159478976602) (lf 100066833784994) (lf 100066833784994)) (node (lf 131956429430988) (lf 8560172043696106668064) (lf 131956429430988) (lf 131956429430988)) (lf 3227941) (lf 837764095402262572)) (node (node (lf 1062946280693858444) (lf 7453151213295266594824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909840411) (lf 7969885257028256448574) (lf 52232909840411) (lf 52232909840411)) (lf 3424613) (lf 954862083089530932)))) (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (node (lf 105564995944616) (lf 5903651732698609958920) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332689952801) (lf 7969930297422576746566) (lf 53332689952801) (lf 53332689952801)) (lf 3359091)) (node (node (lf 5704491029) (lf 105565599039546) (lf 5704491029) (lf 5704491029)) (node (lf 4362592289) (lf 8560199052099731406856) (lf 4362592289) (lf 4362592289)) (lf 136355080093864) (lf 8633913981795782049820)) (node (node (lf 999903581619568790) (lf 13691027532) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 99740291179273090748661770) (lf 8560226080294565445652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958517) (lf 918826689671823400)) (node (node (lf 92919941079177) (lf 1117019159478976612) (lf 92919941079177) (lf 92919941079177)) (node (lf 120960776315028) (lf 7305793448880598712356) (lf 120960776315028) (lf 120960776315028)) (lf 3522875) (lf 8265096202707324796972))) (node (node (node (lf 11074183301) (lf 864791190724673590) (lf 11074183301) (lf 11074183301)) (node (lf 12148048020) (lf 7231862342004387381256) (lf 12148048020) (lf 12148048020)) (lf 1013430876934635680) (lf 3473789)) (node (node (lf 10256777044238822162438) (lf 1116994970223149114) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5704884293) (lf 7231790286609372577804) (lf 5704884293) (lf 5704884293)) (lf 16175177963) (lf 9150593952646429409308)) (node (node (lf 1351843) (lf 9150593983432754987092) (lf 1351843) (lf 1351843)) (node (lf 130306155323595) (lf 8781388851895389683734) (lf 130306155323595) (lf 130306155323595)) (lf 1007677) (lf 1035920280117870632)) (node (node (lf 58827026571307) (lf 136355548954736) (lf 58827026571307) (lf 58827026571307)) (node (lf 122060220711062) (lf 7969930279830390702118) (lf 122060220711062) (lf 122060220711062)) (lf 3375437) (lf 8634112148975479734316))) (node (node (node (lf 614411) (lf 8855392018564662329398) (lf 614411) (lf 614411)) (node (lf 991285) (lf 6494019600652427411464) (lf 991285) (lf 991285)) (lf 108203214782563847118798918) (lf 756690506016423964)) (node (node (lf 10404368996933625331722) (lf 9150539929242110165056) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 127008023044291) (lf 7231844329804901122060) (lf 127008023044291) (lf 127008023044291)) (lf 16040935654) (lf 8633850937998068514856)) (node (node (lf 99517413499013) (lf 1117010363385856086) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989323) (lf 7969876230037792391194) (lf 6375989323) (lf 6375989323)) (lf 3211535) (lf 98967589650476)) (node (node (lf 11068316686594672508964) (lf 7231754255613330292744) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8120967257) (lf 7231979457584931782704) (lf 8120967257) (lf 8120967257)) (lf 3440987) (lf 7896071253637961613364))) (node (node (node (lf 2214731789) (lf 1116992771199893558) (lf 2214731789) (lf 2214731789)) (node (lf 4362575925) (lf 8781505937789120135176) (lf 4362575925) (lf 4362575925)) (lf 8121032807) (lf 810733700873879580)) (node (node (lf 121506572181645) (lf 8486457149184428113996) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047094341) (lf 7010438369321756573716) (lf 7047094341) (lf 7047094341)) (lf 132507057856689) (lf 100066832859176)) (node (node (lf 1384489) (lf 16107044954) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 7010510435711887654948) (lf 5839167571) (lf 5839167571)) (lf 3227943) (lf 9150422824656682041388)) (node (node (lf 7449485359) (lf 8559955857719852957704) (lf 7449485359) (lf 7449485359)) (node (lf 15101305045) (lf 7969930293024530235454) (lf 15101305045) (lf 15101305045)) (lf 3359079) (lf 9150539922645040398388)))) (node (node (node (node (lf 872488965) (lf 7084387493895012302902) (lf 872488965) (lf 872488965)) (node (lf 1532085) (lf 6125039683181291503624) (lf 1532085) (lf 1532085)) (node (lf 12986944728738332016672) (lf 8191327260602071187536) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375481)) (node (node (lf 117110136283283) (lf 8265096210403906191418) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953567408) (lf 8781587002582412951560) (lf 12953567408) (lf 12953567408)) (lf 61030076604459) (lf 7822284264148849655836)) (node (node (lf 53330676293661) (lf 128656551526476) (lf 53330676293661) (lf 53330676293661)) (node (lf 15705145547) (lf 7231844335302459260950) (lf 15705145547) (lf 15705145547)) (lf 7986798679) (lf 112161460944936)) (node (node (lf 128104447402121) (lf 15704342628) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 8560262117887677497380) (lf 1761367) (lf 1761367)) (lf 3350935) (lf 9150539918246993887276))) (node (node (node (lf 188423) (lf 9150449851752004452406) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 8560027915313891016712) (lf 34638307581975) (lf 34638307581975)) (lf 57731139264581) (lf 11274616839)) (node (node (lf 270359) (lf 9150639005135377612858) (lf 270359) (lf 270359)) (node (lf 55531042086981) (lf 7969660049559096819724) (lf 55531042086981) (lf 55531042086981)) (lf 16175177901) (lf 131951865233436)) (node (node (lf 1351717) (lf 1117009263874310228) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 7305793441184017317910) (lf 130306155323589) (lf 130306155323589)) (lf 1933532) (lf 9150620980841263448104)) (node (node (lf 128654404575394) (lf 909815093511405600) (lf 128654404575394) (lf 128654404575394)) (node (lf 6510288983) (lf 7969786166841337839658) (lf 6510288983) (lf 6510288983)) (lf 3490125) (lf 128654404042796))) (node (node (node (lf 81000834017446539126980612) (lf 8486466144289054965814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 991273) (lf 7969759126551875895304) (lf 991273) (lf 991273)) (lf 128108608413863) (lf 6862963500321660567580)) (node (node (lf 18143888236565) (lf 12885639232) (lf 18143888236565) (lf 18143888236565)) (node (lf 15436792007) (lf 7969732107153134878732) (lf 15436792007) (lf 15436792007)) (lf 62129856716849) (lf 7084360464600666636328)) (node (node (lf 88858040197222780681601030) (lf 14362116182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 7674701306558673305632) (lf 7449862223) (lf 7449862223)) (lf 3277079) (lf 819749696892747820)) (node (node (lf 97318390243469) (lf 5534689829625983565832) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930391) (lf 7305793463174249873470) (lf 136904298930391) (lf 136904298930391)) (lf 3375457) (lf 105565196386356))) (node (node (node (lf 5435957257) (lf 9150639002936354357302) (lf 5435957257) (lf 5435957257)) (node (lf 4094074909) (lf 7969876220142187741192) (lf 4094074909) (lf 4094074909)) (lf 8121032805) (lf 98966515908636)) (node (node (lf 990878240020267148) (lf 963882476483821644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7046995977) (lf 7010456383720266088468) (lf 7046995977) (lf 7046995977)) (lf 1085498367919390896) (lf 102265856147496)) (node (node (lf 3288670247) (lf 15033204832) (lf 3288670247) (lf 3288670247)) (node (lf 46734814781461) (lf 7969741127546529169444) (lf 46734814781461) (lf 46734814781461)) (lf 3195179) (lf 8265006130714777223212)) (node (node (lf 4228243495) (lf 6124994647185017716744) (lf 4228243495) (lf 4228243495)) (node (lf 14832803997) (lf 8560262132181328658494) (lf 14832803997) (lf 14832803997)) (lf 3359083) (lf 8855401024664405458996))))) (node (node (node (node (node (lf 286731) (lf 9150593965840568942644) (lf 286731) (lf 286731)) (node (lf 91882494649641645491191848) (lf 7305586267904576503816) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 52232909938767) (lf 8560181070686570725444) (lf 52232909938767) (lf 52232909938767)) (lf 3285391)) (node (node (lf 10134659219) (lf 7822284280641524072506) (lf 10134659219) (lf 10134659219)) (node (lf 1432179870104207406) (lf 7674737322161552801800) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 108807751488355205487820840) (lf 819740900799725596)) (node (node (lf 1826977) (lf 1008918473428697164) (lf 1826977) (lf 1826977)) (node (lf 12101532535098593296452) (lf 7305631310497920057364) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1007715) (lf 8855301938875533361192)) (node (node (lf 26940786647049) (lf 8855491120846208843872) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308434414017740820) (lf 8560054952304818077732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3309873) (lf 105564659515436))) (node (node (node (lf 9463472261) (lf 8633913996089433210934) (lf 9463472261) (lf 9463472261)) (node (lf 1499283) (lf 7674566185375712411656) (lf 1499283) (lf 1499283)) (lf 123709890961617) (lf 3506553)) (node (node (lf 810733704834072708) (lf 117660227125306) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4765294659) (lf 5682263784414951669772) (lf 4765294659) (lf 4765294659)) (lf 130307900137643) (lf 9150503880653881835548)) (node (node (lf 123708011454621) (lf 8634040113371674230868) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 8191075027137100775446) (lf 44535388921869) (lf 44535388921869)) (lf 2040040) (lf 117659019165736)) (node (node (lf 792726454291169416) (lf 9150639029324633423974) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 122610110881991) (lf 7305766428382346068006) (lf 122610110881991) (lf 122610110881991)) (lf 3424585) (lf 1008900881242652716))) (node (node (node (lf 11275411588) (lf 8633995060882726027318) (lf 11275411588) (lf 11275411588)) (node (lf 8120705079) (lf 7231871349203642138632) (lf 8120705079) (lf 8120705079)) (lf 107598678058756990325784612) (lf 15033171979)) (node (node (lf 172041) (lf 7822338327135587500096) (lf 172041) (lf 172041)) (node (lf 954875284410613892) (lf 7453160222693544607756) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856929839) (lf 7084324435803647606824)) (node (node (lf 88253503491431971867082756) (lf 126458065109076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707800064226900869260) (lf 7969885235038023893014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3514795) (lf 131952670539816)) (node (node (lf 26941055131685) (lf 5682227753418909384712) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288981) (lf 8781505956480817807402) (lf 6510288981) (lf 6510288981)) (lf 3473749) (lf 100067638165556))) (node (node (node (lf 94568470126724) (lf 1008906378800791606) (lf 94568470126724) (lf 94568470126724)) (node (lf 11585104751533025091610) (lf 7674638242969750470664) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 130857387475110) (lf 8855211860285916020764)) (node (node (lf 18143888187405) (lf 12885721152) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352519) (lf 7969786150348663422988) (lf 5973352519) (lf 5973352519)) (lf 1657386792259289136) (lf 8855247895680004816936)) (node (node (lf 100616656707747) (lf 1117015860944044122) (lf 100616656707747) (lf 100616656707747)) (node (lf 7584096337) (lf 7453367399271520305184) (lf 7584096337) (lf 7584096337)) (lf 3440925) (lf 7896044227642150830124)) (node (node (lf 1062946280693907620) (lf 7010429355525432049672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136354006221012) (lf 8560172060188781084734) (lf 136354006221012) (lf 136354006221012)) (lf 3514795) (lf 9150503893848021368884)))) (node (node (node (node (lf 1335429) (lf 12080414772) (lf 1335429) (lf 1335429)) (node (lf 132503030833321) (lf 8191029983444245594120) (lf 132503030833321) (lf 132503030833321)) (node (lf 1843297) (lf 8560226106682844512324) (lf 1843297) (lf 1843297)) (lf 3457393)) (node (node (lf 1269907) (lf 8486367067296275890234) (lf 1269907) (lf 1269907)) (node (lf 105565935583414) (lf 8781541966586139164680) (lf 105565935583414) (lf 105565935583414)) (lf 136905372803241) (lf 7527109337371195686940)) (node (node (lf 1564823) (lf 1053954470105088076) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 7674701299961603538964) (lf 1663051) (lf 1663051)) (lf 991349) (lf 7896125290236420390952)) (node (node (lf 7046832169) (lf 131956428636256) (lf 7046832169) (lf 7046832169)) (node (lf 119311307415701) (lf 7231979450987862016036) (lf 119311307415701) (lf 119311307415701)) (lf 3277113) (lf 9150503889449974857772))) (node (node (node (lf 10000375941) (lf 7822284278442500816950) (lf 10000375941) (lf 10000375941)) (node (lf 3557072917) (lf 6125057697579801018376) (lf 3557072917) (lf 3557072917)) (lf 1013431976714764496) (lf 3391869)) (node (node (lf 954862087519248516) (lf 8855446063959214129210) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 111063963566275) (lf 6272559594774731063308) (lf 111063963566275) (lf 111063963566275)) (lf 1071986469458493610) (lf 117658213859356)) (node (node (lf 2886000675) (lf 14227816532) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 6272631657866327261206) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1007723) (lf 8855446054063609479208)) (node (node (lf 1044931881915957384) (lf 9150666053121420951658) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 122060287959190) (lf 7969876236634862157862) (lf 122060287959190) (lf 122060287959190)) (lf 3244363) (lf 123156845821996))) (node (node (node (lf 106507) (lf 7896161326730020814902) (lf 106507) (lf 106507)) (node (lf 8120705077) (lf 7969741112153366380552) (lf 8120705077) (lf 8120705077)) (lf 61029942616103) (lf 6862945485923151052828)) (node (node (lf 729097) (lf 7896161332227578953792) (lf 729097) (lf 729097)) (node (lf 1630279) (lf 7231817308207136849932) (lf 1630279) (lf 1630279)) (lf 131957436268774) (lf 8264916056523206393896)) (node (node (lf 99517413499043) (lf 131955623329876) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436465227) (lf 7010483408616565243930) (lf 5436465227) (lf 5436465227)) (lf 3244301) (lf 7822230229749414133804)) (node (node (lf 24741897609229) (lf 6272523563778688778248) (lf 24741897609229) (lf 24741897609229)) (node (lf 729173) (lf 7674737340853250474026) (lf 729173) (lf 729173)) (lf 3490135) (lf 8633913994989921583156))) (node (node (node (lf 918828892453707908) (lf 1035927976699265078) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094124085) (lf 7305766411889671651336) (lf 4094124085) (lf 4094124085)) (lf 7047274597) (lf 7084360458003596869660)) (node (node (lf 88521223348365) (lf 136352327729216) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973270537) (lf 7969876222341210996748) (lf 5973270537) (lf 5973270537)) (lf 132507192074417) (lf 7527091329569755938856)) (node (node (lf 126455112851618) (lf 15435874394) (lf 126455112851618) (lf 126455112851618)) (node (lf 15034097868) (lf 7674755349754201849888) (lf 15034097868) (lf 15034097868)) (lf 3260709) (lf 8486340038001930223660)) (node (node (lf 3288719403) (lf 7674512142180183867400) (lf 3288719403) (lf 3288719403)) (node (lf 12765696389844703002698) (lf 8781541996272953114686) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457381) (lf 954862083760619572)))) (node (node (node (node (lf 1597603) (lf 9150666023434607001652) (lf 1597603) (lf 1597603)) (node (lf 131953275011240) (lf 6051225685288554807304) (lf 131953275011240) (lf 131953275011240)) (node (lf 53332287299617) (lf 8560226107782356140102) (lf 53332287299617) (lf 53332287299617)) (lf 3391859)) (node (node (lf 5704687637) (lf 7822338323837052616762) (lf 5704687637) (lf 5704687637)) (node (lf 4362477601) (lf 7969930263337716285448) (lf 4362477601) (lf 4362477601)) (lf 1117024664621465768) (lf 8855274910680699322396)) (node (node (lf 1318945) (lf 8855473095452583051340) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 6272586621870053474326) (lf 129206375243971) (lf 129206375243971)) (lf 8121147495) (lf 8633995053186144632872)) (node (node (lf 128104447402149) (lf 15435874404) (lf 128104447402149) (lf 128104447402149)) (node (lf 118761551593620) (lf 7674728330355460833316) (lf 118761551593620) (lf 118761551593620)) (lf 3244351) (lf 954857685714108460))) (node (node (node (lf 13221666949) (lf 8486367065097252634678) (lf 13221666949) (lf 13221666949)) (node (lf 4228309031) (lf 7305649318299359805448) (lf 4228309031) (lf 4228309031)) (lf 6913040483) (lf 3506557)) (node (node (lf 14429905047) (lf 12483067962) (lf 14429905047) (lf 14429905047)) (node (lf 6778626117) (lf 7305577262904345001996) (lf 6778626117) (lf 6778626117)) (lf 15906726093) (lf 123155772080156)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 7969741119849947774998) (lf 114912724082829) (lf 114912724082829)) (lf 958525) (lf 1080956277062664232)) (node (node (lf 58827831877675) (lf 882780302010253320) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777753) (lf 8560226090190170095654) (lf 1777753) (lf 1777753)) (lf 3391821) (lf 8855473077860397006892))) (node (node (node (lf 1155085) (lf 9150539923744552026166) (lf 1155085) (lf 1155085)) (node (lf 532521) (lf 7231889363602151653384) (lf 532521) (lf 532521)) (lf 108203214755541699262988326) (lf 9150341751067296202780)) (node (node (lf 12550643867) (lf 116561118134336) (lf 12550643867) (lf 12550643867)) (node (lf 14362927298) (lf 7305631306099873546252) (lf 14362927298) (lf 14362927298)) (lf 1974385) (lf 9150359772062875484200)) (node (node (lf 774711505958748292) (lf 14362034262) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7449731147) (lf 8560226083593100328986) (lf 7449731147) (lf 7449731147)) (lf 3244303) (lf 6863008545114027376684)) (node (node (lf 97318390292645) (lf 7305541231908302716936) (lf 97318390292645) (lf 97318390292645)) (node (lf 991321) (lf 7305793455477668479024) (lf 991321) (lf 991321)) (lf 3473755) (lf 864790090541957172))) (node (node (node (lf 3288473613) (lf 12214632502) (lf 3288473613) (lf 3288473613)) (node (lf 4362575917) (lf 7305793433487435923464) (lf 4362575917) (lf 4362575917)) (lf 7047274537) (lf 810733701544968220)) (node (node (lf 720662262378037388) (lf 8634031101774372962380) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5436383241) (lf 7305586274501646270484) (lf 5436383241) (lf 5436383241)) (lf 132507057660081) (lf 7527109343968265453608)) (node (node (lf 26940786663461) (lf 16643981402) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 7231871364596804927524) (lf 6107603027) (lf 6107603027)) (lf 3260711) (lf 102266124582956)) (node (node (lf 3154468903) (lf 5682272789415183171592) (lf 3154468903) (lf 3154468903)) (node (lf 15101305037) (lf 8191291221909447508030) (lf 15101305037) (lf 15101305037)) (lf 3424615) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 7527109351664846848054) (lf 2483101701) (lf 2483101701)) (node (lf 1482915) (lf 7010483398720960593928) (lf 1482915) (lf 1482915)) (node (lf 1585320401054597152) (lf 8560262142076933308496) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408249)) (node (node (lf 99516339626117) (lf 954865382295502906) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953567392) (lf 8560262102494514708488) (lf 12953567392) (lf 12953567392)) (lf 13355992209000575549514) (lf 864776897073512476)) (node (node (lf 6510092321) (lf 9150666036628746534988) (lf 6510092321) (lf 6510092321)) (node (lf 128656552321218) (lf 7305631311597431685142) (lf 128656552321218) (lf 128656552321218)) (lf 7986667575) (lf 954855486690852904)) (node (node (lf 97318121808009) (lf 1117024657037197412) (lf 97318121808009) (lf 97318121808009)) (node (lf 52232641372183) (lf 8560054953404329705510) (lf 52232641372183) (lf 52232641372183)) (lf 3547567) (lf 116559775957036))) (node (node (node (lf 319495) (lf 105565330604086) (lf 319495) (lf 319495)) (node (lf 104465886920854) (lf 8781388844198808289288) (lf 104465886920854) (lf 104465886920854)) (lf 55531981545509) (lf 11274616843)) (node (node (lf 5972959255) (lf 128655343566906) (lf 5972959255) (lf 5972959255)) (node (lf 97926681115943859833552900) (lf 8191020978444014092300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906480301) (lf 136349911810076)) (node (node (lf 29140078370853) (lf 14227898452) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323533) (lf 7453367393773962166294) (lf 130306155323533) (lf 130306155323533)) (lf 3195139) (lf 126455112319016)) (node (node (lf 128655344107691) (lf 855777395541000234) (lf 128655344107691) (lf 128655344107691)) (node (lf 6510288983) (lf 8560081977201117233194) (lf 6510288983) (lf 6510288983)) (lf 3244369) (lf 9150666019036560490540))) (node (node (node (lf 95118293049477) (lf 8855401025763917086774) (lf 95118293049477) (lf 95118293049477)) (node (lf 11511308769138041061416) (lf 8560054936911655288840) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 131407143297191) (lf 7084324429206577840156)) (node (node (lf 18143888236557) (lf 1008911876358930496) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436399685) (lf 8560027917512914272268) (lf 5436399685) (lf 5436399685)) (lf 62129454063665) (lf 7822230227550390878248)) (node (node (lf 88859811084653856798556166) (lf 128657222615126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 7969849211738563002400) (lf 1712209) (lf 1712209)) (lf 3293463) (lf 8633895976193365557292)) (node (node (lf 130304007577765) (lf 5682263782215928414216) (lf 130304007577765) (lf 130304007577765)) (node (lf 136904298930389) (lf 7453367415764194721854) (lf 136904298930389) (lf 136904298930389)) (lf 3408225) (lf 7822338320538517733428))) (node (node (node (lf 3288604689) (lf 128655075131446) (lf 3288604689) (lf 3288604689)) (node (lf 4094009373) (lf 8191237149027105013768) (lf 4094009373) (lf 4094009373)) (lf 7047258153) (lf 6863008536317934354460)) (node (node (lf 990879889489035404) (lf 9150548943038434689100) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7047159889) (lf 7231817312605183361044) (lf 7047159889) (lf 7047159889)) (lf 1085497268139327664) (lf 7822284270745919422504)) (node (node (lf 26940786663433) (lf 8634112177562782056544) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 8560036937906308562980) (lf 48933972254741) (lf 48933972254741)) (lf 3309867) (lf 864785693166534700)) (node (node (lf 7449468967) (lf 6272568599774962565128) (lf 7449468967) (lf 7449468967)) (node (lf 14832738461) (lf 8781623061066245931070) (lf 14832738461) (lf 14832738461)) (lf 3391851) (lf 117659824472116))))) (node (node (node (node (node (lf 286739) (lf 123157382692916) (lf 286739) (lf 286739)) (node (lf 91882494582086001678942224) (lf 7453160220494521352200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1576312652513853518) (lf 7674755369545411149892) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3375473)) (node (node (lf 10403094675) (lf 7896071256936496496698) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405495) (lf 7969885227341442498568) (lf 106115691405495) (lf 106115691405495)) (lf 136905372803303) (lf 9150404801462079504412)) (node (node (lf 1269911) (lf 9150593979034708475980) (lf 1269911) (lf 1269911)) (node (lf 12101532535097922191368) (lf 7969714097152671875092) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 1007699) (lf 9150449844055423057960)) (node (node (lf 2751766537) (lf 9150639026026098540640) (lf 2751766537) (lf 2751766537)) (node (lf 12544308436063486509076) (lf 7674638258362913259556) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3424565) (lf 7822338316140471222316))) (node (node (node (lf 10000343173) (lf 9150422830154240180278) (lf 10000343173) (lf 10000343173)) (node (lf 1532067) (lf 7969714090555602108424) (lf 1532067) (lf 1532067)) (lf 123709890961569) (lf 3187075)) (node (node (lf 954848892909928580) (lf 1116994970223067194) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (lf 131407411765419) (lf 112160655638556)) (node (node (lf 123158188531868) (lf 9150548947436481200212) (lf 123158188531868) (lf 123158188531868)) (node (lf 42336231399437) (lf 8560009908611962896406) (lf 42336231399437) (lf 42336231399437)) (lf 2040024) (lf 1116985074618417192)) (node (node (lf 1044931881915957412) (lf 9150666050922397696102) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119311441649815) (lf 7969849215037097885734) (lf 119311441649815) (lf 119311441649815)) (lf 3457353) (lf 8634085127377715462188))) (node (node (node (lf 1122436) (lf 8855355989767643299894) (lf 1122436) (lf 1122436)) (node (lf 450601) (lf 7305658325498614562824) (lf 450601) (lf 450601)) (lf 13134604253569890156580) (lf 6346436651858344083484)) (node (node (lf 729109) (lf 8633995066380284166208) (lf 729109) (lf 729109)) (node (lf 112163408068740) (lf 7674521151578461880332) (lf 112163408068740) (lf 112163408068740)) (lf 13503521126143398363182) (lf 7527046293573482151976)) (node (node (lf 88255274378863047984037892) (lf 9150639019429028773972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132620) (lf 7674755344256643710998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3383707) (lf 136350717116456)) (node (node (lf 33538393350187) (lf 5903588682303826657288) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526963769429) (lf 7305793452179133595690) (lf 66526963769429) (lf 66526963769429)) (lf 3490133) (lf 7822257255745224917044))) (node (node (node (lf 112160656171140) (lf 8634085132875273601078) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819325099) (lf 7969786148149640167432) (lf 12819325099) (lf 12819325099)) (lf 1908841) (lf 9150359765465805717532)) (node (node (lf 33537319477261) (lf 8855473088855513284672) (lf 33537319477261) (lf 33537319477261)) (node (lf 7047094343) (lf 8560081960708442816524) (lf 7047094343) (lf 7047094343)) (lf 132507192107241) (lf 9150395800859894513704)) (node (node (lf 127004935774371) (lf 15033172058) (lf 127004935774371) (lf 127004935774371)) (node (lf 101553901350691461298487312) (lf 7674728328156437577760) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3522845) (lf 837764094731173932)) (node (node (lf 1062946280693907596) (lf 7231790284410349322248) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136354476007638) (lf 8781532989073698357310) (lf 136354476007638) (lf 136354476007638)) (lf 3375461) (lf 112162266251316)))) (node (node (node (node (lf 1597573) (lf 9150620987438333214772) (lf 1597573) (lf 1597573)) (node (lf 132504104607917) (lf 8559964864919107715080) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690018385) (lf 8560262135479863541828) (lf 53332690018385) (lf 53332690018385)) (lf 3482023)) (node (node (lf 1220629) (lf 8633941019886220738618) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 7674755336560062316552) (lf 1581121) (lf 1581121)) (lf 136355549880550) (lf 7822257242551085383708)) (node (node (lf 1826967) (lf 1080976068271964236) (lf 1826967) (lf 1826967)) (node (lf 58829979623499) (lf 7969876226739257507860) (lf 58829979623499) (lf 58829979623499)) (lf 958565) (lf 918826689000734760)) (node (node (lf 7046766601) (lf 136354475212896) (lf 7046766601) (lf 7046766601)) (node (lf 121510330671253) (lf 7969849213937586257956) (lf 121510330671253) (lf 121510330671253)) (lf 3359035) (lf 112161729380396))) (node (node (node (lf 11074117765) (lf 7896071254737473241142) (lf 11074117765) (lf 11074117765)) (node (lf 11363716799950764670996) (lf 6272631650169745866760) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1013431976714764448) (lf 3416479)) (node (node (lf 5838659603) (lf 9150593969139103825978) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (lf 129758144315562) (lf 10469720092)) (node (node (lf 11208532131) (lf 1008922871475208276) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 7010501420816051503126) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1007707) (lf 9150593959243499175976)) (node (node (lf 1044931881915941000) (lf 131957099724906) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 118761685827734) (lf 7674737338654227218470) (lf 118761685827734) (lf 118761685827734)) (lf 3293515) (lf 1116987273641754668))) (node (node (node (lf 221195) (lf 8265096208204882935862) (lf 221195) (lf 221195)) (node (lf 434217) (lf 8560036922513145774088) (lf 434217) (lf 434217)) (lf 57731273252903) (lf 7084306414808068325404)) (node (node (lf 1269787) (lf 954868680830386240) (lf 1269787) (lf 1269787)) (node (lf 6912925767) (lf 7305604284502109274124) (lf 6912925767) (lf 6912925767)) (lf 16108085482) (lf 774711501595705384)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (node (lf 6376005711) (lf 7231844337501482516506) (lf 6376005711) (lf 6376005711)) (lf 3260685) (lf 8264952087519248678956)) (node (node (lf 33538393350181) (lf 6493884492663606050824) (lf 33538393350181) (lf 33538393350181)) (node (lf 8120901717) (lf 7969930282029413957674) (lf 8120901717) (lf 8120901717)) (lf 3359067) (lf 102266661453876))) (node (node (node (lf 385035) (lf 1053942375477182518) (lf 385035) (lf 385035)) (node (lf 4094124077) (lf 7674701293364533772296) (lf 4094124077) (lf 4094124077)) (lf 66528037642343) (lf 7822230220953321111580)) (node (node (lf 121506840682645) (lf 7896161338824648720460) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047012361) (lf 8781532961585907662860) (lf 7047012361) (lf 7047012361)) (lf 132507191877809) (lf 819747497869492264)) (node (node (lf 1035927981128999074) (lf 1117021358502264922) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 16107839692) (lf 8191327234213792120864) (lf 16107839692) (lf 16107839692)) (lf 3326245) (lf 8633913990591875072044)) (node (node (lf 3288719399) (lf 7969660047360073564168) (lf 3288719399) (lf 3288719399)) (node (lf 12765696389844703002650) (lf 7969903271426765963326) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3506533) (lf 8486457135990288580660)))) (node (node (node (node (lf 106663500726404) (lf 131953475846196) (lf 106663500726404) (lf 106663500726404)) (node (lf 131954281685164) (lf 7674539163777948139528) (lf 131954281685164) (lf 131954281685164)) (node (lf 1585320401457315920) (lf 8560262136579375169606) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506547)) (node (node (lf 46732801187861) (lf 9150503897146556252218) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691323553) (lf 8191291192222633558024) (lf 106115691323553) (lf 106115691323553)) (lf 136355549880488) (lf 9150422815860589019164)) (node (node (lf 4362346525) (lf 9150621000632472748108) (lf 4362346525) (lf 4362346525)) (node (lf 13691871426) (lf 6272613643467817746454) (lf 13691871426) (lf 13691871426)) (lf 8121147479) (lf 8855355982071061905448)) (node (node (lf 97318121824393) (lf 1080992560946430052) (lf 97318121824393) (lf 97318121824393)) (node (lf 120960574849172) (lf 7969876235535350530084) (lf 120960574849172) (lf 120960574849172)) (lf 3277119) (lf 8486457131592242069548))) (node (node (node (lf 13221798021) (lf 8633941017687197483062) (lf 13221798021) (lf 13221798021)) (node (lf 4228309015) (lf 7453223270889304653832) (lf 4228309015) (lf 4228309015)) (lf 7181475939) (lf 3539325)) (node (node (lf 117659959222418) (lf 8855473085556978401338) (lf 117659959222418) (lf 117659959222418)) (node (lf 5167947781) (lf 7453151215494289850380) (lf 5167947781) (lf 5167947781)) (lf 15906726061) (lf 10469802012)) (node (node (lf 1368227) (lf 1053958868151599188) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 7231979443291280621590) (lf 130305886871693) (lf 130305886871693)) (lf 208915397509180) (lf 1116985074618499112)) (node (node (lf 90068884478223274941366282) (lf 720652914045222924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401685) (lf 8560262118987189125158) (lf 5973401685) (lf 5973401685)) (lf 3440973) (lf 9150620983040286703660))) (node (node (node (lf 42334217805837) (lf 116560447045686) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120705065) (lf 7305676339897124077576) (lf 8120705065) (lf 8120705065)) (lf 131407277777095) (lf 92369446043676)) (node (node (lf 102265051635858) (lf 9150548936441364922432) (lf 102265051635858) (lf 102265051635858)) (node (lf 15436669122) (lf 7453205258689818394636) (lf 15436669122) (lf 15436669122)) (lf 62129856913489) (lf 94569274638376)) (node (node (lf 810742502000967812) (lf 9150593984532266614870) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6375989319) (lf 7010555469509138186272) (lf 6375989319) (lf 6375989319)) (lf 3293455) (lf 7084369473998944649260)) (node (node (lf 130304007577771) (lf 7453115184498247565320) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709622509781) (lf 7674728336952530599984) (lf 123709622509781) (lf 123709622509781)) (lf 3277151) (lf 864790091213045812))) (node (node (node (lf 5435957261) (lf 8855473083357955145782) (lf 5435957261) (lf 5435957261)) (node (lf 4362575901) (lf 7453367386077380771848) (lf 4362575901) (lf 4362575901)) (lf 66528037642341) (lf 8633886960198017777692)) (node (node (lf 990879889489084564) (lf 8855392030659290234956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7047159877) (lf 7674521155976508391444) (lf 7047159877) (lf 7047159877)) (lf 132506789224625) (lf 837761896379007016)) (node (node (lf 2751782949) (lf 1053965465221365856) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 7453232293481722200100) (lf 6107619411) (lf 6107619411)) (lf 3309863) (lf 7822284272944942678060)) (node (node (lf 4228243499) (lf 5903633718300100444168) (lf 4228243499) (lf 4228243499)) (node (lf 15101304989) (lf 8781587032269226901566) (lf 15101304989) (lf 15101304989)) (lf 3457383) (lf 963869282344288308)))) (node (node (node (node (lf 1409392645) (lf 7822257256844736544822) (lf 1409392645) (lf 1409392645)) (node (lf 1482899) (lf 7231844327605877866504) (lf 1482899) (lf 1482899)) (node (lf 123710025212121) (lf 8781623070961850581072) (lf 123710025212121) (lf 123710025212121)) (lf 3424633)) (node (node (lf 117108525670533) (lf 8634031091878768312378) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624206496) (lf 8781623031379431981064) (lf 106115624206496) (lf 106115624206496)) (lf 13355992209000575549482) (lf 8855301932278463594524)) (node (node (lf 12953329821) (lf 131955086458956) (lf 12953329821) (lf 12953329821)) (node (lf 15705137346) (lf 7453205264187376533526) (lf 15705137346) (lf 15705137346)) (lf 2039929) (lf 9150539916047970631720)) (node (node (lf 128104984289445) (lf 16107044964) (lf 128104984289445) (lf 128104984289445)) (node (lf 103367511432038939215151174) (lf 7969786164642314584102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3342661) (lf 117659287601196))) (node (node (node (lf 581639) (lf 7822338321638029361206) (lf 581639) (lf 581639)) (node (lf 450613) (lf 6272640657369000624136) (lf 450613) (lf 450613)) (lf 57731139018789) (lf 1008911876090232839)) (node (node (lf 188425) (lf 9150666026733141884986) (lf 188425) (lf 188425)) (node (lf 117111747289283) (lf 8559955859918876213260) (lf 117111747289283) (lf 117111747289283)) (lf 1080994218401956012) (lf 6641602578033813061672)) (node (node (lf 55528357437477) (lf 8634112170965712289876) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886822541) (lf 7674728322658879438870) (lf 130305886822541) (lf 130305886822541)) (lf 3318163) (lf 9150638995239772962856)) (node (node (lf 1053944578930204834) (lf 936856482887630916) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8120901719) (lf 7231979454286396899370) (lf 8120901719) (lf 8120901719)) (lf 3375445) (lf 131952938975276))) (node (node (node (lf 112710479093893) (lf 9150548930943806783542) (lf 112710479093893) (lf 112710479093893)) (node (lf 1531963) (lf 8781415865796572561416) (lf 1531963) (lf 1531963)) (lf 130857454854342) (lf 7822194192156302082076)) (node (node (lf 33537319477275) (lf 9150593972437638709312) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973270597) (lf 7231889365801174908940) (lf 5973270597) (lf 5973270597)) (lf 1657386792662138960) (lf 810740297943646248)) (node (node (lf 88859811120682653817520134) (lf 131955757547606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223437) (lf 8191210140623480274976) (lf 6510223437) (lf 6510223437)) (lf 3277083) (lf 100067101294636)) (node (node (lf 130304007577741) (lf 5903624711100845686792) (lf 130304007577741) (lf 130304007577741)) (node (lf 1117015867454570708) (lf 7674728344649111994430) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3440993) (lf 7896125296833490157620))) (node (node (node (lf 5436088337) (lf 9150666024534118629430) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 8560172030501967134728) (lf 1564735) (lf 1564735)) (lf 8121098345) (lf 7084369465202851627036)) (node (node (lf 1319067) (lf 117661435084876) (lf 1319067) (lf 1319067)) (node (lf 5973352457) (lf 7305604288900155785236) (lf 5973352457) (lf 5973352457)) (lf 1007735) (lf 7896071247040891846696)) (node (node (lf 2751782921) (lf 8855473106447699329120) (lf 2751782921) (lf 2751782921)) (node (lf 12544308436063486623812) (lf 8781397866791225835556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3522861) (lf 8486367059599694495788)) (node (node (lf 7449600047) (lf 6493929528659879837704) (lf 7449600047) (lf 7449600047)) (node (lf 1008927826794610844) (lf 8781695118660283990078) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3441003) (lf 1116991671688183860))))))
set_option maxRecDepth 524288 in
private def p20100 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c6798b0101c22b42565cacb169915162a283809987330c3184cf799a20dfa67ac50d0a42187457dc5e90a8214142214acb95f603945654cf381b603745584cf1806201a238ec71d056a1c2a2a3c1b50a8d33be0fd855499db07545d0c131037129a66768a6902fe2e82676c18d02f6062c5274ceb87ee0f5c62e4ce9886e111a673c4b1096a0c5a103c49b040d28461f58310815700cc0554a07989a313c25a84aa8c2b284424d8a0683ef07dc096823b0c2a058a0dbc1ed025607140db43a5874a0b6a672c1df00d1338e13987ce99c31f3c13c87748d1f1a3c13b8884966b08dc59a4cdf886a110a66ec5f30bcd336e1f9853a815b0fcc1c840a9815a002c0544cd9896614ea66bc2ab05ad0b2e2da85fe85870b0c00782ca99ab184c669c54309c933462e38616999f17042f484410a120dfa666c21109f1332e2e185909993049414e4cc78bba105a662c5d31987170c1c04cc184220a822b3c5670a6d32fe04f8396997b17e43154cbb894614ea65cc20f05410a7e107829e8ac715ec2b14cb7814208ca65ac61f0bfd32ce105829a996312dc29d4caf8062019a656c31b063e0aa461f4b6587ee03f256bcad706522d92012c02500cd32ae27784cc995312f41a44ca78426085c27681aa840f071409582068c6b00d431a4ca598f203b401681df00ce326464a4ca387f614ea319c1df0c6503c6078853a994312d42574c9f89da085264ec4f50a75326e1b6836f09ea30e264cc3f90a75325e0ee84ae992b02240534c93895e133a2a3c54704c5320e15382d498df12cc2574c558b1a15d2629c3f90725312e278853a98930e9416a42c5854e0b1231cc015058d18de09981548c6b0e341644633867a01a2103c1ed040e06da317c5cd0a1518a615382c883c300bc0f0833f00d118860f0853a80e301340384619807a31ba307c467189518161fe8c548c030fec62945f583ea320a2f5c2ff1891128629684a0893f14b424f449d8a5a12721f6c52f07d911162878444888f143c223415b807a056a02dc04d00b506de02881b681a7013c069431380a60c4a168c03f05a1057e01e815e82c700f40b1415d807a05720b0c03d02c102ce01d80b28623014c1884059809a0162117c513045d0e0e2888382870f14441c343858a220e121c0c5110701098e298826287e314bc1f842658a6209921bfc51106fd112628784488883143c22044438a1e110a2f2c6210be9172e31085ca8b4b18842d245b58c4217aa2cec62f0b69162e30c858a8ad718642b545938b3a164a2bfc59d0afd159e2ce85668bc717942f145cd8bca17322e3c5e50b8d16ee2f285ba8b5317942d445fb8c1e18022fbc60f0bed16e630785b88b4f183c2d345ed8c1e17b229ec6390a7917e631c85fa8be718e42f9459b8b3617e22cfc59b0b3d175e30285d68b1b18142c640098c5200222b4c6290ad114de31b85368c2f18d429b46138c6614da285c6170a1514f6309850a801314f400443ef8a5e0fba648c2ab05a931b625a853a8bb312f40f24261846a09822ccc029008d15ce2ec859884c307ec01e826118da15cc30c85948b63166c2d8419d80520672024c04902d9323e00782d6991b00ac0234049801a012247dc39d11f501c6038805a9917108c1d745ab8c5216aa644c1190d5d31be637815c8c2b15cc30c85950509165e31786150a15098613082828afb18142cb45498bb215f2038c54900e1154e2a9807087df0ddc20183ee990b076c64245458a8a171a2e8c62f0ba1187e310861e8aaf155c03845c18c5e17022c7cc790541151e2a3858e98fb18642b94585807601c42c280b28af718e42c742078af631f4103454b8c52152a639c50b18e6179a643cc43088518c63188536990b00bc0324c8380a200f40968c83036e15c4314857a8c4f04941504551807a320a2a4c5510c4e15222aac55500e1320e096815c916f06d445b4c81804e011a61dc029187531fe014804898fb18a42c14c7b804e01122acc6190ab116162ac86190aa914fe29f858498f303b4635455f8c0a157a63bc103054131d60f28135826a07022adc55b0c0a15d2639c6390c25160603e858098e3009402345778a7e15da2fec62f0bf931be2bb80710a7e155a636c12d02b5160610180710b02189c2a84c6b805a0192306c12f02d5150e2a1860c98d30f6429345458a8a1892633c51508e61482074c0d101d13196290850d0a8218722a3c5470c5718ac29b4c638c5a105a1cfc51b059e0e7a630c4190c5b17742a0c5410c5a14da62fc02f02a9317605083928acb15942e1c6210b85316e24385248b9f18e42e74523890e148a134c1250865089e13482270375161e3108586874314741de80b10741316628883b706e60dfa62bc00b00260b12629c3f318a531561fa8c53824e3146081829a989f0aac18b4c4d85560c7a625cc4b152a0b9c5434c4b98922a641758a8498930bf41728a8a988f18142ad4c458a1e1124621c5370bd618843184c4187ea0d1a61fc3f5069530f625e853a833b06740244c3b8342012261cc4290a7530de1fe853a986b04d40dc4c338c3a17a631785e8986312f4617c3f50a7530b6297830f07e11a7e34f826b04ee1a5234fc69f04e22242615c531050209ac1314c29826a05c2613c52f08060ddc1f64c2587760d7c61145218a1a1482483c36106ca241a611c2cf0609) (ReplayFast.packedGroup 6 0x92c4004e078a1e381224fc437093d38162968c431a41380615c8d1b00860d94700460f86ca11e468d860e9c0709e40a18daf0c6138062d1830a9bff17bc2d4830a9bfb0dd41e28dc69bf7143c6d24df99a4a11226fbc7fd0f8a10541d04df59bea105a6eccdd9184d37d62f18610806337bc01880fa8c0f0ddc20183a08be717cc3034df38986260a6f8c2b318b137be03480fa9bbb14b46ee4ded84ea18c2494c52f0a5a24a21e9c3d31269357608083ac9ab7356c1e283d31aba249a6adcd5b079637b26adcd5b124537b61db89569bd7146428a88789bd310e4261849e97eb14646324b5f899e117a20ac80108061ff2208c6db04ea1afa207c40f17ea10545af440f8822103c5ad4de796ba2fcc2098bf89bcb146428b882e92df14bc296896e9bc718ac2e78c2c9bc314bc31585cf0c62172c2018c2706ee0c3c11083a11095331e2018cc7184d36d61e88db49bbf0b5423142278222089a6eec52f12e114a624585289bb7050c13c8c44850f0a1c14e4dd98b96174a4cbc47f08f6265a6ebc51910f91d76124875c9bab12e429d4dcb84f2050c6e54dd3828605043664dd187b20eaa6e7c587045d36061298d808f9b1f343ed4dcd98661482175c2fd05ee0bac6004dcb8c62161c2da822f1b96111a6bcc00f1af1372e157808f072d37260a1879a9b8f0ae46e2cd231a0334042f7495386ea0dcc4a94dc3878a0ae41bf496d92ce240c677896c9b8309643ed4dbf8576333a674c279028633a43184dbd86d20c6a6ddc2450eed0e761ce8abc9b5336a42f746d782821b5a6dcc2871b6f084414d4db5823a18b267bc51119ed32f628886170b8e32f26d9c369086136c623d8d229b5f16d46b884429b5b00bc0364dab891a14922b5c56b028936a62e3838699df0d7c6774cd199a20e1a18cc2ab0631369e29685409b4b14b421b8c869a5314b421b8d288e67120c23987329b47145c28c88609b4309243e24d79802e02946bc4d9f82321a7265fc3f9058232fa2ffc5ff0b6a3482663c5d1198d367613688929b37092c4764d99841607aa6cbc38706fe08b468b4d958bf2181a6c0c2590fad19de6c086769a4b171c2f7446f88de34926c9c5e30839364623b84e081d7159c07543858b8e0e126c7c43508d22c026c6c3650c59183e30484de8bd7183c2f54d8b8572333c30e4d898836176e2e785da928b130c4a24453859e114a6c3c5210a2e1ff26c2c2b918b1360e16a84648237046c3164d8184da09ec34942cb8596110a674c5b5057233a26bfc61d0a4135f61b284e49a97083c14d47cd848a1f1233bc7cd04e219da689c52d102508260f8820899df0ad4689403d807a33ba6a3c35d1a8d03a613880e896a30bbc5a84d499a92352a6a1c3fd1a852f3601b82c697932f345e482e314b135ee24482d69af30aa41cb4d77824a347a65ec095197935d6272811504020a826b9c48b0a4935c623385249adf0ad4220412f825e05ba673cce709551a6e0c8860c82b704a40bb815a8d1f1a3c13582710d3535b61f9839293b7031c4ed4d6b88f211c423f89929a8f0ba46aa460f96f6183a2f5cb7b153217ac54e4b7b9a8e2dea6b4c48108fe1cda6b3c12903f6056a6b2c0430e8d358e22b82d69ac312d418a84a88ceb358433a86590282198233ac13d027e19d26b0c6470ca6050c3244d5f87ee2d9a57cc12f02e127be4f780bf15f135761dc83bd1ab70f0c4994d5987fa03f254bc2dd152d355e1ba837e8c3304a430c462d8c5a10722a9c4250a75002600485529aab355417a82fb18293556600830118090026028812d0011354e1f48d5187f20e5a512ca1f144a0b745104d4f85ba28225a8c2e716a130ae0da8c2a95ab2b541824d4d85d60bdc53a4d4b9a96300c1818c049a970be417d8c169a930b8c17782ed181d351e17682e905de30722a8c1f50aa135162b4858297332a2c16f8a7e96cf12ec29d461982ea1862193ca8f064e27625b1cb6305d22d9a5bdcb7b05fe0c0460b4b7b98260c0c60a4b5185c229e256ac5a90c4905f60be8179030a2ecc27b8b9e82fb2dec5cc817d09ee2e22567cacf16a2038456a4acf81ca036c5674d43897a018c1a54d41938a277c4e080dd13b927164e289c701c2284a4e2c0e501b6271269fc143089127a621a844093cf27a416e89e696770ba459d49f7818227da69ec0bb13b52bc64fb80b913bd156e06480c5017e2bc2059c1630ab602ca69dc38b0a7534e625c836c9a6f029c1194d358a3618bc1cf4d338346012a30cc1ef0c31057609481fd02b904de09b816a84130a440c682089a63020c0594d2f8112003410e80a49a5b096441c4d2b8242347a694c6130bf61272693c5fb0ba9349628a85209a470ae4690c4370881347e1fb84309a3b0ad423d84409a370f1423c8d198572333a68bc50906f6111a68ac53901f203dc01680689a2711b421a8d1188820cac2dd85ee9a1f0324066841c83cf12f403181e69a1b12442924d0b829e078a5b9c23716e534260498cbc9a0f04fc2244ac786c2137a561cd07158e0c8c5614d07864a0c9c59f4d05967e02fc53c43db87b6149a681c2bb088134062e3837e868f0ff41a345898bda162267fc3f307ae0e4a67ec437088533ee18783ec99f30f24679c375070132f61b983b907012d36309854309bd2c0630985ed08812b4665e849e8a8f14c413785469597)) (q (ReplayFast.packedGroup 6 0xe401d803f1409007603c81ed025600740e28185040635140a24e558a7203e2729cdb107963732728ccff07e60f5c727c035072133ee1bb8cfa9c9b0fec1cb4e4b899212a2569c1c304be06e20b3c1671c6a005a566c169034d0396246852a81b7039407080db15a5039656680e5169d2bfe55a8b0501ba2bfa240c4810e6e11e43a14481890211f44ce4e49817603240658a0a9c8f07240f682029c8b04e40dc4e438a760cec69ecc9d06dd2bd61748af49593030c08a855b1a790146028804f1591390611a8b2a974b08e45d24de7896e089a207c40f1bcd38fe08080f6882f105c47081190d45105e08e81170d690d461ad8351082d38f663881a49c7712ec0f24e39810a02da71bc20109c9106620184189c6b0b4c2314cf58a1e33d428084ff190d38ce11a855718ab315412e4e31998238be0818db69c5b05a411e4e2b85160a6256acad50a4138a661481a69c4f15ec1324e25806e3842711c531023209c43164e21895206f22e0c5c10b45387e25c8c989c3b09b41324ba5846e2e926f0c2e31819025e04b83869b7b14c463245458a8a148227cc4bb041e13e2656c31b097236f46564ae189662b8264bc0631bc10d162878c6083ab075464b4343868a14e41a14557846a359a104c1f10aae14fc1044e1b8a1e150270cc20d029e06ba57dc50f15f5385e0498cc298af00d462b80a69c2b04ec2244e1384b220da705c2710a8115961ba8093070215940744e05838207a25ebcd4914f6382c54e4bbb824a33025b2c12516c902ae1088e04810f03f407c808701552ede5eb88ec81eb040c07a4b9b97362a740bc8bb69713096c5c1c2490dd5074e0da81d295cb14c429688bc915314bc29888a895c313242554adb95b62eec57281cd17112b6e56d81c503a22b8256dcadb03922e0a3e1c247049e1f0a4f7c9ef018a02e45054e118552005a4b7c25312dd383e137826d0ea537f610781c103c92f666fe87c097af230c140888294cb29945eb82e317b1382e1708a869c0b0db427e489384de09d44494e03854e37ca6fec9b1036a230a6fbc1b9095d37ce10e821f002d378e1118dc1844a005a466c35f08391efe484830f12cd1e46466879081330fec00b809907250f4e61183cb07a50d1e0318346849b370412687be9b8323b412987da849b09346e04c23929e0f144c74a6986c2308a41dc24b0dd11c1e383824304aa1bc2383c83b048e1c1a520c25910790636534818f031a06045204de187fa32a26ecc35f05660f1460547918f22234a466c3cf119924961e68924924f0f3449348d7995a31023c8c3b911ad0efe1e583bf0f2123361df88cc9b430ccc29d492587822492493c3c1124d2cfe1298da096772cfc59d8a0287570ebc08783aa9b9710dc68e4d1f8a3222023e6c2530f99089e1fb853a81ab03541de83f7044e048468f4dc5854e0b624d3c46d134d347e07c83f70a760cf468f44538986114a6d7c4bf0a75366e15c84791b89071e23484c3038d349e1fd839298bf349c61645fd8262317a1dec2210bfa0ef41248874877b17f41de89a08bfb366c1298d9b0bfa08841de823f10f5366e2fe821b102517f66cd85fd0442086c6d04d9b84a617f66d785fd077a1f041fd8d9a9b5f086c1de88189b3710dc296850f1b9536562968de282cf059c2314d59857e0e5a689c037058e33a600a81548eb309243ac4c3388f638124b7c25b0dd1256e11f88188f7f366c40c479f8296054400b42418dd2090437945fd877a26841de87c10bfa086c1de850f12de206467489b08c5712e41a545fd877a253a270c2491065127e1248836838f143c0e385410c56369430485f909c2071424f41c7838e18242f485fd19fa072c24f45ff8bfe127a36bc521186633f2317c2591059181e0a186d6877b0ef44bd8607077a2622303c3bd04361eb421b852d0a1e380c40345c988f20ae41e68dc48a6b2384125880680bf017c6ac451d9be626321dec3bd04360884406823f10e90ef66ee83bd0436147411085350b9208fc43e45c998d210dc28786310b0e17246d781431b2917263d1892d02860254117453590261efc40043bd8a3a08841de821b1bba256c4b4880d10ea0ddc20185130a8214d21dec62f0a1e14741108ddd077a38342a086310b92344c303850f086e37843cf4d1392e210dc6ec43bd9bba143c2a083bd0b9225c4303c95d0c0e21f21dec4370a1e150431885c90bba37643cf837708060ef41d0841706ca22023cfcd130f3d37663d18d13828636ba317c50f0a3a088410d8d130ffa20041bb85410b9237da28ec21b0a3a18ba3ddc5a90bdd147628e82211c2a1eea6cac52518d2119c6fe879c8f77086c3dd8e0b0f7f31a429287f508ce37f228ec51d043618be3d88279101914761108e0f04361efc28e45358b920e8228ec7bb086e384429a85331b2a09e43cf875f06ee147431783a09b2b1ff43f38377061e37646fb47bf84361eec707821b1c220ff46ea87bf044236547098e1584f208fc3af4e138ffa1f141bb83a10b9217a423c8cfc9b2b384c1158753039635cc6ca4e138dae09e409f86e88daf1b5c3a94e118806105413c879e9c1f086c7054e0d87fa3752705c7a304f220023ddc81304f21eea3dfc81704f21efa6cac753102211a426181c71b2a127a165c8e5049620320e7c2b91299071e21b84e1038e073c165849e9c13) (ReplayFast.packedGroup 6 0x65e25e81ea8313024c04a867280a7014c5738add038a2b8a0bac17515ee03145044175817202fc4f6415f8806257a0a3c147164a02fc5144147819202ec50641319b3a0bd4543412d83320a6a075c9b7137203aa07ace490e9903ce1578e1481a70f9c1c940bd84160a82059c47b089101fe25e834680fb08cc044802d01e6019c1fc80a680f727bc06080cd13b500061a78077064a0fac06985610abe16c42a7831100020162037c3eb11f5014e0298bbd039a2e2a029c1d103922e12027c10901e9012666b84a8808b115c247403d88b21342015c2970425001625381c08007000c55e810f154601144e08005154e01f455a80bd008e2aec0078c48800701144e0803d157201ec03e8ab501662aac1a78599008e2aa4007802b05ae2acc22582f3000618640244003807a2ae403d807d156a02cc5558053009e01bc55b8aa50556041c0848aa3156207c4001407b80f601fc098407d85a200f60598aab007a2afc0c0814700fa2abc01e8abf008a27040598aab033a2aa42ab8129156204345518239025a057a0a3c04513820014553814702e904b60b1812c828f02cc555810d156207ec0838aa5008a270403e8aaf033a2aa409485750afa15c42b4803d157e00145538c8d008e08d4149826114a6003400c8283155a2b4c0a3412d8896113c16b8ab480fb02cc02289c1007a16640968201034d00f602289c1000a2a9c0598aab03122abc0f7807d007906260d184f7042a05861b88c3106dd00f602289c118762aa40028aa701662aac05d8aa3021a041c087818915622a9455e8c7d009e00f41ab8161156906260598aab021a2ac411a815a82c30d6c1a98ac1156e0aac6b1415d82720702059c15d154e001408080b282bb04b408a80c91382066c0cb80bb157e2abc551829500fa0434083810f15620a645528abd009e057455c834f0826137410486410c7e10c429c84fc82bb04b406489c101762a8c0cb8aaf03362afc6468047001e057456084d90a460d6455a415d825a03244e0819b191a2acc0658abb01762a8c0b0815d1569058622e83a705b504c65538005138104b60258045138102ce1028aa28093180c55f404581922a9c0808406800b3234559800503122ad2002c1011546012c00281031562065c557823702c100160028abf1556012c0b9804500922aec646823b156a04c40238599155a003c00c8aa914a604b416b82d508960e9c2a88aa30ae215a40a381c5155e08e4059423b991a2acc0c4c00502bb0b8455f4049800a2afc64682f7156501166468005157e2acc02282f71575011656080451566001455f8aab089a012c0b985991552294c0ae82f30af22ae42cd842b090a0db428f8d52808b2acc0028abf09aa135c55c82f7157610ac1b84005808a2ad40818005156101160248aab03360ea4007804482c7003c02340498096040c55881a3155e08d40808161154500160248aab000a012a059c0b302062ac2059c189156a02cc0b141899a66175c55f41639a662afc0ce8aa90312058c025855d032e15dc6b38aaa82c30584102c0bf13810586023800f040a16540b042058ab2058c0f8c39b05a9058e6988aa5017603fc553416183e20a44142413182062ac408081fb01fe2a8c552823b02c615742b9853f0aee056c5548131033a2abc0bd829102c20a0c225825f09a206e426a81c30409058e69880b38736011c003c00f05a9001661d8aa902e6155c2ba8c47046a03fc080839d0b422a92001c03b0476000c2aa858518fa001c0b140038006001405945a19a622a8a1d4c45b05ad05d605d8aa2809305d45608459033601220bacd33155e05d402342d187522ae20bacc8d15660e740148aa902ea2aac0cd804a82eb05d416884510b4215dc0ae46039a662aba1cec101154604141ce45d7991a148a1d4c3a905d22702291c2e11565131e0ba81c50be9101e05f8aa287530b746468ab286b32b0416a82d707360ea41d3844b157a2aec1ad810d156207fc26386030bae101c206837106da148c62983d285a31144152835905a1322e64583b29a2b12e468a4d9d9b3a29ec1748c0a9b3b0b741718a9499c700cc0534b23964609ac6714b239b3a1f6a513c6b7127a22d42b28968900712ec1068802917323a445c828110f127de43a88e5050222d23c2c7850ebe0a043ba474d8e9a289c05f8b228e9b03344fb465f8e9a197c04a86588e9b0244049874c998b117416d4b7d87fa0d0258dc0c9017e2c6a08dc2770235293e2648460945b293c5be818f1459293e0c38189149d2bc6214836c87db0dd466283ec9593215c451828111a922964528861050223622adc55b15922bc272dc2e905ba29fa72cc2f31825355610881ae87030dd404983808acf159c0744d298a1e34a257fc4bd186d2b3e0b481ac9463119c1778d54939f2b3c57f49cd939a28c44e481c5139d28c60e481cd1461294e554843f1565185630a89fc947f28fc24d8a50939b273451781d114a5395e6e68d209ba711ec7294803829e07923d2c465192212a23a7c465091d1cae23284928dc31b84401813f0e9d04f66e987a5027a1caa19ac33506dd3516092842e98e731cc22040e181c20162667c171034919e621a8b008c731aa404a867888a702544074203896e12aa0f6c3f918d9074e2878c42830b09bc0e94145999e35fa03cc00d0c7100fe23884528073))) (q (q (ReplayFast.packedGroup 6 0xc4445745858a62230a2bec0bf017227922bccaf3018a28022bbc14f046515d628e89848ae723cc15c890a8ae313dc0b08c9e8a47148c34c41c997022b640e48b8688df11bc65a8de88ad708e45b9456998222f2c24d8c088acf09b432d4563893a1586374813f02821d4a1dcc56107720f3c42f4561909a0f0c42a455f84a61d4a109c10d02020a741094377857636a468142d186ee034416843b7876e31642e083048abb11b421a8d6e87770eec1bb84031a69156608c83c90ac9155e29785310f9515462868c3288d711ec235454f806e18a2291c5230d4514fe31c809301221fca039c07300b5148e14086888a27262c1e4894a8a17142c382824f0fb1142e12a824b0dc913ee0cc813503c5023604680d689d709b42a0444f856e113a004c3fb001113761738e5a80eb01d4723440787e6101a0ecc1d90bf9117622e84cc89b30fe46ac44d7841e38ea025c0ed009501462598e4a809b013402844a7897637f2250c4b31bed071e29681c6893b08a4303448587aa249a1e3c47b0e650bb61538396826304c46ce82ed05ca0b7c53c413182620f1c17c82f115090f1e60082ff14e904c60988c02828b0aec1e3814488d714343188c650b6a140468e44558f763092226c44d0839113e57f83bc889b334c2f0444386be106220dc51508d6319220ccd6f056a37fa20bc5111985101e1ee8392880b0d8c6c243ef82223322134c3f704d10fae2888e168753024c2a243a387ee35121d0c56b0a990e7e71b82a0873b09dc318439b85862c3a1b1cd2508810d6e1fa8db2826304c4609435986de10b21abc4430b120c421a9c97301a21aea1a3c9ab1366130c4d8432f89a212a2196c3d1079a0f04491432b87f20e42192cd5d085d0c46136822e81d303441388117050203a42b18264861f049c2ad42d1861e317c24e42b7896a30da158c5310b2d08ee1498a1e841308ec104429985720ad447b429189d614ea142c3bb0806318a12bc2570cba09ac32d425784ea09bc34541f98a223342073c0e7023729e41928a7681cf061c0bf8b7480472b0c59e401b81ce046c3894011803600840118a32801b003400880a682370acc38e40e785721c72071c31f0685037e1a98a10815f03e401680f6815709c42b3404b805a019a004c3f90156037c00480af00960c3c4ba83d912a9012e1fc80ab001202bc142838907e60ed4071898f06be039c025831b15e2301c15a89a080970c6c4c7811916da0dac6608d650096288a073c98f0232377409388ed02360c6c4dd40e387f202ac00480af050a37741c583f3076a0f644ac811906be038c10c80e70ff9038e4ac835f10c2038c11f87fc81c708cc10f8525016e30ec0ba8af10ab502be49083d911fd0026055828507160fe41f983b50736102c0048903124224241bb8403023202bc42583a10b96177c20c40af9212046410c87e701222c245788b11049e0d9438d8dab123d002606f839b050a37741c4838b07f20fcc1da80e307ce002405781f910c602c411f880110c6091c1198729043e05440a78dab016e01b41b58ac283f3259c08c835f04322004073c51304f618b2057c3f301be038c14283b507f20e6c1f3800912da25a2004cddd061e0ddc0738403080a260c21c82cf0a3600241f880d11162088443580b10746173410d850b0a26201a004c51b059e10e432286430ba617542d285cb0bca17ec1d1803f093a1284057898d03f236ac398804308ea0c1c184845505620adc1b1800881cf0ddc67d85d30ba2172c2ee839f13060d7c08c841a81c7037c142838907f20fcc1cd83b507ce038c3df897b056a039c195832f06ba0d8402a8057131a1eb424381c5024e0c6c20b8ad681cf10dc2db85b51ae235ba071c35f0232038c4b48437056a35cc394804308fa0c2c3dd844081c70c3c2018d89184d037e055828507f20fcc1da8989123625c44d883d912ba0d7c08c840306ee106c2ee85df0ba2172c1f783a101a2038c43e40ab850a37741fc83f30156262448d850d0232037c2ee824910fa088470588bc81c7088445e40df876a2332055c0ab07f2037c124825301c6212a06fc30f01bd02ae055828481bf094c40082490432218a055cddd01560fe41c583b5122611ec06f8c6504f609c43f3821b1131037e28c884b01be09ec071c2190fcd037e2868da50276094c11987e68157377406f835f01560a444b440df87e614e406f835d06c226344bd843708f60ad46b785e70bde17e42dd849d065e130402b84fb0f5a0834107873104ae238206fc3f301be0cac15a897a81bf14342dc861304f609c4403821b116102ae2868ddd07f20fcc29c83b506be046c06f846708fe120c23d88e5133e02ac39c40df8a1a037c19680e30a061484632862501ce364a071c0e30c5a03746ca40e381ce038c20e85db1859037e28685b70b6616e430f85cf0bc2184c290841d01be140c61642858d720fe435383f30d6a0d7c357830f076a0a6414286bc85330fe435383f30d6a0d7c357830f0d6e0a4623d82b5086e3442142c3d9198e1ab2141c4b3096e085a12fc36506c2242211dc181145908166b5820508f611cc4c842059ad608144ce4209945a05fc0bb8a3a840b35ac4d340b3816611ec6e641fb802a06e20f8c3c718c907be25d8d1480170044005815483a312e461741c58976083c27e41a7858235420cec2d308bd) (ReplayFast.packedGroup 6 0x148431185430c3a167415a8ac706c22b5419884c1059a015423284fb08bd26b63b88dcb134f232c346c27704d61a32477c2b9056a23bc41f499d856a23d2477c0b111dd0cd60a78577041624a449182c3192a189c1f48334925300b401384fb0349248e1058577029e32dc051889500ce13ea3c8c7911be523de25e814f0aee08744708c9500c23812470c1c10cb517660a785d9026a225219ac577029e257c04e8895091213ec22d819b055a0cd40984895829e011c0d241a9897608340d48c7103d5222e0a788e11a1500960d7815d004a342a1d4c2190751214626c895e87530ea471889228f970ae441f43b98a3e0ee227fc2b9056a2252079c0f30bc90ea610c83a91a3e1f2c37784fe875308641d4479185a61192362c2d30cbb133c23243a98752086c6d186ef15ca13fe1ea8c6487530ea42a8821b15ca1bbc1ea84fe8aa30f5c72880ad1c060eaa27fcc650a0614646eb88571b8e21d21d4c5510a3e0fa41e986c50dde197427f85070a5a24a41d486b88aa30f5410d86ef0a1a2b9463285191bae20a443a886b0aa20d941578e230bca1a223b5c6e50f3e08ca362c95f0d0b0b4c1d541a7843a1b940d38df28cbb3194281851910ae1974344464d8c9a31921dcc791048a0ee2340c50d0c6216d42a0861d0a42140428185190d0a18bc6818cc301261a02342c5190a06214432e86848c9b09646f2441191ee193413e86c284e7104413c82730d891a4610581ae877f147c1df82750f211986330869104fa1daa330c26f04e219823b8c99d0d2209dc4454695877a1e0a332c7710d2a09bc332477184e209f43b8466b897a19aa4cec26b04e21a723cec94911462354615879c932f042407c40fd81fa264e0ed80688e9338e46b6466b829e082c10d815d03c919663a4865904de19aa4c8ce3901e9044e1468127022523ce09b84608edb04d40d641a998ea06a238ec71d04ea09ac3b6475391e61d4a467c89d10a224dc3ca8c2b119d216e28a885a8d7f1afc13d82790c8d1afe324827d0d7d26260d78af90359260e088829c911309bc444496d9c1e33824afc92702a237ca4acc213053a255608883b2924f08cc04e8df2924709245204757822204341d847558eae09d413587548eaf206c1378756923f092412c867e8017002c671491b801e01923a4c27d04e21d22485c52d10f92426401814f041a38a242dc5170a32216a460c4bd19311c161248d2c86a70d4c46046ef8dde1c12192c4090649238e5188b5114ea0bcc54248bf84b22e0a3bec77d11c606d444546ef8dde11ec45f4903823e3302448c12319811bbe71886ee8f071e0c13582750ee11e0e3c1826f112123fe13e82790cd523ee13781b519ee142456848f784e209bc32348f384d609d43b548e198e206ba466c2b3121d22fe128824911330964419488d849221c2377c25b0492094423d86ee81fb00bc01980fc90bf0a9c6ef47cb8a5a26ba217c29d022210ba177c9cf05de0b9c4e289ec8f7f0a2c39d47ad871214ea3bfccb90ed3040c6a547538efa09bc445471d8efe09bc446425784ae1c74138827d0ec111ce00a800f02a9094612884728e270c8c485447388f611cc4ca44ad9c4212b236cc6d904f209b436142518e260864128474d8516352a39dc11f05391cd61458123053d13e657084c9149e13e461a46d98db209bc35f425188f61ce4128880c8e6709d43b446e581461b9238ec27704ad0b1e72882c68727393c1c942c7858e02b2389c7050e3a0864389471d88ce08445668599159d1c4e23d8d808e0b11ec23f899e8dcb026c00b43eb86e60faa1d4c3cf07511b862648ccc864b0fcc19246bb87ae02b2192c3d706490fbe13e8e1a8747082c71e8d9882730fbc1d140eb827206fa02bc05701d51ade2878b008d5f0dbc2184327817e02e44f94323804602fc08dc11b064e0c8c19489d681f7190c07d46ad953a02fc5a546a7808e06aa23bc1071c7d0cf6084810308ee34ac19e8e548be3348415785f081ab30f415b80d48d470f84293435782860d5a23bc36f1a550aee23b82bb0d1614042818d0108811a2e6df8d7e8ce709fc70e465d879e0faa132c0d10702332c1324185830a33f232dc4bd00c607a22f8c3711a8506160c285f08c8b053c1058233190206ba2e6c26f0b99190e07f80fc8c830afc195411b8236274a31fc36502e918e61718baa807f10e401f4619817e2caa303ca0f01922c9a301c9fb0176286a2b5c56b1c822cba2ffc0bf017628aa2a2c4ff0a0e15122fec4b5185d17ee1f4813085630dcc15845f9836a17fa202c2b9086a10122d0c0a10b41065e03181968bcb028472645e1886a0dcc28d82b918e5177e1718b1c8bb7280c2ebc0bb143d17561f380f48ba7130c26f45d1886a11a422045cd8a1e363a2e5c5390b61170626884aa88eb170423a847d1325170639b846d0e75137626e8a991bc230522ddc0370c6d16e61a38bfe8b6f2e740bf8a5c8b6704dc2314195832a1d3a2d8ce45095d071623381c5090113766a384dd151516861fd83988b372ffc5f8849b178504f609e86e08aff11e445f4483932e266423c89ac882b1054403420785160a72040c081040d06162bf81848903120423d8d6909061cd2170c2e11cb116566078c1705ba30720c9c19318fd162628785111275008e5618023158a0ca45a3442d886604142164311900a)) (q (ReplayFast.packedGroup 6 0x29ba01ccd730d46108c0068c95043200cc667800f077e0b6401680190872086c0df801f02120a5c01c8b1b017e013617a82e3168500e602685bd0a9a0b6401c840d0996044418f814706461dd41a7854b00ee016c2aa83670366131452f454b938602ec4e344238d4608cc070c19f00eb048c150401f8d461e041648013014e08cc0cf82a108561a8c14787810592004c0538233033e0a842118219077e0b0c21c821b0552035c0fd82a300ca0c846468d731b8a05cc3bd877702ea01dc03a85830b56152c00f89eb069a1de200fc0b9003e03844fa477993d627c450889dc80eb1de405c89fd00ea27fa3cac0c5017e2bd23c0c035006e08ca3bdc0c5017e2bd40ba477993c201d44f14777938602e4001477595362a3c24d8a588ee311c423c89948edf2a4c52e849b15411d966a48b988ec70f043914761897e01941a1475d93661d6e23c89a08eb3166402380a304651d563aa821f043a1dac156833306351d5635884be8e670f441e089568e0b0dac375c32b0d630afc0d3469d98f631fc119469386d604c233ec4910cd7067c334cc770535198e34d816b1a5e08ca0afc15f131918d608183bc8c5f0d841b288408c3f0d942878e228c3722dc3da441986c21062049c0930be117de44e81b50f2917c615c8da91a4517664c781190d79174e0da879a8b930d7c48e415f82be25ca2cecdf509c9165e3c9892f0bf2226a2c4c27104c9154615c8df91b0914ce01a86350026029a28dc135092d14561d282ac8a1b138411944fb8a22184c2f682b90882142467b446f86ca388a21cc20b0aee086c0a78929192909d61b08274877b085415043b78d7222f42b2897086d311a413bc43506ed09d615982cf076d09ae1b488d6848b09d429941f183e209ac399420d92360d0a0f8c8890ef501561ea805483530ef444d40f381e632da02ac2590492015412d86ea832f0b4c0a2c3e90755047613d81410c9d01561248e13049201543e68259035214b437788350a2a319410d853280ab092402a87cd023a0964675882d035220d428a8dd3106504763e681a90a5a0924377811d028a0ef43aa8259106220b441a851503e105160cb811d04921f340d486ef029e096441c88350a2a11bc0a281b10cb5065e1248197077a1d543e681a90a5a096441a841b1065065e08e82490f9a06a429686ef029e08340cb8deb0436226427d8c64828b20c44168833028a20aa08ec6ef04921f340d485e5055e22646f58e5681a70d942e9405580aa0924709405584ee1bbc3e6805510b6148431185f70c3a17a430f824501a614b4286811d075218bc6d88ded0eb5047642d811d1ba618ba1d4c14f03cb12ec10681e4848b091413bcde501a61bbc290861d1bca14b428687cd00aa0924416882f106a0dcc21c859684eb09dc135867c81a71f34124851b0752216c37785210c4617dc30e85e90a3e14340508e4d055e242c43e8d2110660474069875b04ea15020f2c1e503d630a471e40d387f6028423a80d28a370ea442d86ef0a42187412487cd0a1a086c12c88370a66369a23ac3f316cd0476438886d10de00fc42c4117823a045c6cf88dc81ab0ff406a43c7878e11d2137c26f11fd1466286858884cf099c0ae40ab8a6202aa142c52f0509127e0bb8e32807f146c01f43a985621f3208ec69d023a1ac219ac11910610ac61ea821904360cd424f83a90dde14642a882b104921d6c13788228aa31d641378249103d14663ae826f0492209224fc49f066a06a405088511c62140e25f8ca289c300d464a449f84360ea419a849f04e209f43ba449f8d3209bc33443bf843e02da1dcc3b904fa09bc34943b98ede09c433143358352082c0a78025032e086c28f83350c89009610d820b0aee053c0128929026a3252012c21b0416053c3358024826b15dc051821b0416176444a8923026a222a158ce530a06371a0d4c3d504320ea40d482b107720ef43aa8519075206a415883b9077a1bbc34683bf0662394c3a943bf843202843aa8e4d0a320abc72b875286630cc43bb826f11090cc613a826b0ec506a628f82b1077e0f4c10c825909c209641df83b90562086c10c814f07521bbc0d483310c3a148428185190e0a18bc2e4883686631bbc2f48d190662372c2f888c4877f127c1dcc21b075208641dc42b187aa015410d85510432096427086ef075208641588d190b390ac630e85210a3220f202ac3a90dde015410d82570d1a086415883b5077e14f60508d2687730ee41248533903609c433f43b984ee09ac124867c85631d4c1dc85210c3618743aa82570a66143472b8437055e17943b282b104de221429e8886856314346dd877905621d823b2c2570772395c15785e5086e148430d87550a66143413a826b1b761d9429ec3730a791a36346878104de223a346c27504d61dba345c2b31be2355c4a843b98a2e14646f2826b10410cc644f826b11a1015610d821900aa0ee447b8da307521bbc198859d0d16232c13582451039167646a826b048a207a27dc5210c3a17a472b8d191b9613fc13588c480ab015424fc14f196d0cc6472826b1169015610c8da304360ea4377877106620154729868e80ab086c0a781a911820152198c331093d06a624481a880ab0f5402a433184ee09ac34940558dde08646d183a90a4218742f4821b0d3e053c3b889ad00aa1a3446340558dde) (q (ReplayFast.packedGroup 6 0xc7423ec55518a2155410e8007001612cc10786070436149c0dc847c8aab08740058007096632e4150821b09da153e0dc84aa88fb2b84249400b8a9e002c23e454f892e002e29383e10246002a041c16b08c9002e0058525000e14342488233192a00b4007852707c217f41da85b70436087410c829d054205ac13f85bd08ae15c418b83b70b56177c08d81770dea1c3c32885890e15000651b89f9142a28644e480011471002e10d800a8003020c06e800089d30dac00f44d794fa2a5c54444c58f96210a005c00b0a4a11f624283e50902206a005c00b18a2001c67684970a4e0f84213821919621a6c64f849108ca3244258400b8b6e0ef40a98c950ab5001e00580070033320411940078016087410c8019000e118610881af02fb122466740078436001c628817c800f00640058219043a129c0b5800682fb05f418ec52503170f940c54007801605f42928019043a06fc24283e5063a11842f58c830bd63244180801b0686001c0324301981e302c1808a7a88c313bc64e84c517ae118416d431d973611f437788b313321ebc0da804314b5062e2db80f482fb086c005817d0a4e121426b821d037e13a410c80190b6e08cc63c831d15b605ac0c586d504921b0218ec233192a003c63c850d0a4e086410e81bf051e0a5c27984f70a76198c21c80e309260fd422581fd063a07dc191817f0dd905f631084e882f305f40bc82f5172d00d601a82c889d3002c10c80190b6e0a84119850d09e613b427b8663192a14ec00784e90a4e360c24944e987ca0f8424382db07ea0edc2aa85df02ee006c20644d78016006419cc4d704ce352a005c5990a9e006471783390016195435c821d02aa003c16a85ea8673002c35c852b090a006419c84b909d20b0c37c43398a9e002c35c852b003214ec61c810306da0a6c19c84ef090a1be610c88f3103d1ae629283e48cab153c3b480188017002c628854e8c43048c1f0400b8a9e0064108820f09e616dc303800b00f5038e07183fe8c0f0f842ffc4270a75153e11885b70ab50b4623084c10dde1cdc39186550e7e1be438c8727086e0b4227ac4f50aa5153610e8cce83fb07f452644c586720b0a019c0330c6d07f65d682f5176507d60fa81fd14bd062e0c5817b02fe299a0c5ca4d03162e7a21cc439047208d459c4439966a2e9a00cc82100310fae4a382b31231006600c854f0c8a0faa1dcc5ff0c0d0ede262854c80330064492821b077204541db89488773153c10d843900320ee4492829d04fe25c445e894904ca1ae21f5c21b0032249457283b912921ae41f5895c8a9f0064492854f0c4214ac241881a8c43125c293854f87ca1494248854f0466325400782190c41153e1f285250a9e0864248821d02aa003c310c4cf0b79153e1f285250922086430686210a9e1972310c019043216dc1f08835084e10ac6188621063620c241ac491043218340a985b70ab6029c00984cf1b0520c64128247105b0c8c38a482586462112411cce90591006600c88218b3201ca40fc2db17ad2076009800f014d1f3654e8c0f05ea0dc460e40198f9a006428f848507ca1bbc40dc5b70d5907de52d8a4d141607dc53847cd831e00623dacb33165a126c598477795be2bac24d8aee831f147c24782b1092d006600c818f0eee08cc64a83e5090a003c01a80270ee91de626784608eef166400c85b7090a0f940c7807b0066029c00982c90eeb0b545eb45b784320efa0c7c18f046632540138035001e08641df801907ca03d409183710ee9063e0c78019033e05440d085b7024608641df83e506e201ec053801305921dd616a81308b6f0f9471583bf01e9162e3cd85f10f5d063e24b801980321a742c585248303063c3b7818103fd063e0c7817f0b6e2ee424d8bb08b1700642c584908e37085431cc42b0541185651b8a3d093628ba2efca3514720b74519458b8b16133c2ef454d8a9a292a2d5c4dd003616aa2efc233192a003c10c821d003205ac6c145d786461c6a2dec1371b0516b60c3817f16fe2dc424d8b768b17149c1f0858b00e916ae05f8b3a8b17006429383e10b160a74213853b03ba08522c5c2970462160e086855a8aab137400d8b1a8a9b291416e8a4689bb05fc262c4c505ea0ba45d444c58c722eba211c9d313b20b744ea442194b62a7c24d8a90854b0dc416d813083ff28fc52441b394a207fc521405b9496285c02d8a58834705c40d64073846600e60138c9480330064292401f91c6137200cc5270d460a3c21c821b1ae605cc114801f00720b6c2158421053a0a840de8109033e068c0cc8cab04663254086800f003200b41b7831f064201cc06480bf0bbe2c6a039c06f00e6162c12e80df8c2a02ec11c8a1a80e715342d681470a96037c05d807313f207344fe40df9442284c51182a501bd01be52a8a81093629da01cc42319021a8c14784390436108c00681bf003e35cc0b98229192a003c10c802d00660b641df8ccf033200e42c5825d00de0a7407f81b3083f02fc0268b3a836706cc20f82dd174a281220fcb3b046e29aa037c3bf1ae60b6421c8109052e038c25f853b083e0c7403780c9017e2c6c17a8b2080df0c8c0a3806f1926103416e8a83151a126c52b440d8bae2cea037ca85151e285c0378a0880731a8c01c836782460a721a7c9c91396127c4e841b39792285c525805b84c2) (ReplayFast.packedGroup 6 0x1c1f9853b035613cc01d823301461d820dac34304c105f602d803302f20694008800707e614ec0d584f3015a0f7401d821d043606fc10c83bf08561d5464882db08ae0ac444189b101bf037c05f80c9163e2c5c24d8b2882f319a40038011015a0fcc29d803b043205f40bc829109e623cc12e4179807600440198007015a05f411983f3077a32940bc8011000e02b41ee849682fb13d438d405b800e004401983f30a7608cc05182190076016c09b8075042206640eb405b800e004405683dd07e6087410c83bf08560a840b58c9d02e206640be403380b600cc4488010826702fc011c0230d4a225c3c68901036a034458a40338076016c0088033006e344c03282668067004401d800707e600cc1cb404d967601340994267897209aa12ec2db003d0386191891880cf13d431c405b8076001c008805b07e61ac46d7405b800e004405680e1000e019c00883f3072e00ec02d817883ef08e45da41818302091c41240e1800e03841df806700220f7421581f7040a0ee20fbc2a1007608541df817d85621d741dc40e180ce001c00883f3072e00ec02d80e107e605e600f8c91068636ba070c0110856081a033c00700220f74070849680b732142c74011800e019c11980a31be6016c70f8011071a0a9c1c7853b02f20db42f5417989e619a2008c067000e016c70f803b0432086c10e81bf077e004429383910ae214e40bc8bd706da13f4108816b05b6082416886ac82f3019c10d8219007608740df805b0022149c0038e1f0466028c03683bf06da05e4108817c82f304c46488571051e124c225845b03fa03d4081843903ee05e4039c3230dd9004600382330146387c036821d043237cc15183bf06f20a3c11483e70716147c718852518b614ec625816f09e60b6c156830d00e6004420f89cd0d8e1b3467786d080b7001c0338233014600ec6f9805b071e0afc6d7405b8076019c10e821b037e001c02d8527065615c41b581311922097413381ab060211743e6848305f61082133c06700b6149c003857106560dac10c825d0262324411980a3007601b41df848f031e116c0d280f5052e10e4130c3231091097624b848106022a7417a8c1c80b7001c033821d0466028c01d8219043606fc1df828f04520f9c1c5851f0a4a14ec1b8826702e601942778199097e0d0c0468c91076e107c2ef849f02920a5c02d8a6d05ba29aa0a4ca2504c21032094c18702fe1862008c3b7083e177c2118177025200440a4856d0ade16342cf825d04722cec50483290579099e03380070466028c01d838b0a760dc41338c910ec1099e1f38525092208742d54261817604ce6a78a0480cf019c7188132836711cc3ba413380ce001c70f803b08e62f34099803b000e0f9c1ca80a30c6d04ce0338dab0a4e00ec00381330b7605540518009072d019e0038067036609842b88705040a123c2de8a9d1b8a2dea130c1b300ce19f429541b387ce06cc0efc5550cd1075e34e876083670f9c68680678432019c1df817b846201ea0a6c2310729019e01d83e71ae6019c09ac635053501ce1db817b09ba298c53282dd14c1019e01d83e71ae6085201dc007026a01cc10c823306720efc10e803b02de019c1f98cdb186212442928209078e195403886ad071a0a3c0ef81d7029a132c14e80ff0856007c648882d0ad2166c3b782f5176a2d541308bd0829b0a5c1b78431074a007a033c233014637cc0338527092a19446e282bf0c41019e68683e68077001c03982330146087419c8219026a00ec1f9806707ba146c0b587788077001c039823301460ce409a86b90a7212f4033803b00e30a8414d804b04ce078a033c2190a4e0e4424b814c807701cc10e8219000e04d40b583390076324432e403b80e60ce40038233071a1ae40eb80a3097a019c10e8219026a05ac1b583bf03861b0426785d70ad605dc0c38a4b139627ec0d98a4902360d340088077007601c22b5c56b104a16b430a46c180e6001c35c813504320a5c11983e70a4a0e340eb80a3097a019c10e816b06720dac1df86c10c0604440a383230e221c34201870e8c0705dc02186028d831b0441686d508ae185405f87b48dab107c2ef46c1852e010c4fc80bb14311ae610e821b1c0a08cc051806700fa30f2039c00700e6336c0ee86688d3b324400f465587aa1d8a039c77f00e5194629585bc80e7001c09a80730922054c2db852b0b7a3714303862186d617aa303c2bf1be516f62b8881e8b6f14941f345ab843205ac32e414d9c0616ca039c669029a001c09a820f03ba01cc66d85ab043205ac42f85b28b5714941f384810b131f342b8c3d50e650d261fc834880e7001c10781dd026a125c29380090a75001e00380730b32001a27cc2c305920aa425a800b801612ba003c0070cd1062e25b8d988017086c0dc40078016001c108820b03160874286821b0466325400782d509f208446b983e502620dc42fe836e831715c4005819f02a208442db818b02460f941b885eb05aa004c053807a8317062c2b8c00b0aab067c29244f98372134467344ef9ae6333a23ec47d14960be45d5447d85fe0bc4522400b8d3a002a18ec907123a252c6ec898a8017002c23e831d0a4a12141f280070a1a086c1198c9509f22f5c00782d8863b0c74628847d0436002c00384b319da149457084ab07ca0b6c27785ea863b))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4a0d9c9cd14ca2f2400e81c8831f1b2c364864708220994361417b82b603f607e82f905e22a6207eca7f05fe303207bc3d5079a1e6a05cc0b906be0d9438b40b98e5a0d84388407985a62552019ce351be500662cc8018800f001c01985990465001e0198007013a011a019c007006603f41fe817b07c2049466480b9000e01e401980f701fa05ec1f0809d031e189c0d981db0aaa08520ddc111067906ce003803301fa05ec1f083fd036633220c7ccc90c4e04941fe8c6d124e086c00a81c10cb6089c08480f9042a18cc19f83371ae61454218417b8d62179207ec00702f6063c31383f7024a08cc07e8b64831f001c04e818f02f506ce0928996831f33243138125044e33940848e5482f7001c01983e107f602842f28cb70a76078407d40f78066001c1f3812507ee33241f280a10173042407b40338a4e00cc3c080070a7a05ec05c82c9054e17ac19d8c3682f701e40038033055e04e42b880b904320efc3c086eb0c5205ec07a8233011e086c24b895f002a1bac28c848f07fa119c076853b097a12d40dd818f15ca064456d8199052e119421c84c1104e21ec47d88548323162c3dc40b9800e00cc0d68c5d058500ce0038139000e00cc03c8219077e0dc40988c91068601ec07680f48067001c03c803306de09a2019c0070b42121403c836b02b601e41b580b90a76125c3358079091e125c003895f002a086c0988c9108ae116c0d2820b037200ca05cc0070b42121403c83f706d602e40adc30102b60bcc17a8a9c82b72a5417d8c1c817301e400380b9092e08640cf83bf054203bc03d40798322001c0ad80790366383416141b3835a149465b86b1091a2d9c6894079800e0f941f386b101420fec09280f7177601e46898109053d01e61fd80a116ca01e466c821b094e33c20adc00702b614f40c88dd5058506b61fd83fd058506460c8815b000e17941f081250c4e332427a8111086106460d68007032214ac2f284850efe240c0d941ad82b6001c0c8852b0bca121429d84b90272086410e8d390602355400d816b041106460ad80070a7613cc0bec11f0541056e00383fb07ee0f84003815b198203bc0be415b82b605f610c83bf00f5056e05c8007013a03bc65c8636817308640038233077e03bc07a403b8d921b3c2f886d2806712c425f401196920bd45a0400b94da0b745374007800e1d6400380110066002c66c8cc104221802005c0070076002c3c080b90466380c6f9838d057e0dbc2f540b98016053405c8668829b1e041548df28173086c01980110076002c0c887811be60a9c2318ced015b1344258400b806600ec05c8011000e002c11981ab014602b2005c0330076002c0d68151002202e4056cdf3029a3244056414d855a331410d8e450961002e0198151007600440058c911be602b618a836f003d002e0198c85029600ec05c80ad0022001c0a6836f001614e41c883e70246260c218414d896a0d2205cc14f0d2102b6292803b80660044003803b0f0202e40a680ad043e086410d8233077e0874701838f1c22123c0ad8669091e119c100819908ca13044548e43085a15c407a8297087205e46d1852118ca188c33286610a8636420bcc8730d0e21a443f861f104d056e25b820b095211640d2414d871a19ac11940b98076001c0568233071a149a056c66b006500ee0198011000e02e40a6848f00761bac056839106d614e40988c9108ae12a201dc21d0466028c6f9821b07ce0e2c29d84b70076066403a414d8172001c0a68033033e01d41f340b9806605cc0088007051e08a428f8d7303da02e410c821b0466149c1df821d01460e2c1ee836b1be613bc658853b033206e416d82ad009a0edc251841f0472177c0fa8c5502b502e6003801103da00cc6b98219077e02e405682a481730f741b582db0462016e026877b0172279c0ba40338022001c01982190466016c2598cd919b604dc1c5838f0a4e05e4249865082f312cc26487a480b7001c019823304320efc008805b0a4a12040bc838d026e082432a86ac82f300cc008805b0a4a12040038179015a16220bcc03302f2004402d852507ce048c1de41798066004402d85250902001c25b8cdb0b6e162202dc497000e08cc051821d043608642938137071a0e2c658853b092237cc01dc0371922115c0dc84b0806f0ab425184648067001c008803319b200dc23984b31c3e086c18b85b0806f083c3008cb8806700cc2dd8007007600cc2928037002212dc66d85b70902181c2b8836b1c062dec54e40338076001c10c83bf0022016c240817908e605f416a803282fb11cc1f38571153a0b546a44179896e336c2db85710d59016e292803b84320044003803b092e1244293805b071232c201dc2190076124402dc60d08e6360c1de8103193e0a6a01dc00704320efc00884b719b6125c24881ed0a76149c306838b0f4a115c1b5840b009a0edc20f823909ae057c3178174806702b438d801e8023001c01d801107e600cc10c8233043a028c29d8df300b60afc25f84610066086411980070076016c1c6852700220fcc29d80a31be60afc25f82a7077e04dc0bc82090b6619541e386ac82f3139c395405b8022001c1f980330a76016c0bc81ab034a13cc26780110066001c0bc805b034a05f464883f30a7606ac27980ad07ba1d3a0bec17d02f2016c01981a50022) (ReplayFast.packedGroup 6 0x20c10782110022001c1098291053a0fa414f408381060044004816702fe335c1b880db0466086c09d8269068600bc0e28495025e0634240863703b212f407e84af01c505fe0418011000e0b4c0bf8233043e09a43cf849706e209920bfc08302ce00440d1837102fd068e1188177835e116c0d2416781060044004837102ce08cc642821f04d20d0c155879f02ed059e008808301b6020c008837102ce05fe1348177892e09920b3c20b18d6086c0048083002209a4722834307d205ec22b8a0682c3083c11b40e395ca038c3a08deb0dae319432982710ded038e3a1871f0e5e1cdc1a3860e810705dc008c009000e0fe46ea80110106038c66b817f02c209a46a84161800e038c66b83f91baa028c16b83f9057e11cc0b0816682ff0fe411980a304d20dc40b3c341097a12d43b040e385a6069a041c01100120fe46ea80070dd61ac46a98025046206ca012c2d30345004600483f91baa0044012849506e21ac400f402587f23754168401180120fe46ea80110d62123c1b8801e8023002437586b11aa6028c1da83f91baa001c114821b0346087411882ad062a009415881bf15ca197400883710332007a008c371051e0a6c08683b308020194150801d022a1ebc33387ab0ee609c41a240098432002400885250106059c0bf8491000e1494634836b05a6115c161821b03be040c14d8c8519da085410181dd01c614ea0efc3bd0303054c6f9417f8012004404181df02cf001c29383a70a4a31a41198c95001e0b5c6b9845b0cd2001c1198c69192a00b4286828f0452059c14b851f06d60af40b78043048e0d3c0c08a6b148a127c519416f82de061c0bf8b78857b147c1b5801b01722f7c5ca849f1755059e0038c6904663254016850d06d6059c021816f048e152c2ed8181865213120b3c36b003602e458d8a78810700440048083030219a40038c69057a07740b342bd8a4a1244306852504d7327c23241818106077c00840838022001c29280090302124410e80830cd231a40fb84cf07fe32c20fbcc9f0a4906066348233192a003c10e821b1ae613bc10581b909a2339c25f816787fe14ea06dcc8f1929004600880db0302001c0fb81511be60a9c0b38009040a067c1b5817b074e08c413541f782ce036c00481b3891e06ca0c0c00906d607dc0c081670012123a0fbc0db0022059c004848f0366052c0a88df30026001c105836b04360eac722801f1c4a0e2426884b11b5d06ce0d5821d02e1059e06d801100120dac003816705a6068c0d982c304c906ce00382d30346086c105836b008a0b0c72283e907a6339c1588319063a307c6058bcf1832126c1f541a3843e08743b5416782ce05da0c0c2c3003d05de0a2800682cf036c0088007043e08743b5800f02ee1a6c0cf816682ef036c003821f043a1dac1d5801100120dac119838b071a0ab400f819908ca32ec32e416f947205dc52540db82de036a0b5c209043a05aa0b7c01100120dac0038663034612540b782330436321467681b319ae0b1413481dd072a12bc1d384cd0302175a0d9c16f034608cc0048011000e06cc15e83ab03ba1eb20d1c009000e068c24b85b306d612041348395074e09aa0d1c009000e087424b81f70dc90046004801103460b8a0e2c1c504650b8e1b582c3091e09920d1c1a3002200241b5800705c608cc0a882c31be60b4c2fd42e38462001c0d781a508b60a841f48101075d068e00880db801201e61f483d301b50046004800700220b8c119814b034608cc0a8829b1be6043403c42e38022087411881a502e2028c6f9800705a60a6c164c10d12a907160a581a3891e068a008c00906d6001c0b78233002207140a984971be607dc097818d01722a640628b1283ef0b4c2d94011846636b41648233000e0dac24b85b304d20e54240860d074e313c0c6801100e602e40fb416f84620874004836b000e1b94171849502de082417982a7090202e40bd8a99074e02fc00842f387560e340d942e385a60b4624b85b285930af4162c47305ad0af668981b2801300240038dab18b631a4334820f043e0a9400784731a6d0a9610782d7046d002610c8008853f04141d6429182220fa41d640098cd200241b683ff0a760b0c27982648067391411c40098cd20844003820f006608cc10d8ced046e08e4134823304360e5c1ca8ced18de0022135c327002109a63c08e0284730c645708cd6846f084c4ac8105076500ce3348211041e084c331800706da01ac0518269053a041410d826b07660a7c0de83ad04720e2c29d829109e600cc0c083c700e61d0400882370b3509ae18d8c4f19b20e2c1d842698cd2084410782130cc6001c1b6806b052e0a24134826b053e06f407a8239071614ec14884f3030201cc06f8740853f014463781fb05ad09ae14b8211041e256400342698636313c66c838b0ead07f623e81fc84cf1794132c3e902f509861fb8c9d081235da12ecd3d0865036e24b80da84730e3462b41f597e60bd45f041e18bd60b140bdc17b02b60c0c17b82fd14f1076e5eb8d491a9a1d92005c1db00160b8c17a8be88237046c037871483b72f7c53582e917b500460088a0e83930f341ea86a881b70dac0ed4003939e350417180db0006072406e8afc83b70b0c0ad41d7896613f20e4cb0305c62c120d9c49309d100764e681b305ea0ba45ea8bc7003a)) (q (ReplayFast.packedGroup 6 0x42041c23301460874000808305a631a403c408384360eac1ec8179048623b2012c7590466028c10e851f00f200941f3899080f3123c0b886a6804b00043ac821d04661b9410d828d045200941d5838b071a14ec15684b5094a0dac10b800b0f0a096400e407392a6105a037c31b055901ae0298df280cf06e42e040578646225c35288f90aca2402011c023064602c447e4053862a3282027c4c31329010e4a183c9130100be35e85d9124209f402b401b931e25d42018960800f078c0f584b702b9000600c82190002001c00d8cc90c4e089c13081ba8037000400d802f023e32e2017c001000e010c00d852500ce00bc24882d300a5010e027804280cf0604493404f803600bc0008aff00f232dc0ee8ca2805f0004003895f029e082c3228015196e00ba00dc01b008705f4000403b80d611242f785a90b8e0c14183836500e500ce0a282d3091d00be27781a5028a116c247401b800200cc00d8231042211cc6f9802f009e1cea019c01b010600ec0198371046216ec10e8155005e0d0c34d8067059a11cc09d8201000e01e42938525076a0e9c23381df022a01bc02185a30b5217a4308844900ea35f44cf4083803600ec01983710b760004041852504cd020e00d869b043600ec01983710b76019c2398ced1ac6281a039c94d018a0e1a021c305060e010c05c406f80d601bc0398365089901ce466893880df24bc159890480d70a6431f807280cf007c135849080670004003895f033e1494019403b80020fec05085e50f021ac44c980fa803708040008007196e086c1198927011e027410e81b900ce084409b806b04d20b4c155873b021a31bc08f811109a604241d681ef076a0fa461b852506da01a4233801b00de00ec3d880830eee17c4073878681071ecc3cc82770f1501be037873913361ddc073891280df01bc09f8129146501be58d811a8037006c037807d06461e2203ec2b505721e1a037c06f0e2601c403e8159025207fa03ec323098901c649b82b3121901be27f82b5057204fc0c288f480d708440b04067800208cc04e8927196e001c019852500ce04dc24881f70f21019e0008007196e086c49382330066149429383b5043a06e41008d73033201c4166837104d20aac1d384d10962047c14e827f08ce023c033806b00de0d94682406f935e2c6c037406b80fa073c4cf40679152020c03380df00c301ac030408380ce020c06fc0df12ed020e28782b903521e4c2a3893080fb0d94272860b0c2216942f18d0f061101ae03587a712fa1734455407586860c8c4824073856a0ae447840718002001c029c11f00a501ae28e85f10b2d019e42788650be2219a030c9790aea22b43d485f91309014e164829c80670f4c1f4814506e209a4169848f02b50026145829a800300240918207001201d400481230001004620f8148800300441078211000208c4109855a8003001c0048011041e014c14e81d100d608441ed821b0212084c2048959026e39141d6803304d20ed46378067000205ac039832304921c62000c06b08ce13b40308603008600040a340619152006c208882d00e6046c5fa81328023002403a801100120d9c14b8582802308c4008405387ae0fcc2174011801208cc0298c3100220a8402581eb096e01c2008c00900a630c4008800707b601f414b8061092e1204161816b00362dac0648a7e80fb002414e8007046604046458053186200441ed8497090205ac03e84e100362d0405f8a7e80fb0f5c35d82a7058d014e008821d0466086c004800707b601f414d82a1026e09fc0dc810118f2322c13486bb092e1204104805301ee063a03ec21500230024003807d0416004203ec2330542153408081a3191500460048011052e020c03e8009000e086c13f8233011e0f6c0d982b1081204341d683b51362024c07180fd0a32151a07ec7af08f21ef2071c57f1165024e28c81910a8e228434b80931165020e00383d70dd6018203ec00704360a5c11985fd00c23254007836f08120c5c2e5843080c30f5c1f9825c80230d9c004c219002200240308dd500fa083c3028cb880fb001c6d58dd518d2020c03e80e30c0a0a82071c0070a4a36ac62d84f702c20a94626820c8107001c6d5821b18b612e42d88cd702c219a203ec78110461432030c011000e31a403085250012124403e80830cd6143203ecc3d029e12f403e8d988107004429280610922002410d80070a4a0dc4071810309a20a6c0cf8105020208cc10e8c6b0105038e29282a1053a067c268810d046608746358111010706e41a18a07076501860048011000e020c25e85251ae6119c29383b518d2086c046813701c6054c3c08061046607a404781b106e20d0c186817f04fe040c07e8167026a22c408c8698826b04d40b78c8919e60dd41f685c50b7e104c2a185cf07e20e7c1a9416f82321aaa0b3c7210df61cc439485590cad04d609a816704e2098c2c885c3070e33cc15c896282cf091c3414135848e213a07ec3b5144e03f40b78135114606344584135944e04d40b3818d86ca0ae41a98b4e82ff001c29383b518d20a7408a80fd048e04ba0b3c50f125a02ac35541358d6a24d42b28966825f20a434488630aca215a07ec7210df61ca42b2865681c7001c6b98137010631a464a8df30f22133c119831503aa19a2041cd73042a04d2008c2190cd2) (ReplayFast.packedGroup 6 0x156c215802319b2015404d402384ae0a34011809b976e01be2be81750f2a2802011c8a91b4602cc446847f0c99004600e83dd07ae0fcc000828d071a38e4008842b01fe31e40378055037a2edc02a800b192206d41a1802301c101be63c80011c723364036c2170462012614681af034a123c61a845b00161e1420f89cc802300741ee83d707e600440008cd900aa0a3471c8027976e02ea012c2db00dd0046118801d07ba0f5c1c680a3013608746f98079004a03ac00080551c720a3406b801106ba154c4d984bf06661d6c15681770402139430480bb15ca148c3c283ef13ed004602a89b11c7200441558c6b0ec2310401181b4804b0f74051821d00f20f5c71c838d01160dbc0008011042e05da00ec001004a015410d8019004e0074293806c803b00742bb814f004e3254016821b003204cc01288f706d614340008ae5043a049c1da83e91ae601240088cd70292119c14680bb064627dc4d3808d89f62b22024c3e1074e05c41b58127026d009e00e814f003204cc10e85770002049c05186e5004e149c10e80790d0a0422013c01d0aee0874372801902660094046857701460e341c5802707b2086c0008127043e02dc008840b0092122c16d408d803204cc1b84027843a053c000812707ce01e461e82d306d60444008401d84360074012802700320004293805500db0f4c1468127176e00e653880c916b900be07a800d000238e4118806d0755009e00e802507d200bc119810d02a237cc09d8001011a019401981270ab60dc401983e907c20e9c267821700722624233825715ca0a340938003004e0abc6228117013a267a01cc48b033900be00e8039005d04d6287811308f2184c14c85ed088d00be00e802e81c7054464a402f806600bc1f4406d842e05dc044402f801a00041188217035e122c044401d84360004093806d003a08cc1ca8151043e37cc15383ab016e038a00ecc6b01360074036802f026a1e7c320836c826b320406f83f906d9036e00c80f4805f007403680250032028c0478001051a01540938df31b56190401780f5021e103c457896510d2237c07486b280db000412b801d026a05446f9814d09b201b41b680011b560064093855b07ce04ec083810f074e036a0a6c231026b00740128233014637cc00c8134828f225c424890101d2232209acdab04660e341c580a3011e000406f806507ce0a3402a81270c5600bc08880ba81bf312c64e81ae803b086c00c801d02a2000409380df0ab608c400e40df9be6004c09d80b70462037a00ec001024e08cc10f821d0ed6007400c80f51c720eac1698088803b006400e402f824e00bc3c2412f8f22066c0ce401d804a087410f801d0ed504461d3806e803b08a40008055046603ac00e838b071a08740938111034a05c40bb82ad002236841b541118002085a024c28d028e02ec1dc815f08f227da00ec38d011e0a3471c83d9074e0dc410b8c6b0016148c3c289751106007407488c2804b00040938025029e15dc25b821b003204cc0888c950a1a003c01681eb009203d414681271c720eac1b882d70a520f4c0bd819903fa04d40978522826b07d4538412f93ee08d409a8ac905722da2024c001024e0fa409780491ae60dc41a18cd7002101261f4836b002205242458d630091052614683b9029202ee0a680c9017628020a6cb19017e28720a4c9f708f20a6458d823b11d504be1f483e1076a00041d383710a4a0664146800b076e148c11a8135025d04de146800b076e27dc2918235026a28945b182b5098904d614983348267053c0f284891c3104460128577014637cc00c8001043e12dc0938111026602dc07a413387560aac169832e822300942bb84b71a7500ce6d583e8804b00940a880330117086c035cdf303f601aa019c0331b56022a073c0190261022e0198527004a0dac000803302a201b4073814b09f2022c0888df2825311e423688770486239a08dc8b908da27da089c50f190d044600081510026029c187810d83421492045c3e1024e041c1d3821b046216640014033804a0544073800107d200cc259808b1be6049c00980a701c503f610d84a105560eaa045c08b043637cc05b83ab055616c2019c001024e00940738151029613e41b58033192a038a019c3e9011637cc05b803302c605ea073c0190436039c012814b02a237cc0098001024e035c0dc806500a631bc11c836d029a08c400140e7804a05446f980e701f9042600980b70ba903f60008019002602dc09382310ab5039e000802502a2086c09d81270462037c071c0190ab5037e6f984d900da0dac12b8107021e1d6406d8e03074e0e5206dc28d024e374401380ad9596247c34382430d41009e00182af115227dc29182ef1889000e14680030a46002a012c001024e08cc10d821d004a325401380ad1b560fa44c88dab028a036c0dc8ae0817306e45708ce702e2329c0d240ad804a08cc64a8027001e000410d821d0079022610b8cce807b06e410b8ce7035e00f40d240258466022410d821d0dca035c0008025096616c418a80ad1c72102c08940ad843612cc2d88c4f04660eac1c58cd8813b2d5c5b084db16b5020e16980ac804b08cc0518065043a1b9410d8001024e009404e8083076a0eac70182ab0b960e4204ec759046600040938e3901ea0f9c1c5838d1ae614ec25a836b05b6))) (q (q (ReplayFast.packedGroup 6 0xc01980a3002a0a9c2f2804500a236ac0008055176e0a3403282d309a5014602883a9094101160468045000600cc15385e5001e0fa400c8082808b011401940a38556257a019c0030066383405140ad8c2607e467b85ed1a2d024e57283310a6e164c04940a7992e257c029c1fb00a5028e001803307fa31b426740338066000c051814f013a32dc16140a38006028c3c082c3035a33c405086431bdd028e0198003013b0ab44af409b82160eca019c0330006257c00a8005100613446b980330006257c00a800510060aa42f283e900321a4a049c79d10ad012e287804a8067000c4af803305520db4073408d9ae61342019c00312be0aa42f283e10006257c15485e5002a0c6c2518145006635cc0334085929a25144a4408386de078203cc08305d601e460682e51809020e2ca82e118160b9c601407985e20b7c60a406f94e62f9c17a8bf680db123c10285b880cb0f7c6ad840b00362fe202dc9f7176e2b24026847b05720e1c2e285c70bda189429085010881007600b801d1275004602a8bb70021015e6fd8c4502260ae421a893e809b2edc1e58ac8809714444de85f7126d012657286310a6e170c2c988cf0d16244a01ecae5026a142421b803d08f210ec67b894c807b311427d899c807327dc45c850f1886009a01ac171035500460088998805f2f845e083eb002e17dc00ec2b30572244200bc2b5057223e2008c8b30a8e1eba006c03d0f35001e5ad80c914dd000e00c821b00020a3400e80110006001c0a78577026632542868527011e00b4006801701ea033414f8484802f2edc07a805507aa12dc00b8c39187d00362938c95005a023c286828d020e0404006803907aa07241e688d310aa2284074892a801b148c4fb8bb707aa2b2415c8b5315da03745b440078006149c0008007046605446f9814b0006007400681d100f608cc6d6821f051a041c08080b701fa01545db80ac801b01ec10f8001016e085c342848f1311001e008881d000600d4293800100222074001828d003a001c00684290202041429d83ad090a0b540ed84f106de31b402a8bb70199008e5f78bc109362ff2006c003004603d4000828d0022207428c800d000638e411880b9075601546bd8bb7005e03dc1e6803d928e151c450402f97c229c417d8bfa80470044001802e800f004440e800302f604c401181011af6001a011c003026205ec008881d1af600ba003c00118f2085c071804880070044000801d076a000c0a78577192a1434047800f005a008c08a842b084e0404003853b187a0a0c18f805500ae0f6c6b9852505b2119c146803d0015008e2bb808f076a0004146801d00460f6c6b985251c7230c423380bb007b27dc45c803d086a1a3c1bb89a6804715dc047814f0a1a04cc1da8001051a00741f28c31002e008c212800b074e02ea011c3b5011e005c14680bb021e1aba00bc9f7176e11ec00b869f0d1e0aec4d340178d02151456440038022000400e80030856008c119813b0296054410f80170202012c1ed8d730a4a0b6c233805b055e095c146806f115231144fb404b82020194213853b085604541f28c8b1c060a340258c6d00da01545db404b97420ed46d6804b19b201540888cad00ad012e12b828d097e012c0058c4f0105008e0018011004614cc0068001003a35cc0b8804d03a2085c07181a4809b000400e8d7307b60b6c215810104ae0a34005804d13ee22e408d88ef017e009c4da81d280470074001801118f2109c2158001051a008c6368055176e14cc036c343189a002a011c01d00060044213842b000231e40808115076a0b0c0118cd900aa0c6c02b40238586000463c810100d9000e00e8023043e000c1ed80b70ab5000e011821f0466052c0a880170022007400083e50ab60e9c00182c309f207442678217032a2d7c4c44003820e0e9c1568065000610942a9833306de336418d4023803a008c03c83f518da35cc1ed8e390022000414680bb15ca000412b83b513ee046c0464079804600746b983db1c72000412b8011051a02ec01ec9f71172046c01388a903a5009e21a84410aba0ae427f883f05022312011c0110a660004008828d003a008c01e8027003a0fd425a855318d60d2a01ec00d011e0ed4000810f010a08c41ad8217014e06bc0078467007a01545db80931361008e0088023076a000412b828d0176012e45489f7176e11ec340402387ca0034000828d003a0e9c0428231014e003c18b802300aa2edc005842501be0dba011c4a100790046000801d07e600440a7857708ea087405186e500460e443208e0307561d242938079009632bc0038201193617ac0cc8465098217ac23388a9051a02744fb8bb71b460f5429084390c4609142a1846b1b22211a025c01d0022008c2bb80a307e60e4470183ab0135008e0088577011e000400e83f307ae0f741c68e39004610ac61e853b009612dc02a831b0646051c352402380020f742bb83d71c720a34011802780aa009a011c3f319610046008801d07e600041c886b10046040408280c101c214ec07284be81c3015414680d7976e02ce05980cd967202fc53840c199b20d6204ec09d016703040668a00813b2fcc53882e917d5008e00e80110046026e3a480f480470c9400e4011803a0fcc000828d076a0f5c1ee801104660e5c09d8151043e37cc15782a7016e) (ReplayFast.packedGroup 6 0xc6c01b853a8017016c00540078436000c4af8017000e00cc00f802102ba200a010c0010006001c6d58033002e007c02a8bb715ca008415782a708be008c28c89a1135610d4236803b1601008e0d680a10d6200c406789a11186143c01e846d0f6e151c4d24021802a06fc0008055051a17946d58bb7134200840ce894f057226ac2368be48043356c1ef8be100822f0200fc4b3004612a448482ab08bd005e00380330002119c24684890042008c02a8ae5002e007c15786b10a3226844d589e90076310a00fc007002e12e400183fd002a00840008033004606fc02a801f091a1224233828d0bca2684024894f0572312c5be82ab17b6002c013845103362e8a024cbe7178a010615c8056802f00540018007004200040198023037e015400f848d08ce005c16181ad014200c406789a1007b230c07985e71c4e00ee44987c0802f015414685e51342005c5ec8bbe804f1c7470389a480470054259854e804312241d4401f800212342448467176e22e44fb8055096612a415485e5009a2b246c58c66800f005401980010006001c6b0801f007207ec010803b055e1ac41538027007a0124011847908da26a201ec28d17fe2f140208050804f22e44fb846d004d00ee01980070006008400f803b00790126024899e807b000414680151ac200e42f281fb00962b9401e8753133e25ec49e854106ca0f14304862d00922f1427182950ef900f62f280151ac200e40fd8001051a00f404282b917ca2efc020c46d08f2186c4d1403d80020a340948bfe8077000c2f28033000e358400a80390042007c00089f70a1e2b2445c8ae50572046c60889e90082310a010c007000600540198d61007207ec00f8ae500020a34233803b007a1ac4025804f0066001c6b08003002a00e401e801f054e1ac401d846700020084011cae50082021427d83b500cd008615784671ac2005401c8001051a07ec5e28021027611242f486090bda068453982a717da012c17484df0045008619080d9045205cc5c8812b186e0cfc19d8ae917ee01dc0108059039a0e8202bc9470ba6228201ec0030bca00ec2338007002a00cc6b0803903f6007c5728001051a012c01e804f8ea6267c4bd86130a860d9426f8049809e266a01ec03d0006028c01980071ac2005401c803b03f60c8400082a3051a01245f38bbf17ba126c1aa83130b5e152402b81a1046229ac0628b0a80af00045c681b7042e2f4a024c0030066001c6b085e50076005401c81fb00020ae4146804b012500f601d8001051a0dc403c403b88ce000c00a80070066358401c801f000200ec1578026807700040018033000e35844fb8467002a00e400f85e515920ae40134039829e2382013c9f70a1e22e4572878513d217b4011850f0c26071c346402395ca1a54309401f8066007c0ce8007000600046b08055051a35cc5db845f054e17946ad83df1366268423c8bfa803f001c00180010066358402a828d09162edc00f80a3054e0b4c64b85e51ab60f7c0fd89a100462f8415c8946803f00040018033000e358402a848b176e0a3400f86b1055230dc57f833b03f626cc0138d5b07be008c5f98365130d009e2458196803f0dc4005819b08c9001e01d801f054e001c00185e50002028c00a8033007a009c046828d037e00e402480518ee2267a024c36b08f211b448a829912fe0d7c5ef403997ca2ffc2cd807105720212013c001023600e42bb808f004d00f600f80030146005401980508077007c15380030bca028c0198001051a0b4c1b5808300aa35cc6ad83df0135001e0018033003e028c15385e5014e119c000828d0106123c0038577011e009c01d80a3003215dc2f2852706d60ed41f083a7011e25a449e8cf30b8a150c4ca80bb01da0c8c03a890f01a6243201dc0010006007c15385e508ce00cc05180a70106123c0038577011e0064293802707c20e9c1b5828d00de021415c8a6b017e2cda013cac9079a009a003c0030066007c05182a70bca029c0038527091d001e0018033003e028c15385e5014e000404184bf002a06fc1b58467051a0b341da83a50a7600e4025800702760684118806f0076010401e804880831e0c34684c30e3900ee146836b0072010402583b515ca0b341d3803b0ea6267c4bd80c31b1900ee572836b00ae00ec0f84041961a279417a8b0a800f0a342f2804b15ca08cc04780ef00c21d4c4cf897b0c260d942d3800700820c22030cae500fa2f7c5f1806108262d6203ec2b909fe0ad403e854711e900e65728785112600e2053c2a700020a34169848b06d6356c1ef808300aa026e5db831d17e5020e00a8050803f007c0018083035a0b0c05085771b5d020e04182ac811b053c01ac0190069020e00f831a80f30064005401f802a00cc00f80518952011625884b70371007e1b580450552006400f4045808a0144293406787560cb2028c04506d6119c01980510552000c2f28001051a0ed400c80670aee023c005802793ee2b2445c82b91b52009a033c0450066014400182a90bca003c00083e100ce08c403285391bde11dc04d4067802a0222028c48b08bd01161548033000601140284065802a019a028c5e506d6123c1f48078808b0aa422f836b0bca11940cd85fa8067000c01980a3008a257c15385e5014e38340008055051a132c1698d73176e0192022c00312be)) (q (ReplayFast.packedGroup 6 0x32fc3628de2810f1ffc4b588a70f4210d41ab400f801e0ae4043403f9a46337401f408b813636ac04583db0006028c63480a1014e0ae423c809f0ba217bc2d485e30a6a01c61e6836500e1028e6b9809a8117026c6d580030146149c6b983b5013e029c04580390ff9022e125809511b20ae41b9808b0ba1028e04d80030146149c1ee80a08147026c0018535000636ac28780a30a5e029c1b282851b6a2362053c817049623aa051ce0911b502863fa824b11a9027e408824b11d1027615a84550ab9026632080990582027c1cc409b8006093204bc81508d2203a045c08b0bdd01464a1894b0fe61e6c450843508d2014203fc36b05861e5c4a0807f1bb5024e2448ace811b050c08940818102034a045c5c70705022621a850f088219e42f785070709021e28285071b8611e41b140858a1e07e411680ac8107044c1168416810317cc01f407f84be26fa03ecdc90fe501ee28786130c6217b42e1807d0ba201ea03ec8151b2e252a03dc9431b2e203a03cc037056a050c3c7406d856a15ca024c16900062b3c02481a480d7132c1b58205091e0d1c610805f920e17244c540538a1e311433c822d101d0126233813b1bf6015440940278a1e184c2f68cdf00aa203a00cc0270032143c30985ed004e337c02482b50f19009e28780270cf21eda024c143087a35bc3f240278a1e376c33c880e80330ad448b4011803200040138049002200641da81390a1e094c06580c7079e19bc3f580ab04421f1a013c0270093004400c8049076a04e428780790442094c06580c7078619c43fb80ab0f9101261298011003201b4128850f009201e411080250ffa017c3e7404984a2049409c828707ae361c454861d12da1502008c01900020042013c25300da0944035852f04420944036896d00f500461ea806d04a2004411080270091004603680110abd01360298de280230884128804d1002201c297801900da143c4b6801119ea106c2d18609027620440b48045102e36341b280c90612137c16684c108c9017e28b8dbc80ab143c02f40498092015203dc4fb0fe901ae3d1804d1001006600c806a80f3394467f82250149013613c804c80ef082c1508103196501760b48e351bc500c602e8030806b04ec01a844880db01b4000801900db01b44b74075844205a410583a3034a12dc63882230382078a038cd0f061501be0808e2c80db0104001806b8a3e0932033cdfb1025018e11088a880c3018c25a8d9907fa047c043405f9b9e18c202dc09f00bd016629884ea807710d401d40118a1e150457d85570286004202bc52f0e5101562b08cf480a3050c2988112809f07cc2c0404b8966012a026c14319e9012e24486e08093127467a4045842212245664041851632ca009c0131af1005600a8b3e807b096c120403b8a5e0eea01cc479080900de3f3855d102100d6157839680670e1c6ab818880630fec04f80fa805f040411e402784b61b62012c65904de09ec2b34023844605b2010c11f1c55007e6ab80970dbd0066001825904b61c2200ac0010029005e38382591711005612d8003117d004629785310ecd003e23c84fa801b0f44237400585860dac1e983e90009002e298852d1175000e10c8002800f14bc4ba4005863a007460540038436001c00281d1000e002c0018151029e0fdc118806901f5002e000828d0006001c1fb800519b2015465b8d5f03a236ac0758bb700160b0c1f28485005d002e001800707ee001465b8dab0a32000466c8055176e07441138d5f051a0c6c008800d01d636ac10e8cb70002015426a817305860ae45c68bbf17ba002c01a8c4b09ce13cc5ef804901022f4a005c09d05a6257a002c21b0006257c003800f07b6004c0058ae500020a34002800307ee02dc00a80fb18e214942038467003e15f42bc40158006006400a80050016000411880170072022200fcac913ee22e445285110bc1005e003800f00060f6c050800b000a0b0c012400f800a002c265800100aa0a345db806c8017000c4af800f000e0fdc0058003000a087400380010032379c044400b8462053c07d808b00d1001610d800312be087c00b80b7000e35cc00183f7003e001417683e5003201ea002c01f000a001c00b80030466118c0c9800a803f000c050821f002e001c6b98121016e0f9406d40058006257c245821f00020a3400b8003016e001405182a708b6115c2f2848507ca10e400f80551105007e10e80450f49001600b80070006001411981a10017087c05b81210ab5001610f8017016e0004245828d0006023c05083e5000a11940cd800b00aa035a005cd61001500162458017000602841f2821f016e0004146800500aa2edc00c80b2800b1164001848b08ce005c2258007000205cc24c821f016e0284118808f043a0fdc63688a9051a0f94242851905860ab402d8005174e2f045f58be116722e3c2fa82dd003a23bc0e584c719aa223200bc21b0006257c0018007002e067434284cf003e003c04584b5062a154c03f401f85a6067467583f7058632ec15640178006257c00b8001000e0f6c0018ceb043a003c169812f032a08cc00f8d6111c214646b08055176e26c446185470f81007e04783db00170b0c1b7828d0015005e003800308ae11644af800f19d60fdc00b801f08120eca00fc107020203e4267806300d5005e16183f7055a) (q (ReplayFast.packedGroup 6 0x443a3825511d9002e000800b000e004412788188017001c00280110e8d001e00385270016086400680190036007425d85ff1971006e1ed80050a4e1494243821908ce0ed401282b906fe17142f68d070ac6111421a824f0ea10066003852707ba086400f800d800e0014005800d004e14942938735090e119c1da801907ee189c279853a80330ae401985c50bda27a43718d3f0da1003629383dd0031002e10c800b0056006c00383db0016008401287bf001900961ba8373049e1fda006c00d00c614942338527076a13ec1108527076a366c33b8cb1084e081a010c0070a4e0f7400f400d84321494233852707ba0ed41ed8005004a1efc0108031027e00341ba8551057200b46808d3e801b093c00640258a4e149423383dd076a0884454802509f6007e12787f4801708640054019800a1c82005c0070a4e0f741da8005006a00646f387bf0a1600c400583751b36204c12587028033001c2938525000a119c1ee83b507b6143c01b80190062002c29782b9003e17142e185ed073a112436d86ff023a32f201bc0070a4e0f741da800504421c8439486570dd21bec1c0856501a216fc08a857b0ce60a7201ac52508ce149c1ee83b5000a00d43df8031001609cc01b4035800a00d201bc52f09f500d6293852508ce0f741da86bf00ae13ec39040318062093c12a87d480631c0412586de80330064324824b0c9d002e00586dc80530ae41b140078432001c00d400b84961bf2003c0070e9a002a006c2550fa1002e00580050a4e0ed4110800d0052001429284670a4e0ed4110800d049e1fd47008816801b1ba439086fb057214c4136808480170864003800b001900b612a87d280171494243846718d200140058029049e20443fe809d11821f9a005c00b0e6100360038005001a009e00e883b0e11003600285250a4e119c1da8221004e0034015c24f102d0036002852508ce149c1da8221004e0034014c24f100d0036634850f0052093c3e78365001a19ec1fd8cb1102633f42f785e90bc618246ba841c805305040c18365082a1672013c7450a1e009c37487310df60d94298826d0c5a030c02a4027851e070c28786e90e6218f431d86fb06ca08ac2988059169a335431685dd06a2013a011c5a30bba01c2003c219000e006e00e801a80430954127874a803b095412787da8037001438480051075006612a824f0cd9004e15c80888017143c39e872900761c92003c0010f7e002c11080050a4a119c01280091a66004c003801d02ce006c00c401d8a4a13cc2938d33003a34ec2ad401d800a084a00dc0a9027a19d409f81870232197c4ef4019849e019a009c02b0202085411e8c5b0045002e00384b30442149400584ed1c8a12aa005c0070542316c002828b044605b4017400780120854002c221000600145918041000a000c110896c800b022c0028123040d001604587bf011600843a680030042022c1088005008a024c014822302ad00160098003002200846d5853f011602a4002801b097236e46d58003000e119c2698ccc800f14fc0058006800b004c0458011000a1efc00c401b87a60fa400e40198efe36ac001853f1b560f4c6dc858500960844001850f0c62161c00c800708ce075c1ae862d022a38aa003c027006a01f2002c08b0042004c008802d000a022c0108013003600b40088003008e00c44a78007012a025a003c453086a001c029837d06f6020c40c40318116004c010802d0022000c03080070442014401a8031012e143c318858700f610fc117402d9ae614942938221056e119c454802d096e02f4078818b02763114089843500d900b645483b508ce000c287802d0c6216d4021806d19be08b401b40438a1e311433c822d09f61fba016c8a90a1e18c42da802d0d6e01e4089402d8a1210d420b87ef00da01fa010c0130116004401680208063144c23480428043001c001853f015200c41e983e9160e008415c81f8806b143c31885870032185c2e38cf9010d00c6018828b00dd00c6001853f0442010410280070a1e185c2e3808700a2308c679402d8116149400d828b053602d40cc823c804324cc08c86a8803b00741cd401b80261a8c1f18d5b0022102c00d802116de001c4a780c300e5008608a86a31ab6006c003850f0099004e045828b0026022c292829d0202027a009c2210116004c1458db68027004c04580110042000c024803507f208141a382251362381c69482af061a3544052802d195200c2024c035008e088c1fc83e70c820e4c6e04035806a01aa023c28b016a38b2010c0110026022c0108049197e123c023803104161db40f3404981360fec11183e7013100860098011004201aa018c7c1136226cc0e389aa8043004c008800b0a1e022c010805f0a06082c018807500ba04ec0d084671bf601244c380c7018618b2009c1ed00250136630898e803320143d581430621004e00c808b002208841458db7006a0a2c65984d10516000c0268539053a040411e8165186a339c00984b0809b13442568065062d00d61458e2d016a008200cc08b00220a2c00c40218816006c1b5805f0ae20f9c60d40198032047c02d802104160884026401987f601a4003850f19b218c42da8003040a123c00c820b0062011c0d7813b006a023c01340699c5a041c08f802101f202bc1058068813f04b411e409b82d2) (ReplayFast.packedGroup 5 0x28001000e000c38482430031001e123801f000b001401d8e3100350016007823f04861f6c007823f0066003c11f880d00160014007823f0492002401d8d7300221fd463488110ffa001c016881303da1f9a003c811000e1ff2005c00f047e0924004803b1ae60032002c00f047e00d43748015001e08fc1248009100e0f6c1218005091a122c009800b0fb21f5c3e983c1059e02c400b80390fa1005e1ee874905b62d12005c0170016003c11f85fd100d002e007823f04920024403852707ba0054009848d08ce0f6c005880b0ff21fb413a87e08017003c11f82490012201c1ee83b50026005424683db086a002c00e87e90fbe00941b4401d807200ac3ee400b8fe21fec00587e2802f003c11f82490012201c29383dd002a004c246846707b6204c40680330ffa00fc3fa4013802a003c11f82490012122c408400f806a005c00e80210916003c00288788023346c15c8022801f00dc010800f004e00d400b801107b60074002848d10ea024400e8467000a10d4009885d10a600a4684401384f600140178013109900be002803080230f74293400f804200d4007801718d20074002848d002207b4440886110d6001c43e400f8042007401b8527076a009c13d80050076123443a888110d6003c42b4027804200bc01380050022113c34440118a4e0ed4002801118d221d4002886b000a212c002802d10c100460028875086a0074233800510d6215c008884a804f00bc01080370496007400283db004e123401e867f107220cc41780d5078220ac015c2b50aba1eec015403d805e001434482891991009e225801d006a0014013864b044e189c2798490805f00ec01b824b000a20f400e846700ee001443a88290ebe14c4017403b806a005a01bc0050f8900d61238005049e1f12017c279005d00ce0008816806300e442b4025818a0092017c435011900b6236809c805711c4534402588f21062005cd851a4a1572004c009004a0004005402580062062010c005167e220a00fc0010033001441e824b04aa1f1400186f28017001401e87c3000a00f4005401580320004292801512b6007600280150a4a220a00ac0050029006e00d80050f8a090c3ed401b800a08fc125883c80331494004c0090499005e00286e9047e1bca008c443018a0dda004c0030011003623c84711011002e378823f0dcd002600b800584320012003c47101010016002880d000e001412989a0800f00141658005000e35cc39c80050011001e0038dab000a1ce4004c24f1019001e686852500120664145802f053900160058007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20100 : (runProg 6 (evenMask 217) (s20100,get4 s20100 0) p20100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s20100 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,Z6755,Z1182,Z1182⟩,⟨Z2401,Z7798,Z2401,Z2401⟩,Z3806⟩,⟨⟨(R u7 Z344 7),(R (R Z5507 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1554,Z6862,Z1554,Z1554⟩,(R u36 Z2685 36),Z4955⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5730 u109 109),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u36 Z1837 36),Z7073,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u57 Z2939 57),(R Z5119 u109 109)⟩,⟨⟨(R u28 Z979 28),Z5845,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2159 u46 46),Z7507,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3545,Z5243⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z6786,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2485,Z7848,Z2485,Z2485⟩,Z3861⟩,⟨⟨Z485,Z5549,Z485,Z485⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6883,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R Z2744 u54 54),Z4989⟩,⟨⟨(R u79 Z788 79),(R (R Z5752 u63 63) u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1924,Z7197,Z1924,Z1924⟩,(R Z3092 u64 64),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨Z1012,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1012,Z1012⟩,⟨Z2212,Z7586,Z2212,Z2212⟩,Z3649,(R Z5290 u109 109)⟩⟩,⟨⟨⟨Z141,Z5457,Z141,Z141⟩,⟨(R u28 Z1398 28),Z6807,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2581 u54 54),Z4457⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5585 u63 63) u127 127),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1756,Z6900,Z1756,Z1756⟩,Z2825,Z5058⟩,⟨⟨Z879,Z5780,Z879,Z879⟩,⟨Z1971,Z7270,Z1971,Z1971⟩,Z3331,(R (R Z5189 u63 63) u127 127)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6713,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z7656,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3708,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5480 u63 63) u127 127),Z292,Z292⟩,⟨Z1461,Z6831,Z1461,Z1461⟩,(R (R Z2661 u113 113) u123 123),(R Z4931 u114 114)⟩,⟨⟨Z657,(R (R Z5637 u63 63) u127 127),Z657,Z657⟩,⟨(R u36 Z1821 36),Z6978,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2900 u54 54) u64 64),Z5081⟩,⟨⟨Z942,(R (R Z5816 u63 63) u127 127),Z942,Z942⟩,⟨(R u36 Z2042 36),Z7460,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3449,Z5222⟩,⟨⟨Z1121,Z6736,Z1121,Z1121⟩,⟨(R (R Z2290 u76 76) u100 100),Z7772,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3761,(R Z5367 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5403 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1207,Z6759,Z1207,Z1207⟩,⟨(R u79 Z2434 79),Z7806,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3827⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z5514,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u79 Z1582 79),Z6866,(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2699,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5737 u63 63) u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u36 Z1843 36),Z7079,(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R u57 Z2945 57),(R (R Z5126 u63 63) u127 127)⟩,⟨⟨(R u28 Z985 28),(R (R Z5849 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2173,Z7518,Z2173,Z2173⟩,Z3568,(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5430 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,Z6790,Z1288,Z1288⟩,Z2495,Z3868⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1692 65),Z6887,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2766 u113 113) u125 125),Z5019⟩,⟨⟨(R u1 Z814 1),(R Z5764 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z7201,Z1937,Z1937⟩,(R (R (R Z3121 u92 92) u122 122) u123 123),(R (R (R Z5171 u63 63) u109 109) u127 127)⟩,⟨⟨Z1019,(R (R Z5867 u63 63) u127 127),Z1019,Z1019⟩,⟨Z2233,Z7605,Z2233,Z2233⟩,Z3658,Z5295⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5462,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6812,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R Z2586 u54 54),Z4905⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5606,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6920,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2852,Z5063⟩,⟨⟨Z888,(R (R Z5785 u63 63) u127 127),Z888,Z888⟩,⟨Z1975,Z7285,Z1975,Z1975⟩,Z3372,Z5194⟩,⟨⟨Z1079,Z6717,Z1079,Z1079⟩,⟨(R u12 Z2255 12),Z7662,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3718,Z5331⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5492,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6837,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2667,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z675 u46 46),(R (R Z5646 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u36 Z1825 36),Z7008,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2907,(R (R Z5087 u63 63) u127 127)⟩,⟨⟨Z952,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z952,Z952⟩,⟨Z2070,Z7464,Z2070,Z2070⟩,Z3489,Z5228⟩,⟨⟨(R Z1127 u94 94),Z6741,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7777,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3776,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5411 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1226,Z6763,Z1226,Z1226⟩,⟨Z2461,Z7817,Z2461,Z2461⟩,Z3831⟩,⟨⟨(R u12 Z452 12),Z5518,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1611 28),Z6870,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2715 u100 100) u114 114),(R Z4973 u114 114)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5741 u114 114),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1893,Z7164,Z1893,Z1893⟩,(R u62 (R u57 Z2971 57) 62),Z5141⟩,⟨⟨Z997,(R Z5854 u114 114),Z997,Z997⟩,⟨(R (R Z2183 u105 105) u122 122),Z7538,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3593,Z5268⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5436,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u89 Z1322 89),Z6795,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z2504 u128 128),Z3876⟩,⟨⟨(R u12 Z503 12),(R (R Z5571 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u36 Z1713 36),Z6892,(R u36 Z1713 36),(R u36 Z1713 36)⟩,(R (R Z2771 u113 113) u125 125),(R Z5036 u114 114)⟩,⟨⟨(R u65 Z843 65),Z5770,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7209,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨Z1023,(R (R Z5871 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z2240 u123 123),Z7621,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3670,(R (R (R Z5302 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5467 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1409 28),Z6817,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2632,Z4910⟩,⟨⟨Z609,Z5613,Z609,Z609⟩,⟨Z1791,Z6937,Z1791,Z1791⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z5068⟩,⟨⟨Z904,(R (R Z5790 u109 109) u114 114),Z904,Z904⟩,⟨(R u7 Z1987 7),Z7300,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3382,Z5203⟩,⟨⟨Z1088,Z6722,Z1088,Z1088⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7680,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3735,Z5342⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5496 u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u62 Z1510 62),Z6852,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u36 Z2672 36),Z4943⟩,⟨⟨Z693,Z5710,Z693,Z693⟩,⟨(R u36 Z1829 36),Z7038,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2916,Z5100⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5834 u63 63) u109 109) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7489,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3500,Z5232⟩,⟨⟨(R u7 Z1137 7),Z6745,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2320 u46 46),Z7785,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3783,Z5379⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5417 u63 63) u127 127),Z35,Z35⟩,⟨(R u121 (R u89 Z1265 89) 121),Z6779,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7833,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z473,(R (R Z5541 u63 63) u127 127),Z473,Z473⟩,⟨(R (R Z1653 u92 92) u94 94),Z6876,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2719,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u12 Z771 12),Z5748,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7193,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u57 Z3022 57),Z5146⟩,⟨⟨Z1003,(R Z5858 u114 114),Z1003,Z1003⟩,⟨(R Z2188 u122 122),Z7557,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3611,Z5273⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5440,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1349 28),Z6801,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5580 u63 63) u127 127),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u36 Z1726 36),Z6896,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 Z2812 126),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u89 (R u65 Z854 65) 89),(R Z5776 u114 114),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1961,Z7261,Z1961,Z1961⟩,(R u126 Z3207 126),(R (R (R Z5182 u63 63) u114 114) u127 127)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6043,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u12 Z2246 12),Z7632,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3675,Z5308⟩⟩,⟨⟨⟨Z269,(R Z5475 u114 114),Z269,Z269⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6824,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2646,Z4921⟩,⟨⟨Z652,(R (R Z5624 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1815 u67 67) u100 100),Z6954,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2885,Z5074⟩,⟨⟨Z926,(R (R Z5801 u63 63) u127 127),Z926,Z926⟩,⟨(R u7 Z1996 7),Z7453,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425,Z5212⟩,⟨⟨Z1108,Z6726,Z1108,Z1108⟩,⟨Z2271,Z7713,Z2271,Z2271⟩,Z3756,Z5349⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5502 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1518 62),Z6858,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u36 Z2678 36),Z4950⟩,⟨⟨(R Z702 u94 94),Z5715,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1833 36),Z7049,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2926 u128 128),Z5113⟩,⟨⟨Z973,(R Z5840 u114 114),Z973,Z973⟩,⟨Z2136,Z7496,Z2136,Z2136⟩,Z3506,Z5238⟩,⟨⟨(R u7 Z1145 7),Z6750,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2391 126),Z7791,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3800,(R Z5384 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5397 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1203,Z6756,Z1203,Z1203⟩,⟨Z2402,Z7799,Z2402,Z2402⟩,Z3822⟩,⟨⟨(R u1 Z398 1),(R (R Z5508 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u15 15),Z6863,(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u36 Z2686 36),Z4959⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u36 Z1838 36),Z7074,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u57 Z2940 57),Z5123⟩,⟨⟨(R u28 Z981 28),(R (R Z5846 u63 63) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2160,Z7508,Z2160,Z2160⟩,Z3546,Z5244⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5425 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z6787,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,Z2487,Z3862⟩,⟨⟨Z486,(R (R Z5550 u63 63) u127 127),Z486,Z486⟩,⟨Z1659,Z6884,Z1659,Z1659⟩,Z2748,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u79 Z794 79),Z5754,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1925,Z7198,Z1925,Z1925⟩,(R (R (R Z3118 u122 122) u123 123) u128 128),Z5163⟩,⟨⟨Z1015,Z5863,Z1015,Z1015⟩,⟨Z2213,Z7597,Z2213,Z2213⟩,Z3653,(R (R (R Z5291 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z5458 u114 114),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6809,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R Z2582 u54 54),(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5586 u63 63) u127 127),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6909,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2826,Z5059⟩,⟨⟨Z882,Z5781,Z882,Z882⟩,⟨Z1972,Z7273,Z1972,Z1972⟩,Z3335,Z5190⟩,⟨⟨Z1076,Z6714,Z1076,Z1076⟩,⟨(R u12 Z2252 12),Z7658,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3710,Z5325⟩⟩,⟨⟨⟨Z293,(R (R (R Z5487 u63 63) u109 109) u127 127),Z293,Z293⟩,⟨(R Z1469 u25 25),Z6832,(R Z1469 u25 25),(R Z1469 u25 25)⟩,(R (R Z2663 u113 113) u123 123),Z4933⟩,⟨⟨Z660,(R Z5639 u114 114),Z660,Z660⟩,⟨(R u36 Z1822 36),Z6980,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2902 u54 54) u64 64),Z5083⟩,⟨⟨Z943,(R (R Z5817 u109 109) u114 114),Z943,Z943⟩,⟨(R u36 Z2043 36),Z7461,(R u36 Z2043 36),(R u36 Z2043 36)⟩,Z3451,Z5225⟩,⟨⟨(R Z1123 u94 94),Z6737,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2291 u76 76),Z7773,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3762,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5405 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1219,Z6760,Z1219,Z1219⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7808,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3828⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R Z5515 u114 114),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u79 Z1585 79),Z6867,(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2701,Z4966⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5738 u114 114),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u36 Z1844 36),Z7137,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u57 (R Z2948 u25 25) 57),Z5138⟩,⟨⟨(R u28 Z987 28),Z5850,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2175,Z7520,Z2175,Z2175⟩,Z3583,Z5264⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1299 28),Z6791,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2498,Z3873⟩,⟨⟨(R Z490 u76 76),Z5568,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1698 65),Z6888,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2767 u113 113) u125 125),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5766 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7202,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z5172 u114 114)⟩,⟨⟨(R Z1020 u92 92),(R (R Z5868 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7607,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3663,Z5296⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z5463 u63 63) u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6813,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2613,Z4906⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5607 u63 63) u127 127),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6923,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z2872 u103 103) u127 127),(R Z5065 u109 109)⟩,⟨⟨Z892,Z5786,Z892,Z892⟩,⟨Z1976,Z7288,Z1976,Z1976⟩,Z3373,Z5195⟩,⟨⟨Z1081,Z6718,Z1081,Z1081⟩,⟨(R u36 Z2256 36),Z7665,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3719,(R Z5332 u109 109)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5493 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u62 Z1504 62),Z6848,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2668,Z4938⟩,⟨⟨(R Z678 u46 46),(R (R Z5651 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u36 Z1826 36),Z7010,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2908,Z5089⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5830 u109 109),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z2077 u100 100) u103 103),Z7466,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3491,(R Z5229 u114 114)⟩,⟨⟨(R Z1128 u94 94),Z6742,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2310,Z7778,Z2310,Z2310⟩,Z3778,(R Z5374 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5414 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1229 u72 72) u87 87),Z6764,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2463,Z7823,Z2463,Z2463⟩,Z3833⟩,⟨⟨(R u12 Z453 12),(R (R Z5520 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1612 28),Z6872,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R Z2716 u100 100) u114 114),Z4975⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,Z7165,Z1894,Z1894⟩,(R u62 (R u57 Z2972 57) 62),(R Z5142 u114 114)⟩,⟨⟨Z999,(R Z5855 u114 114),Z999,Z999⟩,⟨(R (R Z2185 u105 105) u122 122),Z7539,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3596,Z5270⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5437 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6798,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2506 u128 128),Z3877⟩,⟨⟨(R Z519 u15 15),(R Z5575 u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u36 Z1723 36),Z6893,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u126 Z2800 126),Z5040⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5772,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1953,Z7214,Z1953,Z1953⟩,(R u62 Z3183 62),(R Z5178 u114 114)⟩,⟨⟨Z1027,(R (R Z5872 u63 63) u127 127),Z1027,Z1027⟩,⟨(R (R Z2241 u105 105) u123 123),Z7623,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3671,Z5303⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5470,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6818,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2634,(R Z4915 u114 114)⟩,⟨⟨(R Z621 u15 15),Z5615,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1805,Z6938,Z1805,Z1805⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),Z5069⟩,⟨⟨Z907,(R Z5794 u109 109),Z907,Z907⟩,⟨(R u7 Z1992 7),Z7373,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3384,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R Z1098 u54 54),Z6723,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u12 Z2261 12),Z7697,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3737,Z5343⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5497 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1513 62),Z6855,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u36 Z2674 36),(R Z4944 u109 109)⟩,⟨⟨Z696,Z5712,Z696,Z696⟩,⟨(R u36 Z1830 36),Z7044,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2917,(R (R Z5101 u63 63) u127 127)⟩,⟨⟨Z970,(R (R (R Z5836 u63 63) u109 109) u127 127),Z970,Z970⟩,⟨(R u57 Z2086 57),Z7492,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3501,Z5233⟩,⟨⟨(R u7 Z1139 7),Z6746,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2386 126),Z7787,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3784,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z6780,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R Z2479 u64 64),Z7843,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3858⟩,⟨⟨Z476,Z5544,Z476,Z476⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6877,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2735,Z4981⟩,⟨⟨Z774,(R (R Z5749 u63 63) u127 127),Z774,Z774⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z7194,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R u57 Z3032 57),(R (R Z5147 u63 63) u127 127)⟩,⟨⟨Z1006,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1006,Z1006⟩,⟨Z2189,Z7562,Z2189,Z2189⟩,Z3613,Z5275⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1358,Z6804,Z1358,Z1358⟩,Z2563,(R (R Z4185 u63 63) u127 127)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5582,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1729,Z6897,Z1729,Z1729⟩,(R u126 Z2813 126),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z864,(R Z5777 u114 114),Z864,Z864⟩,⟨Z1962,Z7265,Z1962,Z1962⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5185⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6325,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u36 Z2247 36),Z7639,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3677,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5476,Z270,Z270⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6825,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2649,Z4923⟩,⟨⟨Z653,(R (R (R Z5631 u63 63) u109 109) u127 127),Z653,Z653⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6955,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2888,Z5075⟩,⟨⟨Z938,(R (R (R Z5806 u63 63) u114 114) u127 127),Z938,Z938⟩,⟨(R u7 Z1997 7),Z7456,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427,(R Z5216 u114 114)⟩,⟨⟨Z1114,Z6731,Z1114,Z1114⟩,⟨Z2274,Z7769,Z2274,Z2274⟩,Z3758,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5504,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1519 62),Z6859,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u36 Z2680 36),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R Z703 u94 94),(R Z5717 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1834 36),Z7059,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2928 u128 128),(R (R Z5114 u63 63) u127 127)⟩,⟨⟨(R u28 Z975 28),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2145,Z7497,Z2145,Z2145⟩,Z3519,Z5240⟩,⟨⟨(R u7 Z1146 7),Z6751,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2393 126),Z7792,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3801,Z5387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5401,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1204,Z6757,Z1204,Z1204⟩,⟨Z2412,Z7801,Z2412,Z2412⟩,Z3823⟩,⟨⟨(R u65 Z415 65),Z5511,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1578 u15 15) u63 63),Z6864,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,Z2688,(R Z4960 u114 114)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5732 u114 114),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u36 Z1839 36),Z7075,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u57 Z2942 57),Z5124⟩,⟨⟨Z982,Z5847,Z982,Z982⟩,⟨(R Z2161 u46 46),Z7510,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3550,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u89 Z1277 89) 121),Z6788,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,Z2491,Z3863⟩,⟨⟨(R Z487 u76 76),(R (R Z5558 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1663 1),Z6885,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2755,Z5010⟩,⟨⟨Z800,Z5757,Z800,Z800⟩,⟨Z1928,Z7199,Z1928,Z1928⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R Z5164 u63 63) u127 127)⟩,⟨⟨(R Z1017 u92 92),Z5864,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2220,Z7598,Z2220,Z2220⟩,Z3654,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z5460,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u28 Z1401 28),Z6810,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2584,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5598,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R Z1760 u100 100),Z6911,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2829,Z5060⟩,⟨⟨Z885,(R (R Z5782 u63 63) u127 127),Z885,Z885⟩,⟨Z1973,Z7274,Z1973,Z1973⟩,Z3337,(R (R Z5191 u63 63) u127 127)⟩,⟨⟨Z1077,Z6715,Z1077,Z1077⟩,⟨(R u36 Z2253 36),Z7659,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3712,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5488 u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1470 u25 25),Z6834,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R (R Z2665 u113 113) u123 123),Z4934⟩,⟨⟨Z663,(R (R (R Z5642 u63 63) u114 114) u127 127),Z663,Z663⟩,⟨(R u36 Z1823 36),Z6988,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2904 u54 54) u64 64),Z5085⟩,⟨⟨Z945,(R Z5821 u109 109),Z945,Z945⟩,⟨(R u36 Z2047 36),Z7462,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3454,Z5226⟩,⟨⟨(R Z1124 u94 94),Z6739,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7774,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3763,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1221,Z6761,Z1221,Z1221⟩,⟨Z2454,Z7810,Z2454,Z2454⟩,Z3829⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5516,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R (R Z1601 u87 87) u127 127),Z6868,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,Z2710,Z4968⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5739 u114 114),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1871,Z7140,Z1871,Z1871⟩,(R u62 (R u57 Z2966 57) 62),Z5139⟩,⟨⟨(R u28 Z988 28),(R (R Z5851 u63 63) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2177,Z7531,Z2177,Z2177⟩,Z3585,Z5266⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5433,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1302 28),Z6793,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2501 u128 128),Z3874⟩,⟨⟨(R Z492 u76 76),Z5569,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6889,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2769 u125 125),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7203,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u62 (R u57 Z3129 57) 62),Z5175⟩,⟨⟨(R Z1021 u92 92),Z5869,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7608,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3665,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5464,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1407 28),Z6814,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2620,Z4907⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5608,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1765,Z6924,Z1765,Z1765⟩,(R (R Z2874 u87 87) u103 103),Z5066⟩,⟨⟨Z895,(R (R Z5787 u63 63) u127 127),Z895,Z895⟩,⟨(R u7 Z1981 7),Z7298,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3375,Z5198⟩,⟨⟨Z1082,Z6719,Z1082,Z1082⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7668,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3722,Z5336⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5494 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u62 Z1507 62),Z6849,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u36 Z2669 36),Z4939⟩,⟨⟨Z689,(R (R Z5652 u63 63) u127 127),Z689,Z689⟩,⟨(R u36 Z1827 36),Z7012,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2911,Z5091⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7474,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3493,Z5230⟩,⟨⟨(R u7 Z1132 7),Z6743,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2316 u46 46),Z7781,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3780,(R Z5376 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1231 u72 72) u87 87),Z6765,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2472,Z7825,Z2472,Z2472⟩,Z3835⟩,⟨⟨(R u12 Z456 12),Z5532,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 Z1623 28),Z6874,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R Z2717 u100 100),Z4976⟩,⟨⟨Z758,Z5744,Z758,Z758⟩,⟨Z1903,Z7176,Z1903,Z1903⟩,(R u57 Z3020 57),Z5144⟩,⟨⟨Z1000,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1000,Z1000⟩,⟨(R (R Z2186 u105 105) u122 122),Z7541,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3609,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5438,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1346 28),Z6799,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2509 57),Z3878⟩,⟨⟨(R u79 Z538 79),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u36 Z1724 36),Z6894,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u126 Z2806 126),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5773 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z7223,Z1954,Z1954⟩,(R u62 Z3190 62),(R Z5180 u114 114)⟩,⟨⟨Z1032,Z5999,Z1032,Z1032⟩,⟨Z2242,Z7625,Z2242,Z2242⟩,Z3672,Z5304⟩⟩,⟨⟨⟨Z247,Z5471,Z247,Z247⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6821,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2637,Z4919⟩,⟨⟨(R u79 Z628 79),(R (R Z5616 u63 63) u127 127),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6939,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z2878,Z5071⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u7 Z1993 7),Z7390,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385,Z5208⟩,⟨⟨Z1103,Z6724,Z1103,Z1103⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7705,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3738,(R Z5344 u109 109)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1515 62),Z6856,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u36 Z2676 36),(R Z4946 u114 114)⟩,⟨⟨(R Z699 u94 94),Z5713,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1831 36),Z7046,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2920,Z5104⟩,⟨⟨Z971,(R (R (R Z5837 u63 63) u109 109) u127 127),Z971,Z971⟩,⟨(R u57 Z2089 57),Z7493,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3503,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z6748,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2388 126),Z7788,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3787,(R (R Z5381 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5420,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z6784,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7844,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3859⟩,⟨⟨Z483,(R Z5545 u114 114),Z483,Z483⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6879,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2740 u54 54),(R Z4985 u114 114)⟩,⟨⟨(R u12 Z777 12),Z5750,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1922 u69 69) u109 109),Z7195,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u57 Z3034 57),(R Z5151 u114 114)⟩,⟨⟨Z1008,(R Z5860 u114 114),Z1008,Z1008⟩,⟨Z2207,Z7576,Z2207,Z2207⟩,Z3620,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5442 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6805,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2570,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u12 Z553 12),(R (R Z5583 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1737,Z6898,Z1737,Z1737⟩,(R u126 Z2818 126),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z875,(R (R (R Z5778 u63 63) u114 114) u127 127),Z875,Z875⟩,⟨Z1966,Z7266,Z1966,Z1966⟩,Z3319,(R (R Z5186 u63 63) u127 127)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6457,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u12 Z2249 12),Z7641,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3691,Z5310⟩⟩,⟨⟨⟨Z290,Z5478,Z290,Z290⟩,⟨(R u28 Z1416 28),Z6827,(R u28 Z1416 28),(R u28 Z1416 28)⟩,Z2658,Z4924⟩,⟨⟨Z654,(R Z5632 u114 114),Z654,Z654⟩,⟨(R u36 Z1819 36),Z6957,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2897,Z5078⟩,⟨⟨Z940,(R (R Z5813 u63 63) u127 127),Z940,Z940⟩,⟨Z2030,Z7457,Z2030,Z2030⟩,Z3428,Z5218⟩,⟨⟨Z1115,Z6732,Z1115,Z1115⟩,⟨Z2280,Z7770,Z2280,Z2280⟩,Z3759,Z5363⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5505 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1520 62),Z6860,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u36 Z2682 36),Z4952⟩,⟨⟨(R Z704 u94 94),Z5723,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1835 36),Z7060,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R Z2930 u128 128),Z5117⟩,⟨⟨Z976,Z5843,Z976,Z976⟩,⟨Z2151,Z7499,Z2151,Z2151⟩,Z3524,(R Z5241 u114 114)⟩,⟨⟨(R u7 Z1148 7),Z6752,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2394 126),Z7793,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3803,(R (R Z5389 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5402 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1205,Z6758,Z1205,Z1205⟩,⟨(R (R Z2426 u15 15) u63 63),Z7803,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3826⟩,⟨⟨(R u65 Z418 65),Z5512,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1580,Z6865,Z1580,Z1580⟩,Z2697,Z4964⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5736,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u36 Z1842 36),Z7078,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u57 Z2943 57),Z5125⟩,⟨⟨(R u28 Z984 28),Z5848,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2162 u46 46),Z7517,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3566,Z5258⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5429,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z6789,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,Z2493,Z3866⟩,⟨⟨(R Z488 u76 76),(R Z5564 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1689 65),Z6886,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2761,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5759,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1931,Z7200,Z1931,Z1931⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R Z5170 u109 109)⟩,⟨⟨(R Z1018 u92 92),Z5866,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2224,Z7601,Z2224,Z2224⟩,Z3656,Z5294⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5461,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6811,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R Z2585 u54 54),Z4904⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5604,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6912,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2850 u63 63),Z5062⟩,⟨⟨Z887,Z5784,Z887,Z887⟩,⟨Z1974,Z7278,Z1974,Z1974⟩,Z3341,(R (R Z5192 u63 63) u127 127)⟩,⟨⟨Z1078,Z6716,Z1078,Z1078⟩,⟨Z2254,Z7660,Z2254,Z2254⟩,Z3713,Z5330⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5490,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u89 Z1484 89),Z6835,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2666,Z4935⟩,⟨⟨Z666,Z5644,Z666,Z666⟩,⟨(R u36 Z1824 36),Z6990,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2905,Z5086⟩,⟨⟨Z947,(R (R (R Z5822 u63 63) u109 109) u127 127),Z947,Z947⟩,⟨Z2054,Z7463,Z2054,Z2054⟩,Z3458,(R Z5227 u109 109)⟩,⟨⟨(R Z1126 u94 94),Z6740,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7775,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3775,(R (R Z5372 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1223,Z6762,Z1223,Z1223⟩,⟨Z2459,Z7813,Z2459,Z2459⟩,Z3830⟩,⟨⟨Z440,Z5517,Z440,Z440⟩,⟨Z1606,Z6869,Z1606,Z1606⟩,(R (R Z2713 u100 100) u114 114),Z4969⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5740 u114 114),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1879,Z7148,Z1879,Z1879⟩,(R u62 (R u57 Z2970 57) 62),(R Z5140 u109 109)⟩,⟨⟨(R u28 Z990 28),(R (R Z5852 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2180,Z7535,Z2180,Z2180⟩,Z3589,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5434,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1313 u25 25),Z6794,(R Z1313 u25 25),(R Z1313 u25 25)⟩,(R Z2503 u128 128),Z3875⟩,⟨⟨(R u12 Z497 12),Z5570,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,(R (R Z2770 u113 113) u125 125),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5768 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7206,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z3130 57) 62),Z5176⟩,⟨⟨(R Z1022 u92 92),(R (R Z5870 u63 63) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7613,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3668,(R Z5301 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5466,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6816,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2623,Z4908⟩,⟨⟨Z599,(R Z5611 u114 114),Z599,Z599⟩,⟨(R u36 Z1773 36),Z6925,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z5067 u114 114)⟩,⟨⟨Z901,(R (R Z5788 u63 63) u127 127),Z901,Z901⟩,⟨(R u7 Z1986 7),Z7299,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3376,Z5201⟩,⟨⟨Z1087,Z6720,Z1087,Z1087⟩,⟨(R u12 Z2258 12),Z7678,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3733,(R (R Z5339 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5495 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u62 Z1509 62),Z6851,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2671,Z4942⟩,⟨⟨Z691,Z5708,Z691,Z691⟩,⟨(R u36 Z1828 36),Z7015,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2914,(R Z5096 u114 114)⟩,⟨⟨(R Z967 u67 67),(R Z5833 u109 109),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7483,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3496,Z5231⟩,⟨⟨(R u7 Z1135 7),Z6744,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2318 u46 46),Z7783,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3782,Z5377⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5416 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6774,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7828,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3840⟩,⟨⟨Z459,Z5540,Z459,Z459⟩,⟨Z1640,Z6875,Z1640,Z1640⟩,(R (R Z2718 u100 100) u114 114),Z4977⟩,⟨⟨(R u12 Z770 12),Z5745,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z7190,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u57 Z3021 57),Z5145⟩,⟨⟨Z1002,(R Z5857 u114 114),Z1002,Z1002⟩,⟨(R (R Z2187 u105 105) u122 122),Z7542,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3610,Z5272⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1347 28),Z6800,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u57 Z2512 57),Z3879⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5578,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u36 Z1725 36),Z6895,(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R u126 Z2807 126),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨(R u89 (R u65 Z851 65) 89),(R Z5775 u114 114),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1960,Z7257,Z1960,Z1960⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5181 u114 114)⟩,⟨⟨Z1046,Z6041,Z1046,Z1046⟩,⟨(R u36 Z2244 36),Z7628,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3674,Z5305⟩⟩,⟨⟨⟨Z267,(R (R Z5472 u63 63) u127 127),Z267,Z267⟩,⟨(R u28 Z1412 28),Z6822,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2645,(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5623,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6940,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z2884,(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R Z915 u114 114),Z5800,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1995 7),Z7435,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3388,Z5209⟩,⟨⟨Z1106,Z6725,Z1106,Z1106⟩,⟨Z2269,Z7707,Z2269,Z2269⟩,Z3754,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5500,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1516 62),Z6857,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2677,Z4948⟩,⟨⟨(R Z701 u94 94),Z5714,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1832 36),Z7048,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2923,(R Z5109 u114 114)⟩,⟨⟨(R u28 Z972 28),(R Z5839 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u57 Z2095 57),Z7495,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3505,Z5237⟩,⟨⟨(R u7 Z1143 7),Z6749,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2390 126),Z7790,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3789,(R Z5382 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5421,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z6785,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨Z2481,Z7845,Z2481,Z2481⟩,Z3860⟩,⟨⟨Z484,Z5547,Z484,Z484⟩,⟨(R (R Z1656 u94 94) u128 128),Z6880,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2741 u54 54),Z4988⟩,⟨⟨(R u79 Z787 79),(R (R Z5751 u63 63) u127 127),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z7196,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,Z3071,Z5155⟩,⟨⟨Z1009,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1009,Z1009⟩,⟨Z2210,Z7584,Z2210,Z2210⟩,Z3641,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5454,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6806,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,Z2576,Z4441⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5584,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1743,Z6899,Z1743,Z1743⟩,(R Z2821 u114 114),Z5057⟩,⟨⟨Z877,Z5779,Z877,Z877⟩,⟨Z1969,Z7267,Z1969,Z1969⟩,Z3326,Z5188⟩,⟨⟨(R Z1074 u69 69),Z6611,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u36 Z2250 36),Z7652,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3707,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,Z5479,Z291,Z291⟩,⟨Z1447,Z6828,Z1447,Z1447⟩,(R (R Z2660 u113 113) u123 123),Z4927⟩,⟨⟨Z655,Z5636,Z655,Z655⟩,⟨(R u36 Z1820 36),Z6974,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2899 u54 54) u64 64),(R Z5080 u109 109)⟩,⟨⟨Z941,(R (R Z5815 u63 63) u127 127),Z941,Z941⟩,⟨(R u36 Z2041 36),Z7458,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3446,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1118,Z6733,Z1118,Z1118⟩,⟨(R Z2289 u100 100),Z7771,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3760,Z5364⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5506,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z6861,Z1553,Z1553⟩,(R u36 Z2683 36),Z4953⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5724 u63 63) u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u36 Z1836 36),Z7061,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u57 Z2938 57),Z5118⟩,⟨⟨(R u28 Z978 28),Z5844,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2157 u46 46),Z7500,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3534,Z5242⟩,⟨⟨(R u7 Z1149 7),Z6753,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2396 u109 109),Z7796,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3805,(R Z5395 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20100 ok20100)
