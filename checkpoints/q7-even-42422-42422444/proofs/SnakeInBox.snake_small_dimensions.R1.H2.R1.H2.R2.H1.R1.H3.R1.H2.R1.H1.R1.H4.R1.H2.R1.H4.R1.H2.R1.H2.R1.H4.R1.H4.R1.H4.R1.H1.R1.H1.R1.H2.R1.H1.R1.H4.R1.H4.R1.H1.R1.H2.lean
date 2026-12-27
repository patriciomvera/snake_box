import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s27155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848892238331932) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 8634058096983858167836) (lf 15369347237) (lf 15369347237)) (node (lf 6107603027) (lf 8265123239698251857992) (lf 6107603027) (lf 6107603027)) (node (lf 15906726061) (lf 130855172161606) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 100064886734902) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 1026938369496236072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136903762043081) (lf 9150639020528540401750) (lf 136903762043081) (lf 136903762043081)) (lf 7986798679)) (node (node (lf 14295408787) (lf 1117009264881107028) (lf 14295408787) (lf 14295408787)) (node (lf 2097312) (lf 8486466138791496826924) (lf 2097312) (lf 2097312)) (node (lf 53332690051161) (lf 127552476479496) (lf 53332690051161) (lf 53332690051161)) (lf 3227927)) (node (node (lf 85837127663781805736280076) (lf 963856087935942684) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 8855464076158700388406) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 127553684439066) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993))) (node (node (node (lf 1335431) (lf 9060171816) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 819749693805658152) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544200349672429731860) (lf 9150639012831959007304) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507192090831) (lf 118760409858116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302673) (lf 1080963975456096310) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 1080989262411497512) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232909840411) (lf 9150666044325327929434) (lf 52232909840411) (lf 52232909840411)) (lf 1153058410315186392)) (node (node (lf 12282159251) (lf 1117010363385823243) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 8855464070661142249516) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 127552744914956) (lf 6913024067) (lf 6913024067)) (lf 3195179)) (node (node (lf 253979) (lf 8633850931400998748188) (lf 253979) (lf 253979)) (node (lf 128107668906121) (lf 981901273039798330) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738633) (lf 130852622024736) (lf 66527500738633) (lf 66527500738633)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 126452897726504) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 1008906378532012072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 103367511432038939215151126) (lf 8486511196778003169364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 122060286967896) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 125353654517818) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 8633895976193365557292) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 9150666049822886068324) (lf 6241869853) (lf 6241869853)) (lf 17249018081)) (node (node (lf 14563942537) (lf 1080987064931844192) (lf 14563942537) (lf 14563942537)) (node (lf 13490495621) (lf 7896107283534492270646) (lf 13490495621) (lf 13490495621)) (node (lf 13134550210374361710628) (lf 8191075027137100775446) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3547567)) (node (node (lf 1319069) (lf 963856087936090140) (lf 1319069) (lf 1319069)) (node (lf 15772246211) (lf 1035947767908483130) (lf 15772246211) (lf 15772246211)) (node (lf 136905372803273) (lf 7969786164642314584102) (lf 136905372803273) (lf 136905372803273)) (lf 3408249))) (node (node (node (lf 1237127) (lf 963864887317676076) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 1008916274136809512) (lf 33538393350181) (lf 33538393350181)) (node (lf 53332287348821) (lf 8486484176279750525014) (lf 53332287348821) (lf 53332287348821)) (lf 1666396739890462770)) (node (node (lf 10403094675) (lf 1035937872303685643) (lf 10403094675) (lf 10403094675)) (node (lf 135252212498582) (lf 8412616112101741101100) (lf 135252212498582) (lf 135252212498582)) (node (lf 6510338139) (lf 93467615510536) (lf 6510338139) (lf 6510338139)) (lf 3260681)) (node (node (lf 711654513434574986) (lf 1080990363735162982) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768159698950) (lf 8634040096878999814198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118569510) (lf 87971265249306) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375445)) (node (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 129757137633420) (lf 1117021358502264890) (lf 129757137633420) (lf 129757137633420)) (node (lf 131407411962027) (lf 130853293113386) (lf 131407411962027) (lf 131407411962027)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 1026906486276390940) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8486511165991677591580) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 8486511190180933402696) (lf 14698586323) (lf 14698586323)) (node (lf 1941733) (lf 1769560) (lf 1941733) (lf 1941733))) (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1117010363385823272) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 8634085152666482901082) (lf 136904298930389) (lf 136904298930389)) (lf 16712130775)) (node (node (lf 14295474325) (lf 1008923973335646294) (lf 14295474325) (lf 14295474325)) (node (lf 4765294659) (lf 8412697176895033917484) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 84671790792716) (lf 123710025212121) (lf 123710025212121)) (lf 3195163)) (node (node (lf 86322065875085) (lf 1035913683047612444) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 8855491097756464660534) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 111061009776666) (lf 66527500755045) (lf 66527500755045)) (lf 3375461))) (node (node (node (lf 1597579) (lf 109960491499560) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 963864884028997672) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330671253) (lf 8412679184486756958292) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407411994799) (lf 111063962566726) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 109960223064122) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 1117019159478976552) (lf 16174686383) (lf 16174686383)) (node (lf 12765561280206010400794) (lf 9150612004428334268512) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 140754200363224)) (node (node (lf 14429905047) (lf 1026940571136852058) (lf 14429905047) (lf 14429905047)) (node (lf 55531042021443) (lf 9150620983040286703660) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 8191327223218675843084) (lf 15369789635) (lf 15369789635)) (lf 3375405)) (node (node (lf 778271) (lf 7379517370382741323804) (lf 778271) (lf 778271)) (node (lf 8560262138234951729288) (lf 1053958868151468090) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 96768029491236) (lf 66528037642281) (lf 66528037642281)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 128649974317067) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1080963973643681832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610110881943) (lf 8486529211176512684116) (lf 122610110881943) (lf 122610110881943)) (lf 141303419314353)) (node (node (lf 9731940489) (lf 131948912001031) (lf 9731940489) (lf 9731940489)) (node (lf 1458324) (lf 954857684640153644) (lf 1458324) (lf 1458324)) (node (lf 15101305051) (lf 9150666053121420951658) (lf 15101305051) (lf 15101305051)) (lf 2105569)) (node (node (lf 118757994446984) (lf 1117015862219309152) (lf 118757994446984) (lf 118757994446984)) (node (lf 15369674949) (lf 8486403093894271664182) (lf 15369674949) (lf 15369674949)) (node (lf 128108474179749) (lf 96767089967126) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 1319057) (lf 1035913683047759900) (lf 1319057) (lf 1319057)) (node (lf 129207314768067) (lf 1026943867054456890) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117020816129425608) (lf 1359910) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506553))) (node (node (node (lf 40134925950981) (lf 1026915279751708679) (lf 40134925950981) (lf 40134925950981)) (node (lf 90673421238059478307651596) (lf 1080973869248479272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526963769431) (lf 8486511197877514797142) (lf 66526963769431) (lf 66526963769431)) (lf 1859795)) (node (node (lf 12013723795) (lf 1117002667811340360) (lf 12013723795) (lf 12013723795)) (node (lf 4094124059) (lf 9150485875051465343020) (lf 4094124059) (lf 4094124059)) (node (lf 6376087639) (lf 108860778528776) (lf 6376087639) (lf 6376087639)) (lf 3211535)) (node (node (lf 981871590588432522) (lf 1080992560946429963) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 118211393167559) (lf 8412697182392592056374) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 93468823470106) (lf 131407277777063) (lf 131407277777063)) (lf 3490133)) (node (node (lf 12013887651) (lf 8412670146501176623132) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 8265096218100487585864) (lf 7449731147) (lf 7449731147)) (node (lf 1062978719843958954) (lf 118758665027626) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9060024331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949679992307723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 8486529180390187106332) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430134467) (lf 8486529204579442917448) (lf 14430134467) (lf 14430134467)) (node (lf 62129856929895) (lf 122060286967896) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537246853) (lf 1008906381149601846) (lf 10537246853) (lf 10537246853)) (node (lf 385063) (lf 1080983764853276712) (lf 385063) (lf 385063)) (node (lf 16711885013) (lf 8634103167064992415834) (lf 16711885013) (lf 16711885013)) (lf 16577650871)) (node (node (lf 10537312389) (lf 1026938372113596502) (lf 10537312389) (lf 10537312389)) (node (lf 6644359235) (lf 9150566939844758159404) (lf 6644359235) (lf 6644359235)) (node (lf 1013431976714764448) (lf 7969759128750899150860) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522845)) (node (node (lf 990879889489084564) (lf 6715389547731715719196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745161) (lf 963880277192015930) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 8781650062872800903194) (lf 62129454243913) (lf 62129454243913)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 117653515862027) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331929636) (lf 1035922479140667432) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 990909030104334484) (lf 9150548947436481200212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1080995317913600174) (lf 127556637229126) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695879) (lf 117656804573242) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 819749694074175532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867210) (lf 8855491120846208843872) (lf 999920078253867210) (lf 999920078253867210)) (lf 208914457788476)) (node (node (lf 10134659209) (lf 1080983766665396314) (lf 10134659209) (lf 10134659209)) (node (lf 13490495683) (lf 900819985864540214) (lf 13490495683) (lf 13490495683)) (node (lf 15504007331) (lf 1212436) (lf 15504007331) (lf 15504007331)) (lf 3359031)) (node (node (lf 10671579287) (lf 8264961085922410414108) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 1008923970718318650) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835916005) (lf 122056797306916) (lf 136904835916005) (lf 136904835916005)) (lf 3441009))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 119852807700520) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 8634112170965712289876) (lf 118211661586583) (lf 118211661586583)) (lf 1153054011731837104)) (node (node (lf 11879456905) (lf 136348502523962) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 1026915279751823404) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 90169080578056) (lf 15101305045) (lf 15101305045)) (lf 3252619)) (node (node (lf 50029859676187) (lf 1053967666459263076) (lf 50029859676187) (lf 50029859676187)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062975421309026468) (lf 1228822) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260743)) (node (node (lf 2617548835) (lf 7822320292945868685340) (lf 2617548835) (lf 2617548835)) (node (lf 14832722061) (lf 1117015860944044090) (lf 14832722061) (lf 14832722061)) (node (lf 61030211084363) (lf 130853024677926) (lf 61030211084363) (lf 61030211084363)) (lf 3391869))) (node (node (node (lf 900799099506311300) (lf 1035922481624170540) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1008922871206674472) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865737) (lf 8486529212276024311894) (lf 66526426865737) (lf 66526426865737)) (lf 2023543)) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 8412670155297269645356) (lf 4094124077) (lf 4094124077)) (node (lf 122610245099679) (lf 127552476479496) (lf 122610245099679) (lf 122610245099679)) (lf 3326223)) (node (node (lf 33537319477275) (lf 1117021359777448042) (lf 33537319477275) (lf 33537319477275)) (node (lf 127008023044291) (lf 9150566945342316298294) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 8191120065332397817882) (lf 131407143526599) (lf 131407143526599)) (lf 3490135)) (node (node (lf 55528088969251) (lf 9150539909450900865052) (lf 55528088969251) (lf 55528088969251)) (node (lf 13893198023) (lf 8855392028460266979400) (lf 13893198023) (lf 13893198023)) (node (lf 7315742821) (lf 108863462883376) (lf 7315742821) (lf 7315742821)) (lf 85771235426332)))) (node (node (node (node (lf 1335429) (lf 94567060045864) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 8855473069064303984668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043744303020015894674) (lf 8634112164368642523208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211023) (lf 130856782774366) (lf 7584211023) (lf 7584211023))) (node (node (lf 139275) (lf 1026920779927552054) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1080987063388209192) (lf 11745452199) (lf 11745452199)) (node (lf 16711885001) (lf 8855473103149164445786) (lf 16711885001) (lf 16711885001)) (lf 206716307161192)) (node (node (lf 10256632915856606773254) (lf 1080981567373705302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 8855446056262632734764) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 111060070252556) (lf 1859683) (lf 1859683)) (lf 3195173)) (node (node (lf 2214846491) (lf 8043555121041219354652) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147913) (lf 1053952271081603130) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273269289) (lf 127554087092256) (lf 57731273269289) (lf 57731273269289)) (lf 3424615))) (node (node (node (lf 4630585349) (lf 123154631229480) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 100059450884136) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232775720983) (lf 8634058127770183745620) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856946281) (lf 130855440597066) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842271574581133446) (lf 123154362794042) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 8043600165833586163756) (lf 3959840787) (lf 3959840787)) (node (lf 999919527894007962) (lf 8855473108646722584676) (lf 999919527894007962) (lf 999919527894007962)) (lf 17181802716)) (node (node (lf 14563860617) (lf 1026943867054456843) (lf 14563860617) (lf 14563860617)) (node (lf 15369543875) (lf 1053942375476838454) (lf 15369543875) (lf 15369543875)) (node (lf 59930162520133) (lf 6272586621870053474326) (lf 59930162520133) (lf 59930162520133)) (lf 3244351)) (node (node (lf 1297054836638056464) (lf 8855256896282189807644) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13893198019) (lf 1080981565829988410) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 7305676356389798494246) (lf 136904835915977) (lf 136904835915977)) (lf 3391859))) (node (node (node (lf 188423) (lf 819749699509993516) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 128649974464552) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076770979996205891734) (lf 9150639019429028773972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 974931)) (node (node (lf 1543675923) (lf 963880280480464968) (lf 1543675923) (lf 1543675923)) (node (lf 100617260679318) (lf 1116987273641410604) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 1117018061242564708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 9150539923744552026166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 118757322850326) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 6644129827) (lf 8412616103305648078876) (lf 6644129827) (lf 6644129827)) (node (lf 120959836651660) (lf 1053968763756265530) (lf 120959836651660) (lf 120959836651660)) (node (lf 13355938164705535475786) (lf 1392682) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506557))) (node (node (node (lf 352267) (lf 1080958477897957420) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1080980466318344232) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384981) (lf 8634112172065223917654) (lf 14564384981) (lf 14564384981)) (lf 8121147447)) (node (node (lf 10182981046450943836164) (lf 1035944469373550603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1432176570965278750) (lf 9150539918246993887276) (lf 1432176570965278750) (lf 1432176570965278750)) (node (lf 1008928926708908190) (lf 108860778528776) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277077)) (node (node (lf 18143888187405) (lf 819740897712603164) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 8855446061760190873654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 111061009776666) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755)) (node (node (lf 11611185315) (lf 8855401011470265925660) (lf 11611185315) (lf 11611185315)) (node (lf 16040714439) (lf 8412679177889687191624) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 130855037943876) (lf 7315693613) (lf 7315693613)) (lf 85771235573788))))) (node (node (node (node (node (lf 90117) (lf 963856091224653852) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 8855419025868775440412) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704933395) (lf 8412697192288196706376) (lf 5704933395) (lf 5704933395)) (node (lf 16175177957) (lf 1654858) (lf 16175177957) (lf 16175177957))) (node (node (lf 1663115) (lf 900819990092513334) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1035945568885194792) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 9150666042126304673878) (lf 14564384969) (lf 14564384969)) (lf 7986798647)) (node (node (lf 10537312403) (lf 1117009263874179083) (lf 10537312403) (lf 10537312403)) (node (lf 17181311136) (lf 8855401020266358947884) (lf 17181311136) (lf 17181311136)) (node (lf 53332690018337) (lf 81373255860236) (lf 53332690018337) (lf 53332690018337)) (lf 3277079)) (node (node (lf 85837127663780156267462668) (lf 981870486713860124) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 9150611981338590085174) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 130852219371546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145))) (node (node (node (lf 1597575) (lf 3892641803) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 94561892663336) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544200349672429617172) (lf 9150666034429723279432) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 132507192090799) (lf 122058944790596) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433745) (lf 1116992772206690358) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 1117018059967332392) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765570287955625001034) (lf 8486529217773582450784) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 140754200477928)) (node (node (lf 14429642899) (lf 1117010364661170262) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 9150611975841031946284) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 7969876222341210996748) (lf 6913024035) (lf 6913024035)) (lf 3244331)) (node (node (lf 6375596059) (lf 8855211860285916020764) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874296258756) (lf 1008922871206674490) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66527500738601) (lf 6494001601647080685604) (lf 66527500738601) (lf 66527500738601)) (lf 3457387))) (node (node (node (lf 10000343173) (lf 126450682626059) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 1026920777309929512) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311441748167) (lf 8634085149367948017748) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792527921200) (lf 127557845188696) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 2214731785) (lf 126450682773515) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8855256905078282829868) (lf 12282388627) (lf 12282388627)) (node (lf 6510321749) (lf 8855491124144743727206) (lf 6510321749) (lf 6510321749)) (lf 2105593)) (node (node (lf 87970997764232) (lf 1080987063388209163) (lf 87970997764232) (lf 87970997764232)) (node (lf 125908377215173) (lf 8043681236124437119030) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134568226422339960868) (lf 90170020102166) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3178821)) (node (node (lf 15100813469) (lf 981870486714007580) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 1053962166686400570) (lf 15772377291) (lf 15772377291)) (node (lf 9150666052579048063176) (lf 8781442903887011250214) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424633))) (node (node (node (lf 1368199) (lf 963864884028997643) (lf 1368199) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 1026930672914726952) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48934106603593) (lf 8855419057754612645974) (lf 48934106603593) (lf 48934106603593)) (lf 2023651)) (node (node (lf 12013707411) (lf 1035937874786959432) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 8486403088396713525292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338135) (lf 7305676339897124077576) (lf 6510338135) (lf 6510338135)) (lf 3195149)) (node (node (lf 8043492070650799079562) (lf 1117019160485757030) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 113812943986883) (lf 8855401025763917086774) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777123) (lf 8191075029336124031002) (lf 131407277777123) (lf 131407277777123)) (lf 3391829)) (node (node (lf 11476983971) (lf 7896161312436369653788) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1117024657037197370) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690250) (lf 108863060230186) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 1035913683047514123) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 8634085118581622439964) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 8634085142770878251080) (lf 14295916739) (lf 14295916739)) (node (lf 15906676909) (lf 1818718) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887580933094851559428) (lf 963870384875814966) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 1008926169741606952) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 8855446081551400173658) (lf 15101272277) (lf 15101272277)) (lf 16712130743)) (node (node (lf 1220741) (lf 1008923973604081750) (lf 1220741) (lf 1220741)) (node (lf 5033730115) (lf 8486484153190006341676) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490649) (lf 7969687071156861091852) (lf 141302345490649) (lf 141302345490649)) (lf 3375389)) (node (node (lf 121506572230797) (lf 1053928081825529884) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 9150639002936354357302) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 8191264180520473935898) (lf 57731273498697) (lf 57731273498697)) (lf 3391845))) (node (node (node (lf 1335443) (lf 116557292929064) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 981879282806915112) (lf 26940786647049) (lf 26940786647049)) (node (lf 990910679573217476) (lf 8486466160781729382484) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1080995317913796814) (lf 8781560015069509140550) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695883) (lf 109960491499578) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 1080992560946429992) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287405265141786) (lf 8634112177562782056544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 893021)) (node (node (lf 118209782145171) (lf 1035947767908483083) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 8855491092258906521644) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 84672327663636) (lf 15369789603) (lf 15369789603)) (lf 3391789)) (node (node (lf 10805829787) (lf 7822239228152575868956) (lf 10805829787) (lf 10805829787)) (node (lf 1044953874296258696) (lf 1080980466318344250) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 96768029491236) (lf 62129453998121) (lf 62129453998121)) (lf 3309935))) (node (node (node (lf 11074117765) (lf 128652189450280) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438154) (lf 1116992771199516712) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 135804250415303) (lf 8634103163766457532500) (lf 135804250415303) (lf 135804250415303)) (lf 1153054011731837160)) (node (node (lf 10805715085) (lf 131948912001035) (lf 10805715085) (lf 10805715085)) (node (lf 11946721428) (lf 963864884029112364) (lf 11946721428) (lf 11946721428)) (node (lf 14832853205) (lf 82472499068936) (lf 14832853205) (lf 14832853205)) (lf 3162371)) (node (node (lf 118757994430600) (lf 1035953265466703883) (lf 118757994430600) (lf 118757994430600)) (node (lf 14295801989) (lf 8633977046484216512566) (lf 14295801989) (lf 14295801989)) (node (lf 1062977070778040516) (lf 96767089967126) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162439)) (node (node (lf 15100813457) (lf 1053928081825677340) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 1035951066443415610) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465800) (lf 118758396592166) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 1026915279751708683) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90673421238057828838834188) (lf 1117002666804314152) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526426882121) (lf 8634085150467459645526) (lf 66526426882121) (lf 66526426882121)) (lf 1859763)) (node (node (lf 14161207443) (lf 1117002668079775816) (lf 14161207443) (lf 14161207443)) (node (lf 3959840811) (lf 7896161321232462676012) (lf 3959840811) (lf 3959840811)) (node (lf 123710025195735) (lf 1114120) (lf 123710025195735) (lf 123710025195735)) (lf 3244303)) (node (node (lf 1286173) (lf 1080992562758418538) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 8486484158687564480566) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 7453250302382673575962) (lf 135805324288199) (lf 135805324288199)) (lf 3359063)) (node (node (lf 15235113123) (lf 8486457122796149047324) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 8412670170690432434248) (lf 6375989319) (lf 6375989319)) (node (lf 1071985919098699946) (lf 1441840) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 100064886702087)))) (node (node (node (node (lf 1106053) (lf 1116978478555529244) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 8634103132980131954716) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 8634103157169387765832) (lf 14430134419) (lf 14430134419)) (node (lf 7584211051) (lf 127557845188696) (lf 7584211051) (lf 7584211051))) (node (node (lf 11610988677) (lf 1008906378532012043) (lf 11610988677) (lf 11610988677)) (node (lf 11879702699) (lf 1117012562409111592) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930377) (lf 8855464095949909688410) (lf 136904298930377) (lf 136904298930377)) (lf 1117028512710705334)) (node (node (lf 14295474325) (lf 1035945571099918422) (lf 14295474325) (lf 14295474325)) (node (lf 13356277955) (lf 8412724198492798189612) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564941984) (lf 8781415867995595816972) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178785)) (node (node (lf 990879889489084556) (lf 774704901707366428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514274869385) (lf 981894675969933370) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243881) (lf 8781415878990712094752) (lf 62129454243881) (lf 62129454243881)) (lf 3539301))) (node (node (node (lf 872488965) (lf 117657073008680) (lf 872488965) (lf 872488965)) (node (lf 10920940888539839889416) (lf 1053936877918584872) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 990910679573102740) (lf 8265123246295321624660) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1080995317645164718) (lf 130855172161606) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 117657073008698) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 7379517379178834346028) (lf 1466419) (lf 1466419)) (node (lf 999920078253867162) (lf 9150639026026098540640) (lf 999920078253867162) (lf 999920078253867162)) (lf 2105581)) (node (node (lf 14563860629) (lf 1117012563415990362) (lf 14563860629) (lf 14563860629)) (node (lf 117111478853827) (lf 981884780365168694) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 118757188632596) (lf 15772442819) (lf 15772442819)) (lf 3359035)) (node (node (lf 14966579355) (lf 8412535038512355262492) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 1026938369496236090) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108608659657) (lf 127554355527716) (lf 128108608659657) (lf 128108608659657)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 136347495235595) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 123151745237032) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571270) (lf 8855473099850629562452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153054011731804336)) (node (node (lf 11879587985) (lf 136347495383051) (lf 11879587985) (lf 11879587985)) (node (lf 3691405335) (lf 1035922479140782124) (lf 3691405335) (lf 3691405335)) (node (lf 1843421) (lf 7969732104954111623176) (lf 1843421) (lf 1843421)) (lf 3260675)) (node (node (lf 32437539397651) (lf 1080989262411497483) (lf 32437539397651) (lf 32437539397651)) (node (lf 1630279) (lf 8412670160794827784246) (lf 1630279) (lf 1630279)) (node (lf 1062977070777794724) (lf 118757322850326) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342663)) (node (node (lf 2885984291) (lf 7896107269240841109532) (lf 2885984291) (lf 2885984291)) (node (lf 15906463885) (lf 1035953265466703930) (lf 15906463885) (lf 15906463885)) (node (lf 61030211084331) (lf 7453376409769309945894) (lf 61030211084331) (lf 61030211084331)) (lf 3416479))) (node (node (node (lf 1138699) (lf 1053936877918584843) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1026937269984591912) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769417) (lf 8634103164865969160278) (lf 66526963769417) (lf 66526963769417)) (lf 991351)) (node (node (lf 46731190509587) (lf 1008922874092453972) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094124061) (lf 8486457131592242069548) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926708973774) (lf 130851011411976) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178773)) (node (node (lf 15944730714125) (lf 1117024657037197323) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 8412724203990356328502) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 8560054946807259938842) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 55528357437477) (lf 8043744272225569259548) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 9150539933640156676168) (lf 14966972619) (lf 14966972619)) (node (lf 7315742765) (lf 118759067680816) (lf 7315742765) (lf 7315742765)) (lf 819740903148535836)))) (node (node (node (node (lf 1597573) (lf 94567328481320) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 9150620974244193681436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 8855473093253559795784) (lf 1744981) (lf 1744981)) (node (lf 7449960551) (lf 130857453863016) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044590002182) (lf 1035927979182309430) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1117015860944044072) (lf 16040452267) (lf 16040452267)) (node (lf 9150593986187843240136) (lf 9150621008329054142554) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 206716307161176)) (node (node (lf 10256777031044682629126) (lf 1080981565829988363) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 9150593961442522431532) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 1146892) (lf 6913040483) (lf 6913040483)) (lf 3227941)) (node (node (lf 2214846487) (lf 8264916049926136627228) (lf 2214846487) (lf 2214846487)) (node (lf 128107668906181) (lf 1080973869248479290) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642341) (lf 107762877497376) (lf 66528037642341) (lf 66528037642341)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 125353386082344) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 900819985864507432) (lf 58827831861283) (lf 58827831861283)) (node (lf 48934106488855) (lf 8855419056655101018196) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946225) (lf 8191327257303536304202) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187857) (lf 123154631229498) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 8264961094718503436332) (lf 1499315) (lf 1499315)) (node (lf 1810525) (lf 9150621013826612281444) (lf 1810525) (lf 1810525)) (lf 909407)) (node (node (lf 10805747849) (lf 1026943869671735392) (lf 10805747849) (lf 10805747849)) (node (lf 125908377182403) (lf 1080963973643714614) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430971973) (lf 84672461881366) (lf 59930430971973) (lf 59930430971973)) (lf 3277119)) (node (node (lf 10625756950164884652048) (lf 9150404801462079504412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698537163) (lf 1117010363385823290) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 8781415882289246978086) (lf 136905372803301) (lf 136905372803301)) (lf 3473779))) (node (node (node (lf 319495) (lf 94567328596012) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 131948912001064) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061472918) (lf 9150666041026793046100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 811091)) (node (node (lf 1812111379) (lf 981894679258415176) (lf 1812111379) (lf 1812111379)) (node (lf 135252212596902) (lf 7822320301741961707564) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810589) (lf 7453232278088559411208) (lf 1810589) (lf 1810589)) (lf 3178761)) (node (node (lf 120407194837147) (lf 1053968763756265483) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 122055857782806) (lf 57731273252903) (lf 57731273252903)) (lf 3260747)) (node (node (lf 11208532131) (lf 8486403079600620503068) (lf 11208532131) (lf 11208532131)) (node (lf 129755929673868) (lf 1080990361923141690) (lf 129755929673868) (lf 129755929673868)) (node (lf 13355938164705535475754) (lf 118758665027626) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539325))) (node (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 1117009263874179112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709622509769) (lf 8855473100950141190230) (lf 123709622509769) (lf 123709622509769)) (lf 974951)) (node (node (lf 1243039678052057092) (lf 1053958870366240852) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17248428193) (lf 8043744281021662281772) (lf 17248428193) (lf 17248428193)) (node (lf 1008928926440472734) (lf 8191246156226359771144) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326229)) (node (node (lf 33537319477269) (lf 85765799608348) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1261594) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 125905692565667) (lf 8265123215508996046876) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 8634040106774604464200) (lf 16040845519) (lf 16040845519)) (node (lf 16175177963) (lf 1622086) (lf 16175177963) (lf 16175177963)) (lf 900805696441352220))))) (node (node (node (node (node (lf 548869) (lf 981870490002604060) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 9150566931048665137180) (lf 15369281669) (lf 15369281669)) (node (lf 6107619411) (lf 9150566955237920948296) (lf 6107619411) (lf 6107619411)) (node (lf 1974509) (lf 122059347443786) (lf 1974509) (lf 1974509))) (node (node (lf 24740957921293) (lf 900819990360948790) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719403) (lf 1053959967663112232) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 8412724223781565628506) (lf 16711885015) (lf 16711885015)) (lf 7986667575)) (node (node (lf 14295408787) (lf 1117009265149542484) (lf 14295408787) (lf 14295408787)) (node (lf 17181311136) (lf 9150548925446248644652) (lf 17181311136) (lf 17181311136)) (node (lf 1585320401457348696) (lf 82472767504396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326231)) (node (node (lf 88521223397525) (lf 1008892084880736284) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745223) (lf 8855473083357955145782) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 107762474844186) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 1204363) (lf 9328607272) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 900814488306286632) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237829) (lf 8043744303011894837332) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192058063) (lf 127556503011396) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 1116992771199516683) (lf 1695889) (lf 1695889)) (node (lf 62125695639569) (lf 1053968763756265512) (lf 62125695639569) (lf 62125695639569)) (node (lf 12765570287955625000986) (lf 8634103170363527299168) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 140754200477912)) (node (node (lf 12282224791) (lf 1008926172627337306) (lf 12282224791) (lf 12282224791)) (node (lf 8338874188302428700867) (lf 8634112148975479734316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 118756651761676) (lf 15504023779) (lf 15504023779)) (lf 3260715)) (node (node (lf 253975) (lf 9150359765465805717532) (lf 253975) (lf 253975)) (node (lf 972888033719779464) (lf 1026937269984591930) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731139051561) (lf 91270471270436) (lf 57731139051561) (lf 57731139051561)) (lf 3506539))) (node (node (node (lf 11074084997) (lf 126453166161960) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 1035927976698888232) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311441748119) (lf 8855446078252865290324) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 130856380121176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473609) (lf 126453166161978) (lf 3288473609) (lf 3288473609)) (node (lf 12013838485) (lf 9150404810258172526636) (lf 12013838485) (lf 12013838485)) (node (lf 6510321693) (lf 9150639029324633423974) (lf 6510321693) (lf 6510321693)) (lf 17248952545)) (node (node (lf 118757994446996) (lf 1117015861950873696) (lf 118757994446996) (lf 118757994446996)) (node (lf 117111478853765) (lf 8265042165009354391606) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 91269531746326) (lf 128108474425509) (lf 128108474425509)) (lf 3195205)) (node (node (lf 10805813393) (lf 1008892084880883740) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439491) (lf 1080983764853276730) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117024664621465828) (lf 108862791794726) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3449251))) (node (node (node (lf 1630343) (lf 981879282806915083) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1035937872303685672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526426882133) (lf 9150566962934502342742) (lf 66526426882133) (lf 66526426882133)) (lf 2023635)) (node (node (lf 14161191059) (lf 1053952273296474184) (lf 14161191059) (lf 14161191059)) (node (lf 4094124083) (lf 8633977040986658373676) (lf 4094124083) (lf 4094124083)) (node (lf 6510338127) (lf 96766150443016) (lf 6510338127) (lf 6510338127)) (lf 3244301)) (node (node (lf 981871590655615114) (lf 1117019159478976523) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 118210990497987) (lf 9150548930943806783542) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608643239) (lf 7969732114849716273178) (lf 128108608643239) (lf 128108608643239)) (lf 3424597)) (node (node (lf 12013854883) (lf 8043735265026314502172) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 7896161336625625464904) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690218) (lf 8781541985277836836906) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 1035913685531148316) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 8855446047466539712540) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916691) (lf 8855446071655795523656) (lf 14295916691) (lf 14295916691)) (node (lf 1941677) (lf 1900648) (lf 1941677) (lf 1941677))) (node (node (lf 9887652990688889487364) (lf 963870385144250422) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 385067) (lf 1026940568519524392) (lf 385067) (lf 385067)) (node (lf 136903762026697) (lf 9150593986731289870426) (lf 136903762026697) (lf 136903762026697)) (lf 16577781975)) (node (node (lf 14295408773) (lf 1026938371845161046) (lf 14295408773) (lf 14295408773)) (node (lf 6644342851) (lf 8634058105779951190060) (lf 6644342851) (lf 6644342851)) (node (lf 123710025179297) (lf 91268860657676) (lf 123710025179297) (lf 123710025179297)) (lf 3391773)) (node (node (lf 88521223348365) (lf 1080949679992406044) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 9150666024534118629430) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 118757591285786) (lf 57731273498665) (lf 57731273498665)) (lf 3424613))) (node (node (node (lf 1597587) (lf 116553870016523) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 1008900880973791272) (lf 57727112224777) (lf 57727112224777)) (node (lf 990910679573217428) (lf 8634040113371674230868) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1080995317913796782) (lf 118760544075846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302663) (lf 116557292929082) (lf 1302663) (lf 1302663)) (node (lf 16174686381) (lf 1117021358502264872) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 8855473106447699329120) (lf 122610245066955) (lf 122610245066955)) (lf 892989)) (node (node (lf 7896026205551422750854) (lf 1053962168901124186) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953868501719538221060) (lf 9150638997438796218412) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772475619) (lf 91269397528596) (lf 15772475619) (lf 15772475619)) (lf 3457325)) (node (node (lf 10805829783) (lf 7896026204447548293148) (lf 10805829783) (lf 10805829783)) (node (lf 1044953874296242312) (lf 1117009263874179130) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500509225) (lf 7969786163542802956324) (lf 66527500509225) (lf 66527500509225)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 131950455947304) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 109955995090984) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311441649815) (lf 8855464092651374805076) (lf 119311441649815) (lf 119311441649815)) (lf 9445818464107210014896)) (node (node (lf 11879456909) (lf 131950724382778) (lf 11879456909) (lf 11879456909)) (node (lf 11946721428) (lf 981879282807029804) (lf 11946721428) (lf 11946721428)) (node (lf 1810651) (lf 7453160220494521352200) (lf 1810651) (lf 1810651)) (lf 3195139)) (node (node (lf 1269787) (lf 1035953267949748324) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 8855337975369133785142) (lf 15369543813) (lf 15369543813)) (node (lf 1062977070778040484) (lf 107762206408726) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211591)) (node (node (lf 1843361) (lf 1080949679992553500) (lf 1843361) (lf 1843361)) (node (lf 15906463941) (lf 1053965465221333050) (lf 15906463941) (lf 15906463941)) (node (lf 1117024664621449416) (lf 122056931524646) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1026915282369413164) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 963886874261880872) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332425) (lf 8855446079352376918102) (lf 53332287332425) (lf 53332287332425)) (lf 1728691)) (node (node (lf 12013756563) (lf 963886877550231636) (lf 12013756563) (lf 12013756563)) (node (lf 3959775259) (lf 8043735273822407524396) (lf 3959775259) (lf 3959775259)) (node (lf 123710025195727) (lf 118756383326216) (lf 123710025195727) (lf 123710025195727)) (lf 3260687)) (node (node (lf 18143888236565) (lf 1117021358502264839) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023060679) (lf 8634058111277509328950) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 93468823470106) (lf 135805324288167) (lf 135805324288167)) (lf 3408215)) (node (node (lf 8338730055520019054755) (lf 8634031075386093895708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 8486457146985404858440) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 118759067680816) (lf 1941613) (lf 1941613)) (lf 126452897726475)))) (node (node (node (node (lf 1138821) (lf 1116978477548142603) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 8855464061865049227292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569923) (lf 8855464086054305038408) (lf 14698569923) (lf 14698569923)) (node (lf 62129856929839) (lf 130856380121176) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11611119757) (lf 1008906381418037302) (lf 11611119757) (lf 11611119757)) (node (lf 11879702695) (lf 1026943867054456872) (lf 11879702695) (lf 11879702695)) (node (lf 15101272265) (lf 9150612001129799385178) (lf 15101272265) (lf 15101272265)) (lf 2039929)) (node (node (lf 14295408773) (lf 1035945568885194763) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 8486511174787770613804) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909216) (lf 96766418878476) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3211553)) (node (node (lf 990878240020267148) (lf 7822194192156302082076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107668906183) (lf 1008916274136809530) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500755017) (lf 1310752) (lf 66527500755017) (lf 66527500755017)) (lf 3359079))) (node (node (node (lf 1409359877) (lf 119856096297000) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1080958476085461032) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 8412697198885266473044) (lf 1761367) (lf 1761367)) (node (lf 1076488969238724782) (lf 118760812511306) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695903) (lf 119852807700491) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 7822239236948668891180) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253801626) (lf 9150666047623862812768) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105565)) (node (node (lf 10805764233) (lf 1117012562409111563) (lf 10805764233) (lf 10805764233)) (node (lf 125907571876035) (lf 1008906378532044854) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 107762072190996) (lf 15772442787) (lf 15772442787)) (lf 3391803)) (node (node (lf 14966579351) (lf 8486322014807327686684) (lf 14966579351) (lf 14966579351)) (node (lf 12175256455500754599946) (lf 1035945568885194810) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803303) (lf 6494019617145101828134) (lf 136905372803303) (lf 136905372803303)) (lf 3482023))) (node (node (node (lf 1105927) (lf 136348770959400) (lf 1105927) (lf 1105927)) (node (lf 33538393350187) (lf 125351036928040) (lf 33538393350187) (lf 33538393350187)) (node (lf 8191327264458147414166) (lf 9150621005030519259220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153054011597586608)) (node (node (lf 792721505079361672) (lf 136348770959418) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691307031) (lf 1053936877918699564) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 6272640657369000624136) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 50031738724379) (lf 1080989264223535204) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 8486457137089800208438) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 122055857782806) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 2886000675) (lf 8043681221830785957916) (lf 2886000675) (lf 2886000675)) (node (lf 14832672909) (lf 1080989262411497530) (lf 14832672909) (lf 14832672909)) (node (lf 59930564976683) (lf 8781559997477323096102) (lf 59930564976683) (lf 59930564976683)) (lf 3441021))) (node (node (node (lf 106507) (lf 1053936880133685292) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 1035944469373550632) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709622509781) (lf 8855464093750886432854) (lf 123709622509781) (lf 123709622509781)) (lf 8121147495)) (node (node (lf 46731190509573) (lf 1026937269984591883) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094009373) (lf 8634031084182186917932) (lf 4094009373) (lf 4094009373)) (node (lf 8265145767599913156766) (lf 107761266884616) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195157)) (node (node (lf 33537051025429) (lf 1117024658312331376) (lf 33537051025429) (lf 33537051025429)) (node (lf 7896134315035445444742) (lf 8486511180285328752694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941351) (lf 8781415875692177211418) (lf 135805726941351) (lf 135805726941351)) (lf 3391835)) (node (node (lf 10773348921001831055364) (lf 8265105201110486532124) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040714443) (lf 8043744296414825070664) (lf 16040714443) (lf 16040714443)) (node (lf 7584194661) (lf 130853695766576) (lf 7584194661) (lf 7584194661)) (lf 819740903416971292)))) (node (node (node (node (lf 1138823) (lf 100064618266664) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9150638988642703196188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972254741) (lf 9150620998433449492552) (lf 48933972254741) (lf 48933972254741)) (node (lf 110620845065368920025317422) (lf 108864805060676) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 1053942377691824182) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1035953265466703912) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 8855491117547673960538) (lf 1794139) (lf 1794139)) (lf 206716307046488)) (node (node (lf 10256777044239291965446) (lf 1080981567642140758) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161600707) (lf 8486529189186280128556) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 118756651761676) (lf 7181475939) (lf 7181475939)) (lf 3211559)) (node (node (lf 270367) (lf 8412490002516081475612) (lf 270367) (lf 270367)) (node (lf 119310502109321) (lf 1117002666804314170) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227529) (lf 108862389141536) (lf 62129454227529) (lf 62129454227529)) (lf 3359083))) (node (node (node (lf 4630683653) (lf 125351036780555) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 954863182198259752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 9150566961834990714964) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856913457) (lf 8560262138778398425162) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 125351036928007) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 8412535047308448284716) (lf 1466531) (lf 1466531)) (node (lf 6510321755) (lf 8855491123045232099428) (lf 6510321755) (lf 6510321755)) (lf 210014640652382)) (node (node (lf 14563942549) (lf 1035951066443415563) (lf 14563942549) (lf 14563942549)) (node (lf 14295834821) (lf 1116992771199549494) (lf 14295834821) (lf 14295834821)) (node (lf 13134568226422340206660) (lf 87970996813846) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3309887)) (node (node (lf 1297089471455674384) (lf 900805692213379100) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15772278987) (lf 1008926169741606970) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 96768163708966) (lf 132506789388489) (lf 132506789388489)) (lf 3252619))) (node (node (node (lf 581639) (lf 900814492802809900) (lf 581639) (lf 581639)) (node (lf 33538124898317) (lf 136347495383080) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798001593970114710) (lf 8265123247394833252438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 811059)) (node (node (lf 1812127763) (lf 1008916276754251848) (lf 1812127763) (lf 1812127763)) (node (lf 135252212596886) (lf 7896107278036934131756) (lf 135252212596886) (lf 135252212596886)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 120407060603027) (lf 1053968765970890854) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821732469624815622) (lf 8412679167994082541622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 130851950936086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293515)) (node (node (lf 11476967587) (lf 8633977032190565351452) (lf 11476967587) (lf 11476967587)) (node (lf 129757137682572) (lf 1117019159478976570) (lf 129757137682572) (lf 129757137682572)) (node (lf 13355938164705535279146) (lf 122057199960106) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3359103))) (node (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 981902372551442472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930391) (lf 9150621006130030886998) (lf 136904298930391) (lf 136904298930391)) (lf 974935)) (node (node (lf 1243039678521843716) (lf 1080980466318344203) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1441952) (lf 8265105209906579554348) (lf 1441952) (lf 1441952)) (node (lf 1004422578034032798) (lf 8781541966586139164680) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162391)) (node (node (lf 33537319477261) (lf 900805692213231644) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 8486529194683838267446) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 118757591285786) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 15369281699) (lf 8412697168098940895260) (lf 15369281699) (lf 15369281699)) (node (lf 1728595) (lf 8855401035659521736776) (lf 1728595) (lf 1728595)) (node (lf 15906726117) (lf 118760544075846) (lf 15906726117) (lf 15906726117)) (lf 900805696709787676))))) (node (node (node (node (node (lf 286727) (lf 1008892087766876188) (lf 286727) (lf 286727)) (node (lf 1026915284114751620) (lf 8412724189696705167388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430150867) (lf 8412724213885960978504) (lf 14430150867) (lf 14430150867)) (node (lf 16175177901) (lf 127556905664586) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740957888517) (lf 954863185621057590) (lf 24740957888517) (lf 24740957888517)) (node (lf 401455) (lf 1080981565829988392) (lf 401455) (lf 401455)) (node (lf 123709622493385) (lf 8486511200076538052698) (lf 123709622493385) (lf 123709622493385)) (lf 16712130791)) (node (node (lf 1286293) (lf 981902375571374166) (lf 1286293) (lf 1286293)) (node (lf 1597507) (lf 8265123224305089069100) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 6272586616372495335436) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162395)) (node (node (lf 88521223397517) (lf 1026906483658653724) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964745) (lf 9150620988537844842550) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 108861986488346) (lf 62129454243941) (lf 62129454243941)) (lf 3539297))) (node (node (node (lf 1335435) (lf 109960223064104) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 954857684640038952) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311307415701) (lf 8265105231896812109908) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407411994831) (lf 130855037943876) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 1116992772475125814) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 1080990361923141672) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955624935450) (lf 8855464099248444571744) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 136905708339416)) (node (node (lf 14429708439) (lf 1026940568519524363) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 8855473077860397006892) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 127552744914956) (lf 15772459235) (lf 15772459235)) (lf 3309867)) (node (node (lf 6375596055) (lf 819740897981153308) (lf 6375596055) (lf 6375596055)) (node (lf 1044945627757707400) (lf 1035944469373550650) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642313) (lf 7969741127546529169444) (lf 66528037642313) (lf 66528037642313)) (lf 3539307))) (node (node (node (lf 13221568645) (lf 128651921014824) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 1053942375476805672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122610110881991) (lf 9150593983432754987092) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 8781695132953935151192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 128652189450298) (lf 3288604689) (lf 3288604689)) (node (lf 1458340) (lf 900814488306401324) (lf 1458340) (lf 1458340)) (node (lf 6241820701) (lf 9150666050922397696102) (lf 6241820701) (lf 6241820701)) (lf 2105585)) (node (node (lf 118757323341960) (lf 1117015860944044043) (lf 118757323341960) (lf 118757323341960)) (node (lf 125907571875973) (lf 8412616117599299239990) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132901) (lf 93468555034646) (lf 130307766132901) (lf 130307766132901)) (lf 3227973)) (node (node (lf 15100813469) (lf 1026906483658801180) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461699) (lf 1117012562409111610) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080992019110461640) (lf 111061815083046) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473785))) (node (node (node (lf 1122313) (lf 1008900880973791243) (lf 1122313) (lf 1122313)) (node (lf 90673421184014633310388236) (lf 1053952271081603112) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332287348809) (lf 8412724221582542372950) (lf 53332287348809) (lf 53332287348809)) (lf 2023603)) (node (node (lf 10403111059) (lf 1080973871060746312) (lf 10403111059) (lf 10403111059)) (node (lf 4094124075) (lf 8855337969871575646252) (lf 4094124075) (lf 4094124075)) (node (lf 6510338079) (lf 7969786148149640167432) (lf 6510338079) (lf 6510338079)) (lf 3162383)) (node (node (lf 981870491076804746) (lf 1117019160754192486) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 127007083520195) (lf 8265123229802647207990) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726957799) (lf 91269800181786) (lf 135805726957799) (lf 135805726957799)) (lf 3473749)) (node (node (lf 15235080355) (lf 8265096193911231774748) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 8043735289215570313288) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458493610) (lf 8560199070791429079082) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 1053928084040663068) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698602707) (lf 9150593976835685220424) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 1949806) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 981884783653765174) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 1053962166686400552) (lf 7449468971) (lf 7449468971)) (node (lf 14564368585) (lf 8486529214475047567450) (lf 14564368585) (lf 14564368585)) (lf 16577781943)) (node (node (lf 1745045) (lf 1026938369496236043) (lf 1745045) (lf 1745045)) (node (lf 5033746499) (lf 8855419034664868462636) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564942040) (lf 93467883945996) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490077)) (node (node (lf 720662262378037388) (lf 1116978477548240924) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259970569) (lf 954873077803057210) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 122056126218266) (lf 66528037642343) (lf 66528037642343)) (lf 3457381))) (node (node (node (lf 1597603) (lf 117656804573224) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 1026915279751708712) (lf 57727649128457) (lf 57727649128457)) (node (lf 972894631594852500) (lf 8855401042256591503444) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8855513644349823500462) (lf 122059079008326) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433735) (lf 116557561364538) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 1117024657037197352) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 9150621011627589025888) (lf 122610245001371) (lf 122610245001371)) (lf 761917)) (node (node (lf 10805764245) (lf 1080983764853276683) (lf 10805764245) (lf 10805764245)) (node (lf 11953940559313576148996) (lf 9150666019036560490540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007363) (lf 7969759133148945661972) (lf 15504007363) (lf 15504007363)) (lf 3522861)) (node (node (lf 14966595743) (lf 8043600157037493141532) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 981902372551442490) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 1343524) (lf 132506789404901) (lf 132506789404901)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 131950724382760) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981793255562) (lf 116553870164008) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122609976631495) (lf 9150611997831264501844) (lf 122609976631495) (lf 122609976631495)) (lf 1085498367919587504)) (node (node (lf 10805715081) (lf 136347495383047) (lf 10805715081) (lf 10805715081)) (node (lf 1343636) (lf 1008900880973905964) (lf 1343636) (lf 1343636)) (node (lf 14832853149) (lf 7305604282303086018568) (lf 14832853149) (lf 14832853149)) (lf 3227907)) (node (node (lf 32437673631771) (lf 1053967664244621323) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 1044961022799544484) (lf 108861718052886) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227975)) (node (node (lf 15100813457) (lf 1116978477548388380) (lf 15100813457) (lf 15100813457)) (node (lf 13624713357) (lf 1080987063388209210) (lf 13624713357) (lf 13624713357)) (node (lf 1925227) (lf 127554489745446) (lf 1925227) (lf 1925227)) (lf 3375485))) (node (node (node (lf 13490069641) (lf 1035922479140667403) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 981901273039798312) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 9150593984532266614870) (lf 66526963769429) (lf 66526963769429)) (lf 135255098540210)) (node (node (lf 14161240211) (lf 963886877818667092) (lf 14161240211) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 8265096202707324796972) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245099727) (lf 122054918258696) (lf 122610245099727) (lf 122610245099727)) (lf 3293455)) (node (node (lf 18143888236557) (lf 1117021358502264843) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486173379) (lf 8855419040162426601526) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608413863) (lf 7969759136447480545306) (lf 128108608413863) (lf 128108608413863)) (lf 3424599)) (node (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 8634031099575349706824) (lf 7449862223) (lf 7449862223)) (node (lf 7584194667) (lf 127555160834096) (lf 7584194667) (lf 7584194667)) (lf 85770966990876)))) (node (node (node (node (lf 1204357) (lf 1116978478823964700) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 9150611967044938924060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 9150611991234194735176) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 127558247841886) (lf 7584211047) (lf 7584211047))) (node (node (lf 6346382602072256233604) (lf 1026920777309929483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1035951066443415592) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 8634112174264247173210) (lf 16711950553) (lf 16711950553)) (lf 1693419988264484952)) (node (node (lf 1237015) (lf 1035945571368353878) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 8634085127377715462188) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214430691488) (lf 107761535320076) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244321)) (node (node (lf 990879889489035404) (lf 7895981168451274506268) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 119310502125705) (lf 1026930672914726970) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500754985) (lf 122056528871456) (lf 66527500754985) (lf 66527500754985)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 123151745089547) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1116987273641295912) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775721031) (lf 8486484175180238897236) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974385) (lf 122059347443786) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 119856096297018) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 7896026213243641315372) (lf 3959840803) (lf 3959840803)) (node (lf 990912328639266970) (lf 8634112179761805312100) (lf 990912328639266970) (lf 990912328639266970)) (lf 1941725)) (node (node (lf 14563942551) (lf 1117012563684425818) (lf 14563942551) (lf 14563942551)) (node (lf 14295802051) (lf 1026920777309962294) (lf 14295802051) (lf 14295802051)) (node (lf 1876069) (lf 5903651740395191353366) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 1318945) (lf 8633895967397272535068) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 1053959967663112250) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789404873) (lf 93469628776486) (lf 132506789404873) (lf 132506789404873)) (lf 3359091))) (node (node (node (lf 73735) (lf 819749693805658123) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 126450682773544) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061571222) (lf 8855491114249139077204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 974947)) (node (node (lf 1204243) (lf 954873081225707592) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1080958476085575724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810645) (lf 91268592222216) (lf 1810645) (lf 1810645)) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 1117018059967332363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630687948871) (lf 8855392018564662329398) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616135) (lf 127553416003606) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 3422904355) (lf 8265042150715703230492) (lf 3422904355) (lf 3422904355)) (node (lf 129757137682628) (lf 1117018059967332410) (lf 129757137682628) (lf 129757137682628)) (node (lf 61030076604459) (lf 96768432144426) (lf 61030076604459) (lf 61030076604459)) (lf 3473789))) (node (node (node (lf 221195) (lf 1080958476085461003) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1053958868151468072) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441764553) (lf 9150611998930776129622) (lf 119311441764553) (lf 119311441764553)) (lf 8121147479)) (node (node (lf 1243008891726479364) (lf 1026937272601968724) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 483383) (lf 8855392013067104190508) (lf 483383) (lf 483383)) (node (lf 1008928926708973726) (lf 7453376393276635529224) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227925)) (node (node (lf 33537051025421) (lf 774704900767809564) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 8634085132875273601078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 7969786158045244817434) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)) (node (node (lf 10773348923200854310916) (lf 8412679153700431380508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972615) (lf 8265105225299742343240) (lf 14966972615) (lf 14966972615)) (node (lf 7584194605) (lf 1605700) (lf 7584194605) (lf 7584194605)) (lf 85770967138332)))) (node (node (node (node (lf 1204359) (lf 100064886702120) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 9150666010240467468316) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544200349672429731908) (lf 8855491107652069310536) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 132507192090855) (lf 7969903274725300846660) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187975) (lf 1080963973643681803) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1053967664244621352) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 9150639022727563657306) (lf 52232909905995) (lf 52232909905995)) (lf 141303956185305)) (node (node (lf 84023517546408279781031942) (lf 1117010364392734806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235342531) (lf 8634103141776224976940) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 122055186694156) (lf 7181492323) (lf 7181492323)) (lf 3457321)) (node (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 128106595131529) (lf 963886874261880890) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227497) (lf 118757993938976) (lf 62129454227497) (lf 62129454227497)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 125353654517800) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 981884780365135912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151174) (lf 8412724220483030745172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662171752) (lf 8781695125257353756746) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731789) (lf 125351036928011) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 8486322023603420708908) (lf 1466515) (lf 1466515)) (node (lf 6241869909) (lf 9150639028225121796196) (lf 6241869909) (lf 6241869909)) (lf 17249018097)) (node (node (lf 14563844233) (lf 1035951068926492768) (lf 14563844233) (lf 14563844233)) (node (lf 15369576645) (lf 7822320307239519846454) (lf 15369576645) (lf 15369576645)) (node (lf 13134568226422340206628) (lf 87970996813846) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3350935)) (node (node (lf 1319071) (lf 954848888547131420) (lf 1319071) (lf 1319071)) (node (lf 14698504387) (lf 1026940568519524410) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899593) (lf 7453277330577507614758) (lf 136904835899593) (lf 136904835899593)) (lf 3375481))) (node (node (node (lf 1122439) (lf 954857684640038923) (lf 1122439) (lf 1122439)) (node (lf 59926403964941) (lf 954873077803057192) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777753) (lf 8412697199984778100822) (lf 1777753) (lf 1777753)) (lf 679987)) (node (node (lf 10134659219) (lf 1035937874518523976) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 8265042159511796252716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034775) (lf 8781397851398063046664) (lf 53332690034775) (lf 53332690034775)) (lf 3227913)) (node (node (lf 120407194820755) (lf 1080990361923141643) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768226848774) (lf 8486466144289054965814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 87971265249306) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342667)) (node (node (lf 12013838499) (lf 8855337961075482624028) (lf 12013838499) (lf 12013838499)) (node (lf 1062970471896088716) (lf 1080992560946430010) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13355929156955920744490) (lf 127554758180906) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3383707))) (node (node (node (lf 1269899) (lf 100064618299446) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 1008923970718318632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272279) (lf 8855491115348650704982) (lf 15101272279) (lf 15101272279)) (lf 974903)) (node (node (lf 1220755) (lf 1080980468130512980) (lf 1220755) (lf 1220755)) (node (lf 2097328) (lf 8412679162496524402732) (lf 2097328) (lf 2097328)) (node (lf 1843297) (lf 118756383326216) (lf 1843297) (lf 1843297)) (lf 3211543)) (node (node (lf 33537050976269) (lf 954848888546983964) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 8634103147273783115830) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 122056126218266) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 11611185285) (lf 8486484144393913319452) (lf 11611185285) (lf 11611185285)) (node (lf 5839167571) (lf 9150548940839411433544) (lf 5839167571) (lf 5839167571)) (node (lf 1941739) (lf 127556637229126) (lf 1941739) (lf 1941739)) (lf 954848891969896476))))))
set_option maxRecDepth 524288 in
private def p27155 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c036415780ee055a11fc079047d056603b815886bb01741ae435b80ba0d6a044c07501110ede03d83b686b301741ac436180ba0d821afc05d06bd083e02d820e823f016408f411b80b2046a08ec0590239046602c8118876b01ec1da408b80ea022a120c07904811e663e287988edf1f143b7478d8f8a1e323c2c7d30fa11cae3e9872a8e1b1f4c38646cf8f7a1b3a38dc7bd0e351bde3de86f68eab1f2c79546cb8f961b2a3a0c7cb0ea91cde3a087368e5f1d0439747118e821c423c1c7850f051dee3c2877a8ee31e143b847698f0a1da2387c7850e1d1e763da87a28f371ed43cd478f8f6a1e3a3cac7df0f391d263ef87948e7f1cfc3a4477d8efa1eaa366c7cd0d991d163e687448e331f3438c46b18fb61ac23eac7d90d611f463e886b08f9f1f3c35847bb8fae1ac2369c7d50d6119863dd866080231b4c00846cf8d9e0042366c6cd00211b2e36580109e47030c02b8f229ea30bb40d0828d05f13ba606e80591dd13c5e0318f16842b018c10a421d80c6087210cc0630431085e03182168437018c10d424f8102093a123c081048d09260408248849702041254e6d810239b2126c08104990dde0328376825b0184096409780fa025a038c05f00e1058e03f816282c301fc0b0416780fe059a1bcc06506f10dd603283749d270c6c7494f4f808a39fa7a6c6090d713c8e791806a9e9714cc018472d8f6a1cb2737c0c51cdd3d263648e629ccb1b2473247018e461ef43808f209e8f18341eb4f218342016c16a8f2086f701941bd4f4589f213ec7a1c40f096d1cf63be873c9e831ad417f4f3f960e138c57d4f3d82620b223afc73f0ebd1c1e3e587069e77036408c4f3983b6081a79bc36d08b13cd602f804500e11bb62c887ac81371bb404d47a9892a145a37cc7a90df13cce3a586da9dd73a842c1475780fa020c1ee474f8f9a1d5a375c081052602e2373c09b1dd6046a002c09b0dce1bac3e587bd0db61d3c036800506b10f2e04183ca9e630b54440479f8f3e1f4c797c7e10d790236019808c8de31bc404d4f2d80ae046a795c6e701351ee63e987b90cc11cee02b8221006e01aa389c7a90e7506f604d871303793b6e008809b1db61b32393c77d0e4d3ca614b86348e8f1ef43a347538e7e1d4a374c6e901353c9e14b864a9e4b00d402b80c302da01b437a80f69e471c5c0dc46df8dbe1b92790c0dd023108f6176823c9e3f12f420284df09491ece03187b29e3b01e411e47358fa61cd277bc07d019a09cc77b4f1b839a145a78cc1ef05993c5e14a82149e2b1a64789c6b10f821f4c3e8471f8f6a1c7a788c45d026e114a787c12f06013c361b6845c8db31b643b447b3852a1eca785cea90a0d3c2633986989e0f1f843bac7d30ee91f0e3e287c28ddf1bbc04d4f0581e20b22781c7710f0a1f9a3b1c7d30ec53c0608382c89dff16247354efd860a0636065818c8deb1bd43e686dc9df70fec27c4ef381923bca76cc0a1014e3b62390c23f01363b6c39047178e2e1b7e3de86de9cdf016c1128e6e9df3016404d8eeb023d1cce3ef87329cdf00d403546e38f9a1b8a3dbc6610d6239bc3db4ee18a7e198477087889def012c04b471d8e3a3bd63e687209de701f402080968dab1d4c04d86d50de13bc6375809a9ddf1ef43a74eed8f7a1c02775c7010f7a1baa0c6c07d031a3b6237ec7cb0df93ba60cf81189dcf04ec16447098f9a1c223a5c7cb0e953b6e3e686e88e273b6c389416580fe0592772c1b901ee1c54771c7cd0de93b863ef87b69d23020c7484edf8fc23b763e9879e8da31b9436886f701ed05a603f80e702d13b6e3e586e69db3012404b47b383b6085236bc6d70f653b5e1a1842a9dab01fc0b443f787ee13f20f3c33d09ae10aa0f2c1e503ce19ba769c5b90d411b6636c87c89da30aec1644ecf8d161a92766c68b1d693b2e75f85069d9304a422c4ec79d2a00c2762c50707fe1e04761c76508413b060ee804b040d1cc63ef87309d7f1d8c3e9877e9d7b101c23c84d9021210b275dc10f05913ae626686b89d6f1a242428eb58d861a923b2c7c50ec91dce3ef87729d671dcc3ef87be9d63071c28b476b8fbe1daa757c2af055202e2756c4d70c120d241eb47dd8bfe13341e183d68f5b1af431f87dd0fbe1eb2755c5051d531f0c3e287809d4f152c35b842a9d4b118c751c3ff083d3a8604183f106360f2a1c2c38519fd3a7e36086a8870b34041c28cf89d3b1d44381c7a90e053a6e05580b100613a662a18e978d621e343e287d49d2b077c0f0866e88ab1a3422a806507e20dda749c06507e20dd2748c3f307953a3e34484f29d1b134c1ee4e8b8cc619a422b4e898d861aa2743c6870d4d3a1626983e09d07124c3544e818c1a1ae273fc05f01a201c273ec05f073e01c273dc0ff03f200c227bc2970c65116e22d866508a913ce27b80b509e539e620884130cda0b1c73bc20503fa00c273ac60d1ce7136c35c4e718d621dcc737c7df0f9d39b60f182469cd71a6429f8e698f821e2e3e9878a9ccf0994358872d0f6a1f5a732c60d1cc7134c35c4e618cda19940d882dc9cbf12f42524e5d8f7e396e3ef87dc9cb319a4332857f0af20a7410a4e579cae31142328c6c9caf11a42378c2e9cab16b4239869c9ca719e434d4e51881610340184e4d9c9a393e2f98aaa9c9b080451a4e4b897a137c724c4050945) (q (ReplayFast.packedGroup 6 0x117c29e86970a321f1c7d1833d0dae170c31f860f0bc60f3c6934ffb8bbe252c2cd85f50eea01dc03d84c308de3e3c4958fff0fdb1d8c3c5853d0cb6107a276c5df1296257c2cd85f51dba1dd43c5870b00ee01ec7d187ed11f23f14218842d064e11d429e89150a32196c255892b078617a42f184b1053613b43194fc580ee01ec1fe8409080e24ac48a84ab89d212aa3f6c77500ee01ec7c7892b07863ffc2ef894b0b3601ec3ba80771f1e24ac7be891508ca0ffc2fa87630e6a1e2c03c841f0a7a1abc32e8fc48bbf1fb43e087751dba177c7fd893c9fff0c9c3ee45dd8bde17727fecfe50d713fee7f28fa91f213f9603d80790bda180c2fe8fe512bd3f1e10082cc9f5f16f42a545df8bbe0c9c03d87ed0f821dd403b870b1f5e23e47c7892b0c1213347e38fb110de3fb47fcc09507c13f1e2ef832700f61fb43e0877500ee1c2c7d788f91f1e24ac26187851ff221bc2f98fc69ff31c2c7f7c201059d177e03d87ed0f821dd403b870b1f5e23e47c7892b0986182423787bf1cb63b743b1873500f2107c1fe865b0cbe3f2c4ad85df0d5a3f127e5c4cd0ce6149c1e184b11fde178a7d7c07700f63fe47e58fcd1256132c7d74ff9897612f449584091f5f0d2421847ed9f5e238433987ed127a11cc34d4ff78d220b727d7c6731f5e1fb449e870b0ce61a6c237846911f224541a18ff5880e10ba7f9c34308653fc636285169fdf183c26e86bc9fd71eec3ce85de9d17101c21647ed8e16134c7e1845f0fda238423888f9069210ca3f6cfc308be1824269870b0fda01cc19f83d7086623e423289151d1616147844e8b875a0e8c2a58553008a0da41b285270a560f2c01884eb02463a2a7f4c2bb05953f9e3ca87289f8f1f744ad4e3d8b46210a385c70b1c7a23e4263880b09863f6c49e4e3d9f8e24ac204870b097619cc0898e3d0d321a6c22f842b03ce0d2447085a1129538f6385880b09761aac3e08edd1f4638f435c4ed78692154271ec70b1dba131449e8fc71256102425d86ab0d2a01ec03c86c512be177476b895b09160f0c21581e71efa0d2447085c3122a11ac71e4fc78e16130425f8fe88e1703c403b80751fd61ab438581831fcd3f06348812905b91c2e38587331fd61ab403b80791f8224ac03d87731f8e12a27f5cfeb020e3fb6461880a9fd73f0449580f100ee01ec03a87cf0faa1dcc3878f8f03063fa27f0c2f51fcd3f067e08fe10c0a257a7e0cfc11fbe24f27f3c10710153f867f0867300f601e47f587cf0da61e543e18fe69fd71acc7f08fc1127a1324339807b00f217fc4ad86130bba1e843ce87c30fca1af426e8feb0b36252c3058fb110dd3fae34b845f0a1d3fa6405811311f13f9e2ee895b0bfa252c2cd86989fcb256c2eec6130bb93f867e08fe112793f8e36286b89fc317b47efc4c91f213f7629385e29fb71b247ecc1c706013f5e26683c309613f563bf85049d4f0d0c7534fd38a5600c27e0cfc1021e23e27e8c10910153f3e4958fcd89c2129a7e5c07700f60ff420484a912553f06078846f1f923f0449548c385e6230a7e4c07700f63e3c2008ec30eed3f0607888c308de19cc7e0807700f601e439a87631dba1084211865b0cbe0c9c17786ad0fba177c4ad4fc78cbe3f1617788c29f8719cc34d4fc18f821a6a7dfc6c70d713ef63bf87810ec63eee3e184210cb21a6a7dcc52b0a5200c27dbc46f083e0c9c1f04fb5881212c27d9c07b00f217bc2ee4f8f897e3e3a7d8c2f111853ebe22f869a9f5b044c1664fab8d723e562f68f949daf169c2cd88e11296121c76b4fa980ee01ec25d84c909a224ac7c788f89f4f3c4c34b4fa589ae23e27d1c5ff0c12256c4a58fa180f601e47c94f9f84d607cc4214f9d8f861e827cdcf1f1f2e1dda7ccc1b706013e5e3e1869a9f2b01ec03c86030bf6252c4ad8f938a3a177a7c8c6c90d713e3e20084a89f1b133425b46618abe1e6c3304f8b87960c547424f8982f202227c3c52d0bc500e601c838306b63cce799806c9f0b06c407381608dc718341ef4515892a144628a86b50a2106ee04486e303753e0e07681609f03034473ec0471cf911160968f7b029611142584f23833a3c8a7bfc1a505aa04627bec40f099213ac2584f7b825a11240a5418581c206ac0c281609eab081c15e82c882cb17f47aa40ef82c2059407784b0874301141d080709e9714d47a545718ae215cc337431d863e0c743374f7989a60f5a7bbc2fb0d713dd620084a29ee70aec1634f7185623dbe36383008c93181432486b88d3f192434f85cc9edb17fc2f44f6b8a4e152a7b4c2970c8a0ac27b3c3a102893d9630286b89ec7135c35c415785da06840ab4f6184ea17a433582c89ebf18cc3188f5d8a5a17a27adc477080e079a7acc30906b1188631080b88e2b037c09646e38dc61c527abc31706a13d5629385e89ea717ec2f44f3b8dca022a73dce7b01ed3cb626b842c9e570d443048e8c9e4b1ccc3e74e7b8dfa1bca008c6f900211f7e1fc831306ed1f6e2fa87848fb3136c0c847d78bfe1ae23e9c6091ce51f462a483508f9b1bcc07b47cb8da202223e2c31306a10c5e18c83170cdd0b863ea87830a090b6616c866705c11c96392871305f1115622a84568f7b042c73d423d80f208f23dac0db1e490e162c283848f57066c79d47a383363cb2046c075011901ae02b806a80db) (ReplayFast.packedGroup 6 0x1b0c07886ad060204f474485850f22259459b8bb308c2372c1058a5492cb146c29f47918d5e1ab43c8878b0ed21ebc4ad8bb90c2e19024adc3ff08c2108247cc1ef0d5a2e7c564820109c6293c5d2858d0a3614fc3c48e5b0d7a185c17f82ad17550b4e17282f30d86043c169878717450b4e338868b02fa199c16386c305ca0bcc17a895b11f21a1c34482d31762257e0e6892a91f31e1c59a42d387fe07e410c820103de24ac0e6812f14a62f24105858d11f20b4c6a2495b8d861e1c567494b8c2e3742172c6c305ca0c0249ec55f122b1d243c442e5821e199c780817d01e21a2435781b7039a04f4744858505ca27044df89c507fe11842718ecb08410b96333810f1e021a2c17282f713550b9633382c71e021a2c344867105ca0bdc4d642e587fe0bc40f782f7132208044d982e511f31ab4470c51b1dc105f634586870cce05f41798f0105ee26d2461c5070a271e0c3f3417d8d0e05f40878ba682fb199c164817d0d122ed41ff86af01e210843b1877f0a261b0c18086af036e07342838bca8a271a245da866509ba13a42718bc11796132425986c1030a144a0bec17d17ba1b0c4618bcb0f0f0734180417d8cce1a543c38ba708de2f2c78089c905ea2b4c0e686c9058e0c1410082ad1dee295c2e28bdb0b5234840be8d989187199c4618bdd08de3aec5d348c38d122ed42308ba70f0f043c3c3484389a23e42405c4d108551c3e34585bb09db1afc3514489881e12ca1e6c0e102c10606470880b118606041e687a4830338ec0c083cd8e1e12243c184ed12ca117c1e6891512791c3e3878842879b13b424b89648303122447c8f9f09da259403d807903020f3471e8fa30d7e257c2ee85f512b63eac4a54fa389da1aa44b24e3d89da25942df85c1129617d44af484389122384405807700ea060c07888430f0f199c164418189da259471e86ad0912238440584ed12ca01dc03a878703023e560db892b8d860c023c3c45f091213b44b287110f0e2456242891509c6141247cce3b0fa91226470880b09da259426384c5098223e449e892b091210240f383cc9c773fb4470cfa311c21e9471d8f9512bd38ee47087a51f4a24f426a84ed12ca1b0403d80790bba1f5c4ad48e19c760f34470892b00ee01ec3bd8f8f11f23f140f34fab8a4e3ea619f854a9f4b238449584bd00f601dc7e687790f3a3e7c7d1c4db20113e7e2f68fa29d6310ac334854a9d4b0cf42194e3b91c224ac27689651c7638f624b893c9c77117c03b807b097a13847e68e1f8eea3f52692c40903cd238608388e09a47102421548e189da259469288e1127a130c47c84910bbd238669284cf09da25943608d2311f23f3c47084931d61349626784ed12ca3ec48034d238912177a437c5fb0d71210e2768eb512c90f3627689650d860f321e9c31b06ed0f3647083cd1c763e921e6c3cd1d0221ba1e6ce1f079a0f4c47c8d251e9a252a1e9ce1f108624f41e980f111c2348c2618fab0f760cac3ce8fa89c3f3f841e948439c3e21bc42182f51fb2202a70fc8e11c7a3a02421c8e11c7a0f3427689651086252c2fc8d2511f23f3c19590011d4934962158fc50ef21cb470f484391c238f4276896500ea01e469286a10b76257c42185f7054609a439487951ff934964708e3d079a199469286b908563f9447c879d1f9e1eea71ec4d11c7623e2692c5ed1a463e9435c43cd9a4a23e41e98429079a21bc30690089a5314f43d0c78d0f4134961e6886f0c1a0c9c1e980f111c213b44b2807b00f238ec692893d098611b47e48423200a24ac3b383c30f3a256c35c86bf0bba257a692ce3b09da259436086b8879b23841e98d2511f2348c7f083cc9a4738ec27689650bda17dc69143cd91c238ec19383d301e213b44b28fab127a34a436083cd0d7134a619388e109da25946948f9f08c638f27cfc8e107a603c471d8fab127a3f3c7cf4fab898611b47cfd001084534a627689650d8224f423690049a4b13b44b28429069234944a586c30bf234a470fc5f900ea01e47cf4d298e521e547d54d2585ea3f42691c95f0d7e1ae21e9c8e11a5223e47fd893d08da38ec276896500f601d4805894b0656349470f8d2307a6401a806c7bb0dae190a805c8e11a5223e471d8609201313b44b290078d861ae2692c8e11a5223e47fd893d08da01d480283cf1a49401603d8e349ff7238469488f91c7613b44b286c11ff61ae2801c66b0aa140063b487d49ff7238469488f91c763f3c7d8c5ed0c1a3e8c437879d1f621eea7e7c6ab1f2218142ff8fa30c12257c4ad87a1129614743c6859d065614f27d5cfa30d713ea67fe894a9c7738ec269893c9d4b3a9471ecfa1122938ee03b807b1c763e3c71e4fa18d121a9271dce3b1c7b13344954e3b8eea1dfc23684bb09c21412694c4d70bbe24ac03d8075086610b4203891509d23e8471e84f31c760f3c6944e3d8cca13b471e89649f431994276896508ce24f471ec6c10d49349e270870b897a141a2efc4cb081210b2276c4ed0f823c242ef8e3d129513b62ef894b1dba13b44ad85c38be23e82276c4ed0b8624f436287751f523b747d545c39dba13b47ca8fbf0eea01dc03d84bb0b8513b63ba807700f613b425d8fa9127a170e2668fce89db177c4a5895f0b3617d476e87750f161c2c339869500ea13b449e8ffb11f23f14218842d064e))) (q (q (ReplayFast.packedGroup 6 0x21404381a70cba0ae415b85db0d9a18543744fa989a6413a6bbc6c91abe134444781551adf020403f8d69046e1f5c44e4d65839a0c123c3c6c90f0d34ce041807d0bfe0f7212fc6030d71064e829825f0325342e26d83dc83270bdc0c9488580fa01fc80f419389fe0bc403e807f20521fd482390251112130c3ea87690382064c0c784cf01e2408212fd05305e21744040807f098a097c17b902911121f3c6af8773111e055478f888d080e221423c8d0b1ade08dc44e4d0b880e01f4040807f08f2342c6b7825704b635dc6b284d703ce17fc7bb8f4f0291221622f847303ce2212684c5e90bd617ec319425f898a414c178846f04be342433c869b0f821e142fc90409a1311bc262807d00fe40a444c87851f761f04078869b0d3a34cc33b85a1111a120c442425f810602040b2846f098a05ac178807d00fe415c82c8fa91ca61f043c285ed0be621d436386b9206235a412f8d089f53020c0408165113a08dc6ef85a90b5a165c45088851136180c2928fa8a0b30bc42c290592052416e3c287c10d3941660548027042a020c040816505e201fc72987c10f0a17b42f988750d8e16bc35c895d2062082c6b35057898a11bc17890570f0a1f04729881ea0af020c04081650be6212a82ac2f10f921f547299028a0a70bdc42c50518906115a827c6050ead40e603e80810c1640e2826c4870855412e81d88249ad701f404082ad1ad5412635b827ca08f01f403f904589b2044c0ca503580fa01fc81a4e558cf2394c72a869908be11a423788ab0b2e22cc45788c5080e1a3479b5043810602042f985f9118e0594460447589a211d4745504185ee226281fc6790cea226a818c4cd20613e5e7cb86d28dbf02ac053808300fe1b7c27d84b4a07b147429f4f139e2640ee2d48698a06340c4407503589aa071c0c94fbb898611bc3ea86d30ed23eea815c401084140862108401111d357e041807f0996102425b4d038b3e21522b1c5630cdd17462e88d03004a029c09690211abe121468850218d8634426afcd03014e009409685d11abd405e3dd8f258dae18fa6c1cf2505dd35ae303827c9abf3e84688c2f7114d20063dd878f0a7917462e88d03204220046af82f309761adc81590171a220bdc6b54d11814e0094096808300fe05546884d6b8106020442c881f20521eec358878f0e6e0bbc11b903d02ca17a42968899113616240f989649a5f1e742ed45d1900240d440086b70102340c8108d5f05e612ec05580a9010601fc7af85e720761334697903d1b0617446b585d30faa1dec35d84a68ba317442eb87d50d621dec39b82ef0cbe1aec2524d8380fe360a81ec2f7113940ee0538025025a340c81088011abe020c03f815520563446697903b1a22103c22484b8a077020c7be84cb05ee409281cc20104fd40de7af85e6a06b1adc03e8081055a09f2819c155046e35a2818c155125921e633582cc90eb21e44b585f710e921e62f785f310f140ae35a8f0ea047168c2cd884e9e373c6c2fa85f112d53c6e4a885ef12a920068108d031002357e17b87f49003340c40081331e3604dc6af4f1b804a029c09686df1a0634be17b888e9a2301f404082ed1a2205cc69748019002201e3648f1a9003029c012812d20563a2c8108d0300fa01fc40082f7204a34ca400c807100211bc8114d5f82aa34ae03e807f1abe34240bc8d2aa05f3d3c182502d83aa1b2a814c083010217cc2fc9029113940ae787902b1a060bdc3648894a057009405380f1025a1b7c8108d03021e0bdc3fa8889111e13140aa840108de10843b087731e87138425246df810601fc7a1408d806601b436f808ca03f070480f502982ca2262813c1c106014096444846f1129408e040807f1afa0bb46ed502180fa01fc810812f2031408603e807f203f041c0c7501d8db21082681cd030ff2041c68187f9203701f403f901989b60652681d0151a0604dc180501785660b22681cd03202b02ac05480a70106020403f86b30d6a1b1c36488cd1e8a3d7c45d84b50bce22dc46384e10c263862809c6d70f753b0e76186d29feb400420f4d03814e00940968eb711aa01f403f8301039a04bc45d8ff51a6505de0bb8d0302ea34220bbc17f02ee34aa7fac47308de22ac457833d1fe934ce6998d7d02e63472808c29903c6085a807d00903b63c5c805c68f05760b2409782dca0130a547fe500583d207ac33746ef80f20a143774ffd83b6085a286c50d09f53fee08582ce9fdb034c7f2c1af01713f86149826d1fb307741234fd18bea25927e7c59b0a863f2673486989f8b0d940184fab80c23eaa7d8c6410dae1f1a799cf3306b11bd607b86f500d93eae032845a9f4b12841da4fa38bae0eda7cfc7830fa93b862ff85e481f30e3420e806d0dea03e2373c0590dcd3b2e2978ec58d1e19ba71ec3ed0aae0d6a00cc0b7014a085c00c80709c771134073c1b101ce04b21e9c3f107a537463bd87e70ef21e7430985d90cae1af26ccc4db012a065a0bec66702fa0b225d2c6170b26190247cc6af12b6138c3b087919cb61af2172c4e31f320b4e35784611d8905f633382c7021e05f407886890d5e19c436182e505ea0bcc16988f90f222b2c23084e3135b256c3b183010efe06dc28347918ce21a240be810f0cce0b1c36182e505ea0bcc16988f903de1a2c34381f90402086417f829f055a) (ReplayFast.packedGroup 6 0x1d1c3ac48c19d360dda3bec0a5014618d23aec1e5042918761db861d0efa1d72329c0cb030e025a191c3230cdd083e145820e8c9f193c3598652916f06241e648b3819201c2457c7bb0f3a176244ec7c10f1614f244cc6910cdd225628e853c911f17bc270888f0cb619643cfc79f0bb1223e27085ef1ba21fe2195c5f5098611b42ce832b0fd922361e183de8c2b149430a48898d22114a442c5f50c26147469485d891030afc08282cc8ff312f427084a28e93184428f85d88b630cd41a3803084fb020c0408f5c84bb021404383b304fa1d243fc889b106622642d8807d010209747e845b1810a021c1d9827d0e921fe441988990bea226c2d886c310b71e2c42cc7af05fe0a7c3204833a07202123fcc2f7010d1d263618d6b01060204450884f12c20ad41058683207225543a4851b0c021dc42f381770d4a183c2e38481091a198448e83ff11fd1d266b5895512c201f40408f1b0e921e2412e89648e9325844b5851f0d06213c10587490c5f186c2af427d810a35ac13e90390b8909f61d980a9004e08540428d6b04fa228442787f912c109f61d980851ad6020c03e80811066216431781650c0217a441f827d04fe179c28c85f5053e07bc3078641107214fa317c845015602a4425862f0c22386a42cd03f076602146b580ab0152020c04088591bbe381c34c87c10f16216c317895d0bae386a42dc08300fa02040b286010bd2253413f85190bea07bc29f4859876602a40138215010a35ac055808301021fe442d862f02ca21642fa889890b702a401382150ff216c470d48598b62020c03e808102ca180444c827d04fe0a7c0f786411fa220e63c687b08b63020c040860f0c2216c444e4833876602a4013821512ce229c42a87f98416373a2d8c6010bcd0ece0428d6b0b0a16c41d981770ff21fd440fc9670b2621523fcc84f12c2165c4ba43b38b6216140428d6b0766213c4b085970b3225d43b388e6876716c41d987f58b52163c42243b38b62161405480ab0fea215442286c30d121dc42c888330c6a20a430b8e83076620e23fac5850b56164c4b388e30ecf126474445b1810e02146b585b10d0e1d9c68885a905ee207a3b3c2f7114116c62c280851ad605dc2d88975109e168c81c89548b6302142d8859b0b5240e441f45b18b0a05dc04288550b5f167c81c895882ff1a1c0bbc6c30d45021e0428d6b119a16bc440817701e2043c4578825207223042fa80870b3e2354361895f1d6e22ec459895b0ece1e3c0bf81ef0a863f4419588c511561a1c2dc86a282ff01f4040817e810f40e4460807d0102021c12ec1ef02ff183413f40878b3617d433c80870a3239aa0bbc0851ad623342d7888100fa01fc16482cf2036199c33581ef04021fe446088250bea05fc12d88d50cf205dc789425b8d861244352417f810a35ac46688c10b3e17d480d87f90b5e220403e8029002a22bc04388d50d861a9424c88ab06a20cac69a8d1702fe3a62043c59f0bea020c04086791cd61474463860d0bd10216042808711aa096c46688810cf2412c2d7885b20861f043c288cd10b602a404e807d0102209415882a31a2a09746eb45af8b6222ec81a87f90982131c2d747eb9a920b546de425b810a021c46a8881202a216c82185d104b620947d488bb1caa16c43e0878505ea1fe43f585a30fa623023f5c07d0102377c12e8d208b63130c25e85af915e357c45b42b788e613147cb425b810a216c44085d1015200540138215104a096c10588c50b5e230410381f31e62350a12dc85b010601f400a8081004e36dc686825704b636f46d28647040e15241ed4087810a216c4408015004e1b0c15b895f010e1a8c2d888c50fd616c4462885b015602a404e80830102233441282b10fea0a8c1058dbf02ca36d4463862f0bae370a3fac8c1119a216c054809d002a009c41282b1040e0a8c0f9820b1b451fae2dd88c1040e20940f9820b1b4916c642d80a9013a005401385b50b62209446682b11182081c15181f31b550ece05580a7086a138c27d8e18810f02ac05486890d0e021c3b88e8f116623141d988c70c6a186c70c47d7810601f401480151e560f623b8c0ab0152020c04086630d0e3422366c4d30d921f5a30ac5b30a9514362a6866b058d12e63619026810b0bdc04243b389c613a449242b78152064e0138214810f02ac053808300fe199427d84b8810b0214041807f114e21641789029010e22540c9888f1abe222426187d50ed23adc44682b712b6137407884b90cda0b2215bd02905e2130c3ea876900fa01fc23083ff057206dc21080f1031e1fd40b68d2a832701f403f81930fea411415b42b99f3e141a15bc1930fea225425e885920520bc403e807f11123adc44684db032a03c4800895a8327055475b8895097a216481482f1111a39c478f4087810a229c04384d30d8640d43fa81551ade2162043c6c30156029c041807f111e13247be84b5096e1994352850d060102162e8808300fe414c1788193110a0bdc81487f5112a35dc44484c7010a223c2648f7d096a12dc44684dd07fa1994334867708ca41543e787850ee2396c3e0843f0d7a1a5c1a985570c1e16142bc889a810b2224263902905e2055420087cf0ee61e547c784a507ce055444484c720521fac178807d00e6020403f8fa909a62284699889d046e0ecc6838d391b06)) (q (ReplayFast.packedGroup 6 0x195285dc40f0d2204a482850b98b6e411a85bc68d06da114a85ac5b70c950c8e1908322a16711942378c66a163147c30d85d8a15f16dc2be50ad9952118463b50ab8d1a15e215cc4e3057142a61fa8634a14f11944fa50a588ca31aa851c51d0be23a5e74b853e915f14742f888aea1431f043ba8e4aa13f1a1c2c1509d8b5a165454e509b8d1a160a84cc4e90945425e28985049d53141c7548696a12b138c62f49418b36167461048e9801223a248cc94109c62462825c6772095093e149824ea11317d48445093882200c27c9c5f11f25424633c86989f6f136c3e087631f6d422e28f86750f72422a847ce711f1d409633a90250e9142362c7908504ef09dc3f14413882600c230ac33f0c29422e3e08698a113166c82d50878f5e18fa783c4e120f23c1c842c67b0c2e1af2841cfd10c82087c2af4c5198a2315a840c2150af9314630b8c50a0ff184c30d8c1aa0fb184c30d8caca0f7184c30d8c52984b13842718c2497cb11a42398be4a0f310043fc4eb388021fe43398eb29cdf104c3374385870a39ba83bc4e918d13ace7598698a0eb11bc21147158e2a0522839cbcf1fa22f2a838c33f0aa141be236846117f5080e1a682030aa141b62de833f074d41ae1568908a0d31e143e08f08a0cf17d435850658f4214fa831c46d08de2782830c5ef1981417e236846f184141760a2839d02851fee00487fa9f3b3e742ee48d78012235a82ccc2908ce2faa82bc467185941560f18299049d2ffe236846f08c22ffa829c5ef0be2329a7f5c5f10a3a3faa827c6731f2d413666485f5197d412e2348f968c3b0fa430e41bb817e06ea7bdc1b51ef53f2e2ff8fca800b00f400248ed8b0e23b236ac3eb0da91cee2c4873a804719ec01148f98cfa23e272ac3891ca9223e309888e8faf134c3eb488d899a22327c4c03b1f1112ae20284aa9f9b12f47e650478c0a195211ec28d047911d6268904c87ab11d41ea4d6f89b635ba822c6c71a851d262f787489fa3161c7e8495b8986256a821c4851f411eae02c87aa9fbb17f47ee48b3820e3b42020c041116539b614c8e6ca0830fec14d80b8a07f40fc43585fd10e540fe3058601129d40c6243850ea057076c10a50298906116a799c58d03e617e44b24295852a086a002c41d01f5000e002800300163cca813c1db043140967ce869aa043149c2fe854c86bb0c241ae47158e2a052a107c1d5041d407e57a85f718ad406e268842c889f16742274ff98c2e184c60c4e8f8d1e14942bc450b8a16163c2d48a648a1729ac2c98c1c870b142c1c24e6f9a02142e2858e8e9cbb113c60b85a914c5113e2d585a715450fde22783f6907320e43204daf83ba081a6d4c1b3079924f629880308f2319cc3c849098d8e1942478c5ff0a660f042f1448b8d8a122a316c035018a01aa315c62b016e18b2476c51b1fa2185c49e48cd852a085a44ec04d012d1f4603b80dd033e3b6a36ac07700ba10dc0d186d511991cee33a851b113a1a62393c72711e211a4476472788de1194484471989b6065a34fc4d70861107e25f8401083d19262fa863e8a131af472e869a884b3c7439386ee87ab0184032845b016202b42ef84f884ef1f0c78441f58cca19b4171400980be33ac38c83891c1a00240628deb001202f40328da91a360f5432480651b52002405e8d1b01863654057809f05620bec13b81f480131c641c4800906fa0194031801300423fe42848da91b92383439d8e6f1b5e37ac3e88549084a081c13a869f0d713fe636d86fd0012018c0308d511ff2372280ac061028d400607881469ff303647bf4f9f9c3a0e3c7184f5d899a0f726d5c06100be050a368c1790da205e46d54f4d84e2025a6d5c0bf01151e8e34882e2884f1b142698f6486c3152c33484308013002469a420d8d660f8201bc06500c61a342bf4009801236aa011c6170ab900262848009084e34c2004c05f0a12008c1be806300c2015438c83eb1a6233ac6a88dc90712069c21e8e0d0fa204f46d78d95006e0884061806b0db61d2c37e811d0f460024007820d06c13cc6336866708b9160633b869a8a13019469a85091bf5142e1c38580804734d438c80230a130e1c704448b8c0e1ae2011c0231a69074625f902a8047008c1938daa804707441be8e0b0a12142c2458df70046004c7a683509e5737241108dae8f231a5c3c887be9d1f38b41c88e309d071d4477787031de2002408d4e55870233d26e8c51d0be214fa0e8c1d11a69370e292854c9b7f19a433184589b6b17342e585250aa116061c48e428afb1604331857c83a334c40e8813d1c1201941c38dfa83a3018402f814903a20df4699849b084e36ae0328da99bf6368e1c18df683a30df40318023002611e438c8383071237246ca8df71c1a030c1a887d10a6e36bc01b81d08fa3008c00987d08e3301946fd41f587aa1ae20e8c1d104421cec36e871903e9360e33986bc9aef0f0c2f14d6f8c1a3fe26a4c6030a95350e15683049a731a2c0bb420d8e761b6c106875480730c2401c4ce7843e08846734d339a66382c05880ad00ca018427d84f90d12103c22c4d3580be33aa699c0b1015a1214695c4fb1c1534a60bb86670d860c0409e82c89a2f018c03082d89a2b08941108da89a13182c1008925a0060b1a48ec5250afd07b6334866d03d923fe2678196919b0c241bf83588e8f) (ReplayFast.packedGroup 6 0xf7a8bfc2c322fd46ce294833b0a9546c60c780e7028546be3488458986719ac33182dc97ff2ffc61951ad8a5607ec2a64c27a1b6309c64651ab88220c92890c69122410b8627182e0a31308148c4511da23a41e28d4c2bb1d95237646b800908de23728d3c23704c946962758488a3470cec2058430a343187c2f24e6f8d1a39ba3bec78509ba3f52327c77d0c9d465e04191969f1715f48b48e9282bb05747c54899881e2262637d16918dd467e14982970bc92986149824694bf297c23784711812165c530519d83ba09328cdc1c11edd466611b8e66a32f0c540185181a3022e542388ba2a30311bc8c0519594e2082c62051938d8e180c7394bff97fe11cc5a75129a31e45fc894519199da37b41128dcaa2bf02848af4bf397e612da8c7c2bb113146361df83d6969f2cfc5a2846f169d462673b916f2311462e34782c30cdd462608182c8a30f2d3c17b8b9ca30b2f442718bbaa3071e542ed4d15862645ba10fc21f19a234546d2518188e62e3a8bfc6911cdd45f60818030a2df0af415f803085870b041614ed595d22c6c2368af88247048c0a181271da9048e091814299cb103c8b7421f843e3392161c2c3006145ee0048826a2f30a7410b45098ce61422613c4e318c930966128c26a2ef057425b488191020b3415e8030a2eb1aec707421f8456087c66b4def99e237bc1128dcea2e7137413b5105812a342a6dec107059d30ce8828b58984f309c2748c32981b31146368463181933966de8d1519c9000e02e80028d271a4c33740e381c603943374ed38ce63b4a113c2271b7a08a467246e389b61b8a8b8c6b5032145be26784b09f17105c2594227844e08bc66b427784ee360a746ce8d1f160ee4748516d8b4628d28b5c401097e12928b4c68d0af5459e0738190a2cb04ec1d2516386260de28b0c51d0bb13f9e2d085a30b3629a2252c4a50f9d3c0e33e8f030d793b4e33e867f16c909a67f3826889271a1c36084931da5457e05284fc9d7b457c75e8c66a2bf11ac8988c06a2bb147c2ed515b88d230a28acc68d0cde24f6297893ca2af181419e83d6a2ab4384018515389d22bf28a8c3370861453e01782069e073c0c22051458c264512854c51d0be242a28a6c4c314dd452e234846f15d539a62f88e689f3711a47cd51498b3e2a4a854c5a321511f3636587cca28f183c2be42558c26167c12a51458b36095281ec7732225096680e869c84ab17e412a87850f9e428c3d787950c82094c89c425584aa1ebc3c58edd207a096489c473f8b4628f2212c28508490cb639f832ca28716242d18a96a28317c45864f23844a3c8a89fc5f90be22bd2734c6971cd240f2832c78b0ec640f483284208e33044404887188f1b1e347e8513d8eb20ed2832c0f11e31397e32c8e5e890307bc163426189021a9a12ac51d0c820954130906522712c7e58f85ef0be617c4590513b89c2138c63151398a3a176a89bc4c3097a30ea843c4c3097a30d2195c32b210d34be3dd851d1a5d44d628f86830c2244ce105855ea2630cf487a432387ea0c8c1e5512f805e1062896c29d0eb944ae05284fa9f3719dc7cd5129882239da3bcc6d70ef1442e2fb910aa24f0ebc1eb510b8b1e185c885512588220d941924e1f897a387a891c2a30c814486208866ea23f184c87844a58ee6129288ec7770eca107a821c4e321092ff6361846108da410c5fe511b8c2619fc35e4f2f8f0a3cba88cc52521553ebe3018fae8e470a7410a41d383a61b3c3918f1ca1fb077487e47438d961d0c19751178a4a153a855c36d2155445630185529c3f387c3fc4eab9d561a6a889c4011cbd1e8e09487a2a223184c31f4ec58a4a3b127a1c4011e85297e88885950b2e297a80fd01f0bde17cc57b511197da16b453a510f8bee3e9a886c2a32019442e15190f0a20f0a8c132510596f611b45a74c0f898612fc6464bff96a211c45a243bb87760f5a5f9c3f309f52f966078bff17ca2fca83ac4c320e9303e8839105181d442625e8c3ca20f309c623846b17d14416232847117ed31be1ba857c981f303c2318c6e97e730c42338bf2a207147c30885daa2030a4c06682b0a1ff02dc05282b0a1fb0a4c12450fb8c26360a87cd0f9193a17cc58750f98bde17dc58650e9a1d217cc2f78b2ea1ef138c23490971b0543d626c8109091e10ca879c5ef0be62c62878cfb11e1143be30b858f0c7d43b62bf857b07f20dd230ac6090c291e4627184690f2105360a684a8a133101484c4e8789323a1a875cef3074d43a666485f71659439e26184bd18712cae595859b0b4e304a595ccbd0b42307a58fcb2b0bee17d458f4b2b997a17e459540498092025a872c4c5097a2802871ca130bf2268284ac4e12129438634785310cdd437e02490dd819a025a86dc4e909c231ba86cd0d9191a130450750d9897a131450250d7897a260a86ac4e918cd434e785869aa1a30c9c7e450cf8d1a19ba866c5f10be62672835c60720d5432e86584bd0982279a865cc33098a2792858ceab0d393f262f88fc911293b7e8588edf218943262fc878493f7131c4fd50a1a1421a5a863c4bf098632224fdc4bf098627ea862c61b0cf61af2854c1f31cd53c9e79390a8a1870fd432550c189a6143a85fc4e30d7942f626189b09dff146c33a8efe856f17cc15b4fd38aa615341a68fd29e4f3c9c32a4f299e52)))) (q (q (q (ReplayFast.packedGroup 6 0x15642ab8db88ab737942ad8dba908b08742be85851d1e2114496903921ca0204387897111aa21f411b8ce0925b439405580a90c61245e80783008afb08742c2825d21ca02ac05480a7003a02740428d6b032618c42be481f903e25d210ec21d122e24b404e801500e2126449f494d899212da49fc08300fa161435486b30d6a0f7248bc21d0b0a245c345809d002a01c424c86a6922f08744ac88550b1a259c422c68f1da20aec09882dc8943081c7b9421d843a245c250894d12ce226c4b0859f1089226e345858509d9128610e85850942163469c8854894334e44ac421d922e128410e855b199a24fc44d895c927f020c040893e999b02a40558ccc843b02a4055821d199b489c319421d8152009c10e808319b602046668cdf0aae257449fc5ff0bcd226e2e880a9004e087405580810b9e18d449f8ccd0ab6226c17b88c4999b33542eb8cde927f02a4013821d0106333466d8dd305aa226a48bc917127e1a1c05580a90106020401385850d461acc35f8f5f210124fe2c28d38925b256442a859f244e25d248bc8d51a22256434782bb05b62154360c59f12ea00547b98d6b1e71128648b84a100fe333c0408ce305da2352250c07f199e0204671808319ee02ac05480a70b0a1a1c35186b30d6a1b0435f827d1ebe3d1467e84a1096a24b248bc917127e25642c6885499f73d1466cc4cd09f124fe03f8ccf0102338c0418cf7015602a40538585127e1a8c35986b50d821afc7af8f45096a33f42f384a1125b175c496493f815602a401387710d1618d410e8cfd0ab2336248bc0ab014e16144b392430d4e3a7c344893f09f6245c2718cfaa48721144a685a50932238a7e9c6091fa53a962468ea4a483184c8d6523f8cce0b1a91ec6090a9548ee91d89c5098626fa91dc4c5098e2e8a91cc02d082a48de7c691fb096148d64f884c3141d48ce26284c313d148c69188bbd098a270a918c4c1097a2712442c3e107ba0c9c1d78884a45f0cf41f050e58102020c0b24ed78a5607ec76b4c89a1ca282c2608c88a45b17bc7cb522b85ea13143c252298bea3e9a913cd6b010948960e6849a9f9f17d47e7522386a6114a400c51b10011c9e393891e9a8335043255169a2d2426c1b685cca443180429685e4a2671a0c899429584360a54326427b853e09ea90fce93213d12b619084ad079536a67c68da90961469e17891a6a43b0af4163521b8c1608046e152198c1615328bfc4d7069210aa7f6d17f006135061fd8fec8347067c0cc81a31a81485e02b80c5050a026a764c6911d9148562708d82a42719e481d51618a5a45822a9c6090aa5484630f8f869cbf0efc1924d7380f201dc6b946bd89c2396c3b98e5f0d7938ae26b84329bab131c3c24dd39c56374c2ab8dd49c57156c2ac8e2aa417483c9058aa3155e161c554520fa41a483c550858f1539483e2c4859b154d48362cb85a30b5232e2905d20b1982164c65d520b8b1a167c66352098b4a33020c9c1930171481e06e811aa40b168c4c65005a00a091a250ccfb094233da901c6f701f906e60cd81b8837b0a1c0de5201861e0f941ad51ff806601b28fec5f70bea2b828fdc1b302c10a664d88985041628220f1c1e3053208528fccca3189211bc65d43f187e20c6c1bd51f79e7247d615d804f059147ce1f78504a3bb17f48ee51f187863e3230cc61909ca1af210dc29d043547be14f86428e17137c385447d8d8211f2130c68904c147ae8b791eb006147b626886c5206147ae07f82c884b30ffc2328258a3d30aec7e051e7821e123c21751e582263b428f1c5ff200d216e30b885b12c947865e482f716e5422e0df82fc9f671e6c3f24f1d879212c2487c58f1e111c960e082fc893f080448743b589820bae179878483af184c339851f1e1209dc87891ad0f821f1c0d482a1054a3b743cd8fb30e92176c2ae855f07ce0174187820b0de2075c3af908b093e0ed20ebc2eb03ae1c9478e427b8a3a1e3c3ce827b0a7d0c0e3098303053e43c28efc053232d470623291c11f8506ae0d5816084970f94187835883d7092c12381eb0bc503e601a80f8a3bb149c2f2432b8bea0caa3a8c2d51b951c5e03184e30e2d1c0e3a8870302351c5e38b8dcca3b70ebc2f151d9801223628ebc4c3098a1ffa8eac1551e3d474e1ff843ea3a3183c284471780c20b546aa41b9818606e438b806ca39f0e0c71249079122138c2708906a39b00248e5c4e311b14726271888aa1a7130c23790d2a38f01940318dc5087a37328d0c48f23410b7e03180610cd6198c16f51c5898e0ffc80ed01d0d2d09ee89c81ef046a09ea8e1c6070d8e0ab4326506d80ca017c83651c18f82420e3b18ea29e4b3c943e348b98a3617d43f087e30fca1e2c3cc86d721052246031806111720bdc16c8890a35b16a415185f721e146861a18d22928b10d4393890108c22512476c67b11d911f6344847ca2c317ec8d046e3812a1b8a8abc5f122c144e62f89138a197135c8ab49fb93f6432a101c60d040522562f888949daf182476b488d8bfe22327c4c0bf1f11469626491a482bb133c0ae4f618c1646b2691c4cb1a453a0e1368f6087b7016474143d987b61adc1ec51bf808a3b1a8dec36d09060eaa155c2ab054e02e223ec47d0d4146ee09682bf05913fb614b8fec9e533ca432551b98bca39b42c151b7a33e0ac28dac07d0106) (ReplayFast.packedGroup 6 0x35da66ac02f048e093414d88f099a314d443e4ccf8056005c10348398b3e17dc30b88391e6533361798f96981f1b1c30382ad0ca91886311862090f321e42a749d586961a7a4b5c6b507c125868fa8f7285970aec08582ca92bb0aec1638ff703fe04ac01849558a5e0dc42bc493f806203fc768493785761e8a48ec36d123924c626389d4925b020c1f98fe4922f1acc17f490b98c2138c64348eba276322a473c6650cda0b72472d1790bc9238e15682fe885311e4745433b86760d3c214888091b717bc88148c5867a38aa460c5b7238522ae1938d6e913745c4182487d87863db2438c1ff022a0b32124c09701461f74124485da46a131c2628c4690ab303c8848c4690971ad435983d6908b1834882417f8bee184428f817e9053033477b84db1f7e0ac2144c0c70511203635a81968ffb3b443d9430b86163e8a3fac3d90c1a3a8426683e08fe318ac31983f50bd11f5e1de87d18bfe3e1a399c0a30429155e0f187b304fd07960f28216803301c400c855685130a2477847298a4e15421edc3cb099a12ca08fc11f1d3a092a1acc3db06b11b9e382875306bd035603780d48d830e642b7801906ed175602f80d10171159e03c828d1de112b61f984ac8ac7159c2b1444b9c420e0c67f44438896110c33744578d22115a2d7c4db07ad156e1848e3c8aaf006c1bb44a188de2a52007c6e707b6003c1ac422d844636cc6e7822119e1088e116822904463342116cda5045a335a1d9c2271bdd0dee26184c512fd08ee27c86df0171011e0238070803b128411d837b003a35ac1d9881b10e216b42ab43b3847635ac1bd8085116614dc1d9808100fe156c2d787f1206620922adc37b094200742d685d50ab61f5a2eac37b21ca0c3c472455b803a16b411b823b1ad60dec04288b30766020403f8d6902aa175436044a1803a165c1bd8595061e20a2249c407219d0dee00a802706f508ee00e823b21ca0074249896b0942169c30a88e489271ca42ad86150925156e2ad801c8e53439481c8875003a169c2c787290fa21ccc3ebc8ab0c2a2312399c585003a169c2c787d703de0ecc17882370f9e1eec39987950e5a469c14f863d0bb6146432e923d05de0cfc0aa87250ff91f5e30485531b860cfc47147d189761562394c01d0b1e169c2ab88708bab18543fe45578c2a2172250c01d12d6163c4ae4493803a1fd4427859712c10ece2498d5f0baa155a1bdc3b306f612822eac7290039124e1bd84930fa21752249c01d0926133436f81cd0d921ea43eb4729901a1ca23e8c80d0fa2007241ac08301023d4a40fc81f08ca11bc485481f91de11a4479480d899a3ea436f47298e5224a43e8c30f11b616b441a4729803a168c41a46c1803a1fc42cb880c8d4f0ffc23284208afb18242be45d5802a009c25083b28b5f212c872883e8afb135c1a491b48ab7239c2d6884e8aaf0074249c9310b5220d223ec48720350dee00e8d6b207208ee11d883f0b52255211dd023003b007426b823b010601f41ec8ead07ba0cf44ac860511d616744ba430f810601f419f83d882a7181485a401d82a6007405580a7010601fc1878cfb015600a40128015004e11f424286630a5a23041bd905102521742242c08301023db223ec083010219a47b6430f8476054c18784cd0dbd0c3e4b88949015602a4053893709f20c3c318890509c2020c03f860508fa205c24288d502aa0bcc6c585d522d5121640b808100fe35c40aa88d4861f241449b894909c202ac05384f9098623541878155102e11f42f686050c1a18244ba887d12b2184c11b82f11a5d11f6041807d1a150c3e041808100fe35c46c885d71b1508ee00e80ab0052009400a80270b0a08ec460826106f508ee00e80ab00521614343823b06ea1214353423b89321a1c2c286a682a7007405580290b0a054c23e837509260dea0a9cfa902a508e626486b882a7054c43e86c91cc625d43058d0312b10876300827c82a7235410e815312e1087681a881712ea02ac054807d010201fc2e782370c2618c46ba8d1302de07346c9415382a621520c9c6670cd615e20bfd1a7046e460c394414f8bea17bc4ac90e512e100ce2c283891f3d007600e85851a7205fc12e401d91aa215400e8d6b0b5e25d200ec027015200cc10b821d10aa08a40a98971003a053c81a8949045a08bc00a887d0be60bc47b98ed11e72044c48284c30ab500ce10e88550452054c4b8801d010200cc6b5887d046e36da019c8550b0a207c4ba868f0b3e24744ac401d80ae02ac05480a7003a0274041807d010201fc0c985d11b8e34346b38dc51b6e351405e803307ca0c3c11d82390fa1053e46a885502a625c410e822d045e08a40548081004e16140a78217042a155c747857d0d921b0443e82371ee6245c6eb46c1815602a46b586308afb205c42a8949098a0bcc0a989710ab617bc2f989751ad621f22adc15312e2156c4ba85ab0c2a23aa2adcd6b233221f22abc0a9004e085442a86c112b1054e04090e512b216342cf896722c225d20a7c817029e0872046c0bd0119053e02b808300fa01cc040807f1b8e34346b38dc51b6e02f4019814f02a60f94187823904763b6a10ec0ab01520204013821d21ca15f442282170ab6226c4b8896711aa40e443e82370c6a155a2adc8450afa087440f85850d16156435a86a28ab318243ab45578ab6)) (q (ReplayFast.packedGroup 6 0x34c468d803b02d603640e08d95017e066c772406b9aa204d4033c8ff02d1003676882cf05920afc1be81f903fe003400482511a62019c67580411f8a04e468d8d951c1200ec0bc841d08da37dc0dd919703322114035406780120b2416781ff1da217448b78307057e07e46988067006a01a470480fb1bf60e0c6fb91971c0621147c28d7b01fa04dc6ca40fd9a62036c0db816d1ef603dc70586f30e820f9a07dc0691c1200d4004916f060e0afc2268e3b063604b409b8d7b1c0606d46ca80db1c1605b41f380f70df21d6a034c387071a37ec68a8df6801b34c4128837d00d233ac01a800d01fa03ec0b580d901b63544035cf851af50036128837d00d233ac01a86f70df21b94370806b1b2a003468d80bd011205ac0b981ab1af50036128837d00d233ac13882731bb237ac006862c80d71be437086f70dca09441be806919d600d40618f8900d6346c13882731bb200346f5406980823f1468d8d951f1205e401d92030dc900360048069045e08947068dc904360864707856f1bf60e1c1c183ed1c1237dc8cb8e030bae00340d081a9034a35ec7058d510892039a006c0c500ae0a147af87210df2003407d50519482292c2378a3c8cab1b14269865507ba033444ec3dd113a0f5a81ac3c30fa140ce24788c4a047123c692501da0420cfc2e5459d8bea0baa195c59d06553ea67d487c0a037187c0a94c0193ae13046005003867e3c2a7f2c46f03a13f160678f348c3b19d42cb86988ba70a3c2e9861c92fb276c2cb897c9f6b17c48344fb18d223ec27d9c6291f0d3ec647384589df30fa477c4fa98ec6074222ac40f08a93e9652a85f114b1115622a84b09b6f13ac7474489970217c45c4428d85220a346db4455881e12247c284549f47199c22c49d98b36169c5cb82f313b10dd60768166821b123c23c806506ea02ac080810c9ecb135c7b2410d86ea02ac336806513aa45ba080c101021a00c2317c67b0c5d008e2c3802299c31a346704f9f8cfa42fa7bcc3bf24713dae2f991a69ebf01e490b4f538c1a3ae2137c26f2201255634689549d8309c47604f4589ae4542752c4d71d493d0e3028f789e6f02f48ff44cb89963ed2785c5fd1ed506c62fd921082d306c40b44edb80be46fa76ac4cd23191ea626987a8877713341dd4ec7897e3d0a160c2c121c13ab62d0909c97eb2fd42718c009053013c763455b833e481a225c273105109361238cd5049a02dc637837687030e042ad437f9d5a112c1c3837f19e93ab67168e1d071a33e267dc6630cd633ea74fc4d30c120cfc1eb4e8f8d8a4302745c6c30f311d0e25183af0b5d148e28d85230e853a1e30185bd0ca9398e0db8e2a9c7b13747544e2b9e1616026f7c29d2055379633b846f09863aaa6ebc48d1a49374e30782769b9f0acc3dc48b98c2e22e484244a5898205542524dc79f621a626ddc6ad23de0c126dcc51b2265350617a85f70da52c162dc8e8691c71b1c4714aeb8bee441a56ecadb198e186c6644adb8c26185c662424d849a091c29680b706ed2ade4b091ea8c5f147c3174839854620e2514c33f1f5d008e28d90851f66008a319c5e90bc60a6c31949179a821952390c0790e411f562c991348f63180c2a64799858e199c35246898ef61dd43ea877f02f6141a239c2bb22510c462398311122e1a2423087991d6e2b742df8afe8f331e6422f86c31f411e662fa84610b0a2b7451485b91602146c30b86410f5e1ec43c587991fa244cc0f78f73156d1a2648b831108e6117c2c28adb0b7e16e45788a2715e6146c2fa867b0c2e22e432090bf210a1ec457584dd09c21e643448aed0046103c9114917922e11bc5828db3956a0bdc5644da5898a2652582c91723d2452a4a5c10702951ca62fe8728922f2be42308b0523d2197648b8ac4862311cc188846f08c21974582894b23d22b124a5c31108de11cc32e891785ee2b62476c2b50f71197622f865d0d071a1c75a465d88c2117c75b8add160216fc57f8a291d9a3ad455b8667041612044764561881e3f5a188c29f08e6117c2c28adb144e0a9415083110b7e16e45788af31d9a2ad43418eb715d6410c30b88b8862311cc2c2891715f22bcc33a86990f7e1cc472d87c70f36452c2348a2723d22ad4105894b0c1e15842af865d06220b5c0d2861906b1252e5798a2705a2082c4a58d91a04e487410c491788e62b6c57c914b144e161431b85b315e217d448b8937156a484c3e087c70f161b5c6c891691b27146433584810a7d3646307863e922f11cc56d85b315e217d457c914b0d1a0db422f85850ad2159448b82c7059e19b422c8af5825e0bf248bcaf103de47dc55a8679122e39ac8dc851d15e911ce23684ff08e60df476a84671d6e2baa6c5c61b22b935de23485809aeb3d2c7a94d718d8e21ba6b3c3ff0cee40726a1c409078636a421842498a4e21f43048729111a077402582710491086e2b4821a91130cfc2a9445788ae22240958fc49a5f0bd41798ad89a2b019468a430b87d20c2a689c31d06e901360268f5687970f8426683cb07b11c0620e80fc87cf0f9c7d2423d83aa1c0411e48db846e236a072c0e5212534463628d03839a350a67ec2bb235245520b1c0e102c533ee18e837886771adc19d9003059933de20b84151ced338e8b7866e99c3120c79b4293852e0a4c7704cdf8bd20f3c13f4cdb8bfe) (ReplayFast.packedGroup 6 0x4c46a78d3d00ba35746a58d4707da031c03c819d037903f62b680fd026e05e615d82dc82e735642818d3e82b7020c07c8ab6826f03f402281db0ad215942b6805f042a02a405980b7027205cc09d82c502f2055c0ad813682e703f42b4817302f31aec6ae417380be01140ed8215015203f409c80b701661ecc17f82fd05923d0436481c109f619b47c184b3026d056e27e851482af19bc09ac417026904e66708411082504de27a8d5a826b105401840fd8262000a07dc46f14f103e619091a881ef045c0cd81a3034e358a073c46508de29fa06dc0db073e03fc07340db83b601141cf8e0d003a017c06d40ed8a2a253427e40e78726076c76882c9042a409c14e819281b70cc401840cb8f660bf2064c5bf2005031628b81af0a1d030e2938fb30c6503068b28ff0817f1a643e08edd1b8e094c2ed40bb9cae32d4641846118b5022e65384e318e902260ea828b047d01ae3008535048a1792034c1a50342067469b403ba0fa32c200cc3990d8215bc01780190146085a01cc081208100463998070801b0bd456440059c8a18f46f940039a62000c01c8f851af6036c03b80611da20b3c16485d103be0afc0028deb1dee3f843d98d1b1bb2372401d817303aa016c008800d00d233ac03583070062014c6fb83091bf601b4096844d01f23822036c0b3014206b47b8406b81b601dc3e640699a6200e40018f851af601dc06d8ed1059e0b242e880051bd63bdc68d81730f6637247f08dd903aa016c00882bf03be199c3368061008a3d3c76d81391eaa0c1c70485b1011637da006c0bf0019004601d806104a207fc8b783070d9e1b940448f89001b02f467581351b2900161678d31000600e47c28d7b01b6001405d8d1b007605cc0608010800b0b241678ed1000600e4698800d03fe3e146bd829f0ba20014675813505f900160d0828701b601dc02b8035018a1ed40368d950db61b743aa8ee301ee04dc0b98e091a3600146fb8d15079e37ec1f28e028073000c6988d5100b20364034807d018637ac76882cf0592012c05d866b03be0afc128827104f205040358dd91af6382403c8285033e03ec6758035018a08f41768dc900c6409c10a8555053a383c2f280390dba1bfc374806d02360fb41f4837d086a37ec7498e0280733bd4384824102b2175c24e8e031d42477c6fd8df707da00e2061c06900063bdc1674069859e34c468d803b00d2354406c80030186094416482bf035635ec0b980c91bd603043e540c980d2000c06182c9057e06ac6bd8ed104a2354413a826d0aae376411e8dc8818734c468d803b00d2354406c8003018637ac3fe8dc91efe1bfc77180c901ed030e6988d1b007635440618e6d1fb2372405982d5019635ec0b980d91cf63ba2065c0031f060b22061cd1b1a6201a40018dd9018603260b98d7b035603b416440c384ae0304698803b1aa203643e540bb8006012c05d809680d334c46a88d9500060b3c0348d1b00d6382407d814280d3036401d86d0802303dc37b8f3a800734c40b580111b2a01a46a880031a3600ec05f80c8800701a46a88003059e004469880fb028901a6008806900cf019c0c7406980220b2415f82cf000619b43338ed10ba23b6c335804102721f640b480e706ca114c25783310649000e16482bf059e077c0088d951da205ac6988ceb006a030c0ce8069019235440bc85d102d2133c0cb804b017645bc03e818b02d23dec705814b01ce11346fd83eb086a365467580c302b611148ef83c51bee02e41c18283000503260ce80d91dc901a66988ceb006a018400480fc8023004403440bb9a62028c06680cb019237ac6ca8ceb006a02ec0b58ed1059219b4333875d1e46372205dc0cb1b2a34c40648ceb006a02ec0ab8d511f0a35ec06d816d03323b920abc0cb1b2a34c40648ceb006a02ec050819b1a6203641648f831af605b477240fd99d605ac03480fd018636520a0cf8306ea02b42668f7922dd03ee0788ed1008203240a08d9502ae05ac07d81f91de5055e1d08e0d01b20e741cb8df71bf600f407b86f30e961bf41c08e0f1efe37bc6e440fb80be03c4025807d02d605b47798d7b04f20b248f5804106ea033e1988ed480d70364025807d00d6017c779804103f20df48f58307066237dc01e8005083a0cb437d406b88be045c80040119a623b4416782c900d6050470481351aa2036402c80cf1e6a0df415f81df008a05ac02f807d030e00c46bd830700ee00441388dd9011637dc8ef8d151c0637ec21d824b1d3a156a045c077007a001437987070d96055c0ea8dc88023017c022807d00620c1c10385b10c2a33546fb82191bb200f40028dc903aa0042034cceb011634c401a82c9057e0b3c0ef8ed102d601842e8817901ce061c09b84351a3638240348f370db61b743a58ee30e0237dc8ef80531a2a03ec701408b9a6233ac01a8ed102d6354406c808b01ee35ec37986fd0e0e055c7908dc882af078c0ab8dd8811734c401a816b01b203dc37b86e5030e346c05e808a82f33b442e880611a6235ec06d8077006a015c16482bf059e077c0b580f70de605e405e80c51a3637ac02587fd1fc200c46e48dd9060e40b20bccd31006a05ac6bd80db01ee1be43708ed10ba20b24167806d00d2382409b87d880d30e3403480531bed03f66758d311aa2036437a40fb849637ea035d01900d6))) (q (q (ReplayFast.packedGroup 6 0x34b46e280d9034e471c1f580ec83ab017c031839703720bec1d9806105b20c2c14480ad016213ec359822b036e0e04448801f1c2204f41cd82c907ae05841ae866d075e131425985070efe1e043ba87c303aa247c725893283ab046c34b41b980c6017c009802103721ae40ea83b30a8e183410341d5815e027c13a8605056106e61cb806300be07541168e81015e027c15886471eed00d640987ff100619dc34e83ff043e1f043df87630ed6256c220803503710e5e69a8289061608ac1108397044a37ac0568289016213ec448806300c23bdc16c839d073235421cec0ad003e05840b7835c8733018403182d905aa47221cbc0631b910e4e0318f2a844302c40568063003e13ec16381610cda12cc4838dcd044236c21c1c0af013e004c7bb82fb04ea0ac412f8f5487032514393436180ca0184798430b861608fe031806103ea08fa1adc0631b950c2e1ad830b1eee08ba185c2891122018c02f848323220c2c23788ad05ee221a185c30b11450d763f982f70fed0d6e057809f0d66181430682b105fd0d6617984a4865b018c03081f5231d0c2e17b88d0861318147df42ed85e63752144c495051108ae030805f038208aa14ec4970513018402f81cd02910a1e4a28ea2850b1ad432842838cda10c201bc06500c23eac6df84dd006d09e642085b3104d09ce2e283a884b70194030902909ba423212bc4691c55094e36287a884971264241891e848321842fc890c847f01940308483235d08f6247810f02c508be030805f09060522115c1070285087e08d90d284371d446a942179b5603c4004806100be0524083845f08fe1fec46c84c70b021b643534215898e47020efc82f0fde20ac26386a683ab018c02f821e837b134481841bb8be241920dac5210a4506be1158cdc806f01940318037213616146e941ad8a36161c29e41a9821e0f5208dc6770cf2222a08cc2f105e62692086c11b021a3aec15f866d0232043c16784d70862014c01891a31ea9066e0cd81a91976169460e41a98b32163460b419b94d62a8c2c58aa8833334048e78e308237043475d82bf0cda046408782cf03fe046a0c9c66b0cce19b42bf912d032504360c3848f1d76199c12d866b0cda043c7688119005202a4042810d0eba097481c8d6b031717342bf41879d7619b40878f2c82c7017c80a415980a63d5208fc5e30bd20a6c80240879d7619b4087869f021e0b3c0298ed1010e3aec33382bf0cda04640ac80310012047a0acc10f1d7619b47a2411f80623b6c03088a9091e051a08ecab105ea269a08dcf450061046615e8eba81fb18241a484d706c103de2df8343091a1a8435986b51d6103a63318665091a3a9a06dd14b15fa119457740d78f42455a065c04300e1031e5958cbf1282332204cc49b00df2f9470940598e5e3daa00cc0191fce397460a85ad1541006600c8c2324122aba00cc44f1cba167c535401185ee2642007c1db008a003c008807101463ff407e8045001e076c0c38010801f01bc08b800f05063ff407e902a801f032c02c800f0ad245d2007c0cb003201bc02c8003033204ec06d837d03b62334813917905a2383c6f58dfb07de069c21e800b023a026406387051dda367c3a980e88017003c005835880b3032c00c8003033204ec03780db03b6017c02c80d701ee04648bc8e0e82330df40ed85691c8a38cc6d08df51c4e056c21d819b018e0c2471c83e506b103de065800300de045c02281db00be086c10a9027015202cc05b856d0aca04e4162815709fa386206bc06f022e402407e87b280d301fc730815702c501660018045019601a42d982c5020e03fc79c85650ada00640cc813b00de045c06d837d00be062c2aa860f03b6488402c807f02ae059a02cc0d701ee067c02c40f79b1a35b46c38d8508760fb4337835f095a1d3407b8d8880b3016403b80dd0236378c70e8d9d0cde12b471483e906161d643af8eed0de2046406382d10f6637c208dc3ed01da10ec7108de90cde0c24256835b1c6a1d3407bc74f061503b6373811a81af38bc7208e231b1e03dc21d835d01ba1c0a034c1990006409c0378117019600640ed82171f62239c05b80b301520b4480888cd0276036c1be804501ae34ac28884fd093a12bc0348deb01da36346c38d851ac210ec1f68309018e0d62076c05900ee037477486ff0e0a3bb4384875302b203b41f680e90512367a076c2ed1bc503a602c83ed08763d641448d9a81af045c619813b05a20df402f83250062035c070806901da13ec0748e2f023e38da01dc03b20fa185c65540cb8006032c0ed813b119a0bf2065c06f022e032a0b7cd971a3e05bc6bf41a3a2be14420ccc13f0005063e37f8745065d062e07e81e2826f121c2688432825b44847f640e981d210ec21c8e2e81d338b421e8e4080df076c022805f00de04dc098818b059203a415d82150ba247ac059829d12aa04b209bc1db026e23340c7813b05f9063e09b8ed1204d04de03780cb83b6011402f813701fa085405480cb02760b240c9836722dd032e07e80ca82e701f404183d8826f0a74815857502f103f6347817880df01bc0ed83a101fa409c10b80b3016e04dc27f818f0332199c34884fb1dce05cc6ad419d820210ba0ccc18f01fa05e4813418f81fa062e813818782623b4209bc0fd204e3b440ed80fd22f2404446680190276) (ReplayFast.packedGroup 6 0x4d2096c0090259056e004815a833b00240ce4139801204e2086c00902190f3e00488288203002408043c580122ada1d3c009122d0e860048d74873f002467b439d801224fa1ccc00912590e5e004895c81cb00240724393801224f21c1c00922b10e0600484568677002419d43618012338a1aec00919f90d6e0048620865b00248ef430d8012462a185c0091f7108ee004823a8557002415542fb801247aa16fc009232d0b4e004918885870024239429d801245ba144c00911010a1e00482c2850700247e9427b801216c213cc0090dd509d60048eae84bf00243de425b801239da129c0091cf102e600480b880630024018424b80123942120c0091cb108fe76e8796847b22ac44a422f8bf217d4573422b898e130c4eb40ef81de12d2114cf531565089e7fa86591f2d088e0838d98844321bc5cc421f8c1a401a0cad1811739053604a86e3032a0ebc0a64217913a025c00d8e90841b17e42f88ae483bf14b48dc41d5897e24c20b1c4db23c5058626f816103a20b4c3b08171207905860ba86892225016602c8dd082372e5c2cd8b9a821323b429c841e81b31b5c2fa827b0c8102be25f908880b301643c940ad8b461624532409f805644ba043c009026a3c7401840658cde01860048f4a80bf17fc75c4055821e177a01bc6051d09007e004811122f9004e362864a8013004c14e80130012007c24c8e8a80130024009801f058e34cc26e83612396224201ac58710b5007e009829d003e126475b80131a664734448401f80260a7469988911d6e3a2401a84e3003d00d60098d331122019402f85bf0a920dfc8e5401f80261a0c75b89131d121614361829d1a66241c0f7890d1ea61334120830910b62462009c01f00c2017c009858501b200d40b18891105e19dc23486970f821d8c01b81c1028603c4084895b105500de06c80130b0a058c4488035003e20bc23486770d2e1f043b1803701e2043c0ef403781b2004c0b18891006a007c417846900c2017c01b8055028e0df424d403780c2017c0a38009091e209a01ac0d9003e00d40e6847f22f600dc129884104b6213201ac0ad003e20ac44880d90026161400f806500c211bc2618087006a08bc81481b71c79021e04381608027007c428801300be019404f838503a9027e032805f0755004e08d801f015e027c22f822b006a0a2411e84831122475c415882f07fe19dc009906d05620086100860b0a19004e115801f0fde046c00980211076083442682ad1032081c17a85f9059e03c4761420d8b361a5c3e0859d1041075600f8826835317d46ea4163851200d208dc06500be00d408d8163092a0eaa0b1c11b003e058c41d816f8c123d220b1c01f006a036408d85850d92004c010853702c616dc42685f509a61b3435c88470c1a147440c82071ee605847358613017d058e29b84270b89046e02f8065006a046c1d58585112203641be801f00c2061c415846f0986052402a81b7205208fc26e81611d51046e01a8483003e20bc06c8677006a058c1cd832708be224400f822b091e0dec41582870ed21f2434b833f023620ea0b1c45f01b200d41be806500be0e9c247848300ab08ac2c28891003e01543f4882b105e1fbc1bd867707fe1a5c3e0876312b60a1c078803d01e63b4440e882105d623b429c830d0a4609e441d41618cf2207208dc59b109a1b1c82340d9803e2142058c6b50609021e16f832c80c719b47d14035a2f6007e00f88e900c600d400f81cd042e235a031c035003e018402f889100c610d44a2849b1aee235c3e084c307fe1d8c800842080c7007c8ec8035003e0024043889111ba394c3e3879b0f821d8c33c88d7098602c421083fd0cb6018c26e8eaa80c70024032806300c2117434688df0416165c89986bb1b9902c646b80f11b5606dc86984dd06c20b22056c479035100d600f8009006a021e68b8882806b0bdc043401f9a2e058c08d848308be08f41448891003e22b443f88b11ca61f043b1895b01e2138c106401f815a007c11581610236120c1448891016213ec06c84e30069036617b888a806b046c106813d01b21ad4182811b0906117c11e822b051222441be806300be373467781d504523bdc0b78034841b046c0b1845f01b212ec144889100c2017c731814282c7046c24182890496228c44880b1015a13ec38b411b851208f408d838100ca018481480d9016202b466c411b81b20a2405880ad023608fc27d8e11099a241a08dc16301e2017c0308149036e08f406c82891122046c480820d123e256c3b1877f0e161334499420d847a046c48088a302c603c402f8061029206dc06c84bb05122244032902909ba141c3bf876308420ff4670896304160d6a08dc16301e2017c0308149036e08f406c84bb05122244032811b2052137428387810f86394c7de88868237046c0db806500c6018402f8dfd1b9633b46a982291d520b5421e888a83ab017c1c98cea81b308f406c41b985060b320d3c1131f5a19b421640ed8d8e097a06cc28906160e0469a839701b208a4031805f0446089c6e5813d0705036602f8063072e06e417d83b3051208ac1858d350442004c01080d9040e152404f80970419036602f8063072e06e417d83b300c20b641858289015a02c427d822b1a6a0884363838111220df403282010b8a15540ea91c90fd64644112813d1a8a)) (q (ReplayFast.packedGroup 6 0x22722c5c46f0b1647e22d8c5890b46450c2d2c46f14e91666017801b040d162e2cb8a7287df0fbc54a4187830e160636388e30ae915e686a8c848aeb3dcc768830123ee15be09782d887df165c65140ad9d5a02b475683ef14c507ae0f585e68adb1a3c2b445038a0629322b4c2bb1ee647dc16d4565814244aa2add0830fc1155e1a0809307b114f68ad8c3e8a7729b42348a708a6330946c1434b89ae102c1258101069610ca291c5310a4514e627d81b3096d148e334852f020210b2290c97b0b46271a288c4e315fd01361eb804d07b9143e5fc846517d5140e2d08a5489eb12fc2618bbc89931b14257c6050c9512361e7843088830bc45ed4187a3d211040c34039807202e210ac0e102cd061e34a8019091a061c2d1859b15322a1c10a8a79092f043c8194215830e11a433b84c50b46166c34d82150f8214ec1758a5a891b061c2d1859b1166263223cc4e31bc911ce19883d688af1b24180445381e23b420c3c18708831a5400c84118d9207343d443ed8d1e0b6a1cec4c7097e27f20c3c8b3030d08a6271822886bb04d41ae42299faa114c3c2418787da08a42088187163e3dcc0fc801d12c2483c3478695003216140868441073a31341b3852f08de47442bc418784520c0c2088bd505e6131476880f1209e3eec22f81871899104618184c50b52104452a82f3209647a45404455824200c2229c63921ed111626b833d1a85110626e84e1011642ec649441389c611a42844229821a08a41f684130b523b440788a2f14e6295417885f71f75104e626846f1f863b443e080f10ec63f9483a8fff192508a61f6801d05763dcc4b08ed1241e0c0c0fc868f0a5a08a40ab84410b5229545408413151911065ea8c750826324a21ed233098e281a21cc2bb1da2097c16344118b5217bc54f43ed994e16a454a4303942a16a44c3422b989a16a4539422981ca433a110c4110705071e115822913a1065e4ed82f515c506568c380af821a071c057819705ee117c1108194832f071c17b8196845308ac2628be8832f02bc0cb81c704523f0c3e487830f821dd43b186c7172e2e3c263822f158e181c6888b951d722e4c7638d2702da0742117c2f5219108a617b89bc8213100408441c7815e065c5a3810d0ce626a459886c7167e131c1178bff038e33342fc8228845f26a459f84c70ce62cc4363822f199a17e46818ab2845f117c110c1cd03ab1b142698516832f04340cb41c7968a3f0c3df8e5b0f822d0c1f692150352183c8358ab2832f065c17b80af032e19e45cb81c10d8e41145638a4d21522e6426d886e832f065c0578b4716622cfc5a78b451f86130c3e081a91566070482241a985e243220cbc0af032e19e417b81c709aa1b1c5cb9045158e29348548220832f071c26a80af0d8e2d1c3399045156628ec854886f169505d65fa84e109d22fda0a6c1e31f1502be08680ae82371b246b240afa30e006408d8175015e05340d48441015e046c0ba814d0352119417b845f17fe2d0426481968353117c5c7918108ca13245c88197a34a13ac7be84551f0a0c6c22d414d829a10e4220869d0f820bdc5a681a9135105365cb8b8f173626f42fa84c720b5046e00c80af099e046c22f81c1020e065c020814a8237046c05781750872053417b8b4c829b11042fa905b09860bdc5a281c70d920c0c02f8b4a823705d40578b97171e2e6c08d81d5166219fc2fa8fa7098605345ca417582ea08bc5ce82f313c108be0ba843d02ea08bc05782f70d5e1ab45cb8b8f173626f422b82f50d3a2b1c3e087c70c1a1fb419387dd173208f630980d882eb05d45ce82f115d2088e0e0822282eb00640578175047a0bdc239423d887208f4220c2f7167d08f634e87c10f160bc435786ad0fda0c9c17b8ab3012a223411e8b4a82eb2e5c5c7817503ab117c23291811722070c275851082eb2e6c35786ad0d3a1f043c587ed064e1f745cc9145047a2b1a0a6c1c70d920c0c02f8b98815f461c00c8175015e075422082f7015e05d4229814c88832e5c5cd85f520d105360ea814d0cf20bdc5cb9229173505d60578175087b046c4ec82f313bd05d6057817508ae0bcc4e890630f0e275a0bac0af045e0bdc057822f0cf21a5c3e08763171e26f45c981d101e205d416483750b9a3602117cb3105e626a2057c019015e461a0b4c60f046a3b82057c44502d202ba0a6cb4d168e10f422040af88f219e434b814d05ee2e3c5cd80af172505363e087750ec62fac60184bf0802074420f905b01e20c9c0a6822e88f32d345a3843d211105a622f81c1020e36f40a581451e9e05a444d44739fb62ffa222c445230d113e0f780f1059d111678487c1088a113c22982f708af1e1c8c044538f0e2ffa227c44f05ee1dd43b186af0d5a2e3c5cd8b930fda10040e8832701e2136c0a68ac7228a2e642ff8f91172a13843a1414d89b60532227c7750ec61abc3568b3f16622d0c3f682f10802074426d8327156603c40a64445972e10e617b8b4683ab075421c89d0888317d482d443d967e12fc5a1422f845e47f460a4439898e13045f3441d8c4e18a405c4417898a3c52209c1551f350fbe2cb8c1087db2d1425e8b4287d717e47cb43e98f121e5489c43e7821e3fa21eac10f1da1073e4ea80308237046c5ce4039839e145a004c009007101a6004806882af00240ab41358012) (ReplayFast.packedGroup 6 0x117c36d8f96828b12ec3048144885f0d0c2178ea70a52040236dc19701fa161430a86db040222223a7ca870b4631d2252c40509d212923a6c68d1e191d2e62685a314f11c9e07e86150e4d1cfe00e85850e951c9e39f8197024209042d4859b152a2a7c1158a4308de1c9a120c73f032e1c5c33c80fb04823e5a07dc6f701f611bc2d18c4c8def1bdc6534241832e03f40908585163e1d341b682410326338479e91bc8e9b065c38b8745194e08ac58f80fd024200742c28e5718ea394c3e0876312b603c416782c903fe1d2e0c9836705391d160cb85a30be22aaa390c7210b1e16a44c44709881e1c223a0d20514291cfe0cb80fd0e7e1c1430a859b08791cfe382858f0e671ccc26184c714111cce62084c513d51c9e33c922c8e4326342cb8a188dfb048437e8a488e2f04845c085a3149112862d4859b094208aa384c483216d1c1e0cb920e8e0b1c144f784c518891c1626184c714191c0e33b867916b91c0633b867916c51bf62cb8b848def168c54c46f38296037c0a446e582422d5c2cd8b528af342542bc463988de11a461641978dca065a120c1930482175e0fc82c681ab072415780d48a7b42cc29e45b19216138483b458b8cd60af415f852184f63eba264c66b1e01065e8cd85850de613240cb450d94220bd458e443187e243aa0a2c145086113ee27d899f05e62b4a27dc2f505e227220cbc1970de603f42c286c70c0a13ec86544d996ea11bc5aa43f5962617cc65242cb809618e20cbc1970de603f400e858507de180c16543ef8b621a542c583ee8597143410281fd0bae0b2a1e6c3cd05910fbe8a183ee832f1bcc363867301fa161430290470c963ca4157860f07ea227425d84cd032e222419f8ef707b1065e26c86f7032d136626c82f70a420bd437e46f78dee413a378c61501f9049e0938ce082230b1c16781110539007e00f82cc8d77007c14e82c889b3136417886ba8b5b1bc45a884c513550ade15b8abd0be22b0215bc5f30bf22dfa0cbc1210d2a065c26c82b70be616b47cb85a320a11bfe86690e28dfb288c2d18ad08def19e4090869b0f7e0bdc72d8fa50b46478490a8bbe8de703f436381530c4a00742d046d182160a7235dc1211472168c59b45ad96e611bc8274595a27e2bc42f98c4a8a171a3448e443da46610f461f4503890e34921bdc6f306f629c226cc121157a168c510448d867a432c69286ba856f048439f8b52832f04845bf85a3148d03f637b850b23361bdc2ca85850992048437b8595056e140c07e81970cea165c0e38a2512fa136452f82f50da1065e0e38b49091a065c6048bed0cf211bc7cb42b78dee16548cd82b68b2b00742c280ad04023d8490c91150cd614a47e3805101fe00c207ec4d70c0a16141a480fd222a05160828144856f0adc37b858509910ade2ca85ad0dee0adc518842d85ea262215bc42d0cf21bdc15b45d7805a0bea216c5950b5a1bdc21644d98dee299c2cb8c18856f16542d685d7154a28c415b8988885b0484522440d89863e5a0d3c60f2429044e26c81132346069c216840d04b508361068ae10be6304a019c0331caa33e21c4cceb071237ea214c10108511bde28186f7040a07f4292801d0b0a1b7417d46f782421bdc28146fb8c123ae237ccac305e22cea37bc585222e007416382cf00a234540c946f58dea307c2f98ae68deb17bc2fb8ae48de7131c26189848de3131c85e415f826a057c7c646eb85ee2962374c2f305e225da238c46b08e230a2372c585181d168636386e505fd140e0908695015e16b42d0850305ee290a373c19306e20a72372c301037e09d2371c13d06011b8606f8c328dbb0ce491e408f811e0f7235cc6b90b2e314a36dc53b0b2e163c34446c181d60b7229dc6c10a7508a626282288db3092c21546d18be63e5a365c60b1f211b062f785f716491aee75083a28d7329d42c78a788cb3165c59345a58cb203ec2c785a5152d03ee07d8a988cb316a42cb8cad08de314a327c1fd040a092c8f345df803a16142a788790a52177a050c0b301420ac20c3c6b90b52165c62984c31959048609086590a16061c19f86590242142c0c385850c9e222235cc69f0b1e1a8654b84c314e91a7e54c84c314f11a267278a348c9f16140c3923d0a52193a29dccc30be62c9a285c53b0d2a142c5348597183514ee2d685a70b2a2a9a073c0e70a7519660c38525003a1614304923d1b860ce43164655820210c2246cc190be62b8a0a2c585236600742a586690cc61232090c427030e04840a2454da0222392165c01d0b0a1952090c603003a1614165820503fa04846a4833505f50b2e2c2854d0596048232ac27b0616152a328c34321e906761a1848f0339049609282d88243007461981210615193e00e862c8c8f2e7c2348ba28c7b429c4f34639812e3bdc327462187e20f620cec585236600742a586690a560672303c10d093513ee793864a87970f2c86183d8828b00740c384fb06720d3414391e90d2a180c303849b0c420514090825a828b180c00e82870c42051407f825a8c4300742c2854d0506198c3104145828e3f140a2462d83fa0f1227dc1870b0a180c2a586630cd6007427d830b0c43048416e44fb830e1614102855287770eec27d4607803a16148d9834901fa152c2efc52b0201175e2d68595152d132636284c90c0a3c9c32a45d18aca))))) (q (q (q (ReplayFast.packedGroup 6 0x171c100831105fe0a7c32087af08161e144e988f913a111b62f78e8b03de3a242c286c31c1211b42338c2b0c2200d43d690590df6309222ec68308ba2fc483f8bfd1c291176704846d08ce30ba0dacc6d09d223aa07acb8105ee2f52079c45d01ea03cc31081b481eb0434079862118b2320423080f48c43043475b87870c4232c463f846118ad18863b385bf1d6e043431085f50ed23292310c45f1d1607bc3b385bf160a1b0c3108cab006a3292310c45f021a0d3c75a866705923a2c0f787670b7e16145828eb70d861da449582ff02763bdc0be8e99064e18841d247699896118463940f381e61da40dad1e90f3103ce3b480f3190103d62088cb281e704343b48c5907fe2874263896f12da0df43be83470f2e2cb417a87a101e203d407982c91da20acc5c586851fea1edc0da861519891e860868c59098e3b0a3bec769209a1e843be8a1c8f4303c4768879997c21e5617b8b8a8efb043462c83ff17c21dae26382f31d851da63b38499160a16fc3c386c31d9e1e648138dcb021a0d3c36186a50cce0b247678eb7060206dc0978d5305aa05f45b08b7709120ae222ec10d08ba157462c905f0f0e32ca2aec10d1d6e1e1c231c46317f62fbc2308c0a88c71574837846318d5157682b8c4288bb1da46108cc908ba1dac2ae8e128ed716143b4876b143a31643cb84c719920f3459682f5201a0a8c556445d8ed21dac4b8845d0efa0b2415f82828efb25c423fc0ff050511763b4876b143a31642638795199225c412985850f2e2ab42e5852508ba0b3c5f0820105e64434596445d8d1a11fc6598971021604cc337829d17c20dc4179877d08b91e5e1e690e88f2b1da43c9c78709351dae3b480c70b9a38323b4c75d1c111d7e09d902e85cb0ffc1728ec28ebb000c362c6c30dc515762d58aac886f30ec26089ee8867147c30d90c5086e15721fbc4d10866202c36291ed018203141fb475b930612fc4bf439d873a30d426089e88eb3357c40484c112511d5650484c1190d1d4e4c284c115151d4639082868e9f3b2c1c9830c8e9707bc2a04741956a130c55d44a1936213045b343cd9fde40e41008d09058e042c3a0434f8942130c2638a0a869b03ec83441098ec6042213fc1071fdd085e040807d04fd072e269847f0c0a072a0eacf83079906ee34b87c10a3a373c0dd41cb83aa36dc74781cb042e3a320e1c47f038505162d98144866709c41ec428f8cd60afc15e855106720d3401842898666421c25f8c8483a7170c8ab8f93051e074a0dcd1a303720d3c1444745990a130450341c383860752287c0411f020a02238c4710a1d0d1e10090391a120b1c19a834705390d2e2be8ed7069645fa3a1c3f107491d0619c829c85071b7412d82828aa718246da85528e7f27d42608c5c8e6316f44444727953e17d45554723853a0b1a127c27f049e0a02317c20b0c5d0b7e6b782df1089102e2f9922a833719b420540af8d2a02ba056c0ad03351bf633d86fc83af17bc0eb42838dba0a0a285c5b30a1506b62fa81ac81d316fc0744721899a3de236ec5290db91c1e25e8742849b39b4126470189ae48ba37ec59f11711bde2668da883af165c0eb42d385a60442244c4890bea17bc5bf463d8c7a11bc23489e2801b1bdc179800c8def26fc17889948dd31ba417a82f113951bc617989908dd32b5417989a089931a3433584c905391b6e784823d0f8d19660cb84748b4b19645ab452f96f2130c5ab44c986e2160a250cc43098a27b223ec4bd098a27f2181d0c70605102e15e810113aa0a721a2cba1097a2e8a199d087187d0c0e8738c428483184c42c4197868a0ccc080824b08f903f621584330816040207dc24101f6161401040fb848203ec0cb80fd09420c0c17a84c90e411286378824088ef1ba44bd82f514450c0e23b858f0b5228c2120c1970d2a482c07e81210606128412085a301f6065c3a082f314b51286181819701f603f40908bd505e6090450a430381f6065c07e8121048216a42cd8303085f0bcc52a440d940e0bd458942d785ae271c17a8ad085af0bc4179899c84572bc417a89e88413044c4e682f11345044e17982f515ad03ee09080fb0b1e16a40898a4501fa185408980fb0b52166c0908a42830f184c7cf41138226125c07e4113822603ec0cb878709421e1c08980fb0b36065c0c3822b0b52166c2618a94833b14bc1b38331082a397a0c3c1130cf203ec2d4859b245a2a7a089c0fd0c2a044a0a2c50b0e464462089c0fd02260674247810f0d6e3fca089c0fb0b52065c07e858f02261c0433c8186822717bc30a8aa481f7065c07d8717032e03ec07e86150df903ee08981450cf21c040cb80fd0b0a1a5437b920b081a17b43558b1f0e8a44c404a8c4d01f6394c3df8fb70e620ff432f83ff0e9e120c1b68ce1216e045c26e82d70a1208248a3440d8cf244c437b80fb081a1d2a120c1070b0a3c040e082cf03261cfc1b68045009646c2089c1450cf203f400e86db022618543808197030d044e2478112830f061c2d28f96828b1c0407e8145085e125c120442f8e0e051638081450e4e1b6c0cb87210e0210bc26287850f8219e42d2869a8e03104407e465985ee2eaa264c585067e132491e45df92d2170c4a944778cb228d2217ca990b2e32b20a2c19701fa0d0c2ef81fd040a007412581450242161421784770e02) (q (ReplayFast.packedGroup 6 0x17ec82283050c8a298411240d1838e1b1c7b781c9037e4894068804f01fe0bfc2fd82ad0c8a089404081dd1b5e09e417d83c71fb9071e2fd820d058e0b3c745866b057a04f40e390450c8a29842f2420d8d8e17ec7b781c9037e086c09e86a50cc61dc4106421b8bf63b4416492270cd608361ad85e51fc2242204ccdaf044900860108003041a086c81080190d9a026210dc021065a083601082cf0d8a3a2a0d7c7f10bc9052e0ba8e108237034c8db4021835e083408d9225000606fc068804f01fe052c01081fd1e160c540b28fdd034b0a6c123414b823606bc10680190ed1046e13a81af041a000c379814b02362f940d280191c25052e13a86f3035e0834001814b034b4394141414b9fc2052c02786f3034a1df479c8207005e14d410d85ff233e1fc411241a59fc2013c30081f9054e0694146c22509ee1fc42998e9a834b013c3008225058a08740d285710e9e0e140ca4275835e083400182418d9a126a112c5e50bce020c030421b8d1e43b2019c033032908366948e88839b17dc66641af835e073491285cd040a08040fe800321ca172c0df82fb01a20b1466a816523ba0c842b141cd835e073436182fe839b000c0698fe1041a07342e6420d840208320e6c0d3037e073409e86830f6e171c106cf6923b9073676882c90f6619ac0e68f6923ba17ac90f85c6839b18041008e830bca171c04186270555071e3618304835f0bf40018fe1035e24ac2e685cb02ca07f4100815b0ef906be4958456834b14b4300821d04be0c842f440f3a47e05da002c00519ce334c1128dac800b37040d78da68007001400180ad80e21b1c0cc4003800600140d28f73058e199c27680f300df0b1c15e80cb02163dcc91382fb0cd61ec433384ed00de02b40c9836f0b4103ce82280f30ef906960028003034a032e36382c90cce13b406541a58006001436380ff034a06fc0e6813d025e3a245f282ff201e0b6491381c7050602b472141c78d8e0bfc16c922704ea189425741a59ede0012001c0050d8e000c0a3c19900e1000e00181470f0e09020a3c005000603ce213849a81a33b440a340cb9da21e1c180849b037e051a063c04f1d2a19bc1e78529040d01b62a487ac800700143638003059e1b8c7454003800a1b1c00182fe80171bac52340038f0e000c1a7855d000a16ec2da82ad00163d543748159003624ac1bc81b70b562fec605820d0571002e00282ad0f0e000c1a7855d0b7616d436380f1009e081c3d6802f06f2002c5fd8bef18160834172400b8d8e1b8c1bf4003800a1b1c00182ff08be3ad433382c9009e1b1c76787a903de16ec2da8585053e0ab40368ef7040e1eb46d7812f244e1684017818506f20dfc065800b05220f641f982d51a9a34146aa8d3b1a9e1b5405e8cca8017117c1bf83e31a1a351466b8dc5051a02f421d81a50015000e0f780050b7616d436380031d9e3ad43d486670592013c471877d040e1eb4097802f06f20bfc2c2829f06fe086c0654003818e000a065cab3168e016459840c7800a1b1c3714005818e001408d8f4f01a2032c1674005818e04fc0e38463093603cc038813f1e9e3cd43d080a3014a3324318800481e7031c03880c7027e173402081990a8e15244b540c78f26071c3de80f30f0e118c18e8f73058e0b3c3be866b057a03c40858085065a01bc3da80c71a2a153a196c5530b990c7607987bd0f26071c1a7832d08da1df40df8147058a013c07f856b03fa15cc1c2831d19f6458c91e457393ba307c5fd8a6715ca1bd45a58c2105ea1a14789431d8a4a0e1418e85770ae648f41898e9b18dd15ae3c987bd08da1df419680f3038e031c3b4446d865a071c23180f30f2615ac23680fb1c8511b6664846d184115ae76880ff01e2071c07982bb12c20cb43c984630f7a1a3c2b581fd1d8a0c741fe838513ba2fbc37a876b173115ae0638e12865b1e4c07987bd0b9a172c196877d037e15ac0a3d1bb028d15ae3c980f30b9a172c2a4820503fa16140e3834f01e215ac1bf8bfb17de0964610432da0160cb417e40f3838e1a5407947bd8f26071c3db8787079a173406380988f6f3a2c74486830402171a3dac66702ee064c10c822d155a262c53b8a47150a03ec33c91c488af115c24d47938eba1e4a3d6d14f06a1129617984a48ad70b1407f856a8f531ecc17f47a181f61a547a7811b01311e5e7a78fc505f901be0e6813d00dd1df603682fc865b172c2a4832c8ed3073404c475f84da43f2038c2cf008604ec038871581a20bf22a9c2c7057a0b3c7b9810b0aa60f3419c808505f515ae2b5831d863a3a6c689406d829201b438a432d9dee07f40ad83d8862b0cb418a81fd06a104fe361813f03333f1481740d781ae3742019c033033101460288053059d04fe745813f059d1bee86e83d88c4331dc2748c9487130e2470645ab9bf6368c675446d95ba18ac2e5846d1c8d00160028e42836b44ec0da45918cd60c92240c101059111b62d585911551071e3c381c688bb131c25f8a04870f0acc24041c7838e0c4624d824197ca38220e3c6c30eba3ad47448e8b0d06199c2c281ef0c560b243af831120fa38546798c0d0bde0e1c0e38c0913ae00d41208c070f0a080417a8ade870f0e341c38df922c63802188c6c30eba3a2c75a8667059203c4341862b1d121614338845d0bde11b40e38ff91c2a) (ReplayFast.packedGroup 6 0x4f42fc846f15ed06ae323846508de2ec20d2c6750cf213620cccca70bee2c4a0cac995097e26620c8cbcf09862eaa0c5d137191612fc6224177a3e61394284414d8c3e14b48554149850a0f5a0a3c6050e01002e0058b2f0bea2c8a09ec5f90bea2c62091c1150db1046e2968fb31fb217a201dc119098600ea08cd07b18a103ce336859081b3161c06c40d38a66034666a8040818f0c6c1b186328173117461e84c113e102c62ff8f6d034a178a057c24b0cb101c6051809680df0a7466a866b00820a72036c721099a1b7c0184067903e24144a48461124501467f0828c808f091c0d740438ade0bf2020c3c11ed900ce1b283a880532fcc259400b8bee17e466040038006002c02081c1028e041c406400b8006002c3cb8003028e1acc167892502761c54023400b8006002c0a386b30f2e01041678281008639fa005c0031de6002c0228199021a1acc35a87ad07c1002e0388003800622cc00540038006088c005401b822207e40ff86ba8007002c8cd80031d6e002c0e082fd010a002c01482d3005a0a0c042800b00520b4c00d800300660b3c16487b30a8e172c2648143052e112c0334033820e002a014c00b1e0200a4042800b000607040838dbd01e6050c182880d08921ad40258191053a048c1df8ce4805300a48cd800a8053002c7808029000600cc75b819480670b140ac87b30cce19ac019824100063adc00185cd017100ce00580330b9a171c84f8f69038a24aa019c177006500a66de800b8f0e000c75b800a802b09f40e3400b801647a4001400b80161b1c00a82fe8033046469789ce802b002c01482ad010a00541e98051059e0b2477b801880a3005400582ad0c0a1b1c014810d21be014402783d307b201b40dc405180160ab486f801500520f4c04282c7003301441ec401580160ab4042802900060dcc2d0400b80520434005806f002a0f4c05882cf059207bc335805107b2012c14e87210b96409c91e83b300323d540578ec10c1a05342f482908163172c06390270766013c1e9806f01620c4c3e281fd05f502c602783d9016208044258086816302c405740c78b960f4c03782c70cd6014491e810b032a02c60688275027a02c200ac00b00de00a40018371002a0b3c164866d0cd60afc15e8051053a096c0ff804b0b9a06541b8837307b203442268447028606fc0d581c907b610741268ee080df020403e80852092034a00ac0030052002c0868015009e0b1410687c5058a013c1b8825f0b9a3ce410383b303c202bc22180d0802b000c1b8806e801700a40868003002a002c16782c90f663bdc33582bf00a20f6418d83d304b617340ca80b9a2d202e4068400b821a00a400a80c707a6002c77b804f02360f6200ac01500fa020c04283d920721f1208dc3130f8a0ddc10090fe8017172c1e982c7045a19b433582bf00a21bdc14189fb0216006405783d904ea03440a6826f0d6a04f47b6821b001619cc34e814b0f821f1c7d380ad0dae36ea063c029021a000c346837100de3bdc02782c5018e07e410081c71eae1fd2063c2c5009e3bdc34680c7199e1eb41c9838307b2110c20784511d4205242ff811a80df1b44163402980de1b1c17f810d0052062c03786c70c0a000c15482af044a3bdc180822107320e9c1ec85490b91031e162825301fe031a112c003059e0b1c3368667044a0c02037c10d0052062c2e5827905920afc141806e852327ec10d800b0ce6052c7348fa7085e261a13cc10d0052062c2e5847f021a00a40c5806e84372abc53d8a9b15462b74195406f8b9601ba014c0150052021491390390b9a0d44019418b80061a340c586c70c0a0c2475c829105920b1c02787a904f200ac0f0821b0afe19147a042918d8e000c346866d0cd63dbc11281bf04420b3c3d48efb0b05062e001868d05220aac164804f04f207f40f081db03150aae14880030cd60afc0c985cd079a08142a4825b23561c841dc82ab0006422c17e84f904410aae0c985cd0a9218243d98ef704360f847b486b503920c02148c2c7065a064a13cc2c501ca03fc1c1427587ae0f64359860d0df63bf2069c0850c1a1d5a05cc3f9052e000c226814301a606fc15880b9043a18c2116c2c7045a0af478b4241a1fe16641bb4225827a04bc22c422184420b2433686671e210886097813d08b5086e34683930b0501460288d1483730c4c3ef83770c9643fa068c1b901a20e441c58cf4838f14b40e3420d83fa14940e3ce6f044200c20dcc0d1029b38941c68d00829717c42f78aa0827f0cec0dc40af815e29aa001c003020e04fc00182cf1e9e1c9209fc003097204fc0018fdb0c0d04fe00180f38382252a068ce2119fe0e3c7214003821a000a065c61f036205348b040ad931a2a441da8a5a813b402417f40879dee3bf2037c3890329008614e8480800700840568021000601bc038813f0332011479a86b50d9202742b2849b17ca390c00c81fd05f600b4043814b1c8206d42d38c2680df008409f80030b9a17f403782cf1b6a04ec38a8e7c80df008409f81990d920c42010c021000603440658f7300de03cc60782410ef9032e01080d1019603fc08580030bf608340e481bf11c6071c1ad802721ca081a106cf6f0041071e1128081050636ba068c003004203447b982c7059e0afc15e810b244e0bec0e381c9037e0d6c47841c78d8e))) (q (q (ReplayFast.packedGroup 6 0x17fc78487bf1cb61f1c3cd87c10eea14dc14c83870d2a48541c5860f080a3e1c91083af03c63f348b482e913810e1e4d782f713850a662ff8299242a183c2f183af079e3f3430b82e913990a6650189af13060e9c4ff42318d9a26c417b89c483d73c243e0878b0786133436f872103360a740f586690a3236a478c853e83d721f41ed82450269066e0498341111900360a680030d9a04242ff8f090f7e396c3e08775010a07ac00682f505e608c40cd852d159a0434221419b9e1204240f586cd00060534042800d05ea0bcc11886ad0f7e396c3e3879b0f821dd43c582991b26066a14ccab9161e28ac1d38b0a84631b34567400d8d5a17fc78487bf1cb61f043ba878b0462003429682990716110c32d84051eb614fc4c081f3132d0a6678487c70dae280c4cc89830546190a006c6ad0f7e396c3e087750ec61e2c1dd92150c1e23c40cd85190cd614d429f81ef059a03c40808fe50019066e90a860f11e217fc34a838b08860ff47ad819b0d2508c64cd82f1138907ae0a686cd02121ab478487c10f1607ac17a82f3159e364c1ed8cdb081e183c2098aca83d71b341e18f090f821e2c0f58d9307b6336c207860f082627e44cb91ad130107ae4cd8985141a10bc8d6860f0fa1053600186cd02123c243df8e5b0f8e1e6c3638291203607ac835860f04620bcc14c921514a60b140a68bca85330e3459942318ce60f3c28d855f053248541c389ae83d704242ff86c71ec6000c80d830905221b343568f090f921e0c3df8e5b0f821dd43b1878b03d60bd41f4843b0462364c221c38b08020032118caef1e820a7c118443b9e121b3414881090bfe1b1c7b186ad0006406c0f582f505530bcc56641eb8f7e396c3e087750f160eec21792150c1e2424154843b0ff20ebc0f5443b8cb6100429f899503e625fa217c99b130a3ccc50443bb9332260c79989fe871748541c587f882131b34001810907760fdc17b923087ef128426283f687770eec1f8c5ad05ee48ea1ddc3c30bfe10247ad833d099647c40d983ba8213042436690690bea10bc1f8843b05ee10de78487c10eea1d8c0868673178a27345d583f389c210da1f8d0690bea3c243e087750ec619cc1f88b6f13722de41f984e116ae10de869911302da3f92217d0690bea10dc21d90690bea0bdc78487c10f1610bc1ed8cdb081e183c2098bb888770bdc5e744379e121f043c58b79085e0f6c66d840f0c1e104c5b1442f878619a428c866b0dee1f7416683270e9510b63a984c521ad10a621484bd09822832214cc8b098a280a205c40b097a13044cd440b960e13144cc43fb963213144d143f985ee296a1fbc4bd135d0fce26b8f090f7e396c3e0877516de22844dc8b79242a183c478806b08522d8c8ea8b3a87e33c243e090c920d217d456141098d9a3c243e086c70612000c25d90c920d2406c08482ad1e810e36528814d17810e1e4ff814d1305042678487c10ec61dd43e4878305220c2426b83e90f160424513838d15e5042678487c90f061f043ba87630ce60fc47a0829f046211bc7f28ec71a4e04240b689928463100478487c70e3e1f043398b15145a146c10587b9070e08c21f8c2f715990fa64c88abb156a2ae423783e39fca3b1c0b68d2687b7336c7eb860f22e50f4e2168390879f26d417b89c8878f187c460436b8c4a0dac857438f890e0e3a1dcc9eb05e62e9a1dac12120d10ece7d4869c875307cc135430d8a5a0c321d3c61702990e8e0f19220858b26c41798b3482bf043453c414d8b1a36e2053c017014d030e2fe80c281ef16dc0a640418a660102074c0e901ed01a63368068817f17cc05f40358bea00d20acc2c502b1029e053815e818702dc061414180fe05021cdcedd0bb508b61168f1487330e642cd916c873328bc2d48b20872328bc2c48a30871f348c1fb438d9e6636ca095c12b05b90e2e30791da8423075c27d41af842206ba077c23523b902d61e18cdb099a18cc1fd80b501dd0e261cd849a803f19ac294852b003d0e1651f82f714a10e0e3048003067e2492009c5fb0c3e16dc00941bf848a337a0a5c14b0e4d06e6005813d03720e0c23781be8707002c09e81b908de2bc21bfd0e504b61ca21bcc59f143d022638e8088821703fc085803086ef17dc133c2a304cd0dce1f48dd086e32f445d6846117750dbe8a48ca086c729ec627859f18b5069682d81a51e29047608e82f10de10d6e1058bc086a329745f1859f17ad0cee2d9921a865b2f3c1798a0c86572ec417989f4863b17dc2fa8a2e863719a41cf8550862f07cc74b43159446294c52c840b12f508fe3a4823f0fa90abe1578b58862742b462742af855e2d92188d01d0e510c161f883a28603429462142d583fa0aaa15fc75b0982131c53742af88c22dea073c0e715362a242308a7a85570c2c2904099999e026214bc2a31b8d0a462668308851b161478580fa850b11f43a24199943a1314659413d827a0662140d04d0be2418213ccc59098e287213ac135077e3e340c48d0a84df161474b424d986230f48ea8c4684831e34369412398fa31542308cae822b0d6c2f240d180c203440184105820a04540188317024508b632b8e96844b449c812422187f618ca10dccb90bee2c72106c437098e12fc5014195832a131c2608aec83931d0c1eb41c5894639242008c28837f17dc62641b98bea) (ReplayFast.packedGroup 6 0x3e7c1808f030fc21f8c3f387630ede1e0c4ad843f0a0e00f43d58355031d007e0018a4b05e2466c5c685f70546113400f817f1706167c41c912300b22e1c3d78b8b0a5a1cac43e823515d505fe5258b8d0546229c3048615067e0c6c5c3817f037a2e2a00fc8a703de11445c1801f0c1241c2228c1f31495113630786130c2e2e2c81a8b868897121c462438b8f821efc3ba8e5b071506be80881af0a99013633684090099017602b805d19d10a1e00e891111ee256414382588893053c4ba42879012131c3ac88f6809f3b4402781fd050e0b0a1e9c20501fe0c2c0fe844907a62bd2224c3e905b1111e0a1905d0a95110e049824e850f14a409541439ece050a095c691050e04ac018443b8c1614ac0fd8550886f11a48584431899a087a196cd271d7e07420f1c6c10cdd06f629381e28023134c24381bd0022031419684fc885f185474f8609067e10c4742411f881e047a20ec4cd078648da08fc527023d104e19387068807183c01d83fb8a4e336a1f9c5f70b26185c1f943f78bee0fce809912287df138c282851321090fae30b86ec87d3076c2a643db8d1217dc2f78a328183125406043d3a33e01421e7c33107b10ef647191f687773c3c16c43b99d2e1b4c32d851b0eca31540918420874f263c1798a5c86f30de44c741c99de607221d1ccb50986316a1cacc59098632ca1c8ca9b098629ea1c7cd6f108a0c9c1d7911c871b0e3453884bf15150e3625e914c870f1d7476642b99f320ae2160c2c115de131c4cd43378d7e170435143338a323b82196c5ff014a0ef444e40918bfe0f0c0488d0a818f17fc06383c106490cae33e8f2e8653186c79743178c263cba18ac5f505b50c160e087188603156c7cf42df8c2e405a16dc6810c2e0b6a08fc3c3023d0b6e2718f2e858b124476641b389ae0f5a004cfd719b621f48f88565036600220f1c5ff1fae0f0c0f1416d82da3c7a160c4c31b490ade26284bd08d227ca09cc12919c204e410981f485332234760887c83d7107477041158bf60452010c1f903d60082117c331044301041e0833283e31a3c14382db05ba084c22a41cf860a3d1a081c10305bd04062048721058204040e741eb89ae010419b83c104e20f7a065c52d0195078e11085e283ab0f04018408d9a3a023467641d38c720c020ddc00d034f14dc0a6417787820cc4299912482e3160c1ca857a82a72f641788b24829b041c0e08dbd0e3236647aa41378bfe0ef42d740c786ce031a093c5f9062d04260aa8ec680bf1b1c02f40bf874645a2006c537001a166c2d180bf07f21c5a05fc00d01f61b3400185a30b12161429b86c70522303c80d8f6513f619cc1f7839107a60faa053c52d0bfe13340cd83c30e421f4443e82450062029c047841c807f0b1c36882ce8023134c19e81bd090e11d409b8517095a06341ec400d821a004400688e31e121f1c306823d04a204240018f090f821e2c6e886731f9200fc76e85c30be21f243c184110e0a1e14175832d1192296c5d5843708de07c4194849d02ee02fc0dd4109802200344718f090f8e183411e89b905ee273205fc4030d9e44f40e9400d801a00440a6878711c602fc78487c1024e043464481a70eea1d8c339815307e60422093c10d00063c243e3879b0f821d8c1a781a702120bdc3398bdf14b217d41d38f1317b2049c5db84e312b605ec869412788de103c093848303aa42dc6be84dd02e2434a084c10905e62ea20d3cbcd0b3a32c205fc7871e121efc72d853716ee069c05f82f31671069e148906b034e2db20a9cc9d178630e4263859c829b00344db82f7139504261a787db18ad02fe5bb8489098a41a2008c00d0a6e042458f8011017e05343c3815303533c243e386d72221054e78487c107f60bac56b414d817e003408e40bf8006004429b800d02122c7c78487c10f1619cc17a822f24563754260814d0a3a374485480bf14f22a442818a98829b3c243e08537001a042458f801105ea3754915822f00061e1c64490231885047656a82f7158102fe33980be8023003400840bf8c2602fa008c67303c6004408e82f7136d047633982f7215225e2084c00d1e121f0429b86c700060a440d48427021207ac17582f7056d042678487bf1cb61f1c3cd87c10ce648c40a68109062a08bc374811d159e18bc90a815309f508c619e838e83530a440068f090f8219cc0f1878703d606a400841eb85ee0fda0f1c9cb132642a44bd41538c1e054a0a6cf090f8219cc08484c1219241a42f88ad482132b345e190a90709003678487c10f1604243568d930532042411882f30d5a1b34001800d03d605342ff8f090f7e396c3e087750d2a14dc1628437065648541c5860f080a100491081e322d204345cf432b85e61abc3568f090f921e0c34a83870c1e48840f19169175e138c2348504858b0a64084823105e61ab43668003001a07ac0a685ff1e121efc72d87c70f361f043ba8437058a48541c58617080204341dc42c5966629441d38bc08533042411882f30d9a053478487c70f360b142968298858b042411882f30d5a1b34001800d03d6053435785ff1e121f1c3cd87c10eea1a5429b82c5177a2f3c1c3860f1f0e48841d781e322d2426419543879e4a3c22162c6cd0533294c5e782c5074e2f2a118c1090d5a3c243e0878b1b2608c408486ad0d9a000c00681eb029a)) (q (ReplayFast.packedGroup 6 0x17dc00286d314e22d4402e8c450f86484c623829900fd02f66c88dc880bb0014538815d187e17e40f9805d188e06ec0c5824080bb000c19b868b00ba02f45a8415d8d8e180c0ae85bb0e1e2d4414c9195052a37220aec8f302ba06760018f7312c2064601282d482bb00ec0ae418b85e22e8a0aeca71188e2d4462085970c3a1f1c3cd862f188604a600181238a4e28a208fc00520d104461da8c4681bb310462285f50c2e161c06e8c471e4a243a06ec0dd03de3dcc5a8807f9b2201fa06ec6c3006a310205ec68700ff46546e4405d8d0e1afc2e08605052901168798b170bee32c200ec889009e01146e482d1001e10d403f808100e601f4041801d1a4233c46ef8e071b0202f4145812900ba355c70d819f01ba3be202ed0e5015602a4022850b0c690116007837d008a15541b6805d022201fc040807d010600746908cf11bbe381c6ff8d81017a48041f28eef0342159a088c0450a4a22240ed82c30289011644490271ffa02a4027400f8706003c285811f008a0cd4088825a808b003c2858045001e047e49b825c808b0444022830a82230114012c02d004a00ac17d40ef98b6164c53d40ed8a7213ca052c5f50f9d026604a8884800b001404c40918786030a002c005007718540014005800a466c01d809105ee03ba048c03b014a00ec04881210d561a7c35086750d3202763e386d721dd00ee01d8099829a001201dc4bb01da04440c884bb000a00ec0768111080615643048091013232b42cb82f70a5e09dc26e815d07063b444b081fd04ea096a04cc4bb007603b408884030c12026412880910d56130c35c8c530f220bdc617852f0d22047c784809d0f8208dc28f839a822300ec25d80ed080602448d68098812312ec01d81230dbe0a441d183910006062c04c8251000a069c0108615033a087c0888059199e0e5404880d0834f12ec36f83910132094400285930c2e20e4029821f0f5e0b4c76e80d311b60e52091c0050976048a0c5c0050976080c091d0070c120532077ca530986293a04ecc57098632c201dc4bb071a00ec7b9809d200e21540dd83830511027604c85ff0c0a1824181818b0512027402cc2a303e6016201dc38d013207bc01d85ff0c0a1824181818b0512027415180598b3e016201dc38d000a12ec01d900710aa16a48cd818a807707bc1c680030132001435586af02460a2430a81a710aa3c2433987c10e560774363818b052e2bac30780ef007507767398004834f1b0c3e94123834e001204cc0050446026409182f70e81034606881dd19a10b06355911085332c14001421f989e130c6544203975a130c5e841b7826a45dc018412391660012052ca3d0986290204ec4f50689026656484c3159d00161f884bb0612026442e8005013a10f4091837a813b0274160860d000a1ccc38286ab0132217409086750d321f1c4fd873b014a0c9c3ee834e813b026442e80050e661c1430b91ad06f5001604c885d02421c144fd86ab000a10f47b981ef0ce63f3c73583270a32147414c834e800b0dec347809910ba048438289fb097618242ac86150a4a027414f82a30582080c3a88157113210ec0fd82131ec20e245f2850f0009048e38289fb0e66075c1a78527016902764fd86ab223e43c41a7860f07863e1a04ccd3906f6026421e8705013a16e4001409d8976027410f82c0813b20e4399409989761824803402197ba008417b8b86804322cc5ee8a1b05e602742ff83d319761b347b98961080a32bc0108b291b5e081c04c85f919a2183c3e78c9b02aa1af2010c09d0d9a3dcc0f78ed101e2286c2ff840512c20f4c65d8bdd05e6259c0108123198e482c2fa91e90771048e4b08f73013a259c2ff802118aa3b4407886cd195e0a448f490451936048c0db832c87a702744b385270bfe000c7688f7314520f4a202c4c5098232bc7ef8c9a813b3b447b98405013a2b72202cf731da210146628bdd08ba2ca411b8de10c560276363809d0775117647182010c5617149058e1a82b74154768815b1ee510167688f732022056e3af804280d7117454a8405130e13145508a8109c6425c0c38f9f20862a7c3078a9d0c0201ac7c38a5505ee056c521445d952a2a04230810d14e5101654a8a81080a11a422e8aa2880b2a8454a8a8109c6117423181871f3e410c54f860f153a1f441d783c3151a101470f446395462a0454a87e30f8635da22ec6c31ce9116e35586ad09c608a421b430b861648f222cc49d09e5115e0058f2e88ab3f440da40538bee448a00ad0211e16014c2fe81fd0dce0052226c5f90b3e448a20ec5ef01f6447a1b0cdd103de3dca19dc6b312d50c8e1b38192863719cc868424786463baa120c121045906f664d8b7104162a4a0b4c1dd048e3f848ce86230bf619320b2c4692141017e2fa8240803f007c02f8b8c803f18dc0b4816513762cf40de801f158906f631b816902ca26ec0d6c3c31089063e1ff88e082d30f0c025800282cb2e345c186cd16f605940b5844d02d2063c3ee8327035a2e1c29680090d1a229c390841d002e0d820c7c5f502ca1e3c3dd82f3167905a6204840f16b22d942308fff060102d62ff80b482cb13143668b7a826f05a473340d98676000a061c16501863f62052c61101b1012e19f87290a4e28a430a86090c660594052813707b2012c7a6417f87fe19ec26184e308c2) (ReplayFast.packedGroup 6 0x322439f867308d61a640ba87c70f7e06a43cd8e5b036a070c24685b70ea9057e0af8501000a12ec07d827f012a18340b38ebd07c20c6c635415f8a02057c089800502ce001417b91e516b5059e235913102e9057e28080050976117c644873f08d605d40d4833d036a181424681470b6e0722080c59b004101360b38101009a098417981b30c6e0a0412e87e1030e129464f41018232013417981b3098a05ac271867d09fe133439086df02be17d479782f70c2605fc14c8b8b0202005c0f8417f898a0bcc0af84e30cfa17d47978613009a06cc0b3815d18b1059e14c811882bf0464026826105e606cc26284e30cfa0a6431b8cbf05020c5a08cc11902be0bcc0d9802102ce375c001411982be013413082f3098a138c33e811904ea32da08cc63705e61314271867d0bea3cbc0ae811882cf057c17981b30042013413081670fc20bdc0c3817f032e32da026c15f04c205ac026800303c6093417b817f032e094c5be424d8bfe18dc21a84ff099a0f0c05a86691fae10c42e841e3853201320cbc2f3098a17d4252815d186d05fe0bf85f5094a0b145b5417f858a2df20b3c15f04c20bcc26287750fb64754647404d8bfe057c13082f3036610d427f80210a5a05fc0b384cd07860024332804c82cf0bcc0d984c509c610d427f84f304ba1dfc17b81670bea12940cb8c0482ff057c17981b3004214b41308637098a05ac271867d086a13fc0bf84f305ee059c2fa80a50ee60574086824c82cf05ac64a8b8302aa1a3c6bf816706ea078a12ec2f3036613143ba87db23aa32520bfc5ff04fa40d4053860f08ad057e13082f3036618dc262816b0aaa185c821831502be1f84001877523aa05fc12e828b189e111464a428b851630d40878ea4851705ac05a866309323ad212ec15f20861f8426282f3062a185c0bf877523aa098400181b304ba312c6488dd7197d098600182610b7e1d9a144c5ef0f0909d62f7831684c3000c30a833f06fa14dc17981b30c6e10d427f80210c2e410c3f087e50eea1b5c8ea817f04c218ac3ee8f0b049a1614549848f0696014c58842618c2a0bcc0d980210c2e1314271843509fe09842798e1884c3185401083fb2342316412ec5ef05b5094e24c8ecc8367131427181b3086d05fe17b817e832f119c282415f88ce057a0b6c16d0e1503f6268819701f9030e06183828373048434c41a98bde173c07d81a881db0f0c0768fd682bf19f427181b8815b02b41fc8a48815b02b41c38aae820b101c74a8104815b02b40c687c10ec6094c543878715323b44078895b02bd02b61298a8704ba000c0dd8aa103ba19443c38a9908d219cc056869684bb29e43c38a9904a611e454342538f0e2a644278003021a47a453c81bb15420e0c0fe8253040a0bec2948365066a0c9414683af1d660efc548425b8c120a3a120c5cf0839059633b81648453166c3244115906a045210cc4bf1ee9072e31387d682c312fc0b040398d9200e20e1c67b086506ce23482288347081416a41498c0a05220cec1c3039502b61c181fd040a213c3e08609069201240d983c1077e3934056418d82423c2209cc6a700fd01261a484d704961952008c33d1eb611d4243801106761024024818d0345044e00188bb14a609045e88113179206ec2d18ed11ee6258478480f103de1f043c5819d20e6043403f800504b204e45d8419d84822f440898bc90b0206ea091ced10d8e0ef41dd4113843209045e881211e121f0c3e083cd159e048c45d88b3021a271403f8005033a35040898dd4843309045e8838303fa08141e68acf14a6000c45d8219179616cc012827b05aa3c2c5e79241179908665298b35070607f42aa820b04323722120c2991796294c1c38b35043f36440354123800617dc2f98bcf02462f32101c6170b1e43c204cc099158907761a1828c83730fbc35583ea834f16fc13041a189a6180c7f1419f8be641a20c5c5290aa102662288b828067136c3068098803f007c5b8400f911207f4007827b0066096a0aec46105c100462438d2500210336340835723a50286193828c811b10041c5406b8416372202ec5f500d6033402e8b5d0bde17d45bf814d0d9a26cc22d8b7280bb01742fa85ef0d5604840468c7308a60962046c08d0bea0334090869d0f821d8c2f786370d5605742f6808d1e9217d406680a1033e24440c5419f8ce61aac755418b89ba15e47eb84150871028609085f5019a017435584531acd017603586950bea18dc35585ed18521b947a480a100b9033623884110a7901ae0a6808d0bde17d431b86ab0006104429e806b0b52484c06687c10ec6057422d82f71765057600184110a7a1a5402e8ca51276319c7518259064e03c416782c903f207fc336866b018e0bea066c5f50d5627dc50380a189c610da046c5f50bee1a54339863707320c7458f886910da21ac2f68f090f7e396c0a6899d00061b341be8b130372186422d8aff0906384c2e285550a5a0db46fe835f1dde02346f6863b05420a9428484e71de102368cf90ff01420ac42ea80cd0119047e2db83aa80ff01741c38b5100fe0a6402ec05d187e311c08881ba80bb01741e68aee822304445d182f31166279a088c111188a01744718aee822301745778c47022217d41e68c3e8223048408f405d800a017462285f702ba2e8c1788111070e05760c5805d188a)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec7b9896100e601a401581f901a101a6019895303763b440788f7312c201dc03a820700d21ab435581830206204207cc7c101f206ac46580330242000c4b083cd1ee63b440fe8168835700cc3e080f902421dd439a872b00ee01ec03a8079000625841e68f731da207bc0fe816910ee0bc4177826b0cbe1aac2f984a912d20244497416980e61b1c15585bd01c205a46b940f9879a1dd439a872b00ee01ec07c88cb0342044c7e68291116903e6001838303de03e417b885681f301dc03a807905e20bbc13182b5053e227c071c6c71d0d013e0278033037601ac1e687c11dba01ec03c85dd006606ec3e0872b01c6253c43985f7070621240f781c281c700cc0dd80e310d640fc1c187c10eea01dc03d80f910ca3e3c42f8f630d923f3443340f98a4e0fec43e829b1fb1038e3e0872b00ea01e42fb80e303de074a071c03303760e0c035c89705ee22fa027c7c10f16013c2fa806b00d300cc090807300ee01ec03a896105763dcc76881f903de259429f81810a321a3c33780c31af234640c4806881871a3c07180f9006101ae29b807700ea01e44b08f731da236bc6878d69116e062476c404f8c6e1f0476e87750e5601cc03b807b03920f347b981ef03aa06ac439804f0186218c255806b10c9075603a80790bee074e0e1826b05e2208a0e4c72b00ea01e47b9883d03de0ddc0d5894f1da203c47b982bb12c201cc435903f03f2072424f812d0a6604aa0e4c7750ec601dc03d84ab124e3f7c49c895b021a23d20e1c07500f2099a0d5c03300f601e47ce818c80d701ec03c85dd078621ca019c03312be00cc03d8079035625bc0ea806b12ae06844b981c91206070c3d285dc839300cc0ea884280d707540d5896f00d620542e187a70e6e074c43d81c911a5074e2e187a70e5e17c40e9885283ab1adc2f681ab12de01ac40a803300f601d403c885303aa255c36581a110f625cc17a85dd054609a20eac8530bda06ac4b7806b102a170c3d3872f03a6183443d41d380ea01e417a83a8839301ac40a80330d9201dc03a807905e60bbc15a88a51fbe3dcc768821505fe3bdc1368d06838700cc364807700f61dec7c78239126906ae366803280d73f6c019c1a911a601ec03b803300d606a449a810d12063e3c3bb876505ee229476891e901e2256c490406b928e0a641c38d91106e06040358892806700cc0d4c75d006900ce42981a9102a01ec03c810d052200144b981ab12de03742ee879d0f7600cc4ab827f10f60bc4469403384aa167c019887a835706a440a80030786012c0a641a9928e01cc03d807902d613140018853035221ec1488973079a255c2cf81ab12de0f0c05381810b8a02d430b8de70bc238fa0d5c3cd12ae01ec03c8feb05e6234a0d4c1a90bee0a444b941a985ea131403b807500f21ac4388872f0306113c13541039ee6258476881f9020505fe27985b11c2d05f66b5808282eb06ec1ea80a983763dcc76881ef01e204840ba8005015217e4339818d20d239ac3e082f10cb61d8c0d58421116626fa0bac2510a6e06ec0b3c2bb1ee647dc3d140a982d600342fc816705ea04840f780a920d1059e0b5800d02420bd42fc822d0157043400240a987ce0012041c081010602a40559036824f020c0ea41198a36163409340dd850209fc87440358d861aa401a85c1000500d64af81671d1607bc08c86c301ba00d435480030b7e1a0c7668d911f4205d40358a8082eb059c74581ef02321b0c06e80350d52000c2df86831d9a36440ba810d02fa05fc0358a72818f0cc4063417d80d62a520b3ce8b03de046436180dd006a1aa400185bf02ea1a943328fa11d9a2d744af8b7302fe079c5a940dd835205d436186a90b0a1a9406e8e8b021a257c0b381ef000a070c086817f02fa315a0e1ce8b03de059c4af80ad01ba046436186a90b0a3b346588b790c5e24546e840dd9d1603740b3c10d02ce1b0c354800312be16fc653416783521b0c3548fa109fe000c2df8c4d0116059a06ec10d035205d476681c30232146c29b81ef0d861a943b881a90d52161433886670d063b3416480ad12be2de406e811304160ffc15a88e10cc204f430788f104bd070e0bf85a48353046436186831f423b345b18d9100d602b20bec17d2145058e3c2885882331e1c0d481630d861a9433386650d061aa400185c103ce01fc6298f0113d604645d341a982c61b0c3418fa1021a30aa0b1c6c30d063e847668163032f2d7c17b8bb482c705d436186a90d06000c2e0817f02c61e1c65641638d861a0c3548175000616fc0bf81630f0e328a0b1c5f50d861a0c354858502ea3a2c0f786a502fe0ffc7d08787032e150c6e8832719561f740b185b1190e28241ac8112832f106c002878f02fa1eea0bfc95b0ec61dfc261846109c63e5428341758d861a943338f0482cf118426186c30d4a199c16480f1135901563c3810d00aa1a5407d81d3103e2f940738167037614f41e68383040a036c0129241034602ea0b3c8b31ee6063431e81ef0f820bd43c580db1ba20f3429e405580aa03ec0b383cd021a074c7da853c82cf043402a80fb03a6067c06d415f987213044f6405580aa12ec22f880680ab059c0af800508be01520b3c003226200120afc15f08be0adc39f846b180203ec13b8c89000a186c3098755085216dc246415f800a117c07d850102be) (ReplayFast.packedGroup 6 0x2dc201cc6c90071011e0018347001a01ec0218003008e2c445498ca100ee02e41f986150041011e001804300f616fc07481a70192185421790f9000a011c024813714fa0fcc57d40498f0a1f840248c87030e325a024c2db15160fcc5834047800a318c64e8c99036a19f41944043800600462de86030e6228a430a833f0dba149c165833b07950036008800d0006010c1c185bd061e1b743164043801a06343e087630006004404e807b1da23dcc4b091f70d8e03c40438daf040e051c0f091e90822049406a800501f204541da86a70152317a006c00d032e00441c18205106606440014011813a01ec008804321f20d32021c0030022027403d8049178a010c17b8b6e80872c3c2ff83b50bf2324c1c181fd0a4e18541f480471da20a4c02140498bfe020c0248011013a19cc03d8f130bea17dc5668b09070608140fe85270c2a0cfc0238b0b01460bdc846809715723a141618f3e8093004404e807b015a28ac2fb83b50709004604e8049085a004415f40498976027407e812d070608140fe86090092000c30a833f01a246d421480af041901260968609070607f4102809d01a6000c87285270092185419f8005008e01c4742412d813a0a141ce80118022000a07ec6ab013a19cc006818d00061f040ad8175215200440c0409d82fe00c40bf807b076a12ec0bc848b02fe01ec1da812d02f203f404e83d5041902763068121013a1b6c3668c9681fb05fc03d83b5097604b40c687c1024205e430680fd041a1b6c0c0c6cd00f628046ea8c3881fb000c30687570d1e0aec24380fd0a46079c19e82130136091c7a3412d82fe06343e082bb000605e41e6869500f62efc4948181076a12ec1ce833d1eb604b424380fd08563d1c0ca85230426199404d8246832b17140e74181806205fe1e6817e82f30f340bc817f801a065a0bcc12100f60f54002803120d1056e20581950023004422541338c2a3262068c63721f2018415192410406325a03dc0d105e629440998bc7070e01ec14c835b166504ce06882f302fe2efc0bc815b001a3dcc0998bc30c020142068c17902fe1abc3568805130627f40c08a050ce600342d1818d05763b447b989610f8203c40f781f90f1639ac77f8dd10a3227fc50081c70d1e27cc337825901a227920c0c983070e01ec14c89af041627fa0bfc3cd02f3056c154899882b70bc417a89c2826706343e0878b0b9e03ec0f78dd1177e0f3456641318b9e03ec178819e825b27f4175828504620e72030cb0d1616075c51540319ee6080403080311ad63c6a018cf7304020e1c0fc8ed112c20aec0018017006204b4331839306320c7c16e8131025e04cc8228272825b3dcc0fc8961002e00c4183806104020e1c7688003025a1554471835d0502056c1ea91e9082205e402e81b509e6377406185d31c0905e61c382810242000c1ea91e9082201740da8276825b3dcc0fc8961002e00c403082010e42238c1c38f7303de25842f682bb050218ac90585c5031a386c3e08f49025a1e2c279817f1c2e11540c040618bda01460be8f7303f23b444b088e302f201840d782d90086037c153805080c31b8403041799da225847b9852d0d1e030c0bc85e9025e3f8417e41a1855a1b1c2aa904720d6161430781a1035701e405e41a184ee13840cbcb6905ee2efa080c5870201062629e83128307120c76441818c36185c65e4095899e183404a83bf06620f7a0b4c40109c2104c20f40c59cda07d200fc01f17150116022846f203d00e60628038827f138408940e380060ab407140898112083a09bc1a9004204dc634816918e206ec0c681210f821e2c7b981ef1ba204fa0b4c13718d2068463d8021079a2a0c5809241027f1b3463c4137821a04dc638802109fe30ac002846f079a2c047e187c10f861d8c0cb8ed1176a03c417881d10da631842fb829118f504de01084ff026e30ac002846f037606343e087630f1604847b98ed103de03c41d98dd1084631847ff8c78826f0f540dd409d8bea02740c6412389a61b2a04dc2bb0196034200ac0150135043e15d820503fa1514872812c820b040c39181f905f5040e0ff8ffa80eb0f0402540258b6e01d200bc017004902a6054914081f32bb40ba8c34806b126401a40d190e2092a065c1f9042609140f6407b853202f203ccca3152a082c5b940778afa043c1a1864f027d01ce50f8613143901ae0598ffd05b101a617a8118809f0a8c09b83f6806717cc6c5402b85860e0a00ac033005601cc00a80fb00d201ac8488896802b00ac019804f002a01cc015803300d63c242c280750302187441e40758d8e406c065401580e600540158033009e254a039c033005619cc34c828d067e000a00ac033005601d40dc903b0d361a642c78181006603ec2c281bb00e6000c41e801503ba20c4232882c80eb19cc019406b805606340194069805600cc027c18d037500ae3e0878b0e1a1dd476e804f01f200ac14887c10eea00cc0348f7300d501a6019806900ea01ae0dd806a80eb01dc03a80791da2056c6878d6903120852034c03300ee01ec6b880d1117e22d40dd8fcd12c23b44034811281a300cc09181bb05ee225a034c07700f2135410a88e31b5e35a2015c03300e601dc03d89530bbe06ec00182bb1ee63b44015892f1f1e3f3425588fd1286246c24384d10d220412015c03312a6)) (q (ReplayFast.packedGroup 6 0x5483486ff163e1654148800d006e478200ac009081a08ac00a82f501222bfa00ac00908f227da000c14d001200044a88a13021a312c3c38ca5006e0034003c103020a00bc03040018f0e238c07d8f090f7e396c3e386d70ce609440a68009006601ec04082d1012e186487d82410bde061c16084e7054a0a8400091e913ed000678487c70e3e1f0400482eb05f21ce4389871b002a016c02b8001000e07dc11940978066053403d808101f6002450a84c51e121f0401882eb17a9020607d8f090f7e396c0048081001a48543098a15006e043462640818012020407a4091898a138c12b817b0d4d020600480fb1e121efc72d87c70dae1f0476e86730c3243ec12082c109ba139c15282890c2617bc1288081075e17742ec82e703b222f421240818c1a13343ab8f5d096a12c404981410bae04d203dc0fb1e121f1c36b8009194e414c888403788de3f0c3e487830f821dd43b183e280670434004807b006605344c34033806600dc527846f1f861efc72d87c10eea1d8c412807b0102000c30484db0c2a0cfc0b48a57001a0a4401280ad044a2962019c07b01020f3401982f1144e00dc2378fc30f7e396c3e087750ec60f3440d80030c12136c30a833f02d228c40068291004a02b41128a32806719cc1e68383000600dc27f80050c120cfc1468f151e12466c05683db012217dc2938033001902061e68003006e13fc002897b12fe11dc4bb846f026202844c585f70a4e025a03dc00902d601ec23b82f3079a295203dc16b006e13fc002800900f629545278003079a11bc8278a230bee020203dc03700f602b4068846f1f861f043ba810900ed03460b5800914e6032600183cd002101ee004807b019200ec53940c98c6e00dc27f8005001211bc064883f000606cc8278a81063a052c067c1770209032601d807a8183158400640a1a0b60284113407b806e13fc002800901822a7453a807b0ce611bc0e640c1806e002433a858f082e17dc0608a73079a289a060c6750b1e1a643e087750c6e0024060831d0296000c17b80b71485030631b816b006e000c1e6833f07b60924084800c812f28a40564037812e000c00b80c107060f3410281fd10660aac13d80ad051a1e1c51685f7021a001401b90688183000c00484111529025e76880f1021a06343e0876323d21e1c53f80050271020600880ac80cb08141c1403785e2044a013cecb061900260048003092e009c0dd818d0f821e2c09088b31ee607bc6e880370872203c47d88c700620bb201bc1bb024206343e0878b004e3dcc0f78dd11da203c445980090006125c3068331006e47a476a80550f821d8c00681d102be2ea44f6859d18ad00de00183311da203c47b988b3092e0aec0c687bf1cb61f043b1860d019e003401b8ef700ca3d0c0a4860f1f8201540e8853080cb003419880f1092e06343e087750ec61a54750832107a2060c060805503a22ea44f68c2d23aa044201bc0030c1a033c00683311da203c424b818d0f821d8c34a803707b21fd4190818300aa13cc0e88e0b185a137c0884009804e06ec00481731ee6088421c4009837647a400183310682009c0648427092e06ec0408065099a0f0c04b86df036e029c0044081903e10e2032c0030192009c0dd8331064e06343e08763001a107c06883af084e125c3df8e5b00ca183c29840658006032401381b103760d0419382bb031a1f043c581210c1a178c2f386690a32198c040901100ca15040f782cd01be0b8a068c695084e000c24b8111001a06343e087751c9623bc21c40c98006009c0dd80b78c1a020c7b9822f087102d621c80af89a60f0423940a98336055a004c4cd0ea204d48f8800901da3e1433180b703ca0b8a04bc24519a1022633180b4808f1b1c2ba4027804e1b1c0dd85370ae9009e0dd818d0f821e2c09083610152025c0dd818d0f821e2c09082d10a6e1a540018f7312c207bc8fb82071b5e3f446e4802703c202246ef85c50d1e0434057860f008e45a46ed878701b502be0c687c70dae08a2054c09703763b4407881211166268c0868af7098e47a412c8b02813b12c400640978f0e05d204ad1e9001a13848a9407b879a28c2038cbd700f647a4038407b812a2e0c768807b0c4200340018bd71166285c10a81551afe1044279407b80f631dc5eb814d142e1e1c654804d0522330203dc07b012b0bdc5eb408785a2087c010407ba3d22e0a00dc003012a006a03bc291001901c617b8b8280c3005c0364049874a000a023cccf1e720e4c0b84035899a0032019ca27011a28b2012c383073e3f2a006c003006a000c023802521ca01d4169800c804b011c0248061004a03ec78487c11dba0f34019919b001900ce5878c9d046e000c019813280c300941e68061151e000c30a80d080c3009407d8f090f8e1b5c1e6861300c228ac160813080c3009407d8f090f8e1b5c1e6805300760182024c047079a00940248bc314a249045664049801a466c5e24047829a0032012cbc7009222cc006c1a9001a1e1c86c8047192a2a4c001807b004a2c442fc81f302321eec010872d00e208d45e38237193e4584296836f009e3282038c26515d60a7c65086c7217100960068047192a000c03885f50be200c46508c9f004a06f405e4071801a1e1c86c8c8d00f6043461e807102ba3192038c00d178e00348f4804985ee) (ReplayFast.packedGroup 6 0x1374640847b1ee6258476881f901ca0e02012c001005600cc5f084ff004900ce471802c803700040918280800f000400d802d12e239940034025804a000401680310f2900960008cc9000600b401282f704023dcc5c5401b800200b44b8801a805b00043cc8033005a15b2019c001005a01c4015810d04f228745568b2d00d20082016c001021a00ac13c8017155a000c5968be105e225c401d8021010e0fcc5c58cc903463dca015c001155a000c4b888b31e0205345c582d3010e0d9c2d98192804b0004012849718b100960008199143a0bcc03880a50ee632cc0268c8102120034207802b09060092015c0010332287417980710042040416f402580020db476487948013182419c818a800300041e6802480030094004800121ca00a606982d2804b0534004401383fa0f14008c02d03461662004c0030026125c014800100121a5400883cd1da2040c7b980f101fe47a40fc8287024e0e840858271079d00460098029000600440234013800600a400080b7000217fc0418003092e00a40c687bf1cb61f040098009005613ec02280050f0a00cc012821a8067004c015802909f606343e08003092e01140028785000217fc041800d006e149c01940378012312409e8037142100ce0068003092e00140c687c10eea004c000838300960b0c1d781370b623922015c0010bfe3d2400085ff010600a40c687bf1cb6004c0158025011215a2015c029006600ac8858095211900ae0068003092e0004004802b0a4e329c02a8a148057003400085ff0106000c24b8029001200e401583af0096329c02ac037189900ae006818d0f821dd4004869500560444653821907060b0c0da402b8242002401b8165189a00ac617402980060004014833f00ea005c1bf4039806618740008039011a2834885899a807327bc885899480530004014803900aa015c27f860102fa001a02bc4ff00120034270908d034203d202ac029000218040be80030026002405e8105015e01e201cc00900262df4009800905ee2f4a014c003002600cc0048045092e00a42cb920d1422328c624803700ed00a60228003092e0014009867300121a540148a11163a328c2868c4923f2443c01b8077197100a60048045002606ac0048003092e00cc0148abd13662d4c885803700ee2e02014c013043e00ca009c0290076002400180010a5a1a542ff8497002601140c48fc30f821dd401c8f6d023602c40f482c6807300141d783c3001a15e40e24013800600040e585ff0a5a1214014868d06da077c314801309a611ec01c4013800217fc014868d00760024009800306da077c30780f7092e00cc02a805708de478202bc009189a46b45784055800217fc014868d0076004c001836d03be183c7e187bf1cb6002428484dd23c2158490a800c80531a54000803b0026002400183c70052015c307803300aa16a47328f090f7e396c8f08277242a1374384800c80af14b405f405580760024009800300020f1c07a4029800200ec004801300060f1c07a803b0012000400184971cca1a540c48fc300aa00143e08775006616a4014800d038a0ebc6e987d08053087401440558076002400080031cca08742bc8029835a029a009c2bb00520004296868f0cde0ff40c687c10eea00ec0048003092e015430f81b1002640d41d7800500ad01560018497000217fc02a80290a5a1a3c337818d0f7e396c02d80af00c2183c02e8d8280c314b47709035083203ac062405d89ba000c02d84d30076125c00480010bfe0154014805d18ea13a400683c30fba3d7425a83410ca6145202ec18d0f8e1b5c090805d0c7d016e01d800900aa00a40c687bf1cb60004296803300b6336c3078d83011646b42888b1280b7000c24b800500020154014852d0d1e19bc1fe818d0f821dd401d8009001a027c2bc84a3075e02c202bc057001901560008055043a180405a800280af15e42514055800200a401d821d0a5a1a3c33783fd031a1efc72d87c10eea002400180cb013602a4002800d0af2128c1d787d10c1e360a014c0010a5a44842428439005100be2968485014602cc12181ea805300042968493113200ec347866f07fa00bc3398121000603dc0228005005204f478a40458d9a0002017c0010bfe14b4006838b031900a601d800911661032000c10d000100560a281db0a15000600a803b000100560148787000a000407d8033005e0054021853b034a054c0228441164d01169208ad305ee2afa017c0290f0e000401983cd01f6010c78487c70f3600bc08e81d7008a0bdc561402f8ce6001407d802f00aa0bc478a85f705ee2e2202ad10b17bd00be78487c70f3600142f981d7005e0692021d193008501163178ab0805f18bc37c40299166000c00086151da203c41c181fd00ca0f343c3802f031a1f043b18005006601543c28875008a407c0e88421001a0ff439084cd00da04ac07080df00d600a202ac6e904220822017c00101c6000c15d8f01002100561e680018006125c0a68001002a1e1c002800901f60b5c8344015802a00040a680090dfe2c7c2ca802f0522003401b83f4805f067458f4015800205340198009002a0b5c0178047163d00be02a80fb20b6002425d802f098e2bc4625924106123132017c0091426267492083091429005602a8001029a03ec00487030d2e1f043b18787000a))) (q (q (ReplayFast.packedGroup 6 0x24401a822301d2014c001863700520174022801b01da007c26e809d001a03ec7c2874d004208fc1cb8064803f003c309800b1dbe008406c80710a3a035c3cf81ef0cfe3dcc032401b8016025406e801b065500263068011012200d411180e9001e173c072800901fe01c4028801f05ee044c022802501ba005c0828e0523f603ba012c60d0236010c37e802f0041006e0898061012a02d406e88f91f3e05ec46140138c1a088c026801300a200f2009c00f0c6e001c03982f7005a3dcc0f7820100e202f406b40118446000c008804d08220294012800f01d2023444784e120f2001c3bd87e7210a0bdc010802d0a5a3b444b080c3004e1164702401184461e1c029800b002201fc03084e105e639c40804011801e002c00882f3022603ac04a8013111e001a009c00301ca033a008c00b0f9e03e43b9815501f9003e00d86c700161e1c0078011059e03c4009802b0102039c07180388027000c4718f73010a0b1c2c580710566003c7698031002600fa018c00b004200042c68083012e015c062818e802716dc191401180361e1c00188e300260214008803103fa081417d403180361e1c023800f000a1b1c471800b006200dc040803905720bc4022403180361e1c009800f0062025c024806c80631b1c00987a911c6021401880028093006c3c380470d8e0014471800b0572053400c40478006238c00980850d8e1ea400780df01ce00c6000836b0b41004e47180470006238c0078ed101e2004c363800b013e028c03380e30141003e0018017090600c42de800f003a489a018c0030906238c0b3808500620b3c163803f06ca018c0978f6e8063238c0b38085029a006403880030906005c002800b03de1664024866d0cce00c40ac8edb0042146c13783ac8093000c471814d0592059c042801909063dbc09d804906d21682024c071000a000c005811f075601240438020806316dc088401b803600c404582f300d100c600d806905e2088c03c401b8f0e01d400d800b00d2038404d82f723d20152013c9610576009c06581c68053011405b85930c2a0082005c003006200a403885f900d6002c17b804700ad00f617b802c8063238c005c03d00ee023c02a80a90052002c03b801b00e217c40038075017600c41c780ff108900c60148031001502a601480710be2001c00580d1015e10e201ec07723d200f402a8077011f0bdc0344043818203d401a8042807b238c01e404381fe030404780f6807b47a401480710bf2034a014c03d0052032201ec07701a200f40858003067e1854054806906223c2c0878042805309fc8cd80d10052036a021c2f700a900f601e88e3008500f603b803d000e17cc03c80d1021500f601e85ed1e9100f603b81290136006c2f68075007a03fc7ee860f02120c9c059407b81fe012a01ec12900ee02ec03a801b01360ffc2e785370d5617b426f80030c2a0cfc010868100f6033421f8355007a3a8c3b0877309460ebc025403d89be0ffc282877f0ec61dd44ad84a3007a0edc3a3810280f7137c1ff876d0ede1d8c3ba878112b61c1c0b6808a80ef17b405685f50bde01c400380770232002203bc0770bea01c42f780070bee01ec0018615009600841d78f0701fd046e26e84e1018101de03b85f500e202b4085c0e9001101de2fb85ed1e9201da004c2011fde002408541198a4e10ec0fd81be822b183401a83dc82230db40c94109806a03fc1eb41018432129c0aa802481fb044c83c806081f312fc84740ef81de03f408040f781ee03e411d410386fa0cba006c4b30019040625b800c81ff0f0c00640fd8792003207dc3bf001903e6277800c81ef13c400640f589d60032077c415001903b6207800c81d711840b040e9857a175a059c461016502be2ff80ae81cb18040be40e389860b92070c4c302b9031e29980c68167130c18040ab85d21af2048cfdf0019022606c802080a7043404880ab00a605bc03840538166001c02981f301c20224263807a81c3399405540b3816617fc7ef80aa80a702ac029842701c1014e055859f0c2637443c587af00a6038c2638e650111038e732807a81c3006c263808a81230244263802a810f16141938800800300040434071800201c200fc001003d037e00082ae81bb00048c24073800201ca06dc00101b90266000809881ab000407740d380021972010c001004103460008448818b000422840bf80020e9a05ec00106f102e60008362816f00041a840b580020dc2059c0010171002e000800a8033000400c40b180022b6a056c001029d02a600090e8814f000486d40a58002205a051c001129102860008922813f0004482409b8002320a04bc00116c902560008bba812300044c7408d8002283a045c001143d022600089a4810700045ac408180022a6a03dc00115f101e60008b2e80ef000458d4075800232d2036c00116f501ae0008ad880d300045f1406580022cf2030c0011759017600088d480b70004467405780022b1202ac0011719013600089ce808b000452e403980022a2201bc001146d00ce0008a4a805b00044dd402b800229ea012c00113e1006e0008c5a800f00045f0800718b200dc3ca4007800200b401980251966006c0158a1d00062f84003800d1eb612946404037800200b401980251966006c5f08007001a00ac50e815505e6000c4b8916b094a) (ReplayFast.packedGroup 4 0x11415180030c6e002c01486408003011400188b31b7a019400a8000802713fc004806b001e00140088007008a0954038805d0c260184001809501ba02d400d83ff1e06013408b80170382041c0a1828280231b34030800f000a000c004863700160114035802902260a8c00880711072008429681f3009e0064022800900d601843668113001e0a8c0a68011801e000c0058615009601ec01083af20f21de45d240058f0e0012004c0e9000600241d7801101ca155c009802304e2010417d4023800600241d780110aae03a4072802307b1007e17b803280270044072800f0c6e00fc00180c70cda0b1a008c01f00fa03a40098011006a00241d780031e8e008e19882fa803f004400483af0229004e30681ff088500460018411000e003c11186370016004c0f7820100e2004405b80bd0b3e02e40aa82f3010213848b5401180120ec400786130446014c306800b047a374485183730fca1e243c580bf00221ebc32082a5003e02ac35e804d00b605447a8873d0ddd007e08982f30119004e00483af01d21834001800f042e093c04982c70cd6096c14e8071066203cc892835306ce029c011802080230bdc09f911a8013003c11180530016004c00480070c26004417987bb115e1e740388749011100460078009000e184c009860d0022)) (q (ReplayFast.packedGroup 3 0xaec00480110032003c002807123ee017c1f680208003000400480110032003c002800b002601c43ed90670f5e1cbc00a80570066026402c844d15d6167c74b80070c1e08d4199401585ee0002009c01300760082009c00f0c2e004a008c0030012003c00888b3029a3c041828085002a01bc01080b10025005600a85b31111004e000800f000a0024009859305ee015c17883f68027007c000400d814e0032008c00309b622cc0a68f010382041c304866b22ce111a000c0010f0e044a000c00f0022001c30980050012002c00b87af0f0a00640078011000e0014009800900d6011412a800100e1005e004806b001e) (ReplayFast.packedGroup 2 0x3520434009800f0002000c00386150042185c33d82bb1da200240088019000a002c3c28f2f02c61ebc26e86b50d92190414f82fd025e06147fb88e70019004e0008003000e18540108009002200640078637001616142c980d5003a00e407087870101001e0008f7303de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27155 : (runProg 6 (evenMask 217) (s27155,get4 s27155 0) p27155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h40 h63 h64 h76 h84 h90 h93 h94 h96 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R (R (R (R Z6549 u28 28) u40 40) u92 92) u104 104)
  have u122 := (R (R (R (R Z6550 u28 28) u40 40) u92 92) u104 104)
  have u61 := (R (R (R (R Z6551 u28 28) u40 40) u92 92) u104 104)
  have u125 := (R (R (R (R Z6552 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s27155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4084,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z908 90),Z5032,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u57 Z2089 57),Z5680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2807 126),(R (R Z7753 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5159 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2276,Z5812,Z2276,Z2276⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z470 76),Z4582,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),Z5280,(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96)⟩,⟨Z2455,(R (R Z6876 u40 40) u104 104),Z2455,Z2455⟩,Z3425⟩,⟨⟨Z676,(R Z4912 u84 84),Z676,Z676⟩,⟨Z1821,Z5496,Z1821,Z1821⟩,⟨Z2664,(R (R Z7360 u28 28) u92 92),Z2664,Z2664⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4134 u84 84) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z5058 u84 84),Z973,Z973⟩,⟨(R Z2159 u58 58),Z5703,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2854,(R (R Z7808 u40 40) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z320 71),Z4360,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1189,(R Z5180 u84 84),Z1189,Z1189⟩,⟨Z2310,Z5835,Z2310,Z2310⟩,(R Z3118 u122 122)⟩,⟨⟨(R u76 Z522 76),Z4615,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),Z5300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),(R (R Z6999 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3519⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4933,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1864,(R Z5543 u93 93),Z1864,Z1864⟩,⟨Z2680,(R (R Z7482 u40 40) u104 104),Z2680,Z2680⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4170 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R Z5095 u84 84),Z1047,Z1047⟩,⟨Z2212,Z5769,Z2212,Z2212⟩,⟨(R Z2900 u64 64),(R (R Z7843 u40 40) u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4400 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5218,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),Z5860,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z590 76),Z4662,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u102 Z1751 102),Z5445,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2584 u58 58),Z7199,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3620⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z4970 u93 93),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u102 Z1903 102),(R Z5561 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2709,Z7584,Z2709,Z2709⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4218,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1087,(R Z5131 u84 84),Z1087,Z1087⟩,⟨Z2243,Z5791,Z2243,Z2243⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z418 65),Z4495,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5252,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u63 Z2404 63),(R (R Z6819 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3355⟩,⟨⟨(R Z646 u93 93),Z4700,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1791,Z5477,Z1791,Z1791⟩,⟨Z2638,(R (R Z7302 u40 40) u104 104),Z2638,Z2638⟩,Z3707⟩,⟨⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5582 u93 93),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2758,(R (R Z7651 u28 28) u92 92),Z2758,Z2758⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4100,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5037,Z917,Z917⟩,⟨(R u121 Z2115 121),Z5688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R (R Z7759 u28 28) u40 40) u92 92) u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z268,Z4332,Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5163 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,Z5819,Z2280,Z2280⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z479 76),Z4594,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1663 1),Z5286,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R (R Z6922 u28 28) u92 92),Z2481,Z2481⟩,Z3443⟩,⟨⟨Z683,(R Z4916 u84 84),Z683,Z683⟩,⟨Z1828,Z5503,Z1828,Z1828⟩,⟨Z2668,(R (R Z7383 u40 40) u104 104),Z2668,Z2668⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R Z5064 u84 84),Z980,Z980⟩,⟨Z2180,Z5755,Z2180,Z2180⟩,⟨Z2864,(R (R Z7818 u40 40) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),(R Z4374 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1217 96),(R Z5185 u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2320 u61 61),Z5841,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R (R Z3123 u92 92) u122 122)⟩,⟨⟨(R u76 Z529 76),Z4628,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1720,Z5305,Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z7031,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3527⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4954,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1868,(R Z5547 u93 93),Z1868,Z1868⟩,⟨Z2684,(R (R Z7512 u28 28) u92 92),Z2684,Z2684⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4175 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z5099 u84 84),Z1072,Z1072⟩,⟨Z2222,Z5774,Z2222,Z2222⟩,Z2922⟩,⟨⟨(R u71 Z361 71),(R Z4409 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z5225 u93 93),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),Z5869,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4668,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u102 Z1755 102),Z5449,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2602,(R (R Z7238 u28 28) u92 92),Z2602,Z2602⟩,Z3641⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z4974 u93 93),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1914,(R Z5566 u93 93),Z1914,Z1914⟩,⟨(R Z2716 u84 84),(R (R (R (R Z7592 u28 28) u40 40) u92 92) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3863⟩⟩,⟨⟨⟨Z157,Z4229,Z157,Z157⟩,⟨Z1100,(R Z5135 u84 84),Z1100,Z1100⟩,⟨Z2248,Z5797,Z2248,Z2248⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1450 31),Z5256,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u63 Z2413 63),(R (R Z6841 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3384⟩,⟨⟨(R Z651 u93 93),Z4711,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1796,Z5482,Z1796,Z1796⟩,⟨Z2646,(R (R Z7333 u28 28) u92 92),Z2646,Z2646⟩,Z3713⟩,⟨⟨(R u65 Z854 65),Z5015,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z5665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2770 u125 125),(R (R Z7678 u40 40) u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4111,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,Z5042,Z954,Z954⟩,⟨(R u121 Z2123 121),Z5693,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2826,(R (R Z7763 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨(R u102 Z291 102),Z4342,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5169 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u76 Z2284 76),Z5824,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u90 Z483 90),Z4600,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1675 1),Z5290,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2502 u104 104),Z6978,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3458⟩,⟨⟨(R Z701 u94 94),Z4922,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1838,(R Z5523 u93 93),Z1838,Z1838⟩,⟨Z2672,Z7396,Z2672,Z2672⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4155 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z992 u28 28),(R Z5068 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2187 u122 122),Z5759,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2875 u127 127),(R (R Z7825 u40 40) u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4386 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),(R Z5208 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2342 u125 125),Z5847,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z574 76),Z4640,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u102 Z1739 102),(R Z5419 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2548 121),(R (R (R (R Z7132 u28 28) u40 40) u92 92) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩,⟨⟨(R u71 Z742 71),Z4959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,(R Z5552 u93 93),Z1885,Z1885⟩,⟨Z2694,(R (R Z7528 u28 28) u92 92),Z2694,Z2694⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5107 u84 84) u93 93),Z1076,Z1076⟩,⟨Z2230,Z5779,Z2230,Z2230⟩,(R Z2928 u104 104)⟩,⟨⟨(R u71 Z366 71),(R Z4414 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5229 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R (R Z6796 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3322⟩,⟨⟨Z603,Z4680,Z603,Z603⟩,⟨Z1762,Z5466,Z1762,Z1762⟩,⟨(R Z2611 u122 122),(R (R (R (R Z7252 u28 28) u40 40) u92 92) u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3647⟩,⟨⟨(R u1 Z814 1),Z4992,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1959 102),(R Z5570 u93 93),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2722,(R (R Z7596 u28 28) u92 92),Z2722,Z2722⟩,Z3874⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4236,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R Z5150 u84 84),Z1108,Z1108⟩,⟨Z2256,Z5802,Z2256,Z2256⟩,Z3018⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨(R u62 Z1509 62),Z5271,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2440,(R (R Z6846 u28 28) u92 92),Z2440,Z2440⟩,Z3390⟩,⟨⟨Z655,Z4716,Z655,Z655⟩,⟨Z1805,Z5486,Z1805,Z1805⟩,⟨Z2651,Z7340,Z2651,Z2651⟩,Z3722⟩,⟨⟨Z868,Z5019,Z868,Z868⟩,⟨(R u71 Z2016 71),Z5669,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2777 62),(R (R Z7713 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4122 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5048,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2131,Z5698,Z2131,Z2131⟩,⟨(R u63 Z2833 63),(R (R Z7767 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4348,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5175 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2288 76),Z5829,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z514 u12 12),Z4610,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1695 65),Z5295,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R (R Z6995 u28 28) u92 92),Z2507,Z2507⟩,Z3489⟩,⟨⟨(R u7 Z707 7),Z4929,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1854,(R Z5528 u93 93),Z1854,Z1854⟩,⟨Z2676,(R (R Z7451 u28 28) u92 92),Z2676,Z2676⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4164 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5088 u84 84) u93 93),Z1038,Z1038⟩,⟨Z2196,Z5764,Z2196,Z2196⟩,⟨Z2879,(R (R Z7836 u40 40) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u71 Z333 71),(R Z4394 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),Z5214,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2347 u125 125),Z5854,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z581 76),Z4651,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u102 Z1744 102),(R Z5427 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2566,Z7176,Z2566,Z2566⟩,Z3609⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4963,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u102 Z1898 102),(R Z5556 u93 93),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2700,Z7571,Z2700,Z2700⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4196,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1081,(R (R Z5111 u84 84) u93 93),Z1081,Z1081⟩,⟨Z2239,Z5784,Z2239,Z2239⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z389 1),Z4478,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5233 u93 93),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u126 Z2393 126),Z6811,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3337⟩,⟨⟨Z625,Z4688,Z625,Z625⟩,⟨Z1787,Z5471,Z1787,Z1787⟩,⟨Z2620,(R (R Z7283 u40 40) u104 104),Z2620,Z2620⟩,Z3665⟩,⟨⟨(R u1 Z830 1),Z4996,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5577 u93 93),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2740 u61 61),(R (R (R (R Z7647 u28 28) u40 40) u92 92) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4244,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5154 u84 84),Z1121,Z1121⟩,⟨(R u76 Z2272 76),Z5807,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z462 u12 12),Z4571,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u31 Z1574 31) u32 32),Z5275,(R (R u31 Z1574 31) u32 32),(R (R u31 Z1574 31) u32 32)⟩,⟨(R Z2451 u127 127),(R (R Z6864 u40 40) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3417⟩,⟨⟨Z663,(R Z4906 u84 84),Z663,Z663⟩,⟨Z1815,Z5491,Z1815,Z1815⟩,⟨Z2660,(R (R Z7356 u28 28) u92 92),Z2660,Z2660⟩,Z3738⟩,⟨⟨(R u90 Z895 90),Z5026,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u71 Z2022 71),Z5674,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),(R (R Z7747 u28 28) u92 92),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4086,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,Z5033,Z909,Z909⟩,⟨(R u57 Z2093 57),Z5681,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2809 126),(R (R (R (R Z7754 u28 28) u40 40) u92 92) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5160 u84 84),Z1129,Z1129⟩,⟨(R u76 Z2277 76),Z5814,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u90 Z472 90),Z4583,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z5282,(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨Z2461,(R (R Z6891 u28 28) u92 92),Z2461,Z2461⟩,Z3427⟩,⟨⟨Z677,(R Z4913 u84 84),Z677,Z677⟩,⟨Z1822,Z5497,Z1822,Z1822⟩,⟨Z2665,(R (R Z7361 u28 28) u92 92),Z2665,Z2665⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4135 u84 84) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R (R Z5059 u84 84) u93 93),Z974,Z974⟩,⟨(R Z2162 u58 58),Z5705,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2855,(R (R Z7809 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z321 71),Z4362,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,(R Z5181 u84 84),Z1195,Z1195⟩,⟨(R Z2316 u61 61),Z5838,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨(R u76 Z523 76),Z4616,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),Z5301,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z7012,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),Z4934,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1865 u104 104),(R Z5544 u93 93),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2681,Z7490,Z2681,Z2681⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4171 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R Z5096 u84 84),Z1053,Z1053⟩,⟨Z2217,Z5770,Z2217,Z2217⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z7844 u40 40) u104 104),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4403 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5219,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2360 62),Z5863,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4663,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1752,Z5446,Z1752,Z1752⟩,⟨(R Z2586 u58 58),(R (R Z7205 u28 28) u92 92),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3632⟩,⟨⟨(R u76 Z797 76),(R Z4971 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1905 102),(R Z5562 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2713,Z7587,Z2713,Z2713⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4219,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1097,(R Z5132 u84 84),Z1097,Z1097⟩,⟨Z2244,Z5793,Z2244,Z2244⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z421 65),Z4496,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u95 95),Z5253,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 Z2407 63),Z6822,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3373⟩,⟨⟨Z647,Z4702,Z647,Z647⟩,⟨Z1792,Z5478,Z1792,Z1792⟩,⟨Z2640,Z7304,Z2640,Z2640⟩,Z3708⟩,⟨⟨(R u65 Z849 65),Z5012,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5584 u93 93),Z1977,Z1977⟩,⟨(R Z2766 u125 125),(R (R Z7668 u40 40) u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4103,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,Z5038,Z926,Z926⟩,⟨(R u121 Z2117 121),Z5689,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2816 126),(R (R (R (R Z7760 u28 28) u40 40) u92 92) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4334,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5165 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2281 76),Z5820,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4596,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u1 Z1666 1),Z5287,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2486,Z6928,Z2486,Z2486⟩,Z3451⟩,⟨⟨Z687,(R Z4917 u84 84),Z687,Z687⟩,⟨Z1832,Z5504,Z1832,Z1832⟩,⟨Z2669,Z7385,Z2669,Z2669⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5065 u84 84),Z982,Z982⟩,⟨(R Z2183 u122 122),Z5756,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2872 u127 127),Z7822,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4376 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1222 96),(R Z5187 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2321 u61 61),Z5843,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u62 Z3191 62)⟩,⟨⟨Z535,Z4631,Z535,Z535⟩,⟨Z1726,Z5307,Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3528⟩,⟨⟨(R u71 Z733 71),Z4956,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1869 u104 104),(R Z5548 u93 93),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2685,(R (R Z7517 u40 40) u104 104),Z2685,Z2685⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u93 93),(R Z5100 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2223,Z5775,Z2223,Z2223⟩,(R Z2925 u104 104)⟩,⟨⟨(R u71 Z362 71),(R Z4411 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5226 u93 93),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u126 Z2380 126),(R (R Z6754 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3317⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4675,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u102 Z1756 102),Z5450,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2607 u122 122),(R (R Z7243 u40 40) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3642⟩,⟨⟨(R u76 Z802 76),(R Z4975 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1923,(R Z5567 u93 93),Z1923,Z1923⟩,⟨(R Z2717 u84 84),(R (R Z7593 u28 28) u92 92),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4231,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1101,(R Z5136 u84 84),Z1101,Z1101⟩,⟨Z2250,Z5798,Z2250,Z2250⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z428 65),Z4508,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1458 31),Z5268,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2428,(R (R (R (R Z6843 u28 28) u40 40) u92 92) u104 104),Z2428,Z2428⟩,Z3385⟩,⟨⟨Z652,Z4712,Z652,Z652⟩,⟨Z1797,Z5483,Z1797,Z1797⟩,⟨Z2647,Z7337,Z2647,Z2647⟩,Z3716⟩,⟨⟨(R u65 Z856 65),Z5016,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z5666,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2771 u125 125),(R (R (R (R Z7692 u28 28) u40 40) u92 92) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z5043,Z958,Z958⟩,⟨(R u121 Z2125 121),Z5694,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z2827 63),(R (R Z7764 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4343,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1158 71),(R Z5170 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2285,Z5825,Z2285,Z2285⟩,(R Z3069 u127 127)⟩,⟨⟨(R u90 Z485 90),Z4602,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1689 65),Z5292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u104 104),Z6981,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3469⟩,⟨⟨(R Z702 u94 94),(R Z4923 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1848,(R Z5524 u93 93),Z1848,Z1848⟩,⟨Z2673,Z7433,Z2673,Z2673⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4156 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z994 u28 28),(R Z5069 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2188 u122 122),Z5761,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2876 u127 127),(R (R Z7826 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4388 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5210,Z1235,Z1235⟩,⟨(R Z2344 u125 125),Z5848,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z576 76),Z4642,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1740,(R Z5423 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2550 121),(R (R Z7133 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3589⟩,⟨⟨(R u71 Z746 71),Z4960,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,(R Z5553 u93 93),Z1888,Z1888⟩,⟨Z2695,(R (R Z7529 u28 28) u92 92),Z2695,Z2695⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4183 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5108 u84 84) u93 93),Z1077,Z1077⟩,⟨Z2236,Z5780,Z2236,Z2236⟩,(R Z2929 u104 104)⟩,⟨⟨(R u71 Z368 71),(R Z4415 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 Z1353 31),(R Z5230 u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6802,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3323⟩,⟨⟨Z605,Z4683,Z605,Z605⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R Z2612 u122 122),(R (R Z7253 u28 28) u92 92),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),Z4993,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1960 102),(R Z5572 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2723,Z7612,Z2723,Z2723⟩,Z3875⟩⟩,⟨⟨⟨Z194,Z4239,Z194,Z194⟩,⟨Z1114,(R Z5151 u84 84),Z1114,Z1114⟩,⟨Z2259,Z5803,Z2259,Z2259⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z447,Z4564,Z447,Z447⟩,⟨(R u62 Z1510 62),Z5272,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2448 u127 127),(R (R Z6847 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3412⟩,⟨⟨Z657,Z4723,Z657,Z657⟩,⟨Z1808,Z5488,Z1808,Z1808⟩,⟨Z2656,Z7341,Z2656,Z2656⟩,Z3733⟩,⟨⟨Z877,Z5021,Z877,Z877⟩,⟨(R u71 Z2018 71),Z5670,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2781 62),(R (R Z7723 u40 40) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z5049,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2136,Z5699,Z2136,Z2136⟩,⟨(R u63 Z2836 63),(R (R Z7768 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4352,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5176 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2289,Z5830,Z2289,Z2289⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z515 u12 12),Z4611,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R (R (R (R Z6996 u28 28) u40 40) u92 92) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3491⟩,⟨⟨(R u7 Z710 7),Z4930,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1858,(R Z5529 u93 93),Z1858,Z1858⟩,⟨Z2677,(R (R Z7463 u40 40) u104 104),Z2677,Z2677⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,(R Z5090 u84 84),Z1041,Z1041⟩,⟨Z2198,Z5765,Z2198,Z2198⟩,⟨Z2882,Z7837,Z2882,Z2882⟩⟩,⟨⟨Z334,(R Z4396 u93 93),Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5215,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2348,Z5855,Z2348,Z2348⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u76 Z583 76),Z4652,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1746,(R Z5428 u93 93),Z1746,Z1746⟩,⟨Z2572,(R (R Z7178 u28 28) u92 92),Z2572,Z2572⟩,Z3610⟩,⟨⟨(R Z780 u12 12),Z4964,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1899 102),(R Z5557 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2703,Z7577,Z2703,Z2703⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5112 u84 84) u93 93),Z1082,Z1082⟩,⟨Z2240,Z5786,Z2240,Z2240⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z392 1),Z4484,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5248,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6812,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3351⟩,⟨⟨Z629,Z4695,Z629,Z629⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨Z2623,(R (R Z7284 u40 40) u104 104),Z2623,Z2623⟩,Z3666⟩,⟨⟨(R u65 Z840 65),Z4997,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5578 u93 93),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2741 u61 61),(R (R Z7648 u28 28) u92 92),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5155 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2273,Z5808,Z2273,Z2273⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4576,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u96 Z1652 96),Z5277,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2452 u127 127),Z6866,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3420⟩,⟨⟨Z664,(R (R Z4907 u84 84) u93 93),Z664,Z664⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨Z2661,(R (R (R (R Z7357 u28 28) u40 40) u92 92) u104 104),Z2661,Z2661⟩,Z3739⟩,⟨⟨Z897,Z5029,Z897,Z897⟩,⟨(R u71 Z2023 71),Z5676,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2800 126),(R (R (R (R Z7749 u28 28) u40 40) u92 92) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4092,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),Z5034,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2095 57),Z5685,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7756 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z261,Z4324,Z261,Z261⟩,⟨(R u7 Z1132 7),(R Z5161 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2278 76),Z5817,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u90 Z476 90),Z4584,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5283,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6907 u28 28) u92 92),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3430⟩,⟨⟨Z679,(R Z4914 u84 84),Z679,Z679⟩,⟨Z1826,Z5500,Z1826,Z1826⟩,⟨Z2666,(R (R Z7372 u40 40) u104 104),Z2666,Z2666⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4136 u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R Z5061 u84 84),Z976,Z976⟩,⟨Z2173,Z5753,Z2173,Z2173⟩,⟨Z2857,(R (R Z7810 u40 40) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),Z4363,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1201,(R Z5183 u84 84),Z1201,Z1201⟩,⟨(R Z2318 u61 61),Z5839,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨(R u76 Z525 76),Z4624,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1706,Z5303,Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R (R Z7027 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3522⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4935,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1866 u104 104),(R Z5545 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2682,(R (R Z7491 u28 28) u92 92),Z2682,Z2682⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4172 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R Z5097 u84 84),Z1056,Z1056⟩,⟨Z2219,Z5771,Z2219,Z2219⟩,⟨Z2911,(R (R Z7845 u40 40) u104 104),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z340 7),(R Z4404 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1322 90),Z5220,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2364 62),Z5864,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4666,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨Z2590,(R (R Z7217 u28 28) u92 92),Z2590,Z2590⟩,Z3633⟩,⟨⟨(R u96 Z798 96),(R Z4972 u93 93),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1908,(R Z5563 u93 93),Z1908,Z1908⟩,⟨(R Z2714 u84 84),(R (R Z7590 u28 28) u92 92),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4223,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1098,(R Z5133 u84 84),Z1098,Z1098⟩,⟨Z2245,Z5794,Z2245,Z2245⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z422 65),Z4500,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1448 31),Z5254,(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u63 Z2409 63),(R (R Z6829 u28 28) u92 92),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3375⟩,⟨⟨(R Z649 u93 93),Z4703,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1793,Z5479,Z1793,Z1793⟩,⟨Z2643,Z7316,Z2643,Z2643⟩,Z3710⟩,⟨⟨(R u65 Z851 65),Z5013,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z5663,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2767 u125 125),Z7672,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5039,Z935,Z935⟩,⟨(R u121 Z2119 121),Z5690,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R (R (R Z7761 u28 28) u40 40) u92 92) u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z270 u38 38),Z4336,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5166 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2282,Z5821,Z2282,Z2282⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z481 76),Z4598,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1669 1),Z5288,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2487,(R (R Z6961 u28 28) u92 92),Z2487,Z2487⟩,Z3452⟩,⟨⟨Z689,(R Z4918 u84 84),Z689,Z689⟩,⟨Z1833,Z5506,Z1833,Z1833⟩,⟨Z2670,(R (R Z7388 u40 40) u104 104),Z2670,Z2670⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4151 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z5066 u84 84),Z986,Z986⟩,⟨(R Z2185 u122 122),Z5757,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2873 u127 127),(R (R Z7823 u40 40) u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4382 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1223 96),(R Z5188 u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2332,Z5844,Z2332,Z2332⟩,(R u62 Z3192 62)⟩,⟨⟨Z545,Z4636,Z545,Z545⟩,⟨(R Z1734 u38 38),Z5308,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2544 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3531⟩,⟨⟨(R u71 Z736 71),Z4957,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1870 u104 104),(R Z5549 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2686,Z7518,Z2686,Z2686⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4178 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u93 93),(R (R Z5103 u84 84) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2224,Z5776,Z2224,Z2224⟩,Z2926⟩,⟨⟨(R u71 Z363 71),(R Z4412 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5227 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6758,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3319⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨(R u102 Z1757 102),Z5451,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2608 u122 122),(R (R Z7249 u28 28) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3644⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z4976 u93 93),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u102 Z1956 102),(R Z5568 u93 93),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2718 u84 84),(R (R Z7594 u28 28) u92 92),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3868⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4232,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,(R Z5148 u84 84),Z1103,Z1103⟩,⟨Z2253,Z5799,Z2253,Z2253⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z430 65),Z4554,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1461 31),Z5269,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2429,(R (R Z6844 u28 28) u92 92),Z2429,Z2429⟩,Z3386⟩,⟨⟨Z653,Z4713,Z653,Z653⟩,⟨Z1799,Z5484,Z1799,Z1799⟩,⟨Z2648,(R (R Z7338 u40 40) u104 104),Z2648,Z2648⟩,Z3718⟩,⟨⟨Z859,Z5017,Z859,Z859⟩,⟨(R u7 Z1996 7),Z5667,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,(R (R Z7693 u28 28) u92 92),Z2772,Z2772⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4115,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z5044,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2126 121),Z5695,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2829,(R (R Z7765 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u102 Z293 102),Z4344,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1161 71),(R Z5172 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2286 76),Z5826,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3071⟩,⟨⟨(R u90 Z486 90),Z4603,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1692 65),Z5293,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u104 104),(R (R Z6982 u28 28) u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3470⟩,⟨⟨(R Z703 u94 94),Z4927,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1852,(R Z5525 u93 93),Z1852,Z1852⟩,⟨Z2674,(R (R (R (R Z7448 u28 28) u40 40) u92 92) u104 104),Z2674,Z2674⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4160 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5070 u84 84),Z1023,Z1023⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨(R Z2877 u127 127),(R (R Z7833 u40 40) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4391 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5212,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2345 u125 125),Z5850,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z577 76),Z4643,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1741,(R Z5424 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2551 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3591⟩,⟨⟨(R u71 Z749 71),Z4961,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1893 u38 38),(R Z5554 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2697,Z7567,Z2697,Z2697⟩,Z3830⟩⟩,⟨⟨⟨Z88,(R Z4184 u84 84),Z88,Z88⟩,⟨Z1078,(R (R Z5109 u84 84) u93 93),Z1078,Z1078⟩,⟨Z2237,Z5781,Z2237,Z2237⟩,(R Z2930 u104 104)⟩,⟨⟨(R Z386 u104 104),(R Z4416 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u31 Z1358 31),(R Z5231 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u126 Z2390 126),Z6806,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3328⟩,⟨⟨Z609,Z4684,Z609,Z609⟩,⟨Z1779,Z5468,Z1779,Z1779⟩,⟨Z2613,(R (R Z7254 u28 28) u92 92),Z2613,Z2613⟩,Z3661⟩,⟨⟨(R u1 Z823 1),Z4994,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1968 102),(R Z5574 u93 93),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2729,Z7622,Z2729,Z2729⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4240,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5152 u84 84),Z1115,Z1115⟩,⟨Z2269,Z5804,Z2269,Z2269⟩,(R u57 Z3020 57)⟩,⟨⟨Z458,Z4567,Z458,Z458⟩,⟨(R u62 Z1520 62),Z5273,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2449,(R (R Z6858 u40 40) u104 104),Z2449,Z2449⟩,Z3413⟩,⟨⟨Z658,Z4724,Z658,Z658⟩,⟨Z1813,Z5489,Z1813,Z1813⟩,⟨Z2657,Z7342,Z2657,Z2657⟩,Z3735⟩,⟨⟨(R Z888 u26 26),Z5022,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u71 Z2019 71),Z5672,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2783 62),(R (R Z7726 u40 40) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5052,Z969,Z969⟩,⟨Z2151,Z5700,Z2151,Z2151⟩,⟨Z2848,(R (R Z7798 u40 40) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),Z4356,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5178 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z5832,Z2295,Z2295⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z518 u12 12),Z4612,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1700 65),Z5298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R (R Z6997 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3500⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4931,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1859,(R Z5530 u93 93),Z1859,Z1859⟩,⟨Z2678,(R (R Z7469 u40 40) u104 104),Z2678,Z2678⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4167 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5092 u84 84),Z1044,Z1044⟩,⟨Z2207,Z5766,Z2207,Z2207⟩,⟨Z2885,Z7838,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z335 7),(R Z4397 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5216,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2351 62),Z5857,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z585 76),Z4655,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u102 Z1749 102),(R Z5429 u93 93),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2581 u58 58),(R (R Z7192 u28 28) u92 92),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3611⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4967 u93 93),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u102 Z1900 102),(R Z5559 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2704,(R (R Z7578 u28 28) u92 92),Z2704,Z2704⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4208,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1084,(R (R Z5113 u84 84) u93 93),Z1084,Z1084⟩,⟨Z2241,Z5789,Z2241,Z2241⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z398 1),Z4486,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5249,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,Z3352⟩,⟨⟨Z632,Z4696,Z632,Z632⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨Z2634,(R (R Z7286 u40 40) u104 104),Z2634,Z2634⟩,Z3668⟩,⟨⟨(R u65 Z843 65),Z4998,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5579 u93 93),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2743 u61 61),(R (R Z7649 u28 28) u92 92),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5157 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2274,Z5809,Z2274,Z2274⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4579,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),Z5278,(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96)⟩,⟨(R Z2453 u127 127),Z6868,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3422⟩,⟨⟨Z666,(R Z4909 u84 84),Z666,Z666⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨Z2662,(R (R Z7358 u28 28) u92 92),Z2662,Z2662⟩,Z3756⟩,⟨⟨(R u90 Z899 90),Z5030,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2083,Z5677,Z2083,Z2083⟩,⟨(R u126 Z2803 126),(R (R Z7750 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4096,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z913 u84 84),Z5036,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2112 121),Z5687,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2813 126),(R (R Z7757 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z264,Z4330,Z264,Z264⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5162 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2279,Z5818,Z2279,Z2279⟩,(R u121 Z3046 121)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4590,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1659,Z5285,Z1659,Z1659⟩,⟨(R Z2477 u64 64),Z6920,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3441⟩,⟨⟨Z680,(R Z4915 u84 84),Z680,Z680⟩,⟨Z1827,Z5501,Z1827,Z1827⟩,⟨Z2667,(R (R Z7378 u40 40) u104 104),Z2667,Z2667⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z977,(R Z5063 u84 84),Z977,Z977⟩,⟨Z2177,Z5754,Z2177,Z2177⟩,⟨Z2863,(R (R Z7811 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),Z4364,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1210 96),(R Z5184 u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2319 u61 61),Z5840,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u76 Z526 76),Z4627,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1712,Z5304,Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R (R Z7029 u40 40) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3524⟩,⟨⟨(R u7 Z723 7),(R Z4952 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1867 u104 104),(R Z5546 u93 93),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2683,Z7497,Z2683,Z2683⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4174 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R Z5098 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2220,Z5772,Z2220,Z2220⟩,⟨Z2917,Z7851,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z342 7),(R Z4408 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5223 u93 93),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R u62 Z2367 62),Z5866,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4667,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨Z2599,(R (R Z7233 u40 40) u104 104),Z2599,Z2599⟩,Z3635⟩,⟨⟨(R u96 Z800 96),(R Z4973 u93 93),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1909,(R Z5564 u93 93),Z1909,Z1909⟩,⟨(R Z2715 u84 84),(R (R Z7591 u28 28) u92 92),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3862⟩⟩,⟨⟨⟨Z141,Z4227,Z141,Z141⟩,⟨Z1099,(R Z5134 u84 84),Z1099,Z1099⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z424 65),Z4504,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1449 31),Z5255,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2411 63),Z6835,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3382⟩,⟨⟨(R Z650 u93 93),Z4704,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1794,Z5481,Z1794,Z1794⟩,⟨Z2644,(R (R Z7322 u28 28) u92 92),Z2644,Z2644⟩,Z3712⟩,⟨⟨(R u65 Z853 65),Z5014,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z5664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2769 u125 125),Z7676,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4108,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨(R u121 Z2121 121),Z5691,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2825,(R (R (R (R Z7762 u28 28) u40 40) u92 92) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u102 Z289 102),Z4340,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1145 7),(R Z5168 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2283 76),Z5823,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4599,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u1 Z1672 1),Z5289,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u104 104),(R (R Z6972 u28 28) u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3456⟩,⟨⟨(R Z699 u94 94),(R Z4919 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1834,(R Z5522 u93 93),Z1834,Z1834⟩,⟨Z2671,(R (R Z7389 u40 40) u104 104),Z2671,Z2671⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4154 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R Z5067 u84 84),Z989,Z989⟩,⟨(R Z2186 u122 122),Z5758,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2874,(R (R Z7824 u40 40) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z328 71),(R Z4384 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1228 96),(R Z5190 u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2336,Z5845,Z2336,Z2336⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z573 76),Z4639,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1735 u38 38),Z5310,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2547 121),Z7114,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3534⟩,⟨⟨(R u71 Z740 71),Z4958,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R Z5551 u93 93),Z1871,Z1871⟩,⟨Z2693,(R (R (R (R Z7526 u28 28) u40 40) u92 92) u104 104),Z2693,Z2693⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4180 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u93 93),(R (R Z5105 u84 84) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2226,Z5777,Z2226,Z2226⟩,(R Z2927 u104 104)⟩,⟨⟨(R u71 Z365 71),(R Z4413 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z5228 u93 93),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z6772,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3321⟩,⟨⟨Z602,Z4679,Z602,Z602⟩,⟨Z1758,Z5452,Z1758,Z1758⟩,⟨(R Z2610 u122 122),(R (R Z7250 u28 28) u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3645⟩,⟨⟨(R u96 Z804 96),(R Z4977 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u102 Z1957 102),(R Z5569 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2719,(R (R Z7595 u28 28) u92 92),Z2719,Z2719⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4235,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1105,(R Z5149 u84 84),Z1105,Z1105⟩,⟨Z2254,Z5800,Z2254,Z2254⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z431 65),Z4556,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u61 61),Z5270,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2438,(R (R Z6845 u28 28) u92 92),Z2438,Z2438⟩,Z3388⟩,⟨⟨Z654,Z4715,Z654,Z654⟩,⟨Z1803,Z5485,Z1803,Z1803⟩,⟨Z2649,Z7339,Z2649,Z2649⟩,Z3719⟩,⟨⟨Z864,Z5018,Z864,Z864⟩,⟨(R u7 Z1997 7),Z5668,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2774 62),(R (R Z7695 u28 28) u92 92),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5045,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2830 63),(R (R Z7766 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z294,Z4347,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5173 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),Z5828,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z493,Z4604,Z493,Z493⟩,⟨(R u65 Z1694 65),Z5294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u104 104),(R (R Z6993 u28 28) u92 92),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3471⟩,⟨⟨(R Z704 u94 94),Z4928,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1853,(R Z5526 u93 93),Z1853,Z1853⟩,⟨Z2675,(R (R Z7450 u28 28) u92 92),Z2675,Z2675⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4163 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5071 u84 84),Z1032,Z1032⟩,⟨Z2194,Z5763,Z2194,Z2194⟩,⟨Z2878,(R (R Z7834 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),(R Z4392 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),Z5213,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2346 u125 125),Z5853,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z579 76),Z4644,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u102 Z1743 102),(R Z5425 u93 93),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2560,Z7173,Z2560,Z2560⟩,Z3596⟩,⟨⟨Z758,Z4962,Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z5555 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2698,(R (R Z7568 u28 28) u92 92),Z2698,Z2698⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4195,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5110 u84 84) u93 93),Z1079,Z1079⟩,⟨Z2238,Z5783,Z2238,Z2238⟩,(R u57 Z2939 57)⟩,⟨⟨Z387,Z4474,Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5232 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6808 u28 28) u92 92),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3335⟩,⟨⟨Z620,Z4687,Z620,Z620⟩,⟨Z1782,Z5470,Z1782,Z1782⟩,⟨Z2619,(R (R Z7255 u28 28) u92 92),Z2619,Z2619⟩,Z3663⟩,⟨⟨(R u1 Z828 1),Z4995,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5575 u93 93),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2735,(R (R Z7633 u28 28) u92 92),Z2735,Z2735⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4243,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5153 u84 84),Z1118,Z1118⟩,⟨Z2270,Z5805,Z2270,Z2270⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4568,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5274,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2450 u127 127),Z6863,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3415⟩,⟨⟨Z660,(R Z4904 u84 84),Z660,Z660⟩,⟨Z1814,Z5490,Z1814,Z1814⟩,⟨Z2659,Z7349,Z2659,Z2659⟩,Z3737⟩,⟨⟨(R Z889 u26 26),Z5023,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u71 Z2021 71),Z5673,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2787 62),(R (R (R (R Z7743 u28 28) u40 40) u92 92) u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4132 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z5054,Z971,Z971⟩,⟨(R Z2157 u58 58),Z5702,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z2852,Z7804,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z319 71),Z4359,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5179 u84 84),Z1182,Z1182⟩,⟨Z2306,Z5833,Z2306,Z2306⟩,Z3114⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨(R u65 Z1701 65),Z5299,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R (R Z6998 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3512⟩,⟨⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1860,(R Z5542 u93 93),Z1860,Z1860⟩,⟨Z2679,(R (R Z7479 u40 40) u104 104),Z2679,Z2679⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4168 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5094 u84 84),Z1046,Z1046⟩,⟨Z2210,Z5768,Z2210,Z2210⟩,⟨(R (R Z2899 u40 40) u64 64),Z7842,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4399 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5217,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2354 62),Z5858,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z587 76),Z4656,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u102 Z1750 102),Z5444,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2582 u58 58),(R (R Z7197 u40 40) u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3613⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z4969 u93 93),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u102 Z1902 102),(R Z5560 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2706,Z7582,Z2706,Z2706⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4215,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,(R Z5128 u84 84),Z1086,Z1086⟩,⟨Z2242,Z5790,Z2242,Z2242⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z415 65),Z4494,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u92 92),Z5251,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2402,Z6817,Z2402,Z2402⟩,Z3353⟩,⟨⟨Z638,Z4699,Z638,Z638⟩,⟨Z1790,Z5476,Z1790,Z1790⟩,⟨Z2635,(R (R Z7297 u28 28) u92 92),Z2635,Z2635⟩,Z3670⟩,⟨⟨(R u65 Z845 65),Z4999,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1975 102),(R Z5581 u93 93),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2744 u61 61),(R (R Z7650 u28 28) u92 92),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4314 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5158 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2275 76),Z5811,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4580,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),Z5279,(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96)⟩,⟨Z2454,(R (R Z6874 u40 40) u104 104),Z2454,Z2454⟩,Z3424⟩,⟨⟨Z669,(R Z4911 u84 84),Z669,Z669⟩,⟨Z1820,Z5495,Z1820,Z1820⟩,⟨Z2663,(R (R Z7359 u28 28) u92 92),Z2663,Z2663⟩,Z3759⟩,⟨⟨(R u90 Z907 90),Z5031,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7752 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27155 ok27155)
