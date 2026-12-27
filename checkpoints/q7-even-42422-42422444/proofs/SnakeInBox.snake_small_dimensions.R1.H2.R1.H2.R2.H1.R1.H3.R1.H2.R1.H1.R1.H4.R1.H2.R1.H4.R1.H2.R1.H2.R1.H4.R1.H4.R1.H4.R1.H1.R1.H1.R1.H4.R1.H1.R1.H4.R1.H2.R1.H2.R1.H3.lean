import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s29747 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 90117) (lf 90117)) (node (lf 6375596059) (lf 7084324427007554584600) (lf 6375596059) (lf 6375596059)) (node (lf 17114325175) (lf 9371927879724791709760) (lf 17114325175) (lf 17114325175)) (node (lf 15504007331) (lf 6272586620770541846548) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 1315079680977813508) (lf 1080949679992504348) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7046995977) (lf 5682227753418909384712) (lf 7046995977) (lf 7046995977)) (node (lf 61030076604459) (lf 7969741119849947774998) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 1080949679992307723) (lf 1543675923) (lf 1543675923)) (node (lf 3288702989) (lf 9150449846254446313516) (lf 3288702989) (lf 3288702989)) (node (lf 48933972369429) (lf 7231862342004387381256) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 8560289133987883630618) (lf 974947) (lf 974947))) (node (node (lf 10330573015638421438472) (lf 1008911878707740736) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1466515) (lf 1080980466318344244) (lf 1466515) (lf 1466515)) (node (lf 1558297154224209946) (lf 7969660049559096819724) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 972885284000301124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3457347) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 7084369463003828371480) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272048) (lf 1117009263874179148) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616135) (lf 8560054943508725055508) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15503581351) (lf 1008892084881031196) (lf 15503581351) (lf 15503581351)) (node (lf 1053955576127045770) (lf 6051198663690790535176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071985919098699946) (lf 7969876227838769135638) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 29139004465171) (lf 1008900880973791243) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 8634058105779951190060) (lf 3288719399) (lf 3288719399)) (node (lf 990909030104334484) (lf 7305676339897124077576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 828753601907441700) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428072601) (lf 128649974611979) (lf 119309428072601) (lf 119309428072601)) (node (lf 135802505322647) (lf 1117019159478976564) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 6493947545257412608012) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 8560262135479863541828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 9150539907251877609496) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 8634112170965712289876) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7969876226739257507860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 819738704125280280) (lf 1187975) (lf 1187975)) (node (lf 15637815461) (lf 8855473069064303984668) (lf 15637815461) (lf 15637815461)) (node (lf 7449731147) (lf 6124994647185017716744) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 7453223280784909303834) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 702645114753925252) (lf 5100699659) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226791) (lf 9372026947921477763116) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568621060294) (lf 7231979435594699227144) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693419988264484952) (lf 909828290939273254) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14698143899) (lf 1008926169741606923) (lf 14698143899) (lf 14698143899)) (node (lf 16711622809) (lf 1080963973643862070) (lf 16711622809) (lf 16711622809)) (node (lf 14967070927) (lf 8191120057635816423436) (lf 14967070927) (lf 14967070927)) (lf 3195163))) (node (node (node (lf 188423) (lf 3228009) (lf 188423) (lf 188423)) (node (lf 3422871587) (lf 7822194192156302082076) (lf 3422871587) (lf 3422871587)) (node (lf 15503843527) (lf 9371981940512506298464) (lf 15503843527) (lf 15503843527)) (node (lf 7584161895) (lf 7305604289999667413014) (lf 7584161895) (lf 7584161895))) (node (node (lf 2214731789) (lf 774704900767711239) (lf 2214731789) (lf 2214731789)) (node (lf 90068884478223274941366282) (lf 1116987273641361452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 925793) (lf 7231817306008113594376) (lf 925793) (lf 925793)) (node (lf 9372026984762365821102) (lf 8781415875692177211418) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282175639) (lf 864791188308672523) (lf 12282175639) (lf 12282175639)) (node (lf 11879686289) (lf 1053947873035026484) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 8191327221019652587528) (lf 8120901657) (lf 8120901657)) (node (lf 1720444884563509310) (lf 7969885246033140170794) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223348365) (lf 1117019160485757030) (lf 88521223348365) (lf 88521223348365)) (node (lf 368669) (lf 954868679756578880) (lf 368669) (lf 368669)) (node (lf 123709958095064) (lf 8191264172823892541452) (lf 123709958095064) (lf 123709958095064)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 10805829787) (lf 8855211858086892765208) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588483047582) (lf 9371954901322555981888) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906660549) (lf 7969687075554907602964) (lf 15906660549) (lf 15906660549))) (node (node (lf 1400971) (lf 3539315) (lf 1400971) (lf 1400971)) (node (lf 11611185285) (lf 7822239228152575868956) (lf 11611185285) (lf 11611185285)) (node (lf 7047159817) (lf 6272523563778688778248) (lf 7047159817) (lf 7047159817)) (node (lf 1630361895557480490) (lf 7969759134248457289750) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5570256915) (lf 94561490010119) (lf 5570256915) (lf 5570256915)) (node (lf 130304007577771) (lf 1008900880974053420) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522515988) (lf 8560027915313891016712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811059) (lf 7305676353091263610912) (lf 811059) (lf 811059))) (node (node (lf 101715631349911) (lf 1053947875249963072) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307680279) (lf 1035947767908483124) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733373595) (lf 5682272791614206427148) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 999907981276201030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 87045020344130017658339344) (lf 8265006119719660945432) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 1080983764853276748) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 7305703368091958116372) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 253969) (lf 3473791) (lf 253969) (lf 253969)) (node (lf 11879637157) (lf 1116978477548535836) (lf 11879637157) (lf 11879637157)) (node (lf 5167996997) (lf 828743704423596040) (lf 5167996997) (lf 5167996997)) (node (lf 1974509) (lf 8191246163922941165590) (lf 1974509) (lf 1974509))) (node (node (lf 46732801155093) (lf 1053936880133685292) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 8486511174787770613804) (lf 4228243499) (lf 4228243499)) (node (lf 14967054535) (lf 828759097586614280) (lf 14967054535) (lf 14967054535)) (node (lf 7986798647) (lf 7305766427282834440228) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161576596) (lf 136347495530507) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 1144042956669141044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8559982881516640485388) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 8781623065464292442182) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 8855446045267516456984) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 9371999948313946046548) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 8191246162823429537812) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 83567984181259) (lf 1302667) (lf 1302667)) (node (lf 12416589961) (lf 9371999917527620468764) (lf 12416589961) (lf 12416589961)) (node (lf 13893198023) (lf 7231799291609604079624) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 828753601236353050) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954848892909928580) (lf 116557561364532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737416622125) (lf 954863182198259764) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568620961942) (lf 7453367386077380771848) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 136904835801273) (lf 1071957877524906022) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236565) (lf 1144034160575987723) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819194011) (lf 8855392018564662329398) (lf 12819194011) (lf 12819194011)) (node (lf 17114587343) (lf 7453277316283856453644) (lf 17114587343) (lf 17114587343)) (lf 3326235))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 8633850931400998748188) (lf 12013838499) (lf 12013838499)) (node (lf 4765294601) (lf 9372026976508780085344) (lf 4765294601) (lf 4765294601)) (node (lf 16175145191) (lf 8781343815899115896854) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473609) (lf 819740897712504843) (lf 3288473609) (lf 3288473609)) (node (lf 11611234467) (lf 8264961094718503436332) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 8559982879317617229832) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 8560081968405024210970) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 981884780365135883) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 116553870311476) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950553) (lf 5534689831825006821388) (lf 16711950553) (lf 16711950553)) (node (lf 140204243271870) (lf 1044936280431722544) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 720662262378037388) (lf 1117024657037197323) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956087) (lf 1053947873035124800) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709823844512) (lf 6051207677487115059220) (lf 123709823844512) (lf 123709823844512)) (lf 3195179)))) (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 10671579287) (lf 864774695634239512) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 9371981922920320254016) (lf 35738356162593) (lf 35738356162593)) (node (lf 15637979301) (lf 8560009907512451268628) (lf 15637979301) (lf 15637979301))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1368103) (lf 7822284264148849655836) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 7453115184498247565320) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 7969786155846221561878) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 864785690750451719) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 1116987273641558060) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 7231871349203642138632) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 891813892027105312) (lf 2023635) (lf 2023635))) (node (node (lf 119309428007063) (lf 1144019866924613643) (lf 119309428007063) (lf 119309428007063)) (node (lf 11437260579116744491030) (lf 1144034160575987764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867210) (lf 7305586270103599759372) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 1044957171689521246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 1035911484024651800) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 1080990361923141708) (lf 6644359235) (lf 6644359235)) (node (lf 108203214782563847118798886) (lf 855785094202769428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 9060319243) (lf 385035) (lf 385035)) (node (lf 12416589991) (lf 9150539909450900865052) (lf 12416589991) (lf 12416589991)) (node (lf 1495237412451287052) (lf 7453151213295266594824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 8781623039076013375510) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 9371954890327439704108) (lf 7449600047) (lf 7449600047)) (node (lf 14564253847) (lf 7969786148149640167432) (lf 14564253847) (lf 14564253847)) (node (lf 16712130743) (lf 7305676356389798494246) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404098780955983101962) (lf 1008922873824018516) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288719513) (lf 864791189114060854) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913288357382577569822) (lf 7453205258689818394636) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 8855473066865280729112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295801989) (lf 8486511200076538052698) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266394310) (lf 8560199058696801173524) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 981868287690473483) (lf 1433735) (lf 1433735)) (node (lf 828759099600830600) (lf 864785690750517292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714439) (lf 8191029983444245594120) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 8560036932408750424090) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 30238650343447) (lf 126450682724363) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124835161333678096) (lf 1080963973643681844) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769429) (lf 8781532959386884407304) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531562716496056) (lf 7969885243834116915238) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214830101) (lf 1080987064931844192) (lf 2214830101) (lf 2214830101)) (node (lf 12752076954) (lf 8486511180285328752694) (lf 12752076954) (lf 12752076954)) (node (lf 6510338137) (lf 909828289194442764) (lf 6510338137) (lf 6510338137)) (lf 3244321))) (node (node (node (lf 1677860873) (lf 3260783) (lf 1677860873) (lf 1677860873)) (node (lf 12013887651) (lf 819740897712701468) (lf 12013887651) (lf 12013887651)) (node (lf 7047159879) (lf 9150666050922397696102) (lf 7047159879) (lf 7047159879)) (node (lf 16712016103) (lf 6125057705276382412822) (lf 16712016103) (lf 16712016103))) (node (node (lf 401425) (lf 954848891969896476) (lf 401425) (lf 401425)) (node (lf 8633859947400709554314) (lf 9371765739143089799212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 828750301493461000) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107241) (lf 7305793443383040573466) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619768329) (lf 1080963975187660854) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607889) (lf 128649974612020) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622493337) (lf 6124985642184786214924) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 8191246178216592326704) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489035404) (lf 6346382606463792283672) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96114251527134608588390430) (lf 8486457142587358347328) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913024035) (lf 828744804740546580) (lf 6913024035) (lf 6913024035)) (lf 3326251)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 14966579351) (lf 1035911484024455192) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 1008922871206674508) (lf 106115691389089) (lf 106115691389089)) (node (lf 127558517031076) (lf 7305658332095684329492) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 10847144912193109417990) (lf 8633941003393546321948) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509461699) (lf 8781280757807751200776) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458690250) (lf 972878684648833046) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013756563) (lf 94563100622859) (lf 12013756563) (lf 12013756563)) (node (lf 1062944631225090188) (lf 8855392013067104190508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 8560036922513145774088) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 7305793446681575456800) (lf 1728691) (lf 1728691))) (node (node (lf 119307280490633) (lf 123154362794060) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544503480342) (lf 1117015860944044084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 8781325796003048243212) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 8560181067388035842110) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893785) (lf 8265096191712208519192) (lf 106113677893785) (lf 106113677893785)) (node (lf 13624713411) (lf 8634085149367948017748) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 1044936278552674324) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647199) (lf 702645114081869848) (lf 647199) (lf 647199)) (node (lf 15637880999) (lf 9150566931048665137180) (lf 15637880999) (lf 15637880999)) (node (lf 778319) (lf 8781316786604770230280) (lf 778319) (lf 778319)) (node (lf 61030076833839) (lf 7453205266386399789082) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86321931657349) (lf 100064886702132) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 8855491092258906521644) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 891813890416492552) (lf 14161600663) (lf 14161600663)) (node (lf 2023655) (lf 7305703377987562766374) (lf 2023655) (lf 2023655))) (node (node (lf 10671595675) (lf 1080980466318344203) (lf 10671595675) (lf 10671595675)) (node (lf 136901614297241) (lf 8633941017687197483062) (lf 136901614297241) (lf 136901614297241)) (node (lf 17114603743) (lf 7453232280287582666764) (lf 17114603743) (lf 17114603743)) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 2617548835) (lf 774704901304713244) (lf 2617548835) (lf 2617548835)) (node (lf 6912860231) (lf 9372026973210245202010) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266164902) (lf 6051225692985136201750) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 1053925882802143243) (lf 1695919) (lf 1695919)) (node (lf 1044936280432230536) (lf 1008900880973856812) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 925775) (lf 6051225685288554807304) (lf 925775) (lf 925775)) (node (lf 140203773452463) (lf 7453250302382673575962) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256632915856606773254) (lf 131950724382772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 954868679756480564) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865689) (lf 8560181037701221892104) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 8781695105466144456742) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682651) (lf 1117015862219309152) (lf 121506840682651) (lf 121506840682651)) (node (lf 532525) (lf 9371954895824997842998) (lf 532525) (lf 532525)) (node (lf 123710025212121) (lf 7969885229540465754124) (lf 123710025212121) (lf 123710025212121)) (lf 3227941))) (node (node (node (lf 684626317392527492) (lf 3408241) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29140078338083) (lf 981870486713958428) (lf 29140078338083) (lf 29140078338083)) (node (lf 860229) (lf 9372063010803357253738) (lf 860229) (lf 860229)) (node (lf 16712081641) (lf 6494001593950499291158) (lf 16712081641) (lf 16712081641))) (node (node (lf 10805715081) (lf 981870486713761803) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 8560009900915381501960) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 8560181047596826542106) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48930482233365) (lf 105558217064459) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499315) (lf 981901273039798324) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 8781623053369664536624) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 8486204919017992585240) (lf 4228128799) (lf 4228128799)) (node (lf 17114341567) (lf 9371900858127027437632) (lf 17114341567) (lf 17114341567)) (node (lf 1859779) (lf 8191029990041315360788) (lf 1859779) (lf 1859779)) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 4228112407) (lf 774702703892070424) (lf 4228112407) (lf 4228112407)) (node (lf 17114325167) (lf 8634085138372831739968) (lf 17114325167) (lf 17114325167)) (node (lf 15772442819) (lf 6493947549655459119124) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 11611185315) (lf 1116978477548339228) (lf 11611185315) (lf 11611185315)) (node (lf 860249) (lf 5903588682303826657288) (lf 860249) (lf 860249)) (node (lf 1630363545429098570) (lf 8560036930209727168534) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812111379) (lf 1080949681804935196) (lf 1812111379) (lf 1812111379)) (node (lf 11068262641749675245580) (lf 9371810775139363586092) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 46734814781461) (lf 7305649318299359805448) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 7305649331493499338784) (lf 974931) (lf 974931))) (node (node (lf 84122774184073) (lf 1008911876090232843) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 1117009263874179124) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 8191020978444014092300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 1044942878038360132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 8633895965198249279512) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272032) (lf 1144030862041055308) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029942616103) (lf 8781415872393642328084) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774704907479523466) (lf 3383707) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15503646887) (lf 1035913683047907356) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212746) (lf 6124985639985762959368) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175177963) (lf 8560172038198548529174) (lf 16175177963) (lf 16175177963))) (node (node (lf 46732801122323) (lf 1035922479140667403) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 8855419034664868462636) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 7453250292487068925960) (lf 14967054547) (lf 14967054547)) (node (lf 8121147447) (lf 7453277329477995986980) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007049) (lf 131950455947340) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010591510958326464662) (lf 1144040757645852724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 7305604284502109274124) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 8560289157077627813956) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 106113677861009) (lf 9371900836136794882072) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235342531) (lf 8855473099850629562452) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 8560172037099036901396) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 864774700399067160) (lf 1302673) (lf 1302673)) (node (lf 12416491657) (lf 9150620974244193681436) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 6272568599774962565128) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 7969732114849716273178) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822122132367603810436) (lf 9328754740) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 9372062976718496792620) (lf 16040452263) (lf 16040452263)) (node (lf 999917878626533526) (lf 7305766411889671651336) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 206716307161192) (lf 972878685722574886) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698111123) (lf 1053962166686400523) (lf 14698111123) (lf 14698111123)) (node (lf 1116998273120780440) (lf 1144014369366573110) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17114587355) (lf 8560054939110678544396) (lf 17114587355) (lf 17114587355)) (lf 3244315))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 6644097059) (lf 8043555121041219354652) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 8855491120846208843872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 7453178242589612261398) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473613) (lf 85770967089180) (lf 3288473613) (lf 3288473613)) (node (lf 10994736874783114616842) (lf 1144008871808237612) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 794641) (lf 7305604282303086018568) (lf 794641) (lf 794641)) (node (lf 9372026984762097385646) (lf 7231916395095520575514) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159251) (lf 100060658843655) (lf 12282159251) (lf 12282159251)) (node (lf 16174686381) (lf 1080969471201902644) (lf 16174686381) (lf 16174686381)) (node (lf 15101272277) (lf 8560262102494514708488) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388927) (lf 8560199070791429079082) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506840682645) (lf 1117019160754192486) (lf 121506840682645) (lf 121506840682645)) (node (lf 1423172670111186972) (lf 981890277923455040) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1013431976714764448) (lf 8560199054298754662412) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3408183) (lf 286731) (lf 286731)) (node (lf 10805829783) (lf 9150359763266782461976) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 8634112159970596012096) (lf 1581121) (lf 1581121)) (node (lf 15235326117) (lf 6493974571253223391252) (lf 15235326117) (lf 15235326117))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 1417381) (lf 8043600157037493141532) (lf 1417381) (lf 1417381)) (node (lf 12101532535097922191368) (lf 6493884492663606050824) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13355938164155175485482) (lf 8560054944608236683286) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10134659219) (lf 94561490010123) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 1035922479140929580) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 6272640657369000624136) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 679987) (lf 7305703374689027883040) (lf 679987) (lf 679987))) (node (node (lf 119307817394327) (lf 1080969471201902603) (lf 119307817394327) (lf 119307817394327)) (node (lf 30239992635415) (lf 1053962166686400564) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 6124994649384040972300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 1044943977549987910) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 87046200935750735069642768) (lf 8855301930079440338968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1117012562409111628) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 7453277320681902964756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 3506559) (lf 385041) (lf 385041)) (node (lf 12416508069) (lf 8265096193911231774748) (lf 12416508069) (lf 12416508069)) (node (lf 5167996941) (lf 7010429355525432049672) (lf 5167996941) (lf 5167996941)) (node (lf 16175177901) (lf 8560181045397803286550) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801187861) (lf 1080958476085461003) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 8634085127377715462188) (lf 7449468971) (lf 7449468971)) (node (lf 16577716441) (lf 7231916385199915925512) (lf 16577716441) (lf 16577716441)) (node (lf 17114800375) (lf 7305793448880598712356) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822186296669536392) (lf 136348770959436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 1117024657037197364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 8781343810401557757964) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 8560289158177139441734) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 7084274890716363292816) (lf 9150593950447406153752) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5704818755) (lf 9150666041026793046100) (lf 5704818755) (lf 5704818755)) (node (lf 135805726941351) (lf 8560181044298291658772) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 954846692946640920) (lf 1433739) (lf 1433739)) (node (lf 15637881009) (lf 9150666010240467468316) (lf 15637881009) (lf 15637881009)) (node (lf 14966972619) (lf 7305586267904576503816) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 7231871359099246788634) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954848893111279748) (lf 119852807651339) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 62126769446957) (lf 981884780365135924) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568218308758) (lf 7969876220142187741192) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 136905708339416) (lf 7305766428382346068006) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 18143888236557) (lf 1035951068658057312) (lf 18143888236557) (lf 18143888236557)) (node (lf 12013887643) (lf 9150539923744552026166) (lf 12013887643) (lf 12013887643)) (node (lf 17114587295) (lf 7969786150348663422988) (lf 17114587295) (lf 17114587295)) (lf 3440925))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 8855211860285916020764) (lf 15235063971) (lf 15235063971)) (node (lf 729159) (lf 9372063005305799114848) (lf 729159) (lf 729159)) (node (lf 16712016103) (lf 828750302432985110) (lf 16712016103) (lf 16712016103))) (node (node (lf 139273) (lf 864776894657298443) (lf 139273) (lf 139273)) (node (lf 15772000427) (lf 8633895976193365557292) (lf 15772000427) (lf 15772000427)) (node (lf 5704933395) (lf 8781343808202534502408) (lf 5704933395) (lf 5704933395)) (node (lf 7584210993) (lf 8781442897289941483546) (lf 7584210993) (lf 7584210993))) (node (node (lf 18143619768341) (lf 1008906381149601846) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460881) (lf 119852807847988) (lf 12953460881) (lf 12953460881)) (node (lf 15101272217) (lf 5682263784414951669772) (lf 15101272217) (lf 15101272217)) (node (lf 140204243140798) (lf 7305766433879904206896) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 990879889489084564) (lf 1117024658312331376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 69823216672815) (lf 1080969471202000960) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 6124994653782087483412) (lf 1859683) (lf 1859683)) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3277119) (lf 548899) (lf 548899)) (node (lf 12819095707) (lf 83567984410648) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 8855491103254022799424) (lf 4362477601) (lf 4362477601)) (node (lf 15906414757) (lf 7305649324896429572116) (lf 15906414757) (lf 15906414757))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56628540203047) (lf 8043645193033766928412) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 7969624018563054534664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 8191147084731138834454) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 792728653582860428) (lf 1144008871808434220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 7305658325498614562824) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023603) (lf 972878685319921696) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 116553870311435) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578662) (lf 1035951066443415604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 7453160222693544607756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 1071984267011932264) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 1080947480969445400) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570650179) (lf 1144040757645852748) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777123) (lf 891813891221798932) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647179) (lf 123154362793995) (lf 647179) (lf 647179)) (node (lf 11879637129) (lf 8486484144393913319452) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 7969660047360073564168) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 8560289131788860375062) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86321931657363) (lf 1144008871808172043) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 8855473077860397006892) (lf 11879702699) (lf 11879702699)) (node (lf 16577667223) (lf 8560081958509419560968) (lf 16577667223) (lf 16577667223)) (node (lf 17114783975) (lf 7969759143044550311974) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590831888008332066826) (lf 1008922871206674443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 7822284278442500816950) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321435) (lf 6272640659568023879692) (lf 15101321435) (lf 15101321435)) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 9371981900930087698456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 116561454579844) (lf 9150593986731289870426) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266394278) (lf 8781559987581718446100) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 1008889888475185176) (lf 1695879) (lf 1695879)) (node (lf 1044936280432230564) (lf 94563100688428) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16040845519) (lf 8559964864919107715080) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485263) (lf 8781397861293667696666) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84022336846697872777953286) (lf 128651921014836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 1116992771199516724) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332377) (lf 7453376393276635529224) (lf 53332287332377) (lf 53332287332377)) (node (lf 136904768684216) (lf 8191246172719034187814) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10477894764999764770828) (lf 1080987063388209163) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11946770586) (lf 8634085132875273601078) (lf 11946770586) (lf 11946770586)) (node (lf 6510338081) (lf 7453340366678639755276) (lf 6510338081) (lf 6510338081)) (lf 3277089))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 864776894657495068) (lf 15235113123) (lf 15235113123)) (node (lf 5973270537) (lf 9372026979807314968678) (lf 5973270537) (lf 5973270537)) (node (lf 16712081641) (lf 7305649325995941199894) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731940489) (lf 954848888546885643) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 864785691555921964) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 8560172040397571784730) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48930482233367) (lf 1080963973643681803) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855301943827497320592) (lf 131948912148532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930329) (lf 6272559594774731063308) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227907) (lf 8560181059691454447664) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 702645108243398680) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 8634031095177303195712) (lf 12953575607) (lf 12953575607)) (node (lf 7181459491) (lf 7305586274501646270484) (lf 7181459491) (lf 7181459491)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 14966841503) (lf 1053925882802372632) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 1035944469373550668) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757540286628) (lf 7969741118750436147220) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 8855301932278463594524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 5534689829625983565832) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690218) (lf 1044936278686892054) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161240211) (lf 954857684640038923) (lf 14161240211) (lf 14161240211)) (node (lf 1062946280693858444) (lf 9150539918246993887276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573217476) (lf 8781397851398063046664) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135255098540210) (lf 7969885240535582031904) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119309428007061) (lf 123151745384459) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091751) (lf 1144037459110920244) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 6051225687487578062860) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7969885260326791331908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938201) (lf 8486457120597125791768) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161584323) (lf 8855446078252865290324) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1071957876316946452) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 774702707851493400) (lf 647215) (lf 647215)) (node (lf 15637733513) (lf 8855446047466539712540) (lf 15637733513) (lf 15637733513)) (node (lf 909391) (lf 5682272789415183171592) (lf 909391) (lf 909391)) (node (lf 110620845065368920025317422) (lf 6125057707475405668378) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525703317) (lf 105557411659787) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 9150638997438796218412) (lf 11745452199) (lf 11745452199)) (node (lf 14966907031) (lf 972878683709308936) (lf 14966907031) (lf 14966907031)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1117009264881107028) (lf 10537361555) (lf 10537361555)) (node (lf 12953526425) (lf 8855301946572114755638) (lf 12953526425) (lf 12953526425)) (node (lf 15101321375) (lf 7969741114352389636108) (lf 15101321375) (lf 15101321375)) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2885984291) (lf 6715389547731715719196) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 9372063002007264231514) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 6125012669280108625942) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 1080947482513244184) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1400875) (lf 1035922479140732972) (lf 1400875) (lf 1400875)) (node (lf 794701) (lf 6125012661583527231496) (lf 794701) (lf 794701)) (node (lf 9372026984762366017742) (lf 7969759136447480545306) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100615582834835) (lf 136347495333899) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686383) (lf 981890277923356724) (lf 16174686383) (lf 16174686383)) (node (lf 8120967257) (lf 8781541966586139164680) (lf 8120967257) (lf 8120967257)) (node (lf 69826438225983) (lf 7969786166841337839658) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 1144037459715145824) (lf 86322065875085) (lf 86322065875085)) (node (lf 532509) (lf 8855473083357955145782) (lf 532509) (lf 532509)) (node (lf 123710025212065) (lf 8560181039900245147660) (lf 123710025212065) (lf 123710025212065)) (lf 3260709))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 29140078338053) (lf 1008892084880834588) (lf 29140078338053) (lf 29140078338053)) (node (lf 565257) (lf 9372063014101892137072) (lf 565257) (lf 565257)) (node (lf 1925227) (lf 828753600967917590) (lf 1925227) (lf 1925227))) (node (node (lf 11879456905) (lf 1008892087498440732) (lf 11879456905) (lf 11879456905)) (node (lf 3020251173) (lf 8486367059599694495788) (lf 3020251173) (lf 3020251173)) (node (lf 14698569923) (lf 6272631650169745866760) (lf 14698569923) (lf 14698569923)) (node (lf 132507124990128) (lf 7969903251635556663322) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48929945329673) (lf 105562445021248) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388643) (lf 1008922871206674484) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 7231790286609372577804) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 8855139800492854706200) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 8265123235300205346880) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859747) (lf 8559964871516177481748) (lf 1859747) (lf 1859747)) (lf 3260721))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 6375596055) (lf 7822194189957278826520) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 8855446067257749012544) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 7231817312605183361044) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3473779) (lf 1155211) (lf 1155211)) (node (lf 1351843) (lf 1144000075715215388) (lf 1351843) (lf 1351843)) (node (lf 729097) (lf 6051162634893771505672) (lf 729097) (lf 729097)) (node (lf 1630363545429098538) (lf 8781397859094644441110) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3422724115) (lf 1116978477548142603) (lf 3422724115) (lf 3422724115)) (node (lf 97318390292645) (lf 954857684640301100) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 7453223270889304653832) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 828753601639006240) (lf 974899) (lf 974899))) (node (node (lf 101715094462613) (lf 1035933476740448320) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387137825643986964) (lf 1144030862041055284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 8559955859918876213260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 1071964475802632260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 53330676293661) (lf 864774696439644184) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624206496) (lf 1008926169741606988) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731273252903) (lf 828759098391920660) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 127005875364007) (lf 1053928081825824796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 6272559592575707807752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941739) (lf 8781532967083465801750) (lf 1941739) (lf 1941739))) (node (node (lf 29139004497941) (lf 1035922481624170540) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 14564352199) (lf 7969759126551875895304) (lf 14564352199) (lf 14564352199)) (node (lf 8523800679) (lf 891813892295540772) (lf 8523800679) (lf 8523800679))) (node (node (lf 6789122479188201341064) (lf 131948912148491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925158) (lf 1080992560946430004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 7453178237092054122508) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 8191327255104513048646) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 123705863905425) (lf 8634058094784834912280) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161633475) (lf 9371981933915436531796) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 7453376399873705295892) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 864774695634010123) (lf 1433745) (lf 1433745)) (node (lf 15637880997) (lf 9371981903129110954012) (lf 15637880997) (lf 15637880997)) (node (lf 7449731143) (lf 6493929528659879837704) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 6272640667264605274138) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954848893111279762) (lf 116557292929076) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040583343) (lf 864791188308672564) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568621060246) (lf 7969849198544423469064) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 206716307161176) (lf 999900283486847014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043492070650799079562) (lf 1080983764853276683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259563) (lf 8265096208204882935862) (lf 12819259563) (lf 12819259563)) (node (lf 140202699612367) (lf 8781415867995595816972) (lf 140202699612367) (lf 140202699612367)) (lf 3277083))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 581701) (lf 9150639026026098540640) (lf 581701) (lf 581701)) (node (lf 8121098345) (lf 7969687076654419230742) (lf 8121098345) (lf 8121098345))) (node (node (lf 139277) (lf 85765396856843) (lf 139277) (lf 139277)) (node (lf 10994736874783047434250) (lf 7084369473998944649260) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473472877428752) (lf 7453178234893030866952) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 9372022478413690945710) (lf 7453277323980437848090) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282224791) (lf 100060658843659) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 8781623031379431981064) (lf 16711885013) (lf 16711885013)) (node (lf 140203773386943) (lf 8781623050071129653290) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506840682637) (lf 1080992560946429963) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1008911876090331200) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 8781559983183671934988) (lf 123709958095008) (lf 123709958095008)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3424567) (lf 548875) (lf 548875)) (node (lf 12819112095) (lf 9371720692151699734552) (lf 12819112095) (lf 12819112095)) (node (lf 4362592305) (lf 8855473088855513284672) (lf 4362592305) (lf 4362592305)) (node (lf 15906709701) (lf 828750302298767380) (lf 15906709701) (lf 15906709701))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 1351813) (lf 9150404801462079504412) (lf 1351813) (lf 1351813)) (node (lf 1663051) (lf 7231754255613330292744) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 7305703369191469744150) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10403094675) (lf 94567328546860) (lf 10403094675) (lf 10403094675)) (node (lf 130303739125901) (lf 1053936877918847020) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522401300) (lf 6494001586253917896712) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1666396739890462770) (lf 7969786161343779700768) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715094462601) (lf 1116998268757737483) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638307581975) (lf 1080983764853276724) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 9150449835259330035736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1035951066443415628) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 7969786154746709934100) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647185) (lf 83571943604235) (lf 647185) (lf 647185)) (node (lf 11208532105) (lf 8486457122796149047324) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 7231790284410349322248) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 7969903249436533407766) (lf 1941677) (lf 1941677))) (node (node (lf 46732801122309) (lf 1080958477897957420) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243495) (lf 8855446056262632734764) (lf 4228243495) (lf 4228243495)) (node (lf 14967054487) (lf 7305703361494888349704) (lf 14967054487) (lf 14967054487)) (node (lf 16712130791) (lf 7969885242734605287460) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161576584) (lf 139646433067019) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653868811560468630) (lf 1144046255204073524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 6272613637970259607564) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3162463) (lf 13221568645) (lf 13221568645)) (node (lf 8264866511433774596240) (lf 9371954879332323426328) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5704884293) (lf 9372026969911710318676) (lf 5704884293) (lf 5704884293)) (node (lf 131407143297191) (lf 7969903248337021779988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 954846693215076376) (lf 1695883) (lf 1695883)) (node (lf 15637815433) (lf 9372062967922403770396) (lf 15637815433) (lf 15637815433)) (node (lf 16040714443) (lf 7453160220494521352200) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735759) (lf 7453232287984164061210) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 123154362794036) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 1008906378532012084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 8191237149027105013768) (lf 1777753) (lf 1777753)) (node (lf 136905708339384) (lf 7305793449980110340134) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 15944730714125) (lf 1035951066443415563) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752142506) (lf 9371900852629469298742) (lf 12752142506) (lf 12752142506)) (node (lf 9371954918371161129118) (lf 882806691430170636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178785))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 860231) (lf 8855491124144743727206) (lf 860231) (lf 860231)) (node (lf 1908967) (lf 7305631311597431685142) (lf 1908967) (lf 1908967))) (node (node (lf 3288604689) (lf 864776899690758172) (lf 3288604689) (lf 3288604689)) (node (lf 15772016811) (lf 8855256905078282829868) (lf 15772016811) (lf 15772016811)) (node (lf 1745107) (lf 6051252706886319079432) (lf 1745107) (lf 1745107)) (node (lf 7584161841) (lf 891813891624452122) (lf 7584161841) (lf 7584161841))) (node (node (lf 13745439023113) (lf 1008906378532012043) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174817457) (lf 123151745384500) (lf 16174817457) (lf 16174817457)) (node (lf 16711884953) (lf 5903624713299868942348) (lf 16711884953) (lf 16711884953)) (node (lf 140203706269886) (lf 7305793455477668479024) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 990879889489084556) (lf 1144046255204073483) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417495893667069982) (lf 1144019866924712000) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181492323) (lf 6272568606372032331796) (lf 7181492323) (lf 7181492323)) (lf 3260715)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 954846689523826712) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047604256) (lf 9371999937318829768768) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757943185604) (lf 7969732111551181389844) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 81000834017453136398098442) (lf 3473785) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10846928735012479320070) (lf 8265006121918684200988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 8190984947447971807240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 8781442895090918227990) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 864785695783780396) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693907620) (lf 8265096202707324796972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 7453232278088559411208) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 1044936279357980704) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349909) (lf 119852807847947) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512784544503578646) (lf 1053965465221333044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 7969669056758351577100) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 123708011454623) (lf 1116976278525280280) (lf 123708011454623) (lf 123708011454623)) (node (lf 97322144410151951708749891) (lf 1117021358502264908) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608643271) (lf 972878684514615316) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385031) (lf 702645113813434392) (lf 385031) (lf 385031)) (node (lf 15637815463) (lf 8634058096983858167836) (lf 15637815463) (lf 15637815463)) (node (lf 647243) (lf 8191020976244990836744) (lf 647243) (lf 647243)) (node (lf 69826572574823) (lf 6272613645666841002010) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235091) (lf 1144008872681259052) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 9150620983040286703660) (lf 11879702695) (lf 11879702695)) (node (lf 14967005383) (lf 8781442887394336833544) (lf 14967005383) (lf 14967005383)) (node (lf 2089207) (lf 8781415882289246978086) (lf 2089207) (lf 2089207))) (node (node (lf 10404368996933625331722) (lf 1008922874092453972) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12416639129) (lf 8043645207327418089526) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862875) (lf 828753600296828940) (lf 140202833862875) (lf 140202833862875)) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 9371999915328597213208) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 8781623037976501747732) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 1008889885857349643) (lf 1433759) (lf 1433759)) (node (lf 1044931881714614408) (lf 954857684640104492) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 647245) (lf 8781325793804024987656) (lf 647245) (lf 647245)) (node (lf 140203773485231) (lf 6494019610548032061466) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256524826167014998022) (lf 128652189450292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751783085) (lf 1144014369366392884) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901717) (lf 7969885227341442498568) (lf 8120901717) (lf 8120901717)) (node (lf 1941725) (lf 8560181054193896308774) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 1117015861950873696) (lf 88521223397525) (lf 88521223397525)) (node (lf 104465551409306) (lf 8855446061760190873654) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510288929) (lf 7305793435686459179020) (lf 6510288929) (lf 6510288929)) (lf 3178789))) (node (node (node (lf 9731907717) (lf 3309935) (lf 9731907717) (lf 9731907717)) (node (lf 8338730055520019054755) (lf 85767007666204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047012361) (lf 9372063008604333998182) (lf 7047012361) (lf 7047012361)) (node (lf 1974505) (lf 7453223278585886048278) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 954848892238331932) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794259) (lf 7305631303900850290696) (lf 1794259) (lf 1794259)) (node (lf 132507192074417) (lf 8781532969282489057306) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48929945346057) (lf 1116992771199516683) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466419) (lf 136347495530548) (lf 1466419) (lf 1466419)) (node (lf 1117015867454554264) (lf 6493920523659648335884) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3252619) (lf 7969903263730184568880) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 7084252369413516525592) (lf 2214846491) (lf 2214846491)) (node (lf 12953575599) (lf 8855392024062220468288) (lf 12953575599) (lf 12953575599)) (node (lf 1892579) (lf 7453160227091591118868) (lf 1892579) (lf 1892579)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 1080947480969248792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 1053958868151468108) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757942939812) (lf 7305676346494193844244) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745419427) (lf 9150449837458353291292) (lf 11745419427) (lf 11745419427)) (node (lf 129207314768067) (lf 5682263782215928414216) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458493610) (lf 7305766419586253045782) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 981879282806915083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 9371900847131911159852) (lf 1433647) (lf 1433647)) (node (lf 990910679573217428) (lf 6494019600652427411464) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 8191246169420499304480) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349897) (lf 126450682920967) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091735) (lf 1053968763756265524) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 6125012663782550487052) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 8634031073187070640152) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 7305766418486741418004) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 83571943833624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 9150593952646429409308) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 5903633718300100444168) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567638062) (lf 6272631660065350516762) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117108257235077) (lf 105562444922932) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226795) (lf 9371999926323713490988) (lf 12819226795) (lf 12819226795)) (node (lf 16577716375) (lf 1044936277747367944) (lf 16577716375) (lf 16577716375)) (node (lf 2023607) (lf 882806693175001126) (lf 2023607) (lf 2023607))) (node (node (lf 120407060603027) (lf 1117009263874179083) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 1035927976699068470) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 8560036924712169029644) (lf 140202833862863) (lf 140202833862863)) (lf 3490073))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 3422855203) (lf 7084324429206577840156) (lf 3422855203) (lf 3422855203)) (node (lf 13893165251) (lf 8855473106447699329120) (lf 13893165251) (lf 13893165251)) (node (lf 1908841) (lf 6272586621870053474326) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 1116976279532273688) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 1053936877918650412) (lf 58826892337187) (lf 58826892337187)) (node (lf 925773) (lf 6272586614173472079880) (lf 925773) (lf 925773)) (node (lf 9372026984762366017710) (lf 8191120065332397817882) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893331) (lf 136348770959412) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 1008911876090232884) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288921) (lf 7969903241739952013320) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884563640414) (lf 891813892698193962) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506572230805) (lf 1144037459110920203) (lf 121506572230805) (lf 121506572230805)) (node (lf 434221) (lf 8855491097756464660534) (lf 434221) (lf 434221)) (node (lf 123710025179297) (lf 8781541968785162420236) (lf 123710025179297) (lf 123710025179297)) (lf 3162407))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 10773132750418740527108) (lf 1035913683047710748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047159877) (lf 5460866824533992112136) (lf 7047159877) (lf 7047159877)) (node (lf 61030076801099) (lf 7305658333195195957270) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879587985) (lf 1008892084880637963) (lf 11879587985) (lf 11879587985)) (node (lf 24741897609229) (lf 8633941012189639344172) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (node (lf 132507124957360) (lf 8781559990880253329434) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 48930482233353) (lf 954868679756480523) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388627) (lf 1035944469373550644) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 7305577262904345001996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 9150287705672744402968) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 8634058116775067467840) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772475619) (lf 8781325800401094754324) (lf 15772475619) (lf 15772475619)) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 548869) (lf 548869)) (node (lf 6375858207) (lf 8264916047727113371672) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 9150593972437638709312) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638225093) (lf 7305604288900155785236) (lf 15638225093) (lf 15638225093))) (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 11611185315) (lf 7084369465202851627036) (lf 11611185315) (lf 11611185315)) (node (lf 860169) (lf 6124949611188743929864) (lf 860169) (lf 860169)) (node (lf 1630363545428901930) (lf 6494019608349008805910) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 981879282807177260) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 7969732104954111623176) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811091) (lf 7305658338692754096160) (lf 811091) (lf 811091))) (node (node (lf 88520954929289) (lf 1053947873035026443) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 8781316788803793485836) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 972886383511928902) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 53330676293657) (lf 7822284261949826400280) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115221553312) (lf 1053962166686400588) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808365607) (lf 7231916391796985692180) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139275) (lf 3441023) (lf 139275) (lf 139275)) (node (lf 8486322024707295297670) (lf 1080949679992700956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 6493920521460625080328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 7969885235038023893014) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 1053936877918584843) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 9371927868729675431980) (lf 3154468903) (lf 3154468903)) (node (lf 14564352151) (lf 8781415865796572561416) (lf 14564352151) (lf 14564352151)) (node (lf 8523800631) (lf 972878685588357156) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969714099905612644488) (lf 136348502523980) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651925142) (lf 1117021358502264884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329564) (lf 7969687071156861091852) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326223) (lf 8560262136579375169606) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 8486511163792654336024) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235375299) (lf 8855491114249139077204) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 7969885233938512265236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 83571944030232) (lf 1695889) (lf 1695889)) (node (lf 15637717129) (lf 9150638988642703196188) (lf 15637717129) (lf 15637717129)) (node (lf 7449862223) (lf 828744803935240200) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 6494001596149522546714) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954846693886673028) (lf 116553870114827) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1450033) (lf 100060658843700) (lf 1450033) (lf 1450033)) (node (lf 1108004269683425430) (lf 7305793433487435923464) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 206716307046488) (lf 1044936279760633894) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1286173) (lf 1117012562409111563) (lf 1286173) (lf 1286173)) (node (lf 12819259547) (lf 8486457137089800208438) (lf 12819259547) (lf 12819259547)) (node (lf 140202699612319) (lf 7305703363693911605260) (lf 140202699612319) (lf 140202699612319)) (lf 3293467))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 5973270597) (lf 9150666047623862812768) (lf 5973270597) (lf 5973270597)) (node (lf 1621361844068098150) (lf 8559982887014198624278) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 2214731785) (lf 85771235524636) (lf 2214731785) (lf 2214731785)) (node (lf 11745468587) (lf 819749695282135084) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 7969687068957837836296) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7969786158045244817434) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 981884780365135879) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 1144019866924613684) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368537) (lf 8560289124092278980616) (lf 14564368537) (lf 14564368537)) (node (lf 140204243271902) (lf 891813893100847152) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506572181645) (lf 1117021358502264843) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356211743) (lf 1035933474257207360) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958062240) (lf 5682272796012252938260) (lf 123709958062240) (lf 123709958062240)) (lf 3162411)))) (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 14966595743) (lf 819738698689445912) (lf 14966595743) (lf 14966595743)) (node (lf 4362592289) (lf 9150620994035402981440) (lf 4362592289) (lf 4362592289)) (node (lf 15906709669) (lf 7305631310497920057364) (lf 15906709669) (lf 15906709669))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 864776895462899740) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 7305541231908302716936) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307900137643) (lf 7453277321781414592534) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013707411) (lf 819749693805658123) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577741) (lf 1080958476085723180) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 828753600028393480) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 882806692772347936) (lf 2023651) (lf 2023651))) (node (node (lf 119307280507017) (lf 1116998270033264704) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424633159703) (lf 1117012562409111604) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 1044953873154637912) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 954846689524023320) (lf 88521357631641) (lf 88521357631641)) (node (lf 5570617411) (lf 1117015860944044108) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 8191147083631627206676) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253963) (lf 100064618266635) (lf 253963) (lf 253963)) (node (lf 15637733541) (lf 8855392004271011168284) (lf 15637733541) (lf 15637733541)) (node (lf 5167947789) (lf 7305577260705321746440) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 8560199059796312801302) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 1116987273641295883) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 16577667271) (lf 7453277314084833198088) (lf 16577667271) (lf 16577667271)) (node (lf 2040055) (lf 828755801064947750) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1008922871206674439) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1144050653250650164) (lf 12953526455) (lf 12953526455)) (node (lf 12913288357932668928030) (lf 7305631306099873546252) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 8634112137980363456536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14295802051) (lf 9372062998708729348180) (lf 14295802051) (lf 14295802051)) (node (lf 135805189808295) (lf 8191264177221939052564) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 981868290710913048) (lf 1302663) (lf 1302663)) (node (lf 15637880969) (lf 819749693805723692) (lf 15637880969) (lf 15637880969)) (node (lf 14966972615) (lf 7969669054559328321544) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 7969741122048971030554) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238247673875) (lf 123154631229492) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124826914795126800) (lf 1053942375476805684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288981) (lf 8560172030501967134728) (lf 6510288981) (lf 6510288981)) (node (lf 136905708208312) (lf 7453376409769309945894) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143888187405) (lf 1053965465221333003) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752142490) (lf 8855419040162426601526) (lf 12752142490) (lf 12752142490)) (node (lf 1843297) (lf 891813890684928012) (lf 1843297) (lf 1843297)) (lf 3211553))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 9371720694350722990108) (lf 12013854883) (lf 12013854883)) (node (lf 581641) (lf 9150639029324633423974) (lf 581641) (lf 581641)) (node (lf 136905372803303) (lf 8560009908611962896406) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 270353) (lf 85767007469579) (lf 270353) (lf 270353)) (node (lf 15771984035) (lf 9150404810258172526636) (lf 15771984035) (lf 15771984035)) (node (lf 14698586323) (lf 6493974564656153624584) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662138928) (lf 972878684917268506) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48929945346069) (lf 1053942375476805643) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174686353) (lf 126450682921012) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930389) (lf 6051198665889813790732) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 7969885249331675054128) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 1144050653250650123) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732696719620923834398) (lf 8265096213702441074752) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6913024067) (lf 6493929535256949604372) (lf 6913024067) (lf 6913024067)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 12819095703) (lf 1008889885857579032) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 9372026958916594040896) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757943185572) (lf 828753600833699860) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10847144907794593103878) (lf 8486367050803601473564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 8559919828922833928200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 891813891356016662) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 94567060308012) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693907596) (lf 8634031084182186917932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 7969741112153366380552) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 7305766425083811184672) (lf 1859763) (lf 1859763))) (node (node (lf 119307817394325) (lf 123151745384455) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437512780695877238806) (lf 1080987063388209204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 8559964867118130970636) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 7969885257028256448574) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 88521223381137) (lf 1143997876692156440) (lf 88521223381137) (lf 88521223381137)) (node (lf 13356277955) (lf 1117024657037197388) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 999900282278887444) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385055) (lf 702645106632753163) (lf 385055) (lf 385055)) (node (lf 12416508041) (lf 8855419025868775440412) (lf 12416508041) (lf 12416508041)) (node (lf 647239) (lf 8559955857719852957704) (lf 647239) (lf 647239)) (node (lf 69826438324327) (lf 7305631313796454940698) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670547) (lf 100059182432267) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 9371981911925203976236) (lf 12819243183) (lf 12819243183)) (node (lf 14967005335) (lf 882806691161735176) (lf 14967005335) (lf 14967005335)) (node (lf 17114783927) (lf 828759099599880230) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404368998033136959498) (lf 1053958868151468043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622839) (lf 8265006136212335362102) (lf 16711622839) (lf 16711622839)) (node (lf 15101321423) (lf 7305658327697637818380) (lf 15101321423) (lf 15101321423)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 1335331) (lf 9372062965723380514840) (lf 1335331) (lf 1335331)) (node (lf 6912794691) (lf 9150666044325327929434) (lf 6912794691) (lf 6912794691)) (node (lf 9076843046387410583718) (lf 8781695095570539806740) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 1035911486239457304) (lf 1695903) (lf 1695903)) (node (lf 1044936279761125512) (lf 981879282806980652) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 794703) (lf 5903651732698609958920) (lf 794703) (lf 794703)) (node (lf 140203773452495) (lf 7231889373497756303386) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256632915856673923078) (lf 131948911951883) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132503030849709) (lf 105558217064500) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973385241) (lf 8191246156226359771144) (lf 5973385241) (lf 5973385241)) (node (lf 1933532) (lf 7969903258232626429990) (lf 1933532) (lf 1933532))) (node (node (lf 88521223397517) (lf 1117015860944044043) (lf 88521223397517) (lf 88521223397517)) (node (lf 532533) (lf 9150593966940080570422) (lf 532533) (lf 532533)) (node (lf 1585320401457315872) (lf 7453376395475658784780) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195173))) (node (node (node (lf 10268778629) (lf 3342703) (lf 10268778629) (lf 10268778629)) (node (lf 1351717) (lf 954848888547082268) (lf 1351717) (lf 1351717)) (node (lf 729157) (lf 9150666053121420951658) (lf 729157) (lf 729157)) (node (lf 2040041) (lf 7969732112650693017622) (lf 2040041) (lf 2040041))) (node (node (lf 11879456909) (lf 981870486713761799) (lf 11879456909) (lf 11879456909)) (node (lf 3288703019) (lf 8043645201829859950636) (lf 3288703019) (lf 3288703019)) (node (lf 1728707) (lf 7969714090555602108424) (lf 1728707) (lf 1728707)) (node (lf 132507124990184) (lf 7969885237237047148570) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 18143619751945) (lf 1144014369366392843) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 139646433067060) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 828743704692031500) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8781560002974881234992) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 7822122132363240767512) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 9150539929242110165056) (lf 12953575583) (lf 12953575583)) (node (lf 1925347) (lf 7969669061156398088212) (lf 1925347) (lf 1925347)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 1116976278525083672) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 1080980466318344268) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 7969759133148945661972) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282290339) (lf 9371810766343270563868) (lf 12282290339) (lf 12282290339)) (node (lf 981897982089117834) (lf 5903624711100845686792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1062978719843958954) (lf 7305793441184017317910) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1220629) (lf 1008900883591462956) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 8265123224305089069100) (lf 3288719403) (lf 3288719403)) (node (lf 972894631594852500) (lf 7231889363602151653384) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 8560181050895361425440) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394313) (lf 126450682920971) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107859607) (lf 1080990361923141684) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 6272586616372495335436) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 8560199085085080240196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 8855392002071987912728) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 9371954912317672259668) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 7305793440084505690132) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187979) (lf 83572212269080) (lf 1187979) (lf 1187979)) (node (lf 11879620745) (lf 8634112140179386712092) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 6051207670890045292552) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 6493992588950267789338) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670533) (lf 9060319284) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452267) (lf 9150666019036560490540) (lf 16040452267) (lf 16040452267)) (node (lf 16577519767) (lf 1071957875511640072) (lf 16577519767) (lf 16577519767)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 1144030862041055243) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184537) (lf 1053942375476985910) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202833862815) (lf 7453250294686092181516) (lf 140202833862815) (lf 140202833862815)) (lf 3162395))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 774704902915325980) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 9150621011627589025888) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 6493947550754970746902) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 1116976278524854283) (lf 1140957193) (lf 1140957193)) (node (lf 10994466657705893576714) (lf 1080958476085526572) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7584096333) (lf 6493947543058389352456) (lf 7584096333) (lf 7584096333)) (node (lf 8855513644349823500462) (lf 8560054946807259938842) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671562903) (lf 139646432870411) (lf 10671562903) (lf 10671562903)) (node (lf 12953460909) (lf 1035933474257109044) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 8560199052099731406856) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640382) (lf 7305793452179133595690) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572230797) (lf 1053968765970890854) (lf 121506572230797) (lf 121506572230797)) (node (lf 434205) (lf 9372026953419035902006) (lf 434205) (lf 434205)) (node (lf 123709890961569) (lf 7969903243938975268876) (lf 123709890961569) (lf 123709890961569)) (lf 3211559))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 1315075282931302404) (lf 1053928081825628188) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5973254153) (lf 5534653800828964536328) (lf 5973254153) (lf 5973254153)) (node (lf 61030076801067) (lf 7453232285785140805654) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1204243) (lf 1035913683047514123) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 8855301941074556616748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (node (lf 132506990739632) (lf 8781623041275036631066) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10330573011789929414664) (lf 981890277923356683) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466531) (lf 1053958868151468084) (lf 1466531) (lf 1466531)) (node (lf 1558297154224275482) (lf 7453151215494289850380) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 909834889216999492) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 774702702281457688) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 8855419045659984740416) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 6051225691885624573972) (lf 15504007363) (lf 15504007363)) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p29747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5520abc06102ad054e03081528927020c249409180fa024204ac07d01290b9604082e4892f020c24b42e381020b8a0dac07f036921864498882901b224c4064835913e20d23f9c89f0fe51dce445877290b7222c43047d991161f623d6c88b0f591e7644d879c8edf226c3b7482d913621b240fc89b1059207640f881c90b3216c42c484b90b6212a420c85b108110d643e843490d321f4434485f90fa217a415c87d10551dde451877690c7228c4314817902e21da429c81710a520de40b883690a3214443a43e390e60f8a427c873109d1f4e43987d28ee322743b847d7913a1f5a386c8890e192086443870c90232214386477790fe1c3221ac82108690f8e40883e2802b1ddc00a47738ee600523b8c77100291dbe3b78014a14f07fc19483eca14307d48504ff781123fda7fac0891fe93fae02a8fea893f022c24f40a5810a0292050c08501413ee60358fb88943022c25044a581161292153c06b054d0bc604482f088c701b4231416780d2059a04ec0850139028e04280a29f5f021c7d741c5810e0712337c72d0cdd42960268fc89f5b01ac7d650a380d2082c0c48166a14301fc08181c90361427e30180328f4303a43d0504181ea027e042809e8fd341043f4509d82d2407602380672039426e010802f08c542662ef8756a12f083c2ee824ca12b1734849c4f50b2d42463538316902b214440a4833902e20ca3dfc89b0f7d423e03e80e305fe00fc047508d820205ac0a9508b8416036a844c33f0dc90a5e03182968f4703e403cc06700f102f63d180bca10f018c1c6903aa0e7005404790730f2942168268092a1070d6406d435b86b6036a3d7c8730f5d2176440885ca103419c116503ba07602f2417c89d105d41fe044833301b5128e04584a286d30da406d507d81fa0932253c08b094d41ee0ff807f20f51f961c687e4a0f7041c1c68774a0f300dc04950778f161faa83ac03705f24134047477980be00ec12d877905c91e9e3d380bca0e7222c3b9507180be05c40aa479d8f3a02f2812d025052d220644f88810e1941be02f803b00e541b602f901ea08f19342a5502d88220d423f2c05f208e21443f28295001e0014816504780be1e3c3dc9046a07740ec14c481390e6204a835d03f0f8540d600a80bd206a1dc23f7c8510fdd41a619c86e4a09b413405e479f8f3e02f281bc0bd206e06c216fc08105bd419e81f87d0a0cb20dc40b879aa0c71fbc42887989037224440d477d8efa20da3bcc7ef002a21443bc501589d2156480a47818f02210242bc8570bad418638f8742a0bf2294422c89f1089224644988908f4b1e9405e483b913e20ea82ec3af0841416e120842490f703d443d48a191462284807505989a6173282ac069042e0e740b347e791361f9a3f0c88b0fc11ed63e8878b91161e2a3d0c06320a91dd603080bd0f421dd43da8158a0af1fa4820834ea0ab00e40394793913a1e4a810d021069d414e44e87e8a07740ec3f050518482109a824c0632091413e0fa81cb017a0244826c79d11361e423bec0bd0efa1e9a825c7a1017920964458824a093097c14b41938092064a823c0730006054a822c08f069a410e3c99041913a1fda81ed03d01791ff63fe80bca07f222c3da503d8f6a40ee44587a08ffb1e8c7ee81528ef71dec3fe487b810a078443d47b191361ec2818c061206140e6030803b01ce05c480fc073017a407c3c347c590e61f123eec89b0fb91f0644e87c0a06f1f0481ac89d0f3d40ce3e6822aa063041c817c0bd0f421dd43da81548f6f1edc43987e2a05b054c039902b8f62226c3c347ab913a1eaa814c77b0fc9409e4528865913e2192812c7e5017a1dec3d25023869a408605e87f5203f226c3ce487b809e02723bfc77f10f540760798078a0371c7c3af90199f661d0280bc5450a8e133c7e04fb78e3e3eda407c6c70ed11e0e3c1880ea02b1424809c8410e8a1e063c088968f0b1e14450501182c20ea2807c71f0ec1200e44f88028f0b1e144468744a01b1c7c3a2500b84d600ca804c83d0a11401e39387609013228c4045005827607aa801c4ed0ace169409d851c9107220c386483d912620f2800c72b0ed13ffe08d81190e351ef63c087bc9ffb20e4421c8a3108519be337874a9ff709042f44ff9879e0f441bf82f086bb0dc41ae80da9fef09cc19f82f09feb0cec17848579122224c42b4ff3803600bc229426984d2099c1e94ff1879e0f4c0448267067a0bc27f7c3f9079d3fb629d853502393fae08781408a9310fc2a44fe98116132421f84a69fcf3f842368d549fcb030c06385cd0e6a151a7f1c0c701ae09327f0c48308d635627eccfd90a8d3f7e036873908c5064e03380f9032601e27eec8730f6d18fe23186350c7e1c6a7edc08907a53f6610787350b993f5e06680d3006509ae134826b0e353f56397874a9fa71d240d085749fa31bdc37f83391f9f134c06d4fcd8e1e1c542a24fcb896a13927e4c0f900ce067c03c4fc7832e15d2426c89b1099095606080cf04a1093e12a80c3049d3f1619c86e28a93022c264849e8a87152438885429f87083c12685db0ead3f06036843708c53efe391855f0e893ef624786869f77123c2c14fb98c9a3eb27dbc7431f6b1d7c7d9c88d1f63228c4504faf82360712279c7230e8913c627884f300653eb6136833b054d30be26e84e1185d) (ReplayFast.packedGroup 6 0x1e64039808f039a32ea729c2f90cf63fa47298cd50d023332729c03d00e61e243c98873011e12ac0e68e629c4737dc2428c9a9b8b37148d0807d1ca6380471181fd020e0c9482b4e5380fa0c7c17c8e531c12121464e4e5383fa041c0aa902f0f6612ec25a90531ca60b8c33d8fe8a34335cc6c38d6b01020c7c0fe810720af12ec8174dc58202415c8d08dc51b3e0c9425d807f03fa40ba8d0c10101020c7c8d081fd02aa40bc7ee878d234612ec64c51a3807201ca8d0c31f190236ac01c80730dd612ec3c3882d0d7a467633d86811fd2369282bd19d232e3374675831f05f21bac82b919fa3260b7c66c825f0556336a817c061205d41de3d0907705bd467601e810100e61e1c3c787b10ef6055405b81fd090a3bfa8cdc2f92323097c16f4eff9dfe3b6c37582f9069d40de8c8919900be12147bc8e911eb6372c77384bb0656040404081cd03fa40da8ccccdf1916331469a8d1d00fe073408181fd00c212ec1959036a32f04040e6907183fa41c43e181b0a32b0164019519384b60bf416f5191994e1214716518f883206748c64e0b8a9a05a40b981751c4a382c6538419231b0f0c39782cf0e95462e39d871aa313031c06287650dc11fa618f834d0fd20b7a170c31f04b60bd4170504389560bfc0499043069d37e6375835092a313244a84df79bee37e42948df2a07b07dc81e8156a30f1a141f282db0799461642588ab109221a435986830e021d728c1c56308a50c3e18780f70141460621181e30ead45fe1f98379079945f67d8875ca2f70d7c21351798b421d5a8bbc5a10a35052e27a8592828b052c00d8144a2eb1acc3af5173867a10224e6c6a30ead254621f846291ff23fc4a889cc92471cbc3a748ff924623fc8b8c6ad0ead45be33b874aa2db1aa437f516b80a645a621c8452a25719cc89551678d521d5a8b2c59d09de14728b1c4ef0a4145860df81eea2bf05848aec73d0a95456e39e83a6a2b313b428f51578e2a185c30a80590876114a8aac4ed0a39454e39e8161074d45462d18756a29f166c3ab514d85d60f4a343c6b30d0d452e2fb8698a293090421151478e7a05842b38544a28b16ac2c0514380fe020c88e84e92013402442351418d4e1d5a89fc36d084d44f62cf913b837e164a89cc5fb0bf200ca47fc5a311fd0da604180810d0d0d5e1ab8368847f1b3c06d4233847e08cc06d51378cca1d0a89ac6a50ead44ce39a876aa263158c2f0512f85d61a6a896c19b03d544ae2fb8616933f0bac1e6495189b6267a47fc8ff07be2542894c3670df5449e13382f09247248c1ee8950a24b2244433512386be1082890c847223f22443a2511d89d2160a414c06310522094814904b00160a5a88dc08501ea036a42ec85d0c614466029809ea22f06842428e64a22b1ec43c85113839e023a888c7a5102a0fb2256c0e3095a010444e510f8b4607c26ebcde50c56375a886c59b038a006c04f510b808e027a884c5c109ea1642883c58d1f5d1f3e04787cf04554416101838d02a5431e193825f218d440e27a859b0b66164283dc32704be41ea86ac6a521a942ae3c99053215542d617a825b2169427e105841b04a51816302909ea203190c324871a9c9b39340b6817b1d5939366fa81751c9943fe2d287568883110c220871aa1fb02041949036a1f7413c22950f983ca1d5a87bc4ed0a35078610681e0a1eb1b343b350f3870604ba878c4bb1bc943be3c390ed89721e72875c7350b721daa874c21902cd439e0c4824aa0671ec481950e58bee1852845c0692115438e0ff81b0a1c310241bc83d2a1bf1aac18c50dd87ee036a86dc21b1f9d436607d8078a1af1b8c37085fd0d3d42fe30f84628f9f1e4c3e7481189a642fa21ac43510213f3e1a28fcea1ab17dc34f50d38bfa195a3dac7b5045542fe3b290bea10b0bf484250d1895e0242867c2f920f5433603987870f6242da854d0a90f0d432e3098756a19310dc22950c78f421e1c3f387aea0cf419c0aa50c58f3a40ca85fc3450dc541ae0aa906b036542be85f87a89c9f12cc25c84bb1c9e394c10d90ae8f5f0bdc170401582621ebc00a41e183c2065412550c381d21e8403980371afd43062688fc0a17f1ec40aa508d81d20c7c17a908c8097012c03c50ad84be0c7c17a804305c21fac3ec90aca17b1cd43b350bb842e42e60858166a16f07f40838154a16b0c7c82b82e0a16707f40aa50b18eca0d1420450af868a036a856c38304f942ae047800505c142a63d88874a11b096c01d82e120ee01ca842c03f04b641ee0479079a0c60b82838d03f02a940ae8158072a09f10f421d871a8623014418880a0a08b415408a83d2a0831cd42dc8766a077051c81cc5a503d940b6071803f05fe227a812c7e31fba05627f3c04f03c241027f0c73d07490eae3f0829487470e8c38983aa9fb70bcc05048a3820e056244fc07d2089227603e90849137018c812489380c640ea445c0e1209d18fe036863e9113012403c477981021de2443c1f720712216191902c91070cb483d487f8cba3f9a43ec0871fb521de0fb908c90eb07dc838487380fa41e2436c4851fc101ce02f8072836301fc0d8429580c60a52049c07d0125025e03e809685c3020417041b380fe06ca0dbc07f036d023e03e808e892b020c24a445b80ca116a14dc06305350a66031829882b301840ac415580c2)) (q (ReplayFast.packedGroup 6 0x465c0fe810702aa1ecc4179053194a32e41958681098219fa682d197095632c24c4c20d099e01b43f58ccd193633546618cbb007a07344bdc4c10d020cac07284ab01221e443f3881f0cff125400982e481bf1c4c38c81a10312151c20c8545105a06541e380a3011a14042a484550b5205a401b80df0cfe25ec68284ab131201ca682c4851d5926263c4879301be00dc04881cd090a37da486c3d7121925ee0c483c7222d19fe05180df006e08343898719034206242a38545099e01b441687eb070e10641e390b1032a05a4084867f0956250c18e833700e61e3c3bd84851dfe3b9a4a1c4190e32068438981890a8a08342a3806d099e036c4bd83d7128519fe0848419078e02342808549090a3bea280c20d0a01042601b80df2199028e10687130e3206840c485470a8a133c036882d0fd60e1c20c83c7032a06740b48109014601fc0fe81070cfe446c18e89891a0a03ac25a902e9a0b26243898719034206242a38387041a10642a284cf00da20b43f580a3021207f4083816902aa1ecc3e081b70aee06540ce83c70cfe0834267806d0a92446c19b8341063a02140b4810703fa05547ee878d00fe100c7298d0501d240bc72787a1090a3d5a682cf2301d641ba4c4c387041a106438c81a10e2606242a28547099e01b441687eb014604240fe810702d205543d987c1036e15dc2a48195033a0f1c33f911b066e0d0418e9053207e26246978d231a2a097c20182df1ca60bd4682498980da0834267911b066e0d0418e81fd00fe01843f58387083242c40ce89891a1a347469a8dbb84be367634082e4931301b410684cf22360c7425a80f120951fae044833d01b519fe0b4810703fa01fc33f81c720e119fe10690b104a216e4204831d06820cdc33f8dcb090a322a33fc1551fba1e3433f8c9901e2415a33fc0eb23421e842428dba8147042410684190e32068438981890a8a20b42a3806d099e06540ce816901460d0488d898881470f141c3820d078e42c403684cf02d2028c2808d9d066e2622280c5b304a211fe2cf81ee81470dfc1c083c5041a0f1c858806d099e021488d831d066e100c7298e85006a014c70280a319ba336c66c825f05ea0b7c3f587d904fd028e03684cf22360c740b480e90a02469c11d867f00e61e1c3f3847f04be0b7c17980a288ff3b6c23f8ed68cff3b147698ecd1d761a0484645018a9240dc2d9867b04a2071c2808dff218e19fc76b4dff9c0242346ff467f81d201cc3c487ab0202431c33f4e0599be3b9c23f8ee2802b018464e8ce519ba339c66d8ce10202020c12f80450a0a10ac00a4435886a381423f8e08886b040401c85010f421e243d584351dae19fe09885051db510d608085010f421e1c01c80610102097c86384350ede3bf42158ef48a033b3c23f8eca886b020401c810100c219fc3408ecd1df61e841c7825f0f0e1e243b787ab0262141428084349b3b367c6d08d6b190236ac6ce919d218d26261c3820d21621c5c20480db0b720f141e3808b04a21a840e389891b8b04040838d6a9313022c8388d9f1b5626246d24109870e083420c871903421c4c0c48545216220b42a3806d099e065438b81090c4e388c6cc8d8f066e036c1e28dc49c471c4c38c81a10312151c0368545099e0674106911b066e33140758e229ca7014438c871304d6021410683811d09388e0c4819d0e261c640d0854700da08342a284cf22360cdc6628039067a3a1c1a08e79063a05a41e38e5f020637ae040825f00c601cc3c387dd0ede412421490be8c4f08346f78d69066e446a084c387041a106438c81a10e2606242a290b1105a151c03684cf032a06740b4837507ca388c18e8341067a394c6f58d691bda326c6fe80e90c4e09442ed83c70211189e1c3820d083242c46fe84cf06ea0f940eb81e50213379c08486270ead042603981090f11189e01d83111bd10426040825f00c601cc3c387dd2092187c3948627072a202c44081090ee210a42314e53870e20b472947af80a61c3635680a0886700e402f87a104be1e1c3c487e70fba1eac8248729072a1e0c3d780810cf617b47f48e750d0239a4386810308661dba73ace631d5a1c3408185010261394e0c4871903421c4c2a2820d083242c47294e23841a10648588717078a388a729c37f07020f1c1e287130e3206840c4854700da15142678195033a05a438b8419041a388c065831d0682100c7298e75234939fe2428e889ceb1c6438985450a8e3a140b48e751cfd3a1603684cf006610fc8d3823b013d39fe0288e7f0fd61e2c7408cc1215a32fa740c7a1090a3a0273fc2e505c2097c7384e758e261c642a38545099e05a433d9037234e08ec04f80a3006a014c02882f31d0a333473a8e7f04b641da742c0810d0233547428e691d4a017c3d0825f020610ac3b88788a34f09440f29094a06f133c21f84a09ca731fc6cc8d8d1b161e8412f87870fce0b9433d86811b263fa42c385b303de0942711c419041a446c06d8d991b8b363404586a11b262626340898907ae2552416c71903421c4c0c485450b52151c0ca819d02d210641068387018a037407a80fd08121d642e18765078a0f1c81b8dc51c4635a46c68c7f1b320c7c8d186eb09761e1c41686bd0cf61a047f48d929c4711547118e53234b3a242428cc29ca700f418f82f91ca60b8c3f587ef0f16) (ReplayFast.packedGroup 6 0x6d62a385650e920b540da846f1c5117c67438d8f1d2a00dc4bd8e8f0a9211bc74644ad80fe15142a587670ad215943a4824f05aa071c0da81ef0eaa167c37f85490d3e1b7c30f845f006601642568e871cf23a3c749832704be12d4100889a895b19fc21a87c91aea389c7158e2f106612bc21584b50af2124a23fc4090e261c6415382b90e9611fc2a5864d0ecd11fe38b8713216214a4328410988320f0c10680c508121d6407a80dd018e428c0c48109216216e42e1824f038e01fc02f847f006e12b40fe867f0f8a1f043cb8091011e135417c879f06420c9479a44ad895a14a43a5867108c610dc242847b1d4112b62a38749090e11bc755447f838e017c25685f103fa11fc2a485470aca1d240da82d48be317c43d7807f20961e7c3f087c10cfe36346c58d9908fe41242a4862b1b2117c625b84bb0be215246ee47af863e0c846d945f1896a43c2256c1c703de1d5434d84a308fe19fc21a87c71b0e35cc6b88d7f0fde0cac6dd447f9b1a362c6cc8d93063e097c25d86eb0d020b9435e88170fe110d60818434821310641e1820d018a102407a80c7018202fc85181890a8a152c3b385690aca1d2412782d5038e06d40f787550b3e1bfc2a4869f0dbe117c0198059090e04246cb8dc5086a3612084c05f095a04247598eaf1d063a2c751820109720c8423f44ad9ca237ec7108e43096a07f418f847f85f212b2084c16d021110d60b69070836b01540a34095802a0e1c20c87190e26028c1e18381214606241bf83c7078a083404a8253049e031406e80f5038e10240da85450a961d9c3a481e1086a11fc2438ed088ff017c19084871e0236a47338edf040a12e403e907483c3193415341b5881242c42e181b50e9214a40f04435890e3ba20f0c48708de3be20dac5470e96152416282b903c206d46d08ee51daa3b1c7758ebf064e1a0484241b5836a0c7c1908ec4836b10d46cf8ee11d7a3b6401b81b4886b11fc01b843488ff36ac6d38da51b361a040ba908c886b0be404787950f221e2c3f38073232605d476141e19b12398c7348e5d1cbe396401b832b036b1bac8214095802a0e1c20c87190e26028c1e18381214606241e383c50a020dd410683e50ad215142a3874b099e42c42dc85b3057219c42a4840908c6031418e801f086e092c8bb81c7028e02547328de71cba397c72d817b0865025622a80951c12380c0ba8434812b11540b684351c0900561c384190e321c4c05183c30702428c0c483c7078a1404106809501be320465d80f503c2092c1298c9d038e168c2b4875719ce15142a3874b0f5e05bc2d982b90a9200520c4c20d01fa0cdc12984090ad216e42a240df80fe14043898719083208341e2838101be094c12780dd01ea071c63f8c8b191201840fe867f063e1f1405e84b9097632548588c9881bf10641e181af041a15a42a2874b0a8e133c85885b90b66176c16286710a92102423180c5063a007c21b824b22ee071c0a381ef01be06d408390710cfe1f1c3f780a103120bcc0b78ca5197232c434082e2836b332423b8cce831335946838d251aba1a0417040df998a34c4653810702de41c204ac0a30e2610641c38095078615a48b74095870e028c06f85010e2e1c4c1ba871908320834129824f017e030406280dd01fa071c20483c507020dfc1e190a3036a11fc2f88095198a34ac33f80410f8a1e5c048409581ba0be418f809503120b7c8c9879104be1efc33f8cbf055633022f8c0bf018203740e38387018a10241e181b508fe17c401a805901221e443f387bf0cfe331465f831f232519fe0fe8107036117c605f80c101ba071c1c380c508120f0c0da847f035e02340198439086e151c2a585650e9242c42e181470dfa1a8432881ef0eaa0c5c2f89199194d17c617c831f03122c2c5828b07161e2c3416f85f10e521ac433084e904be217223fccc303fa041c0d887c50f2e024401a803d008200cc6528d1f089e051a0dac1c7018e030405f81af011a06d425584af1a46347c21c8033093e015c23f41b5818a19fc0da831f064e0cac6868d35054e1d94823467f85f20bf467e84ab095e0b146978d2b0e9610e402c856508a506d606e80c703120b7c171800f000a19ec04787910f7e06d40d88577091e07f42518ccc8313037406080bf0fda1fbc3e28799011e00d4001803d008200cc0da81b10aee07f41008c9b199233440a384370aca3f9206fc501083208340c480df04a6093c05f80c101ba03f40e383c5078e0e041bf8cdd19be12ac25782f9063e3394670919f08721fbc0198799006a023a06fc5010e261c6420c80de8a03106410680f9231e094c2b483c283131c4c38c84190312037e06f83c5078e41141e185690a8d062620c820d04a6093c06e80fd038e0f141e38cdd19be0be418f809520c6467a06fc7130e32106410683c5078e337482283c30ad215143a590b10b660b2c1628ceb0a92337c66c832b19ca0394375803f2085028e3898719083208341c3819d034206540c485450a8e133c036882d21620f1c3f580a3011a14042a480df0cfe339464e8cdd19d600f419586810956250c1a0833719b6337c12f80e305f241e4049467f82d206740d0819503121c6438985450a8e20b41c3820d083242c41e380a3011a14042a480df13120834267806d0fd60e1c20c90b11a0a19fc8cb8cb08cff))) (q (q (ReplayFast.packedGroup 6 0x3a2e036806b00ce11ac2428d129cd701b403484ed0a8d331e0b58cc69be339ac0b881771be139ae706816d1cd53a26812829a9ce30ef47384e878d4a1282742c72f0e993a0e398874c9d03167c0df81ea9cff15940a348bd91860f5c45e4e798eae169422948f187f21092471c8e311e139de2cf87569ceb0de41d64e718cee1d32734c06d00d6399e2fa86569ccb0c8444d4e6386f20f3a72fc2591cbb0cbc14b4e5b9fae118a72cc4d108c539562fe86a09ca7031c06287650dc9393e21c849e9c9b03f420d8251049617740d54e438e6e1da2717c579036d228e0fe88a29c57018410287a49c4f03d40eb809c9c4713dc223871a9c43080c0ac4e1f83fa041c0e4816b20d5339e67386ba9c17114402a861a9c131c8c87583f908022eec1eb8b509c0b133434884470941380e2dc91309c0308cc6f34dff90d221224a2c3af084523c645a88cb025622f2471c94511c604a44784945824e04944a24dfd8d8e37d639987669bdf1c843a04ded89da37ae39e871a9bd31cc41db874e9bcf168c2f24ddd8e6e0fec3b54dd789ea16444a8854a9b9708343f54db38b5636cc38387031b771a0c813875c9b6716ac8c28d969b571c7c3a04da9877a1d326d3c7551b4307b40f5804f0141366e30b861500b245a26ccc73d0a81365e2d5857c9b2b1ac42f686829b1f343c79e84691e7d36367978f410d023d226c5c085010e08e40f4480f8e66203a6c4c08b010e167c2ca4d658ad2248a6aec247035134d612384269043208442085069a4f1a7c35086a30dc533662cd8cd89a4b0a2c1894d078eaa0c5a66ac085010e3352682c5a10ac64552675c6bf19cf21443d24ce58b36093266cc08b010e16d42ca4cd58b4609040f64cd1891e1a0a47ac553119b13a428448bf91ea334445f812b119933460938125129123d645c88e7025223d2666c085004e0064043903b03d132fe3aa81ec997719cc3a546338c661c6a652c3c1124532663918c988f071e0c1ca4c99872a1d143c1c78311313256420889709e5324e2dc85e2977316ac2bf4b4f8116021c8494a558472108a529c72f0ada1d3a527c053014129160b084ed202e146a138c27104e61c6a518c081063e1e923b7c06304b21dba511c083097e1e72510c32d040e412a13ec25904f9283e02789888ba317442d7498981ee0c1c05049438e4a1d7a450c0fd105b083406d47f181fa1de610780da8e0b11ec7c04627883a10647b545f191422232280c4e90afd06d603481b4873313d489d4095812a0f0a171d1250d09037e377877f11290256106824b04a6168c39785690e961d3c1cc80950e321c5c00a83c70702411416586710a8a151c4a884cf21621a84231801f086e45dc0a381ef011a0b8c06f86270851037e1e3850101be339c65d816f193910a65a783d717710b8e51083d7141d02561cc872f041a094c12585a30ad21d3c3a583d3035e07540eb81bf0376428c1c8840901b20d0419b8345012a151c2a184e70e2a13dc32d87f1094e463417184291a5a331468e8d0d1a6a329c6988d2f0c5605bc3408a4e8853150c2d483e5085220b42428f791eb61a047ba44298be237bc7058e2c85c708342d48409068a0d0418e824b038e0f9417184290e0a250c3bc8f5708e63d3a3bcc7792186097c3c387e70fba0b7c82482f91bad250e4a1868108de12147d449438ef23cc42398f328ef31de42428f608ef31de42398f648ef318ac52986b30cf22942382c4290ef21c144a18c891a4e342c690862b095628c24a1c06101061a0464c8d5b1a3632e4071803d05f210b412f810120e51de66a9846b1ab910a63138429196235740b78ccc8853189c3828429194a1a0465c442982de10a2382ccc30d023352313ce4d0c4e05b40bd8eb10d023a22313c62702ea37b43408dfc8c4f387c3408e5485c720b41718627006e00e4219cd8102ea35a2171c433085205bc63f8cc3007a0b8a219c433195e31f46528cb91946001c25b80e305f218ac22d90ab1045189e3bc862702ea1c123bcc16d02f61de2416ca55148a288c803905f0afd1fc624f86a0812b1cbc12985690e9e428c12585a30bc214d404a47799b2a0b8c74447059ad20b8c6f646279b020b8c70f45f182da05ec74842e381c60be4047906305c510ce63e8ca51946038c12f90ce8853324c68b8d651a4a3574071803d05f21a0483d4399841a094c2b4824b0b460cf420483918b7217820dac06d0a850626268876682130e443828398814714a422187670c86118a04ac72f0e36151c3a584430c7d005620c820d070e0f9438c83750e26028c1e283c707020f0c8518189002a0254084824b04a6071c2d185690a8a151c3a584cf216216e42d98549058a0ae4338840908c60c7400f8429086e45dc0a381ef011a06d421981070cfe41c421a87c702ea387c70d8e150fde097c256c2f505bd10ce07484331bda37f46f48df50dd611fe34090b4886701fc08184331c9a05ec7448eb11cee1a043bc44338072017c7408e7f0f0e10cc3b7825b1ce106d603680eb036a3a1c3138e791d2200e4081817b1bd506d60839071086a05d4716410988321c6438983c30702428c0c4837f078e0f142808717041a02fc06080c5018e037407a840908fe042425690b10b72170c12781c70be2041c33f9071086a1f140ba8797036a14a42a48dcb1eea1ebe01b84ab0121) (ReplayFast.packedGroup 6 0x328c0348c9b195201741318eb1096e11ac3df8cb31fa6148c2958c9f0c0e1c6c0fb80ef1c3e40c465583c719390e3e03480671d6615ac0d3414f80ce053c2338cad04f6234c2b089d484f7009400b8d0508a5053e0338cb30a4614ac0a785d91d25053e033806b194601a464d8ca9019e017445988d313aa3b3c25b846d04c610bc2188eeb0f4a32e43bd9029071e18b422b8741112e1ef40c082cb194e0b14650814f04b2260414a8411070e42c4655414f9166017420583af069a25ac4a6827904f6053a1c7c8b3071e272a218c0cf0182019c07780f1193e329c20e8252885f01a40338c9b019e030410181f719563be464f438f80ce32a4131806b194601a464d805d1dd6004465c83750c65098e033806b19460c841658ca684c3098c13087768023412c412845b002210c42178775071e3b9a775c62b065e412c412845b002210c42178775071e0e2c773c7411d6f1ddc4464eb38bba11ac6594e939d6237dc7674e6b8f021d02726c5cf03c5389e2fa86169b4701ac0338d171a1e3ba46884d618e2a1c3c2a3488b80fe222a43ac7391cd5196628c87568cab1964387865490e7033c0608ee684ab11cc7c541e39d2a01b4035806900ce138c77581e31a723cfc74b8f89090a121c7568f871f16095471985170aea3f1c0b4852b0a463c44303861103ee1c6c792906f0f0e1ec443a8157020e0e3477683c71ef509560f1806d1dd6019c69c8f8900d23a5c0358f3f09b6138c27080cf023e05b408082550f0e1e243c787b10f261dec8828f7b10e6373c6b08da3034a39340eb90b31dd9368e775806700da078c69c80691d2e05b47594d6180da01ac79f80c1002e3d9c190893f9fb60d3a439c06700da34e401c811f019e01a40488873038e073c0e68f111dda0f247268f5d05f23d9a12ac06700da34e401c80691d2e05b403941c983923adc0e68dae8393073c0e48da283c724fc23d84851dd6136c2708e9500da01a412a81691ac2078c7498ee91d3e05c478c41e3819e030412681e3134538767ca88831de1268e3ab86a91345358612a8169127e11ec24384851dd63a5406780c100da01a46b089a7049a389c0b68ea71d56387474f4e279dd624fc12a8069090a35844d380cf02d2030412684871d2a01b47588e4b1c8e38762ba85a51bef18343ab4d6182ee05c46fb49a780da01a4736816d1c1d095649f8eeb09ae136c27184e1134e095475947bf81a601b403480670ace13b46b081a722ca3f6212ac25508f6121403680691f363ac474f81a10072040470e8f1884ab121c242806d00d209547558fa71c96068401c81011c3a3c7a12ac06d00d601a4308825503421efc73e8f071c3200e40808e1da05621d23dfc1a10c22181c03680691c3a37dc7368ea91ce614ac291906f0e361e1c3c787bf0ef6389c74e83c721423982713c06d00d222141658e8c9c3b389c0368e1d0f0e41bc8d18e129c3b01b402e87b102aa055c0048101020e0e343ce8e071c7a0c9c1e48e1c9c4f0684036820303fa07dc78b8eb71e3a14ac29183c70e350956036806b00d2019c00b8ea71ea2391c0d38f2d0072040412c906f0f0e1e243d887930fae0554882827f03fa3e5c1798ef70832389c12a8dd9038e024277dc6690e7239a2765c71f0eb9269e49f847b090e121477584d709c6269c75d4e1f871a0cb481e49a780da066c0ca8fa71f363c6c034806d1d4e07dc0358f510c223cb483787870f6221d40ab8009020e0e344438ef71f2e0c9c1e48f60927f136c74a893f0ab6269a49fc4db1dd6019c0368d571162135c2718d55127e05a40cd81a1195e33d4033806d00d2332c0fb810100d6344c06980cf205e0cbc193832d1ab634846a187650b9a15dc1e48e1f19c524fe0368eeb00ce01ac68980691996135c27180cf018224fc67a824d04a610646a18203071a0cb44418ce303ae07546478caf00fa04043ba493f9d2a01b477580671aaa01a466584db127e356423c8d471dd232bc0b588c6927f019c775806d00d2332c0fb8e951aaa15d40358d1309ae136c2718efb127e32bc080816b1d960cbc1908d5b0dea34b249fc06d00ce355428a893f0eae1aac1ee89169df7136c27089a29dd7138477584db13453be620c82529deb09647324eeb88ca11bc2368067004a005c33a8d4f08a6019c236846b08de358c2328d4f0a26459a774c19b0a2e15d2773c1a104a53b8e1fc87689da71d5c06980251da53b8621684929dbf07f48184edb8e6a39aa76bc59d0ead3b563068cd78a261d5a641ced51906073466b4ed5839e07246404ed38d461282765d02f0ace22b274ac6771d293b0e7568d3892e325c44b54e959d5e3a547618565019e03040b482530042005c7658ec71d9a05ac0a38ece9da301b40338d3908da34f2767c06d00ce32dc2368cae9d070edc7414ecd80da01a40338cd308da332a765c06d00d2121c2378eab02e23c7a763c06d00ce33e42368cf49d873a141e08ec29d8b1cac3a64ec39d5e22f275fc6a90c293af623d8e9e9d77234c759c4db118d3ac60368eb108de11ec71f4eb180da019c657846519593abe33b8ea292e313844b8414f82a2053c81a4ead88de11ec7be4ea58e620ecc3a64ea38e5e36a2750c1290a19358603680671ac211bc7d24e958e5e45ba749c06d00d211bc75381711e353a46837878705261e72747c72f1cd5)) (q (ReplayFast.packedGroup 6 0x34aa44ec42f071e06d40a780d100da01a4033805d0046173c6ea8e191c7e384c6518d4719ea332c6578757040a3f9c25c8479191e356403e804101ca12bc1658d2d06421df444e86eb05e60be46ad8d210d1a0bc2651ce1300d2019c2328cad199233cc102875708da3f9c6a78c8d01ca328c01f860f1a01391603e832101c61e9a71fc42f071e01b40338e3c9c3310bc1c7806d00ce386471ecd391c53119469b4e1d85f20bf469682bd1a0538660a785a9043e06d41c785e51c27008400b85a10b463ac40cd81429be701a4033846519913756217838f00da01ac0338d1313471194688442f88f610ba46dc1710f6b1ed4039487b8042005c28a81430b4615d2275c78700e5024e17f8092885f11bc1c781b5029e0304036806b00d23df471f8e9f1e9a066c10280eb0972121c7ce842f09d63c642ef875711b60b2c7b6832110f60a541c3838d1f2a23ee20c809491b701b40358f4d04b20b14795487b80da01ac7a6832100ba1f84814904b146201f47af8dd5061a21ea275c06d1efa12e471f819b00d23a7c0b884ea885f01b425c80eb033601a474f88db085e174c0b888d291b701b40358f4d00d23a7c06780c104a6093420c81d51c39235e32e86630cca235c46d86a90a1717d430a44eb840a15342e785690ac623744658747111e20ec28584eb09d2221e0aa878b8b5a214c3dd438f836a0e3c3c5846f004a005c22985171d9d1e2e00b80250c1a06d466b84528efb1df4272438f9cea06d40a7806d00ce23ec65784871c960e3c2e785d309c2136c7078fd30a26268a1c7c06d00ce32bc2438e4b1c521d240348df3040a12e4075806b1c3201741c78e4520961e2c3f086111c2609648378887052a05a47078387071a0f0c20c8e3c871f01b40338caf090e392c71484b900d237cc7738e0f02e20e3c30888b3110e384a773c57700da019c65784871c9638a40348df3040a12e4075805d1dce3bae3d38ee990a616b2773c0c100da005c03e807f1afa381c76dc1d7013d38a6035806d1c320c841658e289c8b034c03680831c9e391247dc8fb03693ace35a862e9d2701b403487150e1e152a745c6b507d2250a73ac1b500da019c4cc85171c6732a42378e329c9b1c64389854a8f031e0428341b5829e16a40da4e1f81d20c84001c79d205e1e1c00180729b4701b46d1818188de12147c3414f9c3e11bc0a7417f84be226a0a7c14f02fe387c242806d086211ec0c08f9a9c930c9c8244a458e7a2912723c2030fc9387e0bf814f00da019c43f8e1f1aaa356423b81811a8d387e036806710fe11ac6b184650302352a6fbc5f120c106060c08df69b4701b40338d3908d634ea6a0c7d70fed347e17f90208c5b1aac3ab44598642096417f889d012611643ca87e1052d1766395874a88af1b443b44181804a005c28c845282ff18b40a78067004a005c22b817f08ca06046a6417f829e05fc316845708da17742ec84651a3e01ac0338025002e06046884d1f9a3e1d5c0608067002e23ec6a786ad0c1e0284680803f1919347e03480670eae23ec6a78cc919e607dc0778ca3896e019c02e8ca31a3e0204193879d0f221a9406980c100ce009400b86ad0c1e02842508d01191a352417e84ab0125328e068802313b71ab435282f091f7145c4cc47bd837e398a22bc62d02fe053c033806d1a72066c22b462d82fe053c036862d033615c44cc8eac8c5b053c0bf84578ac6008400b8146885f11bc78c41818a2e114a0bfc45708de393422b88fb13963a544ea8663085e053c033817f0c5a21d20bfce4d1d2a275447d89cb0cc610bc2a687210e82225c3de8457029e328c774819b11a605fc0c0846503ee3a544ea89cb0cc61c843a0888d1f621164459806700ba368c6a6862b01de35441658d2b064202f44098d410eba276a6a0c32103ee1d643b28d41071a10441f84ca39c9a3a544ea88fb1396198c217854d0e421d04447883b08ae053c03384651a6e145c28689b091f710bc0a78e4d08ae19b42378e9513aa019c3168ca310eb11946a7462d93aa019c7748ca31a7910be22b846f085e393474a89d500ce18b443a89cb0cc623ec6b1462d885e115c726806b00ce197447d8d170c5a21d44e5462d9d2a2754316862b0e823b6c446917d13b510be22b8e4d1d2a275403389b10aaa10bc4cc8ca188ca352a4ccc025002e114a217ce4d1d2a27544d8855508ae11a423a89b1085e1d1a22bce4d1d2a27540a7806d00ce115c4cc89b10aaa328465ccc9b1aa9328674a806d00ce15d40cd8ec29333053c65085151c9a459c4cc4cb58e7a39d2655c06d00ce275465185231ab126664e884dd1331328e331866513963bec4e84ca180da019c65088fb1aa9328622b806d11f6326e23d8f9a88af393422b814e91f7393474a89d5029e1584469813b11f60f7c4a644579332326c012801708a6145c4cc806d00ce355422b8430993701b4033845710d91efe036806b1d163d42303c4851e5910c624284871f4d053e726806d00ce053c65784871c9610c4291c99908af137433a89d08863053c0368067195e121c72584851c8e3ac472485d91bed10be447883b0a190e3e0368067195e121c72584851c8e3ac4012801708a615c446384dd0cea236a131c4ed0a41053e2378067029e3a542b48cb308ce09ec656414f9d9e39340338cb5029e0e3c459816900d6) (ReplayFast.packedGroup 6 0xa541c383c287cf01a4036806b1cfa0c84060805d002e05640eb83e71cc21f1c3e2807f03fe1dec05e84d9127d0f9e034806d038e075c8718e60871f1064306838e811f0bfc0474121812a053c082848100da0fc43a481a10a9a00e403480eb00e61e1c3d883e702423a3408091050c4e3dac439887b0bba0e1c7b8820502a50f9e03683f10e92120401c806b00d239f479c810100d201b40358e7d01d60684456805d00e61e1c3d883e71e960c8c101879d09aa231a1f3c06900da01ac73e81a1083221ec43983870bba054c1028f52824303ac46e88ad0cba00e4036806906421e843c387890f1e1ec43ee87d70ef60b143da83870e461d0444a885f10f6227412c829702423a74080876f0bde18bc6fc86eb05030f641a741218fba0c8412c8297115a01b4034805d071a0f9c31785ef0ede09fc140810305fe04847308d9103ae22d21f3cdf909760f9c3ce489d80da01a47398f290202441243dc41907851ed646083af11790fc60d0848107e205b445687b5083221cc2ee848702da01b4035805d1eaa3dcc7d5832101d61e8410290ee8f6b0fc4036806b090e3d547b98f99064203ac72343f180da01a42438eaa84c7025403687a9020a02540a7811f019e030403683f103421ed47e9824d0b4a098a3dac09500da04141f885df0eae0254036814f020a0fc42ef81a1023e1ed420c824111c6033c01085210e3213bc0e283ce8f6b041404a806d029e0fc40d087b502da230c35683d911751ed603680691d791206240841d0b0d1ea623d84871f39161e06880c10d521ab41b9448180da0b2c24084308ae30af430b4481883a0e3a1f8c48519350e3e84c8872820b025403681051e220e3c785848705963c7a1c7c14f00da01a40828e6d020201ac7838f11023e02544d387a106421e1c3f387b1220a3c5c1c783f11b5e07241e4919b1e110fc60a78095020a01b4788838f038e047c4d3806b1e0e1e843c7877b064203a40608017013a0bcc1ed834c871f01b40348e6d0202047c4d3806b1e0e1e843c387890f5600e409884ff13323c64240844d08963c7c1628f0311621dba082c14f012a00e4036806b00d205dc1f8838f0b0e02dc0fb81f91d2e39f4746847b090a121c18887a11d3e3a9c75587870f121d243ee87ab133213fc098800f020a0a5464c89d50ae223722c3c095029e05dc073803906221ed2282c4ff02610e3e1f8809501ce053c01c806d00d20c44282838f1d2d14161888095090e0fc40a780e700720e3c28243118b9e0c42282c06d00d20b2c75543f1829e073c0e3806d018201a400b83f1013e36421f8c1c7029e073c03680c100d6005c1f8809f1b6d0fc60a78101038e025424381cf02ee01b40ac8dcf1bb60b2c6e390a90f410e3e0fb88da82b3030400b809e812b01b4033814f1a72025467a81590b9e019c0368069199607dc080816b02aa40fc3e880c1002e03bc11581c7039e027c647415980ce01b40348ccb029e34e404a8cf503ee04040b58155207e1f4407783110456071c0e78159191d0c462e981e282b303bc033806d00d2332c0fb810102d605543dc877b1fba01ac68980c100ba005c04e82f3062234840ac830709c2136469688b3064202f2188c06700da01a466581f7020205ac0aa87b320a601ac6898327232105660608017013a0bcc035806d00ce344c1838d2d064203b41a740a9839e0384048409580da019c0548d5500d2332c080809510e6102c033806d00d2332c20c8d43040601ac689841d1a5a0c841c681590f7220541f88759062203c41c78775110601f467181d7191d0e3e033806d01a6033c25c84d7096a13646ab8d5313a217342c38ed2812b01b403380a91aaa06840348ccb0bba355c10284b902020c44120806b1a2603042b1850519c601fc1c789991a020b2c69680f111061dd46a1838701290e3e033806d00d6344c1908d2d05960e3a282c06700da071c0358d1300ba075c647807d007a03944cc8d471a02434416587911a5a0c843ce4311834201ac03680671a2601a466580cf0182425c1258d57083a10641028d2d1a860c84078838d09721dd465a88ae8153019c0368025002e02a427f850508a6351a054c06700da01a4665816f0a9a047c0678021113a02a4647831119c607140ef81d7034e4554465431180ce01b40348ccb02de047c44e80a9191e030400b809f00ce01b40348ccb02de04040fe81550f661eac0548c8f0a9a047c0e381310086340c18881a7119616948aa431181820c4487c40a980ce01b40348ccb020202a467181fd215e21ea054c03d00ce01b40348ccb020201ac68980cf004207140e381310f521eb43d88795220a05546a180a90792023c70e8d20913b1534036806922ca150c2d98e951362156c4dd487b807a0734098450f8f5a1f0a217c025002e1684229438f933234020dac7150a41053e217838f00da019c71e838f085e340444e81b5029e1d246568cf30a1e174c655450f871e10bc7588d01036a066c3a4887b029e16a40368069113a15d4287854b0e721cd44e68cad19e601ac03384650ba634446a8862b1395273606980d10dca27343714cf380da019c679846519e9340603680671992351c23c8d58999311b443a4cad829e16a4034838f1d6206d40cd80cf113a03041298419049a07540368fd30a1e152c38983ce991b11946464ca388ca)))) (q (q (q (ReplayFast.packedGroup 6 0x23761df8a5291b7085488348d78d263fda461c8c30142234e00e801f119f0bc406c84a0919706fc2c9871907a5230e06280c705e200c4250487b90f6230c43648c789a60cfc06d48c387ba1ab4354892a91830f9482d487b90f621b245ec3d707ba244a45dc713079922d635686a5124d21ee26e887a9167197c3a148b187f244ca457c2411bcd22b60df842e913b1da4443c7131fdd21ee356887a90ff0f74495487b87ba2462439c379074921b64a086a909ba255a40dc72d1b511f5e3998ee28f8f0fec72147bf8e6a1da23dac41d04a11e8638b86568f1f17dc35286168f03133419f86950dbd1dbe269821b0eca1732386c5c302951bc61ef83e115c11b764fb855513f91b6e23787a8886310c443f430587a60c147f8462f886221b46b1443188de10c2313c06701e63f3a0abc7b702ad148e12c832d05291206079910a885f13bc2c943ab8c0200ca1c5c71f20321d72188c63b1cb109f634a84a084f709b47fa42638996163c2e641e383b233940e2414f8e721942069c2170811033e36d80d90db902561758314811f013403c405d9d6e1d0a00bc62b1cb9004600b8011012a11bc034806708d6333a00bc06900ce00440f1809500ba023c2378cbd002e3b3476a8fd2811f0254237801100ba0c442918ecc80d7073c047405d802202540a7811f04f6005e2378df2802302542378067012a0eac13e814f03c6098c313816b0ede33cc2ee801108ca3532008c14f012a078c13e82630756189c0b5876f19e6177c2178d01023e0404682806700ba081426187570596004465187350e7a0c8400b8c8d00fa00f4071879f0eea1e4c1c688e301c603440678067038e090404782c5081233fa008c095098608140a7862702d60eac2178d0103c609f4131876f0b9e019c02e82cb19460c8400b8c8d00fa038c72288530b5e1d6400886a501a5004604a83ab085e08140a781010986078c13e82630c4e05ac3b78775071633cc2ee8e9300ce11b4317854d00da01ac02e84810cb618ac00889e081a7034c06886f10dc1005e06080170e191dbe08f80cf018218bc2ba84ed0a4216941268cf28c4f0eac131827d03c602540a786270ede18bc2ba476f823e033c06080670042005c27685210b4a167412688b5038a027c641462f80ce1d24664462784c609f4313856911b9189e13183ab11ae09f42a6814f0202025408f8d0511961d1c447883b08ca12dc30385cf00ce233c2d98d4d040a221a303c4e90a0d17be08f8d048b0f1e143ae43ab84c609f40a78025002e0eac0b583112306234a2b8c1d104550eae04a846d08de09f41d580c100ce009400b84530a261d5c30686ad0142325a22cc7df05290eae04a826304fa053c0f1811f007a266422c8d050a2615c4439841d0eae3aec072846d08de01ac033805d0c1a184c68c8d5f1a66342425583aa8ae311bc763860d0ae1116622c827d19ae26622b8c08d00ce3b1c30882cb19da0c6c67782ff123e136c48b445981a6009474343ab84b20c8404984590f2a05441d5426384c609f401280170a0b159c22944d9859615c226ac58f03890f9e0fb83e684c70254131806709aa328c13e81e3034233cc07681f702d2053c06080170622136411581c7039e027c64644eb85be1fbc51844d983ee040483344d584c6078c1658d00890311946a8442f80d6019c4d143f180fa020c6dc438f8e8e13a43c0427d84c60254235838f04fa019c0a7811f00d2069c67b809508ca0c446a588d3085e17a21f3c0ed205d09f6033809508ca352c13e80cf00ce053c0f18101071e025425b84651a960f9c060825104a6400c4cc43e780d6019c68b805d083a10646988d45064203c41c682030ffa22b41d888ae871f019c04a8ca100ce053c0b58cf702d201ac68b81e3023e033c0608025002e09f41268253083235141c68e7900d601a43aa89990d5214744b887110e320eb213ec42f029e047c8aa899883c7019c1318da3012a119469b81e31da1098e237809483c7009400b8ed508a505660fb812182020552082c20502a90256036809502423ab404a806d024204142438f8a820b053c034806d02423a5c04a816d007203ac2758121012a053c034806d1d2e05b4080810502b203ac0f185dd1f12081425c82630bbe09f47b3841b0b0e1d5a13ec06d00d63cfc02e83210f3a020403f8f5d07923bb20f1c121012a053c034806d1d2e05b408081e31f1208140aa8095024201b40a780691d2e05b40758fdd0f1a41bc3088f2484c701a40368e9700d63cfc02e83a31ef60cb41c688af0ff9078e090806d020a01a474b81590cba15340358f3f0b523a540f189d504c609f41f2838d074625aa13ec06d1ece087c7bd841b1302105440d874684c704840358067068e060630882d082b3025403681810243041404a806d090204840ac84851edd05660908263029e025401c815902da040413e87bf0f421e243d580c1004a005c04f8453038e141213ec06d086205640b6803900da1efc3d087890fae0b14303827d090a376213ec25905fe09fa0acc06d00d21214753412184c6053c04a8105090201b403483f10e920b14090816d00e23a34739838f1d3a09f46c8815907ce075c0818e6084fb01a4036806b02da39f40d080390182017403e82ff09aa071c092909704fa3aa43ec84b91441135612c8321205a023c20587950fc2) (ReplayFast.packedGroup 6 0x403a767c6a91d9d3db635b8ef9204e250a7b5c3dd16393d961bc87310e3533fe67f82f09ec31aac8944f5f88120f327adc37907a93d5e1c083cc9e3b0f6456a4da39df2409c7a54b6196c22b7252cc6a91e39234e52c88d294bb11146d14a5987ae0f7c52e48d391a629627aac1df06313d4e1ef8a6694d30f741ef8a6884e71aa41394f5187ae2bda7a7cb5f07b22b6a6d1cda30ada15027a6c1290a1133fe2fd8cfe9e6b0f745954f298562195a345c4e90bda1adc3928ef90d16219c45288611e521d7a78dc3d71e691a2e2f684e9108a2194440911d1e361a2a798cf3116b93d2e35b87250eb93bc61518ef09e730f745984f3587ba2c02799c3d915c13cc61ec8ad89e5b2d6c1ec8ad69e572d9c581c3d707ba2c0a5b3cae307b22d9a794c3e506ea0f3278dc2db1e353c9601682f09e4703d404e4f1f8e5e1c6a139c2731e3b3b3c2524f1b835e0dd41e94a7795aa0f8453b42738d5209ca1d9c3f911750e961bc917f07e61cc41d9827b07493c661ec8b569e2f0f8453e4f0b838210142c987110ed53c1e1b786fe9e030db4210485b90b6412a77ec6750dfd3bde83486fe9dcf15b47ea4cbb8e5e32ea75dcb3b07ba2e9a5b0c3d916c134ce13d88729a1309ec6844d198e7a05842a24d09875e21ca539c33f07990d6e1b7835a876f1cc433c83b70e99233e395876684e7342413988cf14e63aec73b8f0694bb0f7452e4a739cee3aec52cca5907b229ca467cd0904e60f7c75d88d284e709cc4658d091a32233c5308a76919f346468483df119d346613988cb1a1234647808ef71a1209cc4658d191e023ac476784a1099a3bf47738d331e130f745364d33899a1d5c37b85890cba0f441f283dd14de34cc5334f0787ba0f5c52e4f03848e178a780ceb1011612345428a7f1d9e128406c84cd1dfa29f435b8ef910d222a44a183e51ff216243ab4eff8e2636a2465c59f119534666848d1907be3bb277ec6691d8e195415486fc9a330f7c1398d091d9e128468c84cd0dee19cc3784d1987c23b3c25084cd15c61d5c2cd85890dee2b641e8865d0cd215441f28d1915b53bee33a86f69df317b435b868291a70f6c4694a6187ba298257ac3d707ba2bd2467c3e115a909ce68488cf04e53bde1ee8a689de31cec4394eed87c22b7257ec3dd15f93b9e33c86f691a70f8456848cf805a00bc467427391a63b3c2508fd704e6099c229861a9dc7014404f4ed587ae29ea769c3df16b934261b18d090942111c33a8d9a9da32e0c1ef8ab09d9f111c21c8ecd8cea185254bc3d7152d3b1e2fa86690c2d3af653a83db16ad3aee1fc87570ed616244434eb788023ace39b876a9d6310fc26484a09d570a2c18a4ea988723262753c71307a522ee45d876a9d3f23941ed893a9d3b0f5c4754e9787be23ca74ac12b22853a4e39a871a9c27364480d4df99c2637e2747c3af07453a361eb8bf49d0f04a473ec377070939e638f8e729ceb13dc0194e7382524052736c3d7180139861b1831a99af2eac66b8b989cbb1c9c1f4875e845f08bc06d4e478e72150202ec5ed0e420172656c5ed0e4a32b2722cdff0b0538fe38f85512242355a71eca7d07b62d7a65eccbd114d38ee2b585409bdf197c6f74e378e2a1c3c2a04e198bea3862718c6b50cbe406a717c3a71c3b084408981c48e171c2c2844e198cda1942522c3f91489384e1ef83d7153937e654183db16c936e66dc8cec9be706bc6edc3f31cc5335e5c789b1175d2a7e54f8cd69bab0f940d783ce992f19ac2fa8dd4953319dc64b450b8cd6142a4f0c9e1153137660d783e510c20dd41e74c8386be320a40dc66b1035311e39286b50eb931066208c469bab1cb43284dc798261ad46054db987be0f5c54d4db78dd638ea620c6b518812a7e1ef83d7153d36ce35986b718b936be35986b71885368e222802f0e5e152c711837902cd364635986b7173d355e2748d969aab00cc6a8c3810c5f13e438d4431886218ba6a1c4e91a8644726a2cd971a873ff42834d338d6e3eda698c6b7071534ae27c816322b9346635b901a9a2f0b1c37f4a8787be2a1a382c7051a75344609390149a13133437d4d03a0261432680c365063532b6656868a988b1ac462245f18be21d12345c5ed0d6e1a2a67fc2670c3533de1af831a99e719b430b4cef8d66406a676ca8107b62d8a672c6870d6621a4454875e99af2a141ed8b66999f0a3c30d4cc99c6238ec3ad8e36997b22448304cad90c2219a655c6b51285328e10480da99430f7c1eb8a949937018481e4c998516186a64bc28b0c39323641d88650a0e1c1c3444c8385160c6a548cc8307be0f5c5484c8394ee0f6c5ac4a9994fe0f6c5b04a53867e1be2522c76d0ed61ccc3c04a218e561daa4fbcb9f0d6e2eb24f0c3d707be2a624eac33f0dc1028e29780a28f9f03843e741ff83fe43f244fc0e3113d09f6266827c80d703b403549d18e4a3aca2e8c4b90ba127362b38a4493971c5c1e747b581fa1ed2313c0850c4d078e10481e2812b1a9c04a49bb81fa427a049c03f012526c63598db2934f080471749a381ca4342450c3371141266608390709303168c8864971807a444a442c0ed110922b62ce88ac84c70854131496b842a1352054c03d015107861a181e0927f0fa4803492b843642c21ccc59f0731247e354912a90ef018443b49178d4a452a471c5651d1d)) (q (ReplayFast.packedGroup 6 0x366c8ab859691eb04a447a4d45876a4042656c2770c3132562fa861897730ec48a9468b89d21a2c16d8cac96cf0ddc1ca4b0b8d523b1a407c6a90c3914de58580d10a6e2d9c40784db16e9203e58580d10a6e2d9c66b8bb9215a136c2748b71168e3c6464a8b77101e34c62708b72901f0fe45b886a922ce203c5b7866300ba0dd41e783cd03b233fc19984248b0715f483d8582992b16ac2708b73192a181c2248f7316de198c6984bb99616034429b8b6709b62da25b3ccd716da2d345cc8b7b16ce2e1a585c53716152cee1dd8a5496172cec8718bb907ba3ea41ee8df30aa20f5c1ee84e909b62b9c5798b0d06ee1c8c1fc8745111e22042f68b0b101e40625dcc3dd165e2c245748b1f0aaa2d9e226872316cd2cee06890c717720f746ab8b2516762c445a184e9091e153c2268d449aaf0f746ab8df389b62c1a6abc4db09d215441ee8ae716262c341bb87231c7e16ac88f8745114e223c3ae867d11012ee606890c707ba2cbc5848b31163e1c7c2aa844d16cf404c30346fb889a181a29bc6fb1f1214dc7cb46fb81a21bec66b90cf1be62d9c6848f2c96cf441c4238bb9035e376c5b38b611e32123c6ab5107907a181c684844d1e313fc683a8ff114b2186c00e875515ed2ee65dc911d16ee123c5d44df396da2e1c5ca848f089a350c6f98f30a19f03445b484db16f51bee37d902707ba3ea626d8b1095ef07ac0f780f501411bee57b90e301a2376c88581af22fe0de437d9106967b45fc13d83f30e7a21ca37dc3dd0df61aa459e8fa9219e19945a046fb87ba33fc199833f0df62cf432e915721de3ea48678663166d433e2a890ce9f5319945914b3d8aa21d1c44788451f522cf45898b27222713a47dd4fa997723ea267fccff05e2443600e803108a5433e38f90cea20f376c0d7855507ba2c2458f91071655442e8bf85371f11438e06890c7a1860f7426d8b0495ef438c7d281af218e0f741eb8af915fa2bcc57b8551220f123c46bc44d1a8514de39b840106f23adc72188d70a6e1c6a882c04d05a943f62268be2a1e341d47f88616a1df17d48c550e3a18e2c0c1ee83d715f22bf45798af721a3123c71f50cfa2422ee62748bb8a19b19d4146861ca18f034457a4f1d8b860e6278dc55712990b8e171874296cb3c6c5b24b5995ea3c745ac50c387ba2c5285ac55b187d42ae61f855f14852f5e2a78bd6a1430ddc3918392a0eb1c5c2fd8a58a077156c5f74fdb828e424a7d5c7211745335e5e28b990a9e2e0a5e2c55b0aaa2dea4a7c55517892536525854f1481238e0648faa915b415c1e6452b87ba28321c5c5fb050a186a068c52b0b4a03448b3844f08a23f6c27688e30e5e40c483a894d09c22562068c52b115a11442278fdb0b4a0e2c8b384ed0e6a40c44a7873522ce0fe481e87570ed2172430680d120ea021c842494fa15625364a7894d20e922b62d284ef115a06fc2cb84cb20750e2e7ed8fc719ae42842ad838aa167128c794c4cb099a233a295c5a50a56459c7ed84ed0e6a146c2909031026e04fc85090ab0e6a40f42e485291e5142c63329098a157426426f8f199e322b4a83dc1af20f53f3e2f686b10d093b361ec8ace8a573f6c2d28fcf09de22b40df851b0a5640c452c87171d9a423684690a0a153195c32882a10dc1423627090aa9f9f42342d28fcea11b3f6c2d284ed0a3615347e38cd707170e2c846866521550e2e85090ab21520e2c857c4df16ed0e2e359838b0b5642b626d8b6aa157136c5b950a989c22e92850cb6d213f13745cb509995be0f645b1509788460af42125093a0c60f3c10681eaa11b19945cb4cd7974e2e3c5ba848f19ad42161e783d10112415a83dc5a920d541e6043808907a103460688e690dbd41de05f80c904a6333283ad057006606ec52c505786fe0e040195047810e02140f74f298e6a0fe43df8f2903aa0f4404490469e531094211833920ae1b7c1658f28a0e70f441e780890e26411a838c3d707ba2bcc26f8afea0d7221c81e5069878e1daa833c3f90845418e0f581ef01ea094a82fc33305e1415e2fc85f51fae1b7a824c6770bb1411e1fc8ff907a2411619f87689f130de420087371f120eb2821c3cd11ae1c6a81ec3f90ed540d61ee903509be2cfa766c6a91d9940ee21c84a0a06f1acc765503587ba2c42818c37f0bf61c6a813c3dd165d4096155874ca037137c589501989c22c3a80bc5ed0d6e461c4a150158582186a7edcfdb1f8e13841ee8ffd89b62c3a7fbc23d08493fd639d82a30bea19b43294fe587ba2c8a3afc6b3091e3ef43af868305b60f9438383d1035e3eea7edcfc707ba2cb426e8b089fb31c641e64fd381be41827e7c4ed0aca146a7e3c5a522cd3eae06a821b1ff13ea659184df160d2be61ee83d715f11d7e35986830e021d7a684c3f322fe1cf46844fa586f210041e74f9985b63e5e1bc840107991d4633b87509a6745fc1f98d329f2b10e42524f3387ba2c82522ca4507653bb62708b3895fb0f5c57e4a6994d23bb453f4b659e662d92300c73b0c021c6a78bcf1715b52a161f08a849f1309ec1e64a5987a60f3c19e82f084e709cc52c4afb87ba2bea7bec3791bd93dee38b83cc90af215c3a246f18de22a0a784c3df1e1109ce139859d22cd3de61ee8a5e9eeb17ec14286169ee71aa42fa86690c293dc639c871a9edf0ed47784dd59baa) (ReplayFast.packedGroup 6 0x41fc0dc821d0a9a057c0d6421d9e562d942c388490b520f940af821c97ef0af437f4bcb99ae0f5c5fb494f929e2f2a8c8c36d0dfd062e2d284f1031600ca8c7c5fb050e185a5a7cb4f212600ca8c6c20d03d1462e01981bb2109461e0ae811ca3070de48084cff8e7a33fa8b2cb7b0c0e2e1a663c5b3029532a66f88cf1198e32a202dc13900b542b604591649bd7086c1e741bd837a42b26ccc4f51bd52f5e5eb8d98a2fb0ccc19c869aa2e70f947db516f80b21852786c5d31e19268e3038bfa808301044d151698422044c0b35165887200ca8afcecf093d452e222849e929f156c4a7513b8432069a896c3450dc944ae2678462a25315342a150af9cb21bf2849c59f09fa06f42e0859f215e164c25081bd1fad39a63898e6920ad062e8838137037604740f5818b2125448636089168f071c7c3c1900ca23f1cec70f871aa22f11b42438d388c5f1cf43174f1b8c0e2c7a70fc37b1c3d14ce597854f1635149e29985270e35387e1be803290931c7c42445878e3e161a4a6c0631c3d157678d894d0aba30f2885c73d09f20df438d51078b4a13c401981370a3943c62d48cbca1c7438c85ac5552169404639e9010874705841d14bd7a2be15d25e5cbd717952fde81d8bf70a9e301a81dc5552075438e627854f18d5437611d85e6a19f015c0a350c7901a229a861c10f02221c6a11bc0c701ae094a117c237045d42be2cf8590a15b13f42c94fab8e8641847d5509985160c6265eccbd1d953aa63538e7705d617dc353869f0d361334754849ea12b0fd486e507b8d4e45426b2c3bd1ac941d62b08a14a0e715542b08a04947b15542b08a3c9f6b009c7da4f879a7611d47c350718e3e1c8c5ef5065837e165a823c6eb0ef9411606280c3081140d62f085e90b7a08ca813c2d900960b4a379c6f30ead406e1ee8b50928b0fcc4a2470d866e1022280c70d0a01403e35980df1b553fc620090ea9fb73ce406846f387f2109437987689f6b00640a390469e9b0fe48754f398b660e6279ad06509c91b3e20186cf0ed13bfe2019045079937fe11c8efe9bab1a0c6ff8580875717fc1d5457f89d2223c44688451f6237542bf45f18e3e17c2780c32301e2408a699c3af1a653bb61d78f00964b3bb45924f31811a12c22e0c5c10942165a77fc3bb227d351639e8d449ddb0f745c74ea38d8e1bda6d9c5c90ecd13ae18f84ea9b230f745bd4d579fee036a652c3d7172d2be657c8f3098d336cc6ab8c6896c306bc0f54b419fca2e32573c3dd1665238e1ee8b40907f15b46524751844e154c2eb470d87ae4262280c50116c51a2e6c886b11745196e1eb850187ba2bfa1e0d11d1bfe1a0a1d2c83f0a01065e57e8b60832b0f04762418583d607b4027814681a30e942cf81bf0e1a196c0df859f01a20e644718ae7032a1a2c38c87130702165c75884cb0942007c57b81470ada151c0c28750832b065c0ca4ae781a20e6432d81bf20ea167c39788dd09ea170438d859707022b9a424cfb50e891c064238849112221a43a187010d09368e27b8e928a6f132c25143a5874a14da67fc4f70e3532b63598fd2966306bc88943a58cee0e92594c4db16e10e965948ea3074a3c62594cea3074a136c7984ae78942007c0a38af6874b2b9c1d28b311d4520fe423883d0c0d0e9641f83a491872bdc430c05303dd20fe1ee83d709b62bca0cac1bf0cb6167c068839920ea0de43988f6514b243c427e801d11863f6c57b81950e991e161e0874c8ebf1acc72e474f8e261d32345c3d322e60f3a0cbc1bf20ea167c32d80d106f23d940cb8a5909fa0ee43454197837e41d406883990b3e196c1bc87311eca33fc52c84fd0c1a230c00e874f1fe2065c0a343a58cb60e943958e7115f11a2e00e8fda877f068489643a59e72196c3c28af91dda0e9483a80d116623cd41ee8b09162a2cb457483770e4e1a2c58f859f073216a459588a5114e200c41d875f16521cb43a6874b077e153450381290a1a0e142248cac8ebf17b46d18861091a3bfa345c4e9091e1a2c594872d0e9a1d2c1df854d140e04a4284883f107221a47d888430ebd3bfe27385969ddb1aa43398eff21e1355e3588c60966319dc32d47858cb603440d781bf15f20e9479a90c307ba2c245988b1f15d2123c2748377223a1a2c4238b29107a19ac396874d0e960efc2a68f4d140d196e29b8fa915ce196c5d58b9909be2dd232dc537037e167c3868d5701a214dc7d48ae7073216a471f85510cb63bb4857871f0f0a40da776c4df16e1196e0df90750b3e2eb438f8785174a403c7a58ecb07ca196c5cf4e3f89c22e02461c8e303da369c04280c5018e3fe487088c32129355e0688ae719ae14dc0df8e3f2026355c453889115ce376c2798b4c9c7f2b9c7984d578a6e3ea45738b97172a0e6471f8b9a95cf14dc7d48ae7206a409a595c6b30e4e1d7232dc3d1079e1abc13d87190e26196c758859695cf034429b81bf1aae404c1cc85a91bb63ea459583dd20e215447768ffd15ce1c8c3a2888d1f6240dc80d4ae789be2b9a838c4e116312cae29b81bf1aae404c1cc85a91f520f745988b2b165a406681b88a711221994830501387f241ca7d4c59f22cd3e2626584a099ff0f4c1e7833d19fd355e068853715f241c40df90750b3e355a763c5a9073138fe2d490369aaf1aa433a8d569be71acc1a58fd29aaf))) (q (q (ReplayFast.packedGroup 6 0x12f40fe86df0dce4082248d207011602240438d531a42338c6898ccb064e097c17c81fd020e24a416f84eb0fda12443e281b6921b41e435083f9127a34941ee89148d430bf483c80cb01920224043865d0812195e1e986a10e2636a44f142fda0f2197432b87a11a4a243417e8c97126325741ee893085fb0fe44c789151d8a0aac17e47a18112021c3d083d2921b17d492180cd0112021c15682b716160f4c389874f21520fe44c746578bea41e406580c90cba102c20487330cae349448682b71d8a3d6a486d0790196032420584090cba17d439986571a4a356c76282ab121a0bf6042808919f60bf464282f519150bf617c82fd19f9356e2058b648d43032c92180cd0dca00a415386a11ab5325e92180cd0196325c81286a90dc11a8631286a0a04b17d43968657204a389a7adc3d91261349604280891a491e8638987a08347176476281a300f1349e044808708023d6a4efc37910f91a8606580cd0112021c35086e5248e349a350c0cb00520a9c0458d15010e02249278d1b0c42277c92386a09a4f0334065808b0112349a927cd0b0d02346a926c3d712b9492e04280e501e2322a924c71710f933ee6448cfb05fe347290dc7330bfa486a923c71707a5356e6ad86231a2549162fb802f05d60e0489790d507a613340e1849ea487022404590d4999f1ab42288ccea4830bac04a923f863203dc04f523d81f2012a6abc3551aad48ee12085e2a4730bac8bf523780260a5a91ac203024148ce13390aca46308fc82050f58b9243d28fdc3b523f548be5588129150529262a88559149148b61eb8ba09c8b0ffc37b4dd59baa123c7de87071c8937562478dd4a4571a8c36186f685c717b4358865f05c541f6104907ca453083c104906aa44f0f2c46d9042a44b026418d4445888a162c253522387f6448a910c3f90841487e13882f0a43b0ba41e9521b8da2194290cd0570e35485e2fa866d2426281c1ee8a16a42b1ab418d52138516484635686168d931b24019520f8d8e19a4906c6a90ded0ffe26983fea4171cd42e5876aa4131aa477d4deb842a37aa903c05f00c20194665502d88220c8c8164023806200a4011801d1159481627692038e7a05842a34ecb8b563b2a900c59b0b460712887c047221d451e2769146a3ff34142d0856323fb015c28d51fb82c206aa8fcc6b30d0925ae35382eb07a20f3438b811912d61a7a8fbc4d323d947d62d2852085330cb414c51f3819e1b7c269876aa3e319d43c751ef85460b4a869c3fd0ed5381e7038d7c9c1f1b8486986e29c0f383c0e58e06913f00dc44f51ed868a1b823fdc7d30ff547ae01681409c9711bc72551e98996393a8f3c5770389479602c844f0065478e2d085630bd14786040807f1b3d420612d82f50fd1054e0fb908102a5477e0b58d76a3bb17d43358616a3b701240a351d981f2094a006c00d23af004c44d51b78d4a46da679c5f519e50e5e0308063072d475680e82d0a3a7166c2da8592a3a3164c2cb84cb0872425484241ad82c206b28e7c3df15a540468e58e1f20214736093850ca39717fc22f8656888f1c542c98597088e3e228e2c7350ece170c265849e940b471450385511409472658d8b2f0aa6282a8e2c55f0ab22c52532d1c50d5a2992888c20709724442780c4b9040e3c028e2ca95238a2a8626e8aa0a38f12742c851c59576470e1b68efc94cb29941ee8a7aa2e7206c1de86771d4a3eb4169502381e212e48114fd38d6645cc21283471fa547061b38424a15b0164856406980d242140898032a37f0f5c66b51bd85da0b9c06851bb8c823f028dcc205024146de2fb869a885f167421751b58bfa44ba1dfc59f037e0efa149c2930c611236246869890af154442b457f8b5615fa67cc16d02d633e28d8c6c3122d06d635681b50c35463e89782eb1ef544be353912e80d700f4035415982d60562866c72f236141962cf906495331aa486649718d5a2a62313c21b0c4d024e071809281c303844b84cc78b36331a0dec59f03793a46356918e8ffb018c748478d80c21ff2002c7e30f1a01cc00282969dbf01fc76f4365a2a203421aac36506aa036a8d9c0571fe6050a8d8c5690e9546be338874aa35b15ac64951ab80ae114a8d4c769067e3bfc1e88119038908fe366823e8fe30ff43b4876b084610841ffc3390fe10ff61ff83fd01b5380e2d08e029def3bdc37b51a78aaa156c61c51a58b56401a680c0991a01468e029805703d1468606280c70dc1467e06a80d70dc14676043808b0b2d466e0b18547225615121d4c163075146661d382ab07591b2670f862e82b7056c1d4414f88c21b240a75187a0ae00cc09981bb09f2461a012c6a90cea00948c9c3630dfd443e07980a0a0ff17e422786149ddf187430b85f908a53a664ae8e3587ae263a5fbc7170e1e0e9a4c2c66313092d3e3e087888c97167c5a744358c961c6a16cc241221d066e0cd819905b1087614690c8804b1aa487f80248317415c0c540258d5219d48a880d10bee185c1468d9b0d3e00944c486fe804b1aa48a880d10bee19d46cd869f122e0cfc36286af0c2a185c146915101a21a7c8c88453086e00947f9821d219e464c2ba83c30dfe071c1b782bf20fe06e40f4820f041644a474c8e351a7610d4777421da2a2034434f919108a60094015822f17ee08728c9c37919fd087637f836f057e) (ReplayFast.packedGroup 6 0xa6c3128c82910712dc66f8d71033a08241068c7d1ad635e40758882940b281463e4cdb898635f426384bf1b0e35fc21f831081d303b40748c7f9ada067463e46e9864a1ba24fac9f51af1224e63f8d8481cf039c6c0843302fa082c6b640e799ce224c6c280e71ada082c104820d1ad235ac6bc8cdf1aee35c41658cdb1105039e67388931b0a35dc07382b91ae1039e67381711ad214c46be80e703e6017c10b8d79066208446b5807f20961f844128ce3246e116a671c62b19c5339e2638cfd1b060864219489383e6337c6b8832f0c46339c6b481711ada08241068d6b1af201fc1c680eb1125339e1058d6d02fa339c6c04cfd898a131c6be8cfb8a52360a673c47519c714c46be4cdf90a231f46bb82b919bb121c6c24cdb81d235d2666cd75198b0ac46bb46e98dd20d42648d06d00763242661c0fd211510ae25a842b0929214615b8d768f47350413f419d90a2067402687a288fb11f46c048519af621c43dbc4791b091afe1658d768c73361c37584bb01e2187c18e80d90c7235a40308203053635c419d8d731462214435d86bf0d021d6c6bf8d830f6e152214dc20300c20e34451904b0eea1f84007829a914700240058e888c73117c31c47b788be330c6c3861f01020c7429d858f1ad235ac03081fd0f6e35d47c4867b0dd603c467347b7863a0cd419b8d711af2097c1c6829b0f6e228a661c4bb1b0d33062428c7c994f05a40b88c9f82ce35a2256c31f0959327623a8d84992f1bac1a74c919aee0aac6b74c8f8a5236024c2c9851add322e03380fb01b507e60fc83230f3932268279194990f14b46c04c8588da320e4388d849903063c6c04c7f859a35d2556c3231af106760ce8d76947335d4502c2c91aed280e237846b08ca31f46c090a51af51e0619f84cd0d2a1e0425084a30062162431682f093f30e7c6bb4445899611124fac39b1aed05fe040817e93c71ba4311889b13b3020403f898f9ae60f246b5489b8642018c44d87a52042095c12f885105e635cc35d83c90cf60f1452c4985858635da49ec53b1b051f966b484330fc924c62968914831b06346b690a3125b04540898d6b0402360c7f689298a5a35f448ac46b1b0106360fa81fb1ad6360c8b4818d032214ec63e8d8108e635f2486c0171af921c61678d768c730cc425d84630a7614c430f8d831b021d6c10386bf0ba2213c43846338c7218ca483c46508de352a2aec55d120715542b0855b147123b629785250e35239e50883df13e922fe50291c8917314fc38d489f87ba280a43ac0570291216e1e9821307991ea64fc8aad025229f23d0c7170d260f4a3a7c27701291b1e27490090af9195e3978656869311b423788748287050c331885b06921d3c3d0865d0d8e1ea41ec89248d8f1b1c906485b8692050c39f80250f421d3c469481b89da3dc23d4c98502851e861a486a18cba19be1b6916c86931a841a4892d07ba19ba3a7c3631a491be6042808720711a8633281428cdf050c33289588ccf1ab464142fd810a022486f4195883241e20a1c14305fa26ac26d89d88287065400c802b0052009c72d82fd017e050c00c80c910361974396878504a6021404381e9004e39fc7ea41438e5a19743c2872d0cba050c32bc5650e95050e4ef881b032a0bf406580c90cae050c33785291bfa102483c4143819202fc1288019004e050c05f8079117e121c0428087193a327c63e8ca703961bb44814657817e206c06681950196032432e90790812176405185291bfa484c1b942fd8cba433417e449186c61be217ece9919aa241c1ef895c8347022c0448e54832b06540d1895d1c6a0bf40ca81a312ba1244275c3bb20f20334065808b010a02240438cd5047244fc65f842706be0fe406890d70d390bf60ca81a312ba0bf4248c3df120d0bf60ca81a31d32071c0ca80850112102c83c8ccd0832106c17e8f5d1ece373c18f82f9113d0bf623a81948347197477381a28393032c0648089010e277c20483d08347068c666865d0392032405f90cd04a50aa632e84750f51068e32e81c9019202fc12581a2839302240438ea71b51068e00c80270282021404381a308ea07220d1c019004e050432e88b911ce068c1eb88ec834703240138ea5077a059c6f8419593be19740ca81a30bea484c17e80cb017e0dcc58582a90f410bf62fa9243019a0224043907907f20f4c389836d2151068e83c865d017e032c1a4819509220dcc35480c90812068c15e82fc834706540d180cb00520a9c32e8ec513c6343c3128d38892319740ca81a30112021c83c83f90cad0d263568085011242620d1c0850112068c356909883470b2432e81a285fb492430b41a38112021c1e9874f1261065604480870cba41e4692819503460f4c3898da91261068e32e80cb019202fc00c840903463a620e4c1c91c0d0656486924d1a4a0bf4350890d019600a415392430192022c03d80270112021c32e819502ce492c2758925122a0d246968d2f1a3a337c6868cc5097a0c9c12f81fd11350d269039243011601ec044808706920be41a5849119ba348c661866703fa12f442d49158116021403d8089010e32246488c8f1902322c6438c7f04be12f40fe8e6489d7021448a84eb191e189464349159a5a189468644eba40e0334065808b00f6022404384910c4218946858d1519b6330468d82f9063e)) (q (ReplayFast.packedGroup 6 0x35b420880e921020ab46b7401381d224b405d80d9022635ac03f802f031a360c263801318fa045c6be90bf01d2005a08bc0e90c56005e77a8984802724b403181131ad601fc05a904b104a1e9481481171afa18ac0098016822f02ec06c8117022a00bc31f8d850a6207d62448d80831b063426284d6831b018c074892d0176044c6b5807f016a1e943bd902903ea35e40c68c7d033a35b4375888483eb0cf46b9825f002e135a0c6c53b1afa11cc64340bb822635ac1d08d7d0176080449e40bb804e0084073818d01b607d46b682171b0e330c6ba86eb0976037423e8d79017635c40898d6b00fe0e7444d41f5842e361c23a81f4873b0e846be818d005e42fa0fac1131ad607d40c683a11afa00bc85f80bb1ae2018c0898d6b00fe02d4013802101ce063406d80dd017a1f141d08d7d073a35fc08b811501fe00bc0bf8d73036e15dc253869711710e8610b8d87004e0084073818d01b6037405d8d71022635ac03f80b50c5613145018d6d03ea20a424b40138026116a1cec2171b0e1304013802101ce063406d80dd017635c403181131ad601fc08a80b501fe14d46be8fed073a360a10bc113022e04542d882170f421c6a10bc217031a18dc37186e701ce044c08a847d1af216c43178d7f004e008406d80dd1ad602d407f83a10812102c1ae8d7506a21fdc3e089a70a7a360a31bc113022a045c2d8862f1afe440429a8d7c8c5f1a541e945b1842e063423e8d79022e0454017912d220235f429a84a11afd14d6013802101ce063406d80dd017635c40898d6b016a03fc25e85351262360a2d6ca031ad914d6031807f0739085e013802101ce063406d80dd08fa35e405d8d7100c6044c6b5807f022e045405a802f0eb21d8c3b2871b1b06080410b8d7f097e15e405e884f0b610e7610080bd0f8a269a0c6c91508fa35e429a8d77073a063229ac01b0a6a13246be80c708de11ac63e8c8100f114d60898d6b00fe02d425980bb1ae2018c05e87c501fe35fc4d38d83099e24a226bc53b1af9125e8eb845a88fb044c1f28115079d11d608a8113098e13146c18fed1af902ee4fc8117022a00b415380bb1afa0bd6323864f0e3502ee08b8115005a0a9c42880bb18f907866c282af1add02ee39c871b0c6e327205ac31d03c2361c01680b505ea0a9c31e8d85017610d62368d7c86df11d463e42f5816a33146ba832313e9078617a80b4817702d40f089f506fa02ec19883291b0e35cc349862e83c302d418e802d054e07843208d871b0a0c946ba82b3065b121c63e40bb816a02ec6c382f5864a333205dc0bb09a235f410cc46f043102ee013831d0042039c06d80b5005e006c016905709f202ec15386df0dca0dbc2008aad1ae902ee3228434816b02ac18e80ff005e006c0108027005a039c6b8832f065a0c841938d871af235d46b980b51142036c6458d6d18fa415c1e48d6b01760bc418283571ade462436f8d8305ea045c27e8d69094e05c46bf906f169e269a17ad1010c660a6664e8d7c817735c41938d73065a35e41e4802f004e008400d9057065e361c01686930176360c27c8d550a7a047205dcd71064e35cc1978d870d2a35fc1968d79079235ac1908d75004e02d401088a11ada02ec05b80ff0ba615e44d38ee90f9102d66b8832f1b0e13346bf84d11afa10b42698d8300420c9c6b983211aea0cb46bc80bb016a02c407f802f0036009c82b83c91ad615e44d387c30f9220cc24b867b060a35bc12c8773007608666428c7c842f1a442504211833a35b426881f30c3e118c21b8d7b059e1eda0f9c32101da07dc12c82970fc640a442785291b0612e471585d302fe020c6b98d7f0d2a3fa42bb85ac82af18941678d8482a735cc04082f52041019e6418067086e35ec294847c80cf44ac2948d8100ce35c4320807589063612033d12b033a35b403381531b0a18ec6c3832f00e9054e03384cf033a35b4073814300ea0c741908c8b1ae901d6895861f0a7635a40fb81531af224540bf8edf131d019e0ce8d6d0a7635a40fb85352256187c03384bb096a361c6bf91010116054c6bc90db00ea415a0a9c38d02ae0a62073c1f319be35c448a80e718fa06746b682111b06086410d82151ad235e46b58dc5065a0e3403f82170f1a135c0a942178422360c10c8d6901ce31f40ce8d6d110635f40b98c8e8423039c63e8915110635f466f8d7103e6035c06184b9042205a402580791ade007c02684631af6187c23c8a051dea224a108c0e718fa06746b685d30972245466f8d7100c607cc63f8d69042e08446bc8d6b065a01fc05e87d319c608b263fc4b901ce31f40ce8d6d122a220c6be8cdf1ae2336c1098d79065a0e3463f861f12a235fc0418c9a99b7039c63e8cdf1ae2336c1908a3899b735ac25c89151dbd039e48a88831afa337c6b880d7090a11ec2438d811af636147e085290c3e18ec2988d831b0e35a466d80e7065e0a6c76f8d79042635aa0a9c15319c7104451c4c7f99be35c448a8a0503e60cb48434a05922a337c6b8807f016235ac10882131ad20a6c6bc491581d603bc63f4883910611bc63e4883910635a40618915031e01e402684651af5220e4418d6d01de12dc2378c7d19c635e41098d6b140a3b7c2368ce71b09281666f8d71064235d42378a0499cf0b3c8ef4ce3910635b425b80ef08de31f466f8d71065a) (ReplayFast.packedGroup 6 0x34060806718fa001400b847b1af600d481480e70102020c6b992331afd039e0338c7d001a01b46b4843301ba38ac6c180758a52046a01ac00d00da35a40338c7d002e05c46b6847b1af6016401a80fd1aea003c6bb80dd052e0a5430f8151058a08646c28d7d13c601d472c8d86806b019c63e847b1af6003406080bf000a095c019846f086e35f200bc00f13b202ec0018d7500da35a4033894d18f9000e00789d900da35a400680fd1ada07dc06e806718fa017c001400f801a03740338c7d00be01b46b48d79040605fc82587e1207e00d46b8838d002e003c710403580ce31f408c8d7b01ce00d401d8d6f04ca003406080bf00ce31f40028033086e0abc14c40e781fe01b46b48d790406019c63e805f001a03740bf81191af60014073901f194e044c6b6417f801a03040028081010635cc6bf817f1ade099c85681191af505fe004806d1ad235e466f8d71071a148c3f18fdd1c4103fe07f815799be35c2089c06718fa003406381128233019c23d8c7c8227280c6be8487022503fe0368291196903a62e985ae801b003405dc2191afa02e60338c7d00da35a410281e080db08646be806718fa14c40c6400d80ce31f4006847b1af5003607f8d73011202e410c8d7d00da003466f8d710642019c63e80e900be039c21b80bb2096020c6bf84c90fd6036c6bc833f0c7208646be80831afe13247e040bb81fe35cc04482191afa01b400680e70176118c3f580db1af20cfc31c40bb8fc2019c63e805f001a03a405c8cdf1ae20c8410c8d7d099235fc041879f0f82133c6c18a230fea13446c386eb06a2102c06c80ff1ae6039c08c8d7902ae1d64204838707920a546b5800f017606da0abc00d19be35c419080e900ce31f402f80b9043235f42648d7f01061e9c40b885309a2361c375902105e6133c6c180d901fe35cc2e886bd1b0219ec292852f243d04660068cdf1ae20c84074806718fa017c05c82191afa13246bf80830f4e214c2678d8314461fd42688d870dd60d44205875b110a17442d78d771ada36042e781a1046d03fe05c82191afa003466f8d710642019c63e80e900be097c0bf8a310c3e1fbc23d8d7b086e254472c8d7f1b3a361a05cc4b91b06003466f8d71064203a40338c7d02ae02e407f8d79043235f403684bb096a361c6bf808b21b502e605c82190231055e10c8d7d0a7602e20a8c387000a039c0b48151193d00366ba81570019067603680db0056118a0abc067065901d621b84791af5019e51c806710e2361403a8d6908da35f429884831b0101d64388d85086a06746b681f70642018c4388d850dda03a40ab80751b02070c3d2877b110a35e46bb89e30586361c1088d6e838712e467d407590e201d20abc0831afe01fc6b580811ae602cc19080e912a2187c14d83c91af104662948d7c822f0f2420f40ff9ad2080c3f240b58bee186a010c63b1f820c4436f84430d4a186a009c4370621003635f8d84800b00bc0028d7d004235ac00684b3098612f40f98d82801b070c6c38117122a04646b880051afa004c6b480b501fe085c6b681f708de00348178c7d02ae477a10bc00503eb280c6be41f39afe163c24f41c3800a35f408c8d710c5624540098d69016a00340fb85ac823711bc6be4119800a35f46bb82b9056e0dbc6c24117804235ac0178081010635cc6bf84cd0d2a070c253400d9052003422d4021804e008400981af005e006c82b81f2815b102c4954005842e00146b8864f0c8e3542002c0ad18fa004c6b4802f000a08140fe8d831ad6133c08c811b0c7e14a40fa8d84800b00bc01380210036004c6b48117071a35e405a82170c3e001482b891502fe35cc1e481f389f20472056c117002635a40f98067042e00140098d69033a35b40fb89150c3e35dc16482c3059e35d46b78d851dea278c03f8d871ad619243218ffe800b02b400241f39af20e34033c8511ae100160028c7d00ce02e625c8d82815b001463e819d1ada085c30f80131ad205cc8ef8d8105920adc1618cfd1aea35c46b781f31b0d001610b8013005e006c0108027005a00142198cfd1b0e19243218d54800b02b405c82170c3e004c6b480b501fe05547ee80051ae219343208d871b0a33f40fa4217805e118c08b8387002635a405a80ff003600b406c80c70966133c26482a71b0635fc6b88205010624541c68d791aee40bc0b4807911f631f40b88d6c822f004c6b480b501fe045c25984cf0992360c6bf8205010624543ba4117802635a408b8d830a523604660819d00ce05cc6b641e19b0614a40c6c4851b01045e48a802f08c6187c27c80131ad202d407f820509721dd403f88a31ad635c408c82f4822746ec6c240bb899e13246c185791afd005e1c68294802702ec0098d87067e0d14089811507a9004e05d80131aea0ccc19a8d731ae2005c3ef81170c3e392208bc0170fbe02ec0098d75066a35c41998d7304be243405d80d92135005e0898d6b0176004c6ba83331ae60cd46b8825f125a036405a80ff005e414c3e082e5036e19ec3408577094e35fa009c0171afa004c6b880bb01b200bc1508462802f004c6b8801718fa017c0898d6b01760d046bc833b1ae603a449680c500fe02d407f80e7098a1e940ff877b038e045c20584111ada439c6bb411781d2420437481e0802f02ec0098d7106820cec6b98d79033a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bca486c2eb1ef601b2483c011104a471c01948fb88023dba302c0110c09233e2da85e08f031b448da47678b6a1d9a388c4030daa1da22c8d03d0e220fe414c876d117641ac2cd87810b21232e39a814b22d2375a463c011119644f4174882491731b446fa48a38412075412548a1848e108a44dc239084d224e353869a910716748b148618cbe218243ac577093d21c639c8e0e90c31c8435880de90a716842f0485180ae2182427c4ef1f5d1b6e53583df15bd143e1e5871a865b0fe483c832c85f30eec17c43498db60d246ac4407880e482a11fc23f07fa1efa0d8c50f036120ce0438ca2905b3e842328fa68d9301f40418da48b17162c265914a8a8f1cf42a38d610e32147e67f86c8827b04f428f48298e36209627e84fb00651ff633b8e8282a320ec0a842e38e420b8a3fdc06d099a44ba3fbc8d305161fbe04a81c3016a03dc88c46bd9d7a0f5c35e47eb840a408a3f2c2eb21211f8e6348c628fbf022446347c989e63ecc72e47c39bde44947e747798ef23f323dbc11313f604ac50e47a9989e154c63544358ed20ffc3b54433886a10ca3d3c2eb236d1e9639b85b50ed51d8639285ab0ec11e8639a84370312118a3c6c20d24151e2e1b18650804f009c0a0478782c604723bcd12b1ac10a0e1418289006508b6076834d0ff608b23bacff310e91d8e27691768dd31ba49178127024a2e0a374ca4113fa04ac50f46e59c2233e473746c18bee1afe33b92128d7b0f7c54746978cea0a2c40741898b920622349c3d706b91a4627084dd184904f609a813d00651a0683c8ff8883f1c9420f44918cf21242328c6a91df9193e35491c28bc700b42f1464d897a3b82215c4a90855054e39c81528c93066444446478eca47da322c3af244519062b392048c7b1ce48e546398d4a439231bc73521e918be03e91e08c5713b48ff4601880646a22ffc43f14b9178e00d90928b8f171c785437b86f618022e8c78b024116ee07a91188b6303d476d45af80aa402a2d6c0e31a3d161e103875b19d516062c0846b120d160665c8477090a351a1d5c13f026e0eaa29ec6af1fe914d635690fe8a5f1aac87f45238b4a4012284c3af056d135e3968e270556399a262c6ab23250d761ae8b291729130e33b90cc81bf037c3a144c18b463fea259c11f16c112b61518e8e892f168c91d447d8e5a46ba239c5550df50d765b8835d09ba2e921d0c5571c810d761ae847322a227821aec35d08ea2e9a1aec4ad06ba16842d18b7f0aaa0e821aec49706ba15342b0847d0bc5125e24b84ad074329fc1f083a115b9125e2568497175112b6256835d16e237f45ce86630e4216842cd8b7f171615542268e6b0c0d12b64aa8953095a0d742f244ad849208d491844978eb2124e39f802488fb091c50d43a18d560e848bc8b7e87430d7413983630d562ea41d08dab111e20ec5b8844d0c0e440c5c543a18cba1bfa1aec6a91df611d45d385a90d5e0d741d0854d0b7211f21aec4d30d5e168c1ae447d8b0e2ea21aec6a912a625542dd847d0cba1bfc1ae89e088fb16e45d4847521e22e9a1d0c6af08ea2e9c35485a912a625542f483a10cba16e465e8ba888eb19e486644738d56065a221c6ad06be3aaa21ac43518e21adc63b44358d661ad4637443398ea31ec3588c78883f17b435b863087ab167c0df8af6879b19d490943a78d3e1a6419f86e28743391437f439d8bea3dc2129c0fd04a509d61778274828f015c28b8ff3028d0e6e33b8ea4871b1aa430b436f9e0a39ec0b88d0e86830d04153433b87e60cd61bc9152865b0fe415bc2b720790be612182c8816b1a9405a42e58b8640f2167cb1907ba2e02164c36b084d08fe1fe920b047d0ae639985bd0dae1d9a15bc42308420ffc3b4429b8f520a6c093812b14310a6e51d812516f90a66399876a852b07b402781ea84cb044473a4217876a085a10cd089225a0f3210bc2a32305084636187be83eb138426d8c2883e71a8c353837283c344e430c41c38d4e0bac18c41b78d560a24730418d8d8246d20bfc6ab06ce1bfa0abc3f32291054e2ff845f0ca10546381850882370fec8754119805e007c0a041138226049c0948a8082272abc0928b8081ff022c265877881cf1c4438c83a6818301f418f82f9204102ee24791850b0102e6356861a80eb02840f4406d8d4e0bac34f40678d5a0a2c67940358972081c3ce4017868a20b200ac1cf2059001e25c80e5095615e40d987c90f8a20cc3cb8493000e0242007c2132319003607790ec800b033c37184cd0d3d000e0ab8d7700060c846ba806718fa0b2c66e4003800612dc6be806718fa12e40f0400380da35a40338c7d000a05c46b681f5002a003c0018d71000a02ec006806d1ad2019c63e81711ada03f46ba8d770736106482282ab1ade05a406e805f07860ae44678d851f721bb40a94015800a01b40338c7d00ea10ca002c0bb001e000c6b889d9001a03740338c9118f9000e0338c7d000a35bc12c800d01ba003c00a87870fba0a5400b87e7000635d42568d73052e01b46b489d907921ff40fe8d6a802f00146b78259002a1e1c3ee8295001e003406e806718fa017c0a889d90f3900560028d6f04b2019c63e803b001e01b46b4800d01ba031c039843302e235dc6b680fd08f611bc2438d751af635f46c280b9086e3f04292861f0c7e399400a88a2800b) (ReplayFast.packedGroup 6 0xf9442486af0e72054c51c4ac195821b2a17dc65d192a11242d781650cca41c436d82fb158203443a2888f10763ce456fc60717192b0683883dd1a16347c5048a418ad6130217dd0710eea0d7456f82fb01a21d144478c8d1e7234323bac3831a051b6e33286cb8db62b0468945af80ce193c39f920f19f90a8606282a1204d144e12080d08747026c777437ba36e4354369849e86a7014402a81f082cb348c1d1873706a6059427681430cba17d41bd910b0b5d0d4e6918c7302cb31740a18a4102ca13b46428451089e27d46f68a3b19d6144c8b883a302ca380c68e416587463fc46428a411a461b2c0b2828b0ee9059632e8d251dde014c39f857507461cdc0a1865d0c2e1de40b2877506360d4c1b080db0802339e2e4876a97ef13e467546cb8d9629046738d2314820e8c32e8bf71a4b1ab43ba4bf782c20ed430b840117ed348e1d181430cba101c31b835b22d9339e1458ce6990b0e8c7f88c850d5a347652086cb19cf198c5334c858cba187430a87170bf2050c67f83a30e6e058c200919894830e8c39b81430cba17d48858c7309da0dec2d7ca41192a32142d74a41889e2902639c3a30bea442c0a1865d0d960a8c7fa80670c7a1b6467f8c95221a1a861788f968a8f16e42f243a38a8e1a841d18c5d8cca31724e6c3dd1ea5151e33285470d42050c32e89cd0bee1a9431c921320fe3dd45208d1c95830f7436d49cd8cc6273469185470d42050c6368c730ac24034447883519ce1124228844f186227d41ef8ac10c96315424784b107ba0f5c0468b330cce3032325cd990bf6192a673c6a11a46151c276814307be2b048fa8137027e28ec7be49cd9a46151c350865d139a198c52849cd8ace2734673875520fd348e35083a282af346456d8f4f07c20ebc0ab8a7c9a430f7458c4d1f825215643854d1d87ba198c59945478cca1a842a383a318bb198c5cf45478cca151a556c6ad22a1151e55685470d420e8c1ee866318b9346e1bc901698bb3174599859b22e1346656d83e101a229f2533c3dd07be03445334d159a162b7c0688d1387c22a02524ca491876157c51f4d0d96e60d742478b8c9a170f7406886da98bb2e7c6218c7318aa39e452846cb8e7a050c32e86a50f1e18e43658f7506f229fa2a3c6a10a8e0a2c1d187758cca198c5738b9e8a8f05841da86a107461cf40a1865d155a15ac3bc8619221a1dd403b90fb13ea10dc2a34aad8d420e8c3328aac974b0de46cc4aad8cc6317426d8c3087471cf40a1865d0bea0a8c7fa8e670c7a118488583a3155a33fc3528ba50dc133fe146828500652e9619c8c9519462e92556c1430cba33cc7ba828d00650e8e32e873d0546399c2308ff502860ed41d18aad23da0a343c7470b8e8a223c41d88030e160e12088c111219d1dd62b58161035a06ac11d87748b5f050c32e86150eaa16ba520c5f508a22902350c78b0d4133f601288d28d431cfc01286a111a51b2e2fb910a854b1cec36582a50ca533ee0198ceb8e7a466a673c4ed1a3244ac9014ce39f1209ca66fcee3062d33760a1865d0c3a185c66dc4511475333632e817e8ef317e43bc4cc587ba2e8a661c3d71e9d110639e91470c8211048954cc187e63bb265cc4ed0a9532d6277871a8a4301242904a4189e2290228ec2e906290eae2d2871507561472653d1fd0a3916be2d78520994701648824c9f87be2a6a64ec3d71455326e1ef8ac09923377426987c6991f0de41f98e2f1bb5322e7468b80919f166c4674c8987e6108a0adc37d02b5321e36c86d701b53216151863c990704dc01942b787f60ada640c3f3075e3bc263fc3dd19ad0b2612482c891370eec44d4c7d864603c48884c79877634d263bc5630ec531d62d09130875b38741d64c6f87f21cdc6ee87c7244e45fa635c7350b861daa634c72b077a0cb2631c3bb22450ade39b83b1056d30968f9876897530be43f84ba786a60d8406d4ba5818a0d0c5cec07905a92e560dc83549717172406d4435883610d25bfcb7f095612a46e64b7f9efe12bc6e84b718aca37a2169c2d721b20b4a5b0c2d705a6013486c492d81aa24b211fc3f920f23fdc31b823e969f41e4518c36b1461236e46d81c50702410a2c8c5b50b2124c62d189308fbf0344469401180221f7a419c0111065151e00885468fe300443f84829802220a2412c01110490cb6008832c8a3f004428f413d802204f2594c011243116be00885ae886b004421a428380220a0a1d5c01107550ade00882b686b700441ad41e18022078207fc01101fd0996008826495bb00447004aad8022404211fc011047d29fe0088c88802f004400b4a5d8022355a520c011223d28ee0089138947300446aa4a318022420a511c01121a5287e00891e4915b0044456435580220d521fec01107f9286e00891d087ff00441ff464b8022192a50cc011231528160089186845f0044117418b8022062a501c011212927e6008910693eb004470f49e38022415a4ecc0112109269e0088dca86af00441ab498f8022446a119c0110465261600890da92ab00447e840db8022036a019c011006513c600884f092a706fc7d2494d8c06368a49ec605225d24c60089034925b004406b8e008a131cdc284492b8b3615a4467450980220fec28444918d561242494c0110e6637d415c876b068a380222bc73308ad24567d18f9f0af2)) (q (ReplayFast.packedGroup 6 0x2f8a02ec7510e460b3c3a08035111e1b8441d805d17ca1bec5fd405d8dc2136c5ab8be306ee13a402e85c085fb1ab431b85870e6a1b3c17e828f050e0d5c11780db140a02642fc8da303d20f2c18b42fd85fa0d5c91280da8ea31ab473b46e1a0062fbc26d8be08d0338fc5bd451d851606de3548675036e3bba018c03106c60a0c355851c8b83019c5f342b589de17042174035856a00d434086d987b20f5c4ff4681806a0ad45084035856a00d447383db07ae27ca230c3db1da90c4e7698a94806b00d418982b508c118c650a8551142d118655683d707c7156c50b436587ae2dea189c2b5006a2ab42ad8a28856b158401a42a18bea206a149c13f026e28ea038c06705161ab46524035806a10a401a8071052329c45438b4480e300d403881b599062b945a24071955a00d4038873f07860a2c3568067194a0d1c0da886117a2136c5de41b59782136c5ea40dfa01e33bc7809036806b037c01a8197036a00d460982cf0e461d0444a877f0e7e0f0c14586ad00ce32941a386ef09c21abc6e38c03208230520dac071006a065a06fc0350d2501c639f8cde806b00d44698071059e1c8c3a0889510be00d406f41138f6e044c51f40df8e7e0a2c0338cdd07860f6c1eb8a7d05222a02038c03511a60b3c01a873f0516019c66e87230e82225442f83c30626327a01ac03501be0d941eb850109ba3c6201ac73f0786037c167872306ca1d044468fb1112a217c1458067006a0f5c39182cf00e21b6472e8bac80e30a445af40358e7e0f0c356828b00ce32941a387230e82226440e82f3112e216444a877f10be45440da85751f1e3c9c16682b51a763d0c01d825904fe1f5415087dd0e4600d41488e5f0ddd00d61eb805f12ae29846218b9f00e2089c3a88293006a1052150c723191506d6356915120ee1cd40da40df86ca1c8c1f180df0e7e0f0c1678741111a3ec444a885f0a023cac359900f19de40dc1a383e50b5203c43188afb0cda1ce41508f930d0246843709169204e118413d8fd90a9518c62f687c30c621dd612f87e881bf0f8c167872306ca1dd427f87df20821abc2dc85a30a023ed449480df15f61f0c26e82f715e51dd61f187751c062d623bac7df07c71cfc1e182cf0e460d943a0888d1f62225442f888f10760a2c3568067194a0d1c29a8bf107c61f6c5b18c0d182e1dd47638f4a8fb70a448078c108eeb28ac7398bfe87c71c8c8a88bf105e61cfc2ba8f271f1e0b3415a8d3b1e8600ec12c827f0fb63c7417981c707c60e0c3ba88cd21f92fc65fa829117e106d627681b520621144227818a86cb1cfc66f86a906c9337e145806719bb0f0c66e4b8b8b962e2a66ec3630d56329264fcc9f16c5330e7d682d09917322c1eb829116f9320e1eb8ecc8fd30bdc3f44a1194220f745004a7187ae0f6c53842938bda1ae414941b58d5a0a2c2d280b9036a0e2c2fc813f1905329618a831b1f5a4752189ca7d052317b417186b110c20b6c318834706260a448ea4a1b87be0d72051c18901451de62fa8778918f362446340e9897203a217dc71305f5044628881108d93167c8b041898e6a06222f1c02f0bc5180603f86c889af467450d40c181c60302010c4d10041035606a860083f319ac26b40ed81da07e2006c1fb001903a60fd80e8800f08040034c9d8d4e4902034d07900d114ce64685328bff1cbc2ff48ada0f222b2572c3dd15c9326e7c184651f1532362aa855b1629289e2aa8561144d1fc63368c948e33216c7af42fb8e320bec8e946d78dae1fc2642c71b209e14448d54a438aaa158452145ad80fa16b24fbc5c913ed31d62aa8561147d31b62ad8561242d0a662028deb05310ff63df85c907f931761fc8c2495f7330c57d8f4e98ab167c7409161043e026c2eb85a9118d310e6528c049753431c8ba46538e66194a5afc35d16be1d7c5d149f78e6a2ea23e4c6b70f911b664fb835c8ca71b643294c3187f20a625edcb4d0aa22d22573c35f18f12a5e5cb8551170129f671e83df152d298664e8a1c836f026c0db4587880a482a10dc21b0845131e263858694b70f7c53049f187ba27c2528c3dd14b520862d98c74859f20841678a5118ba3f1c3c586631e2d2946331866510420b3c0b2865d14fa2f6c6368723188630c45288ae70d5a0a2c83f861d19ba11242f18c55091e1d141eb888f181a20d4798866694a315848018a5095cf199433182cf15cd310e16786630cca29f464d43a38d5a0e8a56dc15d0ef12b061b3823e939b337c18a4821939a0b3c32e86650cc629f45cf8c430d5a3a4414592130aaa18742f585f9089205945ed83770e46310c0a18c9b10421d14274888f18aa20ec2cf8ea10a1a294408f8a05013645821d1c3a3063529f63c589cd8cc60b3c4e68c5d0d520d9453e866307c22b6a4e6c6630cca0b3c5738ac1139a31ce2d19166939b198c16789cc95830b3c3318a6794ce346217dc5b520d10b3e16782fb02861d8e2fa873909da158c3158763089e2ca246dd01b15d9212670490708b5f085446d42fb80ce0bec3328d1485530aa423684791a8d0bee1678f7308a21974354907f0bea050c734881a859f019c17d85af0cca0b3a32dc5a921b90bee17d85af0cca196c2d790b105f70bec2d786650d963d3406842fb8aaa0bec13b85af0bea05940a1865d0cca1b2c5608bad050a0a340688241212e) (ReplayFast.packedGroup 6 0x110c033835f09023eb416882d5077619d40d88145053615742ba82eb1546044c6598e1b1c5a3854075803b04b20c843d18350853706c454e89f30d5a33dc240835f00ce110c7d682d50cea0b441dd8a87229e0a6c0898c7510921d04447883b0dba0f7c3db8aae8dbb2e044668b8c85372a744f986ad19ee110c033835f09023eb40d882eb05a20eec16d873f053628f4171898107be1b724c0c55516f90a6e54e89f30d5a33dc221806706be12047d681b105d6453c16883bb05b62a1c3a3888f10760a6c55083df130210941f289cb15920b8c56249cb99de38c455f49818d5a1d5c2dd82350492106405c898113952a864f98067153a110c1af86ad19ee12047d682d50cea0bac17383f9184a109438785bb01710a6e1ae82e305362df44668b8883632a744f986ad19ee12041af806708863eb416a867503622a9458383df15422aea583cb7309b62e5a552ca9d13e6019c22181b1160e2a8e16d8b0908160f7c53284df154a0b8c5514b0986ba0b8c5c984df16dd2c1e54e89f314f70bac2214a77809a114a53acad914f5296e52d8a7686830d0436549ff960e29d24f9ca9d0c9e2c224f8c9f307be27c24f9c9ff07c227ca56cc3e107be2b62584c6cb09ba2c1c7bc8a74960f0f848e7434189ba0d0427083e116110b9639a82e49603169c89a4ae387be2b8a348c69109c213743038c1895cb1a948bc4aa787f21a942fb906709b21092550c4db154d08b6191841104592a7601a80b511a6327402981c295271ce451c47c987be29aa1e7c5510f91086610c83570df90eb61d683ce8c9736642fc864a950f19743c782ce8ba308142e84a718da246da536c56722b1298636a86d301b5295e3038c26949b197431c82ce947f13d4749489991320b521bdc54909dd0d062708aa0854f0dec21c90d4808b0a9c1a08044945b43a482a876a893312643698698942b181c60f4a1183ce45c23b6c49f23d21db249cc56b0721089e36890408443088449c8227157925263038b06927328b41108a9c8d7b1af41ec8a9d07c22c02494c95121821a62473ca2707b21b3a35eca6d07b62c02112c22513f905c60b886bd196d233e15f86fe913301347838078912f19b43c743a788ba0e9a234ccf108d23c3a42cc1bf0b3e13ec24e8596905b13dc78f481d903a36bc62046e3818a031c3714373a21e067c0f8433986720dca40ecc4d188a312240dc81b090611dc2358f9c903720b423c846d1f351fa691f83148fbb1204661422184460884603422594960894516446988d23c420a9c67102a51f6e8b490bb079d1db6369876c8fab1cd43698db28f93156452647a98f52295a3e1c49b22111ede4668ab68eef13a43bb46e58a2e46ca31ac63511d91b862bc8d5e82e31b940bb81711bf510c621890c90d031b8424186808dbb1b742ab856115611e964a88e59122d1d7e72783a68dc31a0423b84851a9d1b3e8398b1b0aae282a28dc51b0eaa186a340c68108f211ec6b146bd99f2334a12ac2551f1d1a6e34d8d0e82eb3d0c0ba8e7a8c4b1a9c67b46218c42188c3128f8c8c433cfc3108f488d3711bc79f4005800a1a6a349c69b0d3a022c30246819f42121c6a54349858e3e3a154c2a90691095612a8d3c8cb7196c24384791a6d196e69e847b1f05161e88b858689df13bc76145879a7a11bc7c5451d89b630da277cead1c5110a619c86de875728ec1a1c9f51bd90ad620087a4852313bc15a84390b2d01761d58f7c806b0174214805d036a017414886ad22a200d2100c5b3220613d4100404586861da201ac51d00ba00d40228bdb0aa20f5c5d9403580ba011401a8290808b2edc1eb8b4c806b0b3c02e8747112e2164447884510761f7c28e803502d2071c2c3865b07ae24e45a38b4918aa01145a5465b89b62ec22c3c7df023e161c1eb8b49119a1d445a54587976623343a88bb48a3b017414890030069017628e805d032d147602e89e10a3a0174349451d80ba161c2d180350ad60e4460a851d18261c8c1678743111a3ec40338c0b0cb6311a2c3c05d0a3a304c60184df17d11476355915100ba2fa4391805d059e00d48018bf3180615443a0888f1076459c226859f0c0e2ff217ec089010a0c620facb5b07be2a4a02ec1f511a600d402e81f50a3a08ec2d191ad0ad61c8c1678f2b0a020bf43a1451d83ea234c02e80350e7e08ec2d191ad004907d639181f5059e1d0c4468fb1111e219401a805d0ad61e2c28e83db07ae1af4676875f153e233c53c848f00ce365453e451d955a01720fac1f50d7a1e2c26e8c9e88c30b6c1a38eaa83eb01742d181f50e4600d416791670e8615ac2d1823b1926223c41d8f3906260bf45f68bf908e63002189cbf517d611cc5ff42fd911a3ec432d8b2a84033ac472341f580ba06c6356917880bb06c402e81f50ab611820fac1b100ba156c18941b180ba00d480181b10e7e46fa0d8c05d006a400c81d405d8fbe07d402e83d708c21af426f878b19d9011627488cd0c0e444c247857d008a040c10081b1025d07d602e83d70a3a07d46988b6c83eb147417e805d09e6223c41d87510df60f5c0fa8b868a3b00d4801851c85fb01741eb803520061a045b48fa916f2123c17e806716f90bf61eb9003129213cc44788650bda1f243448b8505b618dc8b3858705fa0d5c0f38d0680bb1f7c02e86bd09b60c4a2e0cbe10c0e))) (q (q (ReplayFast.packedGroup 6 0x113c22889f50bee3aa413a86fa86e7141c5ac43438d4a454414a432f8d5e123214ac32f00760d0c14a83518e6e0de42008e4314e630921a1c03b065e1cdc1a19243016a17dc228844f13ea1c6c65a84f105de0a9a197c32f01ce2a7a197c03b065e039c5438350827b13b42b3813c84eb0a7c13a434381ce0dcc1a1435186a241821b9c55515210d0e073803b150e0a5419789e114fa1d1c447888d10ca3ec41a18f9705b60b8c6dc4351911e22344328fb106850a563c582948687278454f8d1b14f90cbe3f78294861f0ed48c1856b057647ea14ac0e711a50a4e38a829323e90a461ae8861195a2e8a11fc451089e0eaa11ac3af07e6448a08bc2410b463682073c11706be039a0f2c66d23dd039e01d80e703ca2cf20f3c19906e507961d7803a822f045c01d418b82c215ac3bc411787e64172073c03b0bee039c05a844f248611441a140e7822e17dc05a86a500761cfc67983af1252062c2a6855d02c2480c89484f501ce162c3b7891683171a948f885f70076490c0c5850919e602d42f4875f01ae045c39f892903ca189404d916b08a6245c21d905917ad079605a818b23e217a408b8449150e078612c87468317045c580803b0bee2e9208bc6a522f21a9405a803b075e3fcc3ab8ddb191208d4900407188860d7c0388239022e148a05ed067065a0764443408da0060f8a01dc03b017a14d40f2803b01a200ec0f28035017a400c7e3808d150e062c80981bb03c20a520c5c0350482062a0f2c03b017a047635290fe817b00ec08e81e7017a00d43568480817b02340f2873f129e02f206cc2db05c502f6046811d03ca08fc01d803503ce0a4418786ad08162a1c3a3888f111a21947d8832f01b232b481b8cef0d660d1c191820706d20c541f680f109720b6c4098687017a258c2478966865f2efc26f8bd2861f2f245ee8bc117aa2f7c8688bce847f00ec08e80350e7e079c1b3823f0049079e08e803b01a2079601d85a322e200ec08e80351302079412085470529079608e8981007600d4120808d150e062e46d818507ba0d747e98b54830b2bac7e98af0823b00ec75480b50dba02342248a150e7e47c446d8a87129e1d1c447883b0d21037e1ee8aec81b32f6426f8bc2811b00ec06c86ad21fe00ec06c8351006a1ab424081e50dce2a1c391803b030a03641a8803503161d0c44688090d5a1cfc033844319ee0b6c04482e90136023405c87150e2e17e451d8a1903760f94508811d029a0e541bb835d19ae384c1718ba2811b1ab467b808d08860b6c0338a870e461d0c447883b106a102c179844903ce0b8c06f84b1091e137c62840df91fe22347d8899d186630b460d855101bd079e22491a709ba295c60e41e5807603641a880350d5a120401d818501b20d4401a818b0d5a1d5c356873f004a33dc04d808d088602241af8067150e1c8c3a1888d1012102c17981e703ca077c1df842707ca0f141dd8a49061e02e438a8a3b023a05341ca837706ba384c5d6430f94921c8c3a1888d1012223c41d88350e7e11243b68849061e0ddc85084b10f0637dc7db8397065e020c3f587e30aea3c32240c75706be33dc0f288f085231ab42cf8d01037e111c05c88510522114c21d84d686a300ec75480d88317120406cc185007603440c2803b248602d406c87630dba0a9c1a88451089e0bbc0c54351816a1b7454387230e7e03640c291f106a21d0a3b1c0d90d4a061401d873f004a1b7487f8a870e461cfc3a180b506a311245e5825881b3490c352803b01b21d5c55383f9047a08c40ec8a611139036636e8a870e461cfc01d8351030a1d0c05a84490bee490c3528cf30ebe036400282ef0df6096463f8c8c84b3223c41d82590ec60f743db87a28ec70f744a44259911e20ec8b2825909be1db237dc5a508a2113c4fc80330a2e06ec46146dd807617a63528e76830b00ec0c2854d142a130401a4185830a1ab44f944818ea200ea0c2c03b142a00d412084810309078609f8cd50482168c83388f1059617a40a381e08a8f404c83383f911e206ec1dd83590596433c64a86190e1e3092240c5a30a8d0a5612085a303d60fe447881b9169e16f445741858076285401a8241030a0a5424083dd09ba2c4a240ca15007600d41208185052a2a1c7e983dd09ba2c3214aca8706ba3f4c0894185852a00ec0c28a15006a335454387230e82223c43289810902238c4c08a870e461d044478865142a00ec01a8cd5030a0a5424083dd161e2c8c59c848f1df21d8c59944819a1a2eb41ae8ef90ec62e7a14ac821030b00ec50a80350482260454387230e82223c422883b0b46061414a848107ba09042d186dd1fa62c9c58984b316391b765908b0d0df62c5a240c35d0dba12047e984b316ed0a5614a83dd171a2dcc5c084b306b9061601d8a15006a06148a84a158d4a27ce8a8803a93971a948a8498198e600ea4a4cffd1659212650a8c28877f07a41838424861f31643038c4c852b2ce45878b1909662c8a0c2c0d10482168c2f181bf030a32fc14a830f20a20efc26047b789be252458247a39e362c523b6cadf17011b765c08fd3170912ce88984b3119912065c68fd317210d462fb80b50d4a009473b86c30d323b3c1fc876c85a32b5c1f08a7885370f7c528425996d2181c5b541b187f20842089c4dd16ed00ee54e840b0e7e27cc17986ad19ee) (ReplayFast.packedGroup 6 0x92422b81e6802f179c2f087550b4604cc0db818b10a605fc34085810436134437a8017058a1084548421b8d0206dc2aa81e7858a1c120bfc019005610c422983110b0104ce099817f0cf217843aa86ff057a1d4a0c5c2bf1a2d05fe09985e10b4605fc54183e105162b820bfc5e10b46214c76885e102fe168c22683df155105fe09985e10b46214c2f38df91da21bc41ef824702fe27f40a286e90c220e82099c5e10eaa19d4407861719e6430471b40e78a2e433a03bc29d04de1c6200ec01d23d501d61b6835906d60eec0738077059a0acc3f1834300ea134c3f5833910e101d607382cd057e0d7c03a84c10f1e034203ac0e706d60eec03b82cd0fc60d7c3ee821b00ea08e40f387550b46108c06883c90d3901d615f8239031604cc0cc8074826708e40d4881b026604ec8868fd7087a369c30b421b877608e403b82cd0fc6086c1a1c23900561be46c584530332206a073c7e307760db41b58587058213bc59d87dd09d626143f786770c1a33cc0738917068610ca3f7cd3f08de3e323f1c4eb0fc51fae4088a548fc708e41dd84cf04351f7611c83bb0116132c10dc21b1461062e0c1818a8d1b0bb4068449b89a61792176c3f3075e0bb424d91490e7a440c647449b875e0fcc21187dd22fe0bb46ed89170d1a126a3eec3af07e610841bc8ddb07e625145dc907c85db45fc34782ed075e0fcc2118ddb093707643ab42ed87e60ebc2118ddb08420de443e82091462126c264917f05da0dac07f8faf1c3a45723dbc2cf1f6d1bc678486f0811b1cfc046407180ce110c333835f051601c43ee408d811a335a214c241212d0cfe75487ee85470fe415186ad0ed240f43d48429018a0cfc212831721f23f0a3d4cc2505473aa415147a3851606da3c3c0351f320b8a3c1c72717520e4a3b1c2cf19590f3e1e787a88ebf019404184bd20950a6614c919e8ea307c40f6810d23b51bf633592108dbb19d463980d10dba48ac01246fb9cb21bda36ec6731d0a0af48b6427587f209d415146d7a29a1c5c03646a189da113c2288b288c330b3c3a1432f911e22344228fb1065d0836106820f144107be0f8861903dd127e711849e8d2336dc71246538b421792318c1651f6d148603c808f0a41189638a8ccf09e11866104825287531cf41d4448d85b63f3a1bec37d09191826163861a8c070d6c32845e981a20b5a002c5f70009165666d82928a3f19ac3a642838c2a185c02c851e8387180c0dd86050506026c0e1455d87be27f21d4c37d0751151e71184a48a47155c750451d86f2267a284d22d181d120639b848089af30bc28e8c66898f0de4200899e805300a4019408d8ac20232258c6930d3e133400b449989a61bf2246c4f90f0d008e1748022890310044394457944e0f5c0ad443b83760f4a11dc26b006506f62cf81bd04750f3e1e790aa84eb09d43f243ed8c6215642af8b7a876b0ed450c43e3842a24b21dfc2eb0e310ed617788ac87171abc8da432f9d960cbc6cb415b8aaa41d20a4c15b02910dce1fc8456806316d42cd88ca805300a4018402f805e2fda1a8c60309310d0e1dd89f686731ccc36b43358662131a189c5f515b50c3e6378dda847708ec48342d185a20f741ef8a6285af0b5c1ee8a8485af2b8c53742bb95b22992151c2eb12d622ea04ac6a7012a070c6808085013609d450187fb0e2e18140dd914c852b1c8c5e642918e0e15f213ac2eb121a0f448c784cd17290996353917884b30c94823423b810e022c2ca41e58ad63c0a0dbc05b00ce00ee01d805b01ce06dc58585f50cda0a8c3f88ff503ca1144885823f017e0ce45ce41b7836e00ec02d85f5112e19b415187f1221a194c35041b7836e00ec02d8b0b01ce19b415187f11fea18f48d084530672328a0f2c3b5161619b40f282a31fea0b5c07d8338836f225c02d418ba21e07a202dc295036e08ec02d818b00761cdc2008f97237a30920dbc29504b214bc0db42598476062c07387de84770a540c5805b007602d439f80e7089217dc39b8a8706f23aa420082750e36139c11d855d06e508ee1da833480b7062c14a805b047616948b880d084770a5408e805b81ce062c14a805b0e7e09643ef90770d5a15742ba803b0476186c30e838b0e2a17e4132831b013633ea132c2cd05961c1211dc18b0e7e096402d855d00761cf411d4259852a3aa405a84490d4a1cfc0c58a8700b615743a38295004a39dc12c405b81ce062c02d81e18e7e2f2a02dc0e7052a072401d8379031607843ef86ad0e7a08ec30d861d0bf617e46a28a050576026c02d423b8e7e062c0738a870e8e22543bf888f107600ec1bc8295004a1f7c3a886ad089243ec04d831b068e08ec14886ef07ae207427089a284771db41eb831283c30a54754803b02c21cf439f8295004a1e3c1da80b5089217dc352818b150e0de473b9183190a0aec0d5854d03c1062e0c58343077e0d4401d418b80760a540c580e718ee3414315844f026e07241d5418b852a2ab414a80e7039200ec1bc873d077e0d0c543823b07da0f8c0c586190e363514187829f027209921f6cf2b0e8e22347d8888f10ca065c80b8afa84770efc1a1829500760de439e80e70b462a1c224904f21f646ac02981f104760f8c1b984e70e3618243ab43e3947a289c63a8a431be641ca1b9c747111e20ec1b943bf98e60a5213ad243016a)) (q (ReplayFast.packedGroup 6 0x3d0c00f846b1e7d007e0e5801f1e8600fc79f80571cf6018400684770906121479e8f471a1e144428c82c7059a004c29081931e423cdc7a4813b1e0a12ec19286eb03ee16b488c8db480af007c7a1800d08ee121479e8d0f0a2214640c18520807f007c01bc46b1e85007e28b8f3d001a11ec3248d0e800f001c00f869a800f4274003401f800e05a480e8007015a3c1400f8fe71c2d007e687816d02f600fc73d400782d2007c79e80371cf6001c06b80571a1e05d40b68e17012610dc7ef84630bea430c07340938d36015e00f8f3d02d200340474007806e39ec0568f0501e6007c79e8093006e39ec6da80ad1e0a05a4006808f1a1e05b470b805701d203dc12582531146071c2ee8ec91e8a041c0038f410872276207bc00d02d202b4782801f1e7a024c01b8e7b011e343c0b68e1701d2145c07b9149028903de04980ad1e0a00dc73d800d02d2007c79e808f1a1e05b470b80e91e76080c0308db501ca09340e381d523023b2408380f71e8a12e400381ff1e823cbc347830901a103de072807d001a14a479f84b703fe3cbc199801101fe3d247a08331209a1eba074c3370836092c12988a301ce4544016810f03e603a41e940f39e8605d40b78d0f0326385a074c30920bd00de0568f05041605a4006803702ce42e400d8e1701d214c47a1817b00f2343a074c0ad1e0a082c0b4803702ce006c00680790d3503062418f42806f007c79e80371c2e05a4006808f1a1e05ec05fcf430a621a6a01bc3a9015a3c14049801f1e7a36d40b4800d00ae030404780e9017e02240458f2f1e8200dc0e38140806f343c01b897b1e92004c34d40e9886e1a6a060c01f1e7a024c0568f0502d200347a38143017e10dc2368f3e817f015c1d4873d041600cc14e8337083626ec12588a3017e0444498827121c102fe08580e68127007c79e8169001a409c0478180803f36d40728169001a12bc232847b08f23cfc6878f47058e01e41668f21003e3cdc17f809306221e647a4877b064a325a056c169001a02b468780c11cf605ac05f40c1815a343c0b4800d01820386006808f1e7a037629880c388ca3cfa060cf4302f202fe4448e16815b087c037817680d715dc727403f8a623d0a006c0c7001a3d0c242847708d6120c6878f3d1e7e3d1c07d80f301f210dc0098f371b6a3c147a486eb0baa0c940568f45007e07ec31f806b0a72018473d40ad801a3d0c2428d0f01f63cdc2358f3f09063d1c23b8f3d00263d2419284bb01f23c142ea80f31b6a01f437580dd018614ec73d806102e607dc3be827d218a12ac70b817d1e8100fe0068f4308ee3cf42428d0f009a11ac79f8437017d0036063803f001a3d1c24384791a1e3cf407d80f301f210dc2948f371b6a3c1423185310a4a3d1437685d303f639ec030806b06460c9418f8f3b1e923cbc1e2910080d712e403e80dd0efa3bac25585770a923d02006c03f018e01ac009863b1e7a14c4294833912a239ec7a280fb01e603e47a08b7f07e2018479b8db51e0a03843c8881f109a003421580e9063e19ec3ac90891e5d01ae01f80dd018e3d240568f4504523cf47e084370c3e18d42988e7b00c2081403580c11e6e03dc07e8db51e0a0dbc2e9827d1c2e015c05f427d839e40cc0ac40bf817e278a060c0bf018236d402989e281833d243758f45040a018425d80dd00fa0cd479d83c501823cba035c4bb01ba03ec07980f91e6e36d4782832500fa41340354229815a3d1425d80dd08f6343c07d80f301f23cdc6da8f050dd612bc07085d31e6902b6294803f81ba1a6c79f80fb01e603e403284b708ca11b479b8db51e0a3cf47a3807d00d61e443c9803f1e920c943cf800d06b100fe07d8f3700ca12dc07c8f0501e636d403e806b0f2203b479d879b106e207c3f380dd045202b47a2803f1e8210b432684950aee19ec3b786470b9e03163738fca807f03ec79b80f91e0a03cc6da807d01da3cec21c827d1e5e00fc06240ad81f63cdc0798db501f23c1403587910fce08a43cd8837096e03742e981fb09ca1b9c056427d8d2a0f1422286331ca500fe01f87e700fa031c18f82e11116003433d8ec91e8a163c2534229818e12ac7a0843904fa1284797867b0c220b84790406b809a03842558f41087201ac22985171c2d038604980c5858e3c82056c0f31b6a01f407c8f0501f63cdc25b806501ba03147a080e102d206640c78e171cf6073c080806b0f2a1e443cb903f01da1f4c43b81051e7608a41c380ad1e8901ae03586111e4103860798db500fa03e478280fb1e6e0b1c79082ff07421e44070908f1c2e071c37243a1887203743ce831f04fa3cba062c0f31b6a03ec79b84b7018e0314255842d058e3c840498791103e125433d866d0dbd072e21b91aa82fb071c0e58ec9021a13520bbc17d1e860dbc0b481771c2e14c408580e71b1d0d9e1e48f2e86b307dc7a283438a5a39ea19ccd0f0d3611ec7e08f3c8567100401a429d93ea3f8210dd17d139906860d0824e83cf142410d81e704df0d9c32842458d4e0bac8c7890d12d6291426686e31f8a273210dcc7103ce1ab410d8ac322a2138462f421b87be2e820f3cb3507ba2e820c5c73d046a0bb4699417f8a82150c27c90a28267381475f40178bc21d5409981b70316214c00b80590c2210c200bc8530bce17843aa8133036e062c3408017048a) (ReplayFast.packedGroup 6 0x19ec0088f450af23b2401b81c703ae36d401e809101c6025c3b88f3705e6095c16e905f1e5d00de0108f050412071400d8fc9006d004679f80571e8210b425e8e7b0096018422d805f0f6620bc24a85ed0cf619342bb87b9102a1e4c30f869b00423c14006820f008600447978093014202a479d80471d9202b67ab81c4808f0ca420586af0c3e008478280571e82007c70b800703fa15ec853919707de1ca41c48db50eb221740238f23199a033a054c4d30eca44b2049c1c70152024c76440a9838e0084782801f1c2e021c0eb83ff1b6a3cdc01e80e30121024e003899880873cfc02b8f41085a12f473d804b00c2116c02f87b3105e12542f6867b0c9a1ee440a87ab0d36007c70b810100ca020c0038f490c42363435c86290d621adc7a382c71e42010c3b8825704ba024c76481fd0af602a405081c721e502a6440880b01520f9419e83f307260bc41fc8f6117bd02a620583ef1e7502860108f05041e0034054409380ca015c7a08083003e385c080842d00861dc40108f05041e00341e48f3b0406024c05080a984a2177401b40a1803e385c02187ab0f2600847828007038e075c0978db504f2025a049c40b07dd017e02b8f411e7e39ec0258061085a12f422d869b003e385c08080650106001c0068105216e48d47a28ec91e76021c4c286211e8e0b1c790804300be1254418877304b60d9a02fc00d010e261402b805e80c3007c70b810100ae3d0421684bd000e00344118827105e3f7424a8105216e48d47a28ec91e76021c4c2805f87923632025ce7b00ae3d0479f80211e0a003425584a91b6a3cf402985bb149e16c40e38ec9009603ac68790a5006d012e0fe801f1c2e040479f80211e0a015c7a0804b0f6640fc3e0875f03660c742bc8f45041e263c2698f49064a0cac79b83071e5d012e0fe801f1c2e001c0904021803e385c003800d012607ec02580ef0ba636d40108f3d2232071c11587d1207e017c05680f680bf012c6da80211e7a003402f911900a6028402b8f41086e14d405f405f809636d404985d30b52087c054806100be39ec687901d031e179c4cb40a98126174c07780571e8212fc0fd8083003e385c00380a903a24312054c04b1b6a008479e8053010a02dc73d80ad01823d2419280a91e6d02b60258db51e7e1a6c23580ad2039030621b90c10e72190c29c8b28816f024c2e980ef03f6007c70b8007016e40fc3e88570816f007c0ac8e168153012c6da80211e7a014c19580a88043012c6da80930ba603bc02b8f41097e07ec041801f1c2e001c254847b1a1e407423b847908ca3d0c7a38f3f031e0b341638e7b1e6e018408082591e9203fc81787bb063a20dc0628020815b063c7a140a993123cba049c0a91e86024c7a280a9009636d410f8f43003e11ac80e81111e7d02a67a280571e82020c00f8e17000e14a479f8065097a012c34d846508da36d40548f3d1e8e407416682c7031e3cdc7908e7b020202b479d86271e920c941f340ad80ae3d0404180f309c2221407687f4815307dc1a1405781f63cf402b80a90a52030a054c0a91e0a03bc00f8e17000e3d140fd85d30ae202b43e640a981f63cf402b847b1a1e067c05440ad81f63cf402b87b108ca3cfc29480ff1e8902a6054901d1b6902a607d8f3d0186039402b85311cf614a47a284c901f63cf400f8e17002a073476484af097202a202bcf4308ee015c79e408f9e8600340c38079009a02b2025c01f1c2e073c00a404181263d0a00ac0fd002a007c70b8107020239ec1638f47001a023c0254015802a3d1c07e801f1c2e041c0808e7b00822d84047c18f0181005607e8f21003e385c08381031d92021c0808e7b0082039401e8007001a0b340478f37031e061c17f908f1e863c143cc85d50f9e00543bd80b703f63cec1a78f45130a037207ecd0f003e385c02080e5007a001c03987890f261ebc07e8f40820f01040838f430262015e23580571e7d04c60838f430082039400f8e17007a001c7a084ab01221e543cd87ad106e04c42428d0f08d6120c2a78f3f1e8e3f2c16680131e6e03763758f488083007c70b803d000e3cf423d80411a1e1e543d6847708f23d0c7a380dd058e04bc1c18f2081bb007c70b810101ba39ea088c53b0351041e072801f1c2e00f4006810702223cfc2328f3d214a023c07d8f05031e3d0473d84ab02b244540484111803e385c01e80070a5214c47a28e7b01fe04043d987930f5601040988f3d09fe013486441079a1e11ec79e80e50d36015c2948f411e8a1ebc3ca903f01ff007c70b80070a6203da07ec0570d3503ee02b84391e7e0034235869b1e860134282808e80af254402b85291e8619b407cc4831e8d015e7a280f9087213242a485770b12007c70b8007001a12e402b8e7b0ba2138c2e984db01523c146da81d72231015e00f853100ae455453b40a980fa007c70b8007001a0404102902f02420c743d988330f2602a478240f992a210e426484a10bfa1524663842f0296114c3aa805923ba366c0db866909ad03de8dc8e7a81e7007c70b8007001a00541168db505e6293a074d16d057e0e3205fc4ab08a6014c6da40ad88ce3cf2049c4851a1d015e6878485017d00fe26980da803f003401f86491a1e007c23d8f3c807f3d0c00f84771e79007e00f8f3f001a00fc02b846f1a1d015e0cc808e807f)))) (q (q (q (ReplayFast.packedGroup 6 0x24202dc37909da0e746f6828b0ef2016c2b18b710f16135a098c1610ace1de2017c02f08a22a643158b71025f1e8c26b402f8d5a0a2c17e83791bda17e4276839d0756058c017915b22e2169428a87e907920df2095c3790bee37b2090c221044903e631b84071a4e180a011c02301a1003607c87351446003436a8b8a807f083c01f4111877a248a083c4f51f5d04162fe863b0a921a62081c2c50c7103fe10691d8800b17dc44980050dc6086a07ec62d04e6167c29b40fb8eaa3d5207cc0c7019a1b4c00640f78b460e42079c1650e8503b60d880d081d71c8c5b340e58cf61d8a071c2ed167903862fa86fc81bb01045d540c5823e0f52061c16520c103061d8833a817f17b466840478062011a05ec721116500c601d8031011b0d7c221828b22e500c60188b9300ce00ea018c0310cba00ec2628661172d00c630f8b5d017a2e6c0188b991f5622347d8808d169a3974357803b0f4e00d2018c0bd1736187c5ae80bf172e030c7458cab169a03041bc835d202e219443c840d0061030e454877f114a219405e8b9b017e2e5c35a861f00761ab4061835d0bda1a14230803081871b0401d40c180760f9428e40bf8cf2131401d40bd811a011c39580bf172e00ec355861f0ce63a44022828b0d2e0d8c3c28898811b011c05f83b7172d011e01d87a3173100ee57c803b17320ef433b803b1d0a2e6201dca75008e2e5c36e803a808f03040618b930e42197c3a1888f10761a94023844921fe39dc0469164808f06dc05e863915f20b1402340c3817a03041b98af88183034453a40bd817a29d205fc4dd16d902f65b6873f004a427a054cff7084a083c64340318d161bba008c5b5006222e42c880a9125600442c88df8802302f4018873319b20ae40088e80817b02f42cd8938817b3c7401885f50e660bec65a81448063166c49c82b5006102de530893c8143049455e409394160f7403640798cee195a036c07900da287203cca1309b6005c50b406d89ba284a02bc9cb04823f4c1ae40178d52453c33a8016809b33d40b58cca802f43340368057002e01e46f380a100da1aa437b80bd0126005c03c8de700ae17942d086e9028a013405b40bd9f2a04ca05bce51090e32c2050c0a1016e286c24783df16e902de1ef8b8e81432b1c55c848f1551015e0db828b00da01e4050805701533adc01a4057836e1aa403680a100f2015c1d940a18cde33f2049c56b0125025e8b78616812701e400b85e6809b19d403c80170d52233c30b880f0bf20134329845280f3194423a85b9004a1e2c03c409186f20eb2047c5f90c35005e3549209002e1d5a03cc36d11a501b62fb86a90ca201b489089170dea1e3c30a82bf09b224a42c3406d8ca2490c036859b198e07043e1835a80db457c362920880cb0fdc21240178bbe176c00b405784ce0bc482f8a52808f034405e913480831e8c020404385160cfa020c04306ba1a9402b80650d96011c8a88a970082223c41d876d089218e405a87570a020b1405e40478d96010c1ae86a5175a45442fb86a500ca2e3402b8b81172e2a5c02f900c8087015c0218a970cf60b3c3a3888f108a011c5cb8b8100ca2e342748b731a1a43442c18bac808f015c0218a970cf60b3c3a3888f108a00d41bc8b9700ca2e345c0857f175a2dcc5988fa48087010c5b185010d5a454402340438086168c540867b059e01946868f4d175a1c7c0db805717022e3427489590e863444365888f143a0a1c147884510ca15f477c85a9173e17d439c8a9308be13dc71d40438cf60b3c0328d0d1e9a2eb438f8b7300ae2e045c684e9008609043a1888f107621142be84b30b52153424b406580ca2e5c2cd804300ca3ce45cb406580ca06dc2e7828b1a2901960db828b00da01945d6871f0d4a015c5c081b712b201e48a78b97011e16a42f888570d960f9410f859f10b20d4c1da408f89ea44f4365407980ae2e0454b85590b3616cc0f28a1c80db1e8c2804065836e2564030806521aa099c036882520ca1b2a036c1b700aa014436486ca80cb06dc146849d12b217dc4f18a3e80c317dc0368287051e491424e803280bf13a41974057836e0a2c365811d00961e8c68a404b836e16848658c76808f0f6c5404043a2e21b2a020c74709e605945a8403d809e04340ed81408073026c18b40218e5a142c8ee851f043a07e200fc01f0cee007c1b28bef077a364458a874d0e1e1afa00fcc3d1b221e8c58a4015802a0d945f74015987a364458a9239198230e42058165070e26bc4d98c3b002a30fc3b186b3197a31f431840159b222c544da87c707f6324439b8b7b07be2aac1bc8eff18ba0a6452e40138b3e4502008c2330b6a1d9c1a2876a801b0ff485e4007803e385c0068d0f0072004400380eb0026003402040138a523d1481580fe801b00547a180f9002200f40108f05001a013403c81871cf6007c70b810100ae3d0425a8083000e004c16382cd1e923c8479b832501e21bac817847f040a080c7978f451e76133c4d3403d9e7a005423b8f42802b00847828057003e385c003800d033e42947e4901d003636d45bf80151426071c0e6812b1d9228bc104884f03c6148201bc3dd0d9d00460108f0500223cfc34d818701c2023a008c69b0096007c70b8e7b0202015c7a08f3f085a12f403280211e0a020c02f87b3105e1e4c32684950aee) (ReplayFast.packedGroup 6 0x3de060888f108a0254028898b000201ec03f808306f2131c7cb8953130e1e1c174897f11fe44744be862521dd0306000809502ca1d1c061854d132203dc01789830aa225f204ac93b117a000401a8ea907be23aa028c0171306025447580c100a2223c4228001006a0254475807f010603441bc8fc712fa06dc88e828f0c9625fa028c001059e01443a388c50aa2400c4be40c1927602544758ea911790146000855f1f7e1d1c0b289608003030400080511d3d03061ef805100023a7205dc8eb012b0f7c49d405b871623fa000c00112b6014400083d71319000602880c10001004e1eb800f87b2242a000c001001e0f6445e890a801f000448983dd1275000e1ec893280030004041807d0006044400783b91ba1003e000807d010604440408dbf05d618041e48dd305ce000c098800f0b521cbc009805b0176049c09d84df13160fa44b9405b984a15b423e40138ada32ea007c111010601f40008de1010236fc17482eb0c020f245108dd3079606e4001813100f6003c31681330e5e15b40098a050272016c0f8875b1bca13440bf8dd0802720b422e8e36801f0444041807d000237840408dbf0c020f246e981d902c636c2001c1310002050c001872b1e5242cc24f82eb00260f1c317400382860254098800100fa02040a58159001e059c3178dc1078e000c251849f0fca1cc43864003800201f40018081046e07c46d685d30b4a007c46a81290061059e1e482eb03d208dc2514159800204c40a1814b0026129425180d70bfd004e03d87e505d6463c31784cd0025052e03f807d010214dc13182eb1b3d050e000807d012a000c0988083010236fc30083c905d6374c0a58159046e36c40b18de10286103c46241638ba6103c4c14159800201f40418601010236fc1e48dd303720bac098807b0b9a04cc6f0862d06ae016c0ec8dc91b6210444bf85ab1305052e300807f010601f40408a21200216a4357887b0eae07646d8814311a223246ea88d88287020c03e816b02f2364c2968dde826701f404180811b7e27542e68de51bc21d6c0a189ec812b0444000860103ba0252088c1310002044406b84cb026617fc252413380f60bac3fd81c30c5d044603d84a30fca0bac317801383722e9a000c0130222026404d82f3014e002c00080b100f601fc041808101fa04cc8598ed9061a0c2c18390f91d823b9475c827f0fb21fe4209834c8267026404d859f0b8e39dc463830d0b8a0f4420180da81fb4534175838107a2101405b40138222004c29786ab013601fc04180810ce63aa407e8ed906163bba070c3d71295016e099899080270444009805b01c2050e4ee84df13590386088801300b6026404d80e113060f5c01840e180f601fc04080e1229a1a9c175871707021a4c1e884b1130a3ad42e98edc81c3020c26f89951362268202dc07f0106274c4c589ed138a45142d5884b115624fc4b983791cc60f4c1f2830b0ec2038447f40138222050c00984db1349004e04d859f00f6004c2f1844700b613ec7b2814b09be25e20a5c1330106020426f89a112ca1c9c1f48ce48287167c088809b010602044c189d313ba050c00988c7088e273c2c586b30d0e3d94434896d115239720a1c07b0b2e13f427d805a8277137c4f640bb80fe266c4e789d313ba02ec4e0413387ae257a093c083134a26b44d089b1037e2652088c1df012b21ec3ab405180a203040288095022215cc2a68133027621b403688e50eae049c2cd9143129504ee08885730a9a21ec8a7813b116e3a54468413b8252450c1ef88f88267014404a81110ade3a5c4a340c190f6454204ac0950276241204ac0510296025483d89e6812b052c04a83e500a2168c041808107f20fcc4f789750e4e33940ac409592b6014482d835f0285014602880950266059c46f80c107f2256c1ef8b3b1209030602880950266256c041807f00a2025409989c702c626f488e884b115627bc0b6816711be03044ba87270eba1abc8d283e507be241411c8143231e47044f3918513d105b602880950266271c2d485ab116227ba0b3c051012a04cc4e3895b02ce058c4de41678252154c8a14163812a0144099895b07be241429a81428267237409981630222159426d899282c7058c4a081110a9a020c03f88d682c7020c03f911d108e20f4088854d1a8623d40b1413389b6265204ac05113ae2704088854d0aca2374018801f11aa04a48a1405180a20254099887b1cee237445b413387be04ca0b1c44d119104ce46e806c812b04442a6807f00fa025443d8e770266058c111812703a61f2c41e91cd07be11344a0416389b623ba099c1330061025604a887b1dad02564a3887b07be39dc479405180a204ec482859f13ae034404a81598c5a27a204ac4df135101464ad813b120a01ec42c81bf07ba24bc1758095229a18bc02889e28297256c0a1c3dd125d04ee1ef895a82670f7c47e413190f639da071c3af01c5009e00c802681eb0f6c47240918122159482440918f4614d40488df90e6a22c41fc85c30b96172483c80d506aa2e2c12188f0812337e4701835f11e248a412680f50ccd016e01989e32439013e1bc84410c8213b417a8d44805f0de43568ded0bf200bc14582fd00b6058c1d5823f0c3a024402782cb242902461bc8ded02620a2c35682fd00b6058c11f8595005e41541cf873d1106)) (q (ReplayFast.packedGroup 6 0x277c079402980d219d474886ad06f2277c14185f50bf21a5c1b1828b0636014c01490af1a5501a607086751d2209bc35680670d2e0d8c1e6828b0e2a1c3c2fc8315063642bc17380530a96034c03440f38e321c5c3898a39115a032420440e18cea020635683cd0e2e1c3c43e808101e61dac20280e081e721f433a8deb01c30d5c8b640c3842a255205dc0bb17ea13745f040c180ba03da05dc78b16b1020636686f680cb0174327808080bb46c476786c32389015e00b80411e5a015c168404982ca03cc3909061009200bc0328e0300ba331459b405d8092019470181650e8e153483080bb005e24d402e82d6817701240328e03005e05943a390610176400c16b40bb87ba15840364065809201942fa8f7c80cb01940b2874701e61c84830855b18c1019605d8049005e019205dc1650e8e03cc39080bb0ab615846368a4681770124017900311a501260b28747017601240f040bb9fe202ea05ec55b003d02ee02480f30e42059483080bd18220f5c05d40bd82ca1d1c8308217148502ee0b28faa809303cc39080490182058406180bd07f612b415b80bb07ba249205ec0490179030e02481650e8e418439f864521c5030602481650e8e418439f83cf07da0f7432288be80930594830811b0e8e290c0b287470a9a03cc38e8247076205842608d5d035a01240a481ad055a06da05ec1650e8e418485a40bb82ca2f143a340b39eb20aac7c940ad8e6a22c480983f905ca034406a85cb038a3c9405640b1812a1162000c001204502be00083e6814f000473240a5800240ba04ac0010ee1024e65481a50025020e10982151441020600b87de80ff0fe4214407d87ae07d203dc1290e15003e1fc800f0f020912032cff10d1a0c3a011c023143101862fb8951074e1e9202dcb9100b6316c1ee87a3164d016e3978b911ce239b2028c19120aa0454293404f832245a201dc3f7037201940f581ed141e0f4200acacb158e1acc56640138026292c26d8a348027024c356806d22a21572007c3f904ea0bac45d918f01320f4410a8a60801709ec6de4009828a000e3098658800300ec1ec80010026223c00180f30e4223fc0b287470186016c0048933044e156c490400980160004009888f000603cc39088ff00b6089c004400b8002004c447800302ca1d1c061802f0101002600080030026223c0b287470ab61554079872111fe1cfc636804f0029000e009888f0002000c0048723226d000e001800980c200ea001c013114a223c405805b000200ec391874300060fa472e86af0012188c85087a7001d0026009888f0076000427988191016016c33d80a70016002405980af01621aec4378817207e1f843ff8297021205540b982810829000e0008013111e1c8c3a180510076016c205800313da1e04280400380b6000401d8013111e1c8c3a1865d0d460634751800280c30f5c49b4013802602f4030803b0a6a03d2030c013018200ec1eb884500b601ec03080ba80b7000402d81b700760f64145892680b70254000803b081600d4167807f00b6219c43588911096030c07987470e061c842a688ff135a01f47dd89ed1392137c10089dc810315544df405b800200ec2058035014a016a03ec0010076102c01a873b059e020c03e80810bea2c2c33482a506f203842a38f631bc60c2c89340e18d5217d433480971ee62c2c000803b081600d439d82cf00f6020c0408379209e20a467182671ec5029604180810221025607088ff014a223c43280010076020407c83d905c6025449340f981f2020c04089e5022317b434440f9800200ec20580f781f200d2070c0a5111e000401d840b006a03dc7d280010076102c01a837921de139c422807f010604442d4858d0b0a0382088c0010076102c759803481ef000401d840b056502f61eb803a8027004c01d40a5800200ec2058035059e03cc3a3872111fe02941bc88fb00020a8448140a5800200ec2058ff10069014633188fe807700ec08880f68077000401d913700021c8447f871f0e461c0c052805100fe020c04080bd12d225dc61883f90b521efc2c286af0da20b3c380896e817b000439088ff19020142052c001024e044401d807b014a25cc3918131229e02f44e988ff036e19b42fa8745050a0a3430a85511526113c4dc413180021a9430c40bd8002049c08880a512e61c8c01d86630e850296000803b014a02f447f40a58002049c01d807b09ea1ce403381b70cda17d41468b290c7a0aac052890f07c223a442c8fda814b0004041807d0e461d0c1678859093a02946e841278076014400081650e861c8464088fe8223193c028403b80a200ec32780f681db005c076802481ef255c43f86ad07be24048a889a509b6274a060c1b7000102ee03f8083017500ee01d8050812b211406089c300220252060c07f0106447404889b6812b02544e7400585d6001201dc0010f46223c01d8001036e09dc43283690d5e02047e788ff01061a1c06087d71265030643283690fe601f404086eb060500ee01d88b50182247448c808300fe223c422911d1236137c8bc89208183246426f914f124100ee1ee886d07c223948a8803b09be250205dc947223a252a04ac4df1341016e1b4853d11fd014649d88bd01760254028898b0002020c04080c1111e22344328fb101ee264434389870a3a0f943188cab00b5) (ReplayFast.packedGroup 6 0xe745e48bcd13a22f1a030c3d7070a02ec08f81a5047213845574059836e016401a806500960174056861100ae0314277810500c103160db8285051a06dc02c803500ca02b430883df006e13bc2b58529037a0f5c54d8a9509be2a3a056c5f700ae012c32d809701e9016602581b704ee1d1c44780ad018a196c02c80f5a192161a062c1b70c22031403283df006e047c07b80fd01ea138411c83dd05161f2207ec11f043e03f207bc11f036e184401b80f701fb069429884ee81ef102c01b823914c903d60d2853108d103162b5803680af06dc309860f0cb500de02581b70e7e015c0ad828b006d015e025805d036e09dc032873f00ae199407a80dc80af012c0db8065018a015a07ad0710516348403d83dd1411031602e827701ea41c43a0828d0516223c41d80f71a420f7c22684730a46143401880c513f503de60f807b146503d602e82770e8e223c40184dd01ea1c7c07b807b07ba0a2c58240f78516227a07acbc318463a1c51b4057809601740db80650e7e0374145811300ca1cfc06e805701ea0d7426e80f713fd03d635280650e7e037426e908d22a227fa02fc05f0061015e0db828b00ad02f609480ad82a21c2a02bc0350d4a17dc39f83c3009606dc05680bd01ea15d407c80970c72432402b40f98c221c1207ac0350d4a454446940bd8e7e012c47340ad809606dc80e923d015a234c2d18750815b012c0db82c70e7e01941e180bd0aea3e3c332850081230a140db404b81222b940254091836e0a2c03280910681012e04881b700ca00d4205828b009602b436540df82ba14fc11d4091823a1e8c80182cf012200d406f80f506ba01b42b0811301ef01948078cef068e230484640f5836e0b3c13b80f50e461d0c44788031cfa047c68280d081eb037c01a82cf01220f74289818481bf019439f80dd01be1cfc03280dd036e09dc167809120e21d0c44788031cfa17bc68a40e180ba418414a874281b715541c740b78bd229a480b8a6680cb1e8c327873f00ca33f2056c4e1057501fe0ce845d1cb5015e12a8f8708e2122469c403180fe00c402b802917fe02b42708bfa815b130c02b407f80ae1cbc73880568063015c26183d700ae00c401484e1171901f6359835c80333aa400c4057815a1e8c03e83dd00ae3d4203ec0571e59016e830888d1f621c7c8ba80e5016e2caa02bc0ad00fa016c03f8025171a015c4e580c189c2011a02dc057015a01f43d183dd13962c7c27080ad00fe01f43d180251fc9015e056807d0f4601fc02b80251681015e05687a3015a0b3c03f805b00fa034428980571fa63cca056cb250d5a30ac03e8ea90032315c8a884df18a501c61dd807080fb01f41ef83db16b60b4404687a3171d01f61688a7900fa02b40468ab8815b0b440568043156902b616880ad0f162adc53c807d00fe016c54583d711ee0bcc33d80e50d660b3c65e87b7016f081c1f58000815b29e403e82ed07362ad455c807f00b60b44024888d1f62223c4328379202e019c55983df1711022e2fa872d0d4100167548004810b019c221848d03cd017603f80c100ba36e4045808500ba01fc4f0878714f9027e77f87a8811701fc02e87f6810b1cd42fa80850da2068c53889171c3210fc177809915250216056807f00ce1f7a02ec08b01b602b402e808500fe024439a81b7248609a42fb828d016e038422480bd0a0219943a3888f107613742e083d7013d038639a80db012217dc07a871b06ea02b402e81b724861a9407083510e2209dc39f8a4d0c72034c16280bd09de1d1c382888f0aea14c4401822f034a047c1c2908c81eb13dc070c73501b602440db9243011609a42fb828d147102de42c89e31051022e0458099851a06da045c1b701b6024404381bb0c0a06fc39a8cff011618e406982c501320f2c1bd90d48133036c4a680908117413c1e582a6810b024417586a7010a0c643f283610512026436b808b01f9026617586a7010a0c6414487e506c2021c05b4085810a026404d80fd016f06ec0dc80b680bb036c02e809081b7036c7cb82ef1f4a06ec69383790e6a06dc53f8639055e0b1424040bd8aaa02f206dc0ad00fe1e8c3ef40ad9fe2024492180ad1fe2024482090eb068a1f542dc8adc815b01fc054c7a311a5027e1ec8ad2812301fc01a403f801e23c200dc0d10de1003e03f8c6907f2003c11c8c630de1003e1fc9079012200441208249001e40f43b480d5007d003e048824118d2004412492290e263fbc0e2801b013e199c0074091801a02a404880ac81530fe400680ad18d602a42d39170815322c400683f90f7e41e439a843519ce02b456080a90545003e03f86f0801b036c1de807f083206540068211047a003c37840a18142011a06dc0db06d6488206dd243001901fe3d1807e815f0404057407f836e1cd41fc9079207a1da403f80db01a21c44553823d007d036e0db807f0e6a0fe43b4903d065a41e417285af1fde404c13483810d4a1d5c2d38a1f020501fe39a83f90ed2339c81e907905ca01fc2df80d50b5e036c8098249154d034e35286090c7101d635290150c7100ae1fc82410b4600ac2de85e480d301d444d402b969e1092014c01700520db43398e85057a1e2c48f87de805319cc8b640198cea00ac13786751d22038401480191bd6019c1b18499043100ae38b92128033022400c802b0196))) (q (q (ReplayFast.packedGroup 6 0x17dc03a4077853e01da03ec0c907c500460078ef6800b0214002800f01ba1ab439a80c1000a003c04b861f0022454406a8c5d015d00163c580dd00ce1ab402d86e7000a002c06d86b5013a1ab40778031018602fc023917900f903be04e86ad229e137c02340bf8bda1c9405f848f09d2219c1e08dd91ed903b600780248187136c04e40979d5229ec05740818b5216ac04b401b87be0262007c6750102005c915800f0e56006a007d22b002e003c06187de801f48ac00b87df0eaa003c37940c38dfe48ac1fc9013207a0dc483c80c281d7170c01840e5870210ea042c06701b50006000808481430004050401b8002006a049c0010125005600080148027000400940e18002048206dc00103cd03660008e9881a7000437840c580021af205ec00109ad02de00086e88167000421940b180022d92057c0011bf102b600089aa815700044ae40a9800227aa053c001184102960008b10813b00045ba409980022aa204ac001159502460008b5280fb00045c1407b80022c6a039c001167d01960008b2e80c700045a1405f800231ea02ec001189d016e0008bae80970004577404980022b32020c00115c100de0008a8c806b0004558401f8002312a005c0010016007c5568c6509b630d200fc00114362b1a005c0011d75001e0008baf00fa0372000c001000e02a2000c00b000204ac025400b801600044ef804a8017000402581b7050a0a34278800b003e0de438d401f8f4600040258049111a3ec44478865000e1c4c39b873b15f6029480b8196801700040db860b0525001e000818b009500063d180010e7e01042998037006a001c1c3800b14b62bd46ff83bb003e348201bc007070e00da020c3dd001500d62aa800700160ddc391800100ba0f741eb8745111a20241cb8035059e17a4056805b00ca345201ac0070e46002c3a28387036e09dc385811f00f60f7414680010d4a17dc020803513e2281c1ea805e806b223c41d8063006a0f5c1ee8af915e6019426f850080c70f741ef8a4d0892181c01886a51cee01943328a6a8083001c1c3800b00ba1cfc16b852b160600941dd8099003f199400f40358776007a003c035000e01244468fb1111e2194000805d0fbe0de40688c81016d001e0db803505da17dc35280910092223c41d8555000e112430886070a0e00c42738d9b20ca234a003c00b006a0244020871f000209dc2aa870b025a048c024888f017a17dc446873f0c72034c03a82c5055e001c0318f81230615d2031c0630a06112c130809501621e24055832100e634a2020c05d00820bb4795404180ba00042f440358002002c39f803507ba06d457480ed09c22bb201ac29b0015000600089cb006a005c36d40358002272c35280350082002c830888f07be0f7441d914f14be11cc0184001806a1c7c00b800b059e41844468fb107ba0f5c04e850115fa2444000409d81c60b3c00b81b7013a090484b83e51bee16a4457409d87ae0f741ef82cf05361b2c53488e100b500d6005805d013a00d458183dd1a122bc201ac05d013a0b3c020800b070e1c8c0db80350e8609dc447880305ae0f7473e81291482283204ec05d13960b5a04cc05d11c6002a020c00b00ba3dac02089cb14b50106167809907ca37dc2d48041017622bc52d4099808202ec04c914914b502660db82bd20b6296a048c04101c602ea020c3d700171e8c0208a5b00160d7435280650d9602448a789ff0062199422680da8123010403280c10d95002e020809100ba019433d82cf20c222347d8888f10ca0264469840b0e3e1b2c35980e5203245d40788207097202bc78b81b70cda0a3406282f706021a142f980a70166468404e800b1b85031633d82cf159e242402d40af8cf60b3c830889501ca03c442f841f0eea0b8a04cc8d3015e3204660917f06ba055c06c86ca8123010402e87a305ad010604c89cb013201743d18041014a3cac52080368083031402080c10f46024456a80c50082272c1ae86b301ca1edc1a3834b07ca416c05d4091818a026404880310f4601044e582cf06ba418435980e5111e1edc1a3886507ca103482d8b5715a20bdc7de40918132031402080910b5240644e5835c81230104048835d0aaa40344468fb10e3e19ec0729175068e0f9482d87bd0069026606280e08123026404881bc81c3030402040c580ba124a057c2ed11a502b60688a68814b34247954001a06e45d40728323040e000204bc3990061022e35987270f0645d467288a5114e097c193884510ca203416f8683072a1fb438387c50cfe3eea037c56721ed018667085791a91016635685f50cd6142c04b808b219207e202bc3d70175007e01b81b7003e015c0cf834880af007c3a38895105606dc1568007057e01bc01b816900ae1124308848b1f1e3c547b484b70336063c1908e39015e3a6a02bc01f036e00dc02b818f0691015e0db8037003e0ab400382bf02d2015c7c78e9b1e2a326c7b4819b03ee03bc1908e390a52040405284b91f21015e00f82c7036d007e0db801f01f23e3a00fc1b7003e13bc3088586803f06dc13b804b00b203844478803111a202402b8037003e0f7c03083d71cfa02ec08f88a1048e06941f2814d01d5018602591511511007e22a804b00ca017402c80e1112a217c4478803006e06dc13b801f0a62149405683df00c102b6384837506ee) (ReplayFast.packedGroup 6 0xed4011401389860002008c83f0001003e33b8000801b000433b8e8480173abc00040098012002c243847900c1002e24384791a990026082847b1229001e0008db90a020a2c4b886bf074610f422991ab00a607ba002c671000300140038009001631e4000400b86be001a004c00704de04ba003c00b015d001606980b1002a001c068400380f2000c68280bd0cea1aa4001801f20fe0014536880f1ee63afc31c80110e2e1c3c06680c701ae1bec37f8955197245a4182400580f2000c682801f000a159c076864f00260f0c12780e1004a3832002c4510d5241fc00780031a0a01e400f915501860014004860b01d2003439c814f002e03dc107913a802f000c68286a920fe4554061800909da09ac007801f0a8a150406f808901961bfc1b680f2801b000c8aa8d050d5241fc22880c3003e01e400280090c1603a407686fb001a069c0d58543041e1ed437f400d80063414354907f08a24554061801f00f20014004860b02ba0034008924300310036354907f019a33fa004c6a9001e2c2c1c686fb0bf60c4c3bc8e371fae057c07b400581da193c1e18026800701e400f8005001a000c076801d0012005a013c24f01c23c542418f12802f1aa400b80ed23220f0c12780e11e1e11e478a401d8cea000e03c800318ee02f2001c0030009003603c8027000a04d4037844f001a33fc05684dd01510036013806f089e01e409a800519fe193c06c400580f2003400280ae801b01e40068013000a007c03880d2801b01e4002800d0a2e007438b80b901a5007603c800d0a2e02d40b48005003a009c015803d0cce034a015d17114b100360028169003a046401384ed194e0504087810d13b20f4c3ab83f513b5001608e813f026e14d40688e03000a33540e4400580f2003463b860d089e380c801801f006600141e1807705a5009e27687550a321454013802b0a36023c38b85fb003e1f6c43e813c8057009c08585190eaa015401586150e2e21f451d402b8b4201e433a80bc804f009c28a87790a321d5464c40278b4a030c3aa85190a2a1de430d80270b42382c30a84ed005619b416282c705821604210842707ee0fd40168feb02323f8c31f402d826a0be403f402b80f216940624027805a0dfc134826710b6479a00fcb71003e00bc07140258212136c050401f805e02c200ac6a5001b4544006801480370324018400d87ba003200cc03305de1a4c34f84cd10e9005600580b1000e002c03284db01490036023800d01ba137c04e400d804a002c8a880d101620034553400b80322ab405e4007948200060008005800e22ba000cd6501a63594556801b0132006c6b28005155a00ac00f8001046a00dc0258d65155a006c015803f009209bc005801522e2019c2d080c101b602fc01a4001955a09bc04a880510d2010c000800a803735941ef8004800f359400380051aca001c556801b01de3594009802b004e0ebc0038aad00760104005803f04de16a424783df01fe012400a8727230a0a446dd40418b52007c13291410bb610941f2804b0b720102025c74f1cf9010640088071f622104034900700b900ee556805e800f005c2dc8d650096009c1d78091008202742d4802b00b600ec82d89cb07ca002c0038647200e229443280ef0b6e03d42478fbd05ee3dda025cd6501a6009c1d7802b1aca16e4025905b1396002c1f281c706ee0f7403980a500c603bc247808a80970f74025405f87be00da01dcd6501a5009e1648d65005641440698d650056193c01d9051003e45ec2ed91410c8e009c2db8a02804f02a401386908077414489180d28057359401d809d0156017c015836b06be034c0429149098206ec071809300ea280a01dc05f00560dac1af8d6501a60f742d18cd5010a452426081bb01c600ec0528a31012601d607384cb007a2dfa034c557089a143202fc35f1aca22bc069402b9aca0d7c015836b05620b2c20b841d20f201a43aa805f0bca085404280d280bf28c424d8655099e1792015c05f1aca0dac03a808500fa00aa034cd6506be01a203ac35f01a501a68a880d280bf359406d805f06be0db4330810280bf35941b6805f0b4201a403a9135016501d68bc80751f260b343068d3f08f63e1203ac41d23c501a689a80ce80bf007c02f89cb0d4a17dc03a814509b238e416689291c65017e1b68d650166033c06d807b00be0d7c1b6834702021c943ae80b71151017e1af8d6500f616a402f80a700d1017e452887906da0d1c6b2801f0dde017c4578943028a0f9466482cb1cad029e6b2800b06be0db403d83470202029c05bc77f0dde03f2053c8a90bda219434282db108a0d7c4a183e507ba35941e880d3035e029488980d480f735941b6811080d30f7403d401f898617bc00f80b715ce034a00fc5a30482179403480170bde359400981110252029c26e801e8223037426e809c812709042d181eb1aca01a48b48aad05b2105c8878092821302740928098820b359c3708ce8809b121c236804c81ff03fc06e410381fa0372080c3dd00c503fe55683df012903f61ee807280630234075803081f315dc2d340f78aee173207ac577094500c62c9803081e3166401840ef8b6600c206ac1bf006103262cf80308187167401840c18b3600c2046c4f500610006046800080ef09b403b403b846200ea04bc4c301fd0216556811680eb)) (q (ReplayFast.packedGroup 5 0x1c9c02490070eba0f94357801d001a00b401a800500fe005404d801b0d8e19f43bb401d9656311c033804a8037035406481ec802f138402f401387ae009c0348013008600ea009c06900ca3ec4393917507ca0a2c03488631086004c16d91f90bd64842009c0030092005c1e88b31008d002e00183d70aae0122004c1290039000600880030032014c004800b1fe6015c00080eb011a03c4010854a8003000c000801301f245c4037400b80020024224805d0a9a06bc0418107001616a407583a50099002e00c804f00a600e400f854a8003002402e8001003600c48d1800b22e2051c57b400b80060174022852d0a520024000801b0062468c3aa81471dde002c1458037005d011600180090002006c01891a30032014c7f990fb2192015c72640318006002400287a100261e34044808b043e0004224805d00321534029910d028e011403882d50eaa182c1459157006216a40288607107621542eb806880a3000c03e400181aa000c004805300021f5403586a521aa17dc8ab850e8003021c009805301a245c40009213051603ec38b83c9013d013600180628013004c004800b016a018403d403180a644cc028854a804301740c480208013017401881890a4a14a405188ed00720024010c43f12a200842504009801203c201cc3c7226500de02a804d02e1003635786b50d6e00341c3875906ba00dc03b86a7011e25648c782eb225e039438b8605010a0cdc01c4037805201e2016c3e5006e463c016400d87ba1adc35a83d7005200dc021802c80030004006404f809e0032028c0510019015e516800c80170b0c0064005800a002a02ac05508da121c65740559c9632da010d21b0a5222e2005c00b00b60082017c06d0db200ba010c00d0016024400180550d4a008202ac06701a100be1ee802e806300342c080310551002e02a8056800f002c003400180b20002048c00b0341023e00587f6805300a4000408381060002045c00b012e0002010c021000102260058252810b002c1df407f82a6000203ec00b16b101ee00587de80f3002c28040778922000203ad0cd000101ce00581c880e3002c831406f8016234a034c00b15f101960058ca080c7002c548406192e2000202fc00b1b7101762ec800080b715a400040578e96000202ac72d0001014e39580008097002c6054049801602ea023c00b17c901060058a24807f002c515403d801628a201dc00b180500de0058c12806b002c606403380162eea018c749000100be0058a00805b002c57f402b80162eda013c00b180900960058c168047002c604401f81461494749401d8016015a00cc7fd0001005e06a83d0802b) (q (ReplayFast.packedGroup 2 0x1d4846807507ae0004002801909c200ca002c3d700020064015400187ae001403a8001004a1384011400580060f5c02480051072155c00183d7009201d40b488cd1d42113400384e1008d001e001805f0192001a002c075002600142708078800b0f5c00983dd00160ddc0008043002e020400180731f62) (ReplayFast.packedGroup 1 0x52003c008800100da0f5c000803f00ea00f426f80408003000c00280090001001603a908c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29747 : (runProg 6 (evenMask 217) (s29747,get4 s29747 0) p29747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h84 h90 h93 h100 h102 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29747 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z720 7),Z4771,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1592 93),Z5631,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2548 121),Z7056,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4949 u90 90),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u36 Z1834 36),Z6715,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2735,Z7223,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),Z4111,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1090 30),Z5245,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2140,Z6798,Z2140,Z2140⟩,⟨(R u57 Z2939 57),Z7395,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4442,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5379 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6897,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,(R Z7744 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3627,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,Z4800,Z770,Z770⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5715 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2619,Z7116,Z2619,Z2619⟩⟩,⟨⟨(R Z296 u102 102),Z3880,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z950 84),(R Z5005 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u102 102),Z6734,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2771 u125 125),Z7268,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z446,Z4227,Z446,Z446⟩,⟨(R u7 Z1135 7),Z5288,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2187 u122 122),Z6822,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),(R Z7491 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z591,(R Z4539 u102 102),Z591,Z591⟩,⟨Z1386,(R Z5410 u90 90),Z1386,Z1386⟩,⟨(R u126 Z2386 126),Z6921,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7813,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z800,Z4866,Z800,Z800⟩,⟨(R u65 Z1700 65),Z5779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7148,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),Z3990,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1009 84),Z5048,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1993 7),Z6751,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z7314,Z2852,Z2852⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4271 u90 90) u102 102),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u71 Z1172 71),Z5311,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2236 107),Z6848,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7591 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4623,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1440 84),(R Z5461 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2438 107),Z6979,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z825 1),Z4927,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1808 107),Z5846,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u36 Z2672 36),Z7181,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z336 7),Z4053,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1046,(R Z5206 u90 90),Z1046,Z1046⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6771,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2875,Z7342,Z2875,Z2875⟩⟩,⟨⟨(R u107 Z529 107),Z4319,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1220 84),(R Z5348 u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u36 Z2262 36),Z6878,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7669,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z689,Z4702,Z689,Z689⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5598 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7024,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z733 71),Z4781,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1604,Z5637,Z1604,Z1604⟩,⟨(R u114 Z2592 114),Z7064,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z902 84),Z4956,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1838 36),Z6719,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7234,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4189 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1106,(R Z5261 u102 102),Z1106,Z1106⟩,⟨(R (R Z2159 u46 46) u58 58),Z6804,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7427,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z578,Z4456,Z578,Z578⟩,⟨Z1353,(R Z5392 u90 90),Z1353,Z1353⟩,⟨Z2330,Z6901,Z2330,Z2330⟩,⟨Z3352,(R Z7751 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z779,Z4831,Z779,Z779⟩,⟨Z1659,(R Z5729 u102 102),Z1659,Z1659⟩,⟨Z2630,Z7121,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z304 7),Z3884,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z997 84),(R Z5010 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1925 40),(R Z6738 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7275,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z456,Z4240,Z456,Z456⟩,⟨(R u7 Z1143 7),Z5293,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2220 107),(R Z6829 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3033 57),Z7532,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z595,(R Z4547 u102 102),Z595,Z595⟩,⟨Z1391,(R Z5414 u90 90),Z1391,Z1391⟩,⟨Z2401,Z6930,Z2401,Z2401⟩,⟨Z3412,Z7829,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z804,Z4886,Z804,Z804⟩,⟨Z1712,Z5785,Z1712,Z1712⟩,⟨Z2656,Z7155,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),(R Z4007 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1013 84),Z5053,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2016 71),Z6756,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,(R Z7322 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R Z491 u90 90),(R Z4276 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1184,(R Z5317 u90 90),Z1184,Z1184⟩,⟨(R u107 Z2240 107),Z6857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3117,(R Z7596 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z653,Z4647,Z653,Z653⟩,⟨(R u93 Z1487 93),Z5470,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2444 107),Z6986,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),Z4933,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1822 36),Z5851,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u114 Z2693 114),Z7187,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z340 7),Z4063,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1054 93),Z5215,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2089 57),Z6777,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,Z7351,Z2885,Z2885⟩⟩,⟨⟨Z546,Z4339,Z546,Z546⟩,⟨Z1224,(R (R Z5363 u90 90) u102 102),Z1224,Z1224⟩,⟨(R u107 Z2274 107),Z6884,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7695 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4723,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1560,(R Z5604 u102 102),Z1560,Z1560⟩,⟨(R (R Z2506 u104 104) u128 128),Z7039,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z742 71),(R Z4786 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5646,Z1614,Z1614⟩,⟨(R u114 Z2602 114),Z7080,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z269,Z3860,Z269,Z269⟩,⟨Z917,Z4981,Z917,Z917⟩,⟨Z1885,Z6725,Z1885,Z1885⟩,⟨Z2757,Z7244,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),Z4201,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1121,(R Z5266 u102 102),Z1121,Z1121⟩,⟨Z2171,Z6810,Z2171,Z2171⟩,⟨(R u121 Z2956 121),(R Z7446 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z582,Z4467,Z582,Z582⟩,⟨(R Z1362 u28 28),(R Z5396 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2342 u125 125),Z6910,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,(R Z7766 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R Z4854 u102 102),Z787,Z787⟩,⟨(R u1 Z1675 1),(R Z5744 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2635,(R Z7128 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),(R Z3931 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1001 84),Z5019,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6742,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z7289,Z2826,Z2826⟩⟩,⟨⟨Z462,Z4248,Z462,Z462⟩,⟨(R u7 Z1149 7),Z5297,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2224 107),Z6835,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3048 121),Z7571,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4562,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1426,(R Z5432 u102 102),Z1426,Z1426⟩,⟨(R Z2427 u43 43),Z6940,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z808,Z4895,Z808,Z808⟩,⟨(R u114 Z1758 114),Z5818,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2660,Z7161,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),Z4019,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1017 84),(R Z5195 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2022 71),Z6761,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2862,Z7330,Z2862,Z2862⟩⟩,⟨⟨Z499,(R Z4295 u90 90),Z499,Z499⟩,⟨(R Z1207 u20 20),(R Z5324 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2254,Z6862,Z2254,Z2254⟩,⟨(R Z3121 u122 122),Z7614,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u30 Z664 30),Z4662,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5489,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u40 Z2459 40),(R Z6995 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3471⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3822,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u65 Z854 65),(R Z4937 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1826 36),Z5866,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u84 Z2701 84),Z7202,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4082,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1072,Z5221,Z1072,Z1072⟩,⟨(R u121 Z2117 121),(R Z6783 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2905,Z7370,Z2905,Z2905⟩⟩,⟨⟨Z551,Z4358,Z551,Z551⟩,⟨Z1228,(R (R Z5369 u90 90) u102 102),Z1228,Z1228⟩,⟨Z2281,Z6888,Z2281,Z2281⟩,⟨Z3319,Z7715,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u94 94),Z4734,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1578,Z5612,Z1578,Z1578⟩,⟨(R u57 Z2522 57),(R Z7043 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z749 71),(R Z4794 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R Z5710 u102 102),Z1638,Z1638⟩,⟨(R (R u114 Z2610 114) u122 122),Z7100,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R Z942 u20 20),Z4987,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1909,Z6730,Z1909,Z1909⟩,⟨(R Z2766 u125 125),(R Z7253 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4211 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1127 u94 94),Z5274,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z6816,Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z7461,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z587,(R Z4526 u102 102),Z587,Z587⟩,⟨(R Z1366 u28 28),(R Z5401 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2347 u125 125),Z6916,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,Z7780,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z796,Z4861,Z796,Z796⟩,⟨(R u65 Z1692 65),Z5770,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,(R Z7135 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z315 7),Z3976,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1005 84),Z5034,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6747,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2838,Z7301,Z2838,Z2838⟩⟩,⟨⟨Z477,(R Z4256 u90 90),Z477,Z477⟩,⟨(R u71 Z1165 71),Z5307,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),(R Z6841 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7581,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4579,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1430,Z5439,Z1430,Z1430⟩,⟨(R u107 Z2433 107),Z6965,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z814 1),(R Z4921 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1771 36),Z5836,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2664,Z7174,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),Z4035,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1021 84),(R Z5201 u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6765,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2869,Z7337,Z2869,Z2869⟩⟩,⟨⟨(R Z519 u43 43),(R Z4304 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1213 84),(R Z5342 u90 90),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2258,Z6867,Z2258,Z2258⟩,⟨Z3211,Z7632,Z3211,Z3211⟩⟩,⟨⟨Z682,Z4668,Z682,Z682⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5493,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2481,Z7018,Z2481,Z2481⟩,Z3491⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3827,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z869,(R Z4944 u90 90),Z869,Z869⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5871,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u84 Z2710 84),Z7216,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4091,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6791,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z2926 u128 128),Z7381,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z559,(R Z4427 u102 102),Z559,Z559⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5374 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,⟨Z3325,Z7729,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),Z4746,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1583 93),Z5616,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7050,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z722 7),(R Z4773 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1594 93),Z5634,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2550 121),Z7057,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R Z4950 u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6716,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7225,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4112,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1099 u54 54),Z5246,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2145,Z6799,Z2145,Z2145⟩,⟨(R u57 Z2940 57),Z7404,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z574,Z4443,Z574,Z574⟩,⟨(R u30 Z1305 30),(R Z5380 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6898,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,(R Z7746 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,Z4809,Z771,Z771⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5716 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2620,Z7117,Z2620,Z2620⟩⟩,⟨⟨(R Z297 u102 102),Z3881,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z952 84),(R Z5007 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1921 u102 102),Z6735,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 Z2800 126),Z7270,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z450,Z4235,Z450,Z450⟩,⟨(R u7 Z1137 7),Z5289,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),Z6823,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3022 57),Z7516,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z592,(R Z4542 u102 102),Z592,Z592⟩,⟨Z1388,(R Z5411 u90 90),Z1388,Z1388⟩,⟨(R u126 Z2390 126),Z6925,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z7815,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z801,Z4867,Z801,Z801⟩,⟨(R u65 Z1701 65),Z5780,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7150,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z3998,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),Z5049,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),Z6752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2853,Z7316,Z2853,Z2853⟩⟩,⟨⟨Z488,(R (R Z4272 u90 90) u102 102),Z488,Z488⟩,⟨(R u71 Z1174 71),Z5312,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2237 107),Z6849,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4635,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1443 u90 90),(R Z5463 u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2439 107),Z6980,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z827 1),Z4929,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1814 u100 100),Z5847,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2674 36),Z7182,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4058 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1047 u29 29),(R Z5207 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6772,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z2876,Z7345,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z535 107),(R Z4325 u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1221 84),(R Z5349 u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2269 107),Z6879,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3255,Z7676,Z3255,Z3255⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨(R u30 (R Z1521 u29 29) 30),(R Z5600 u102 102),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R Z2503 u128 128),Z7025,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z736 71),Z4782,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z5643,Z1606,Z1606⟩,⟨(R u114 Z2596 114),Z7071,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4958,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u36 Z1842 36),Z6720,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2745 u61 61),Z7236,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4191 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,(R Z5263 u102 102),Z1108,Z1108⟩,⟨(R Z2160 u58 58),Z6806,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2947 57),Z7437,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z579,Z4459,Z579,Z579⟩,⟨Z1355,(R Z5393 u90 90),Z1355,Z1355⟩,⟨Z2332,Z6904,Z2332,Z2332⟩,⟨Z3353,(R Z7752 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z780,Z4835,Z780,Z780⟩,⟨(R u1 Z1666 1),(R Z5730 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z7122,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z998 84),Z5014,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1928 40),Z6739,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2813 126),Z7276,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z459,Z4243,Z459,Z459⟩,⟨(R u7 Z1145 7),Z5294,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2221 107),Z6831,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3045 121),Z7539,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z596,(R Z4548 u102 102),Z596,Z596⟩,⟨Z1392,(R Z5415 u90 90),Z1392,Z1392⟩,⟨Z2404,Z6931,Z2404,Z2404⟩,⟨Z3413,Z7830,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z805,Z4887,Z805,Z805⟩,⟨(R u36 Z1714 36),Z5786,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2657,Z7156,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z4010,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1014 84),Z5054,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2018 71),Z6757,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,Z7324,Z2858,Z2858⟩⟩,⟨⟨(R Z492 u90 90),(R Z4283 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1197,(R Z5319 u90 90),Z1197,Z1197⟩,⟨(R u107 Z2241 107),Z6859,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7598,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z654,Z4654,Z654,Z654⟩,⟨(R u93 Z1490 93),Z5471,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2446 107),Z6988,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),Z4934,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5852,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u114 Z2694 114),(R Z7192 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4071,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u93 Z1058 93),Z5218,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2093 57),Z6778,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u40 Z2888 40),Z7352,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z547,Z4342,Z547,Z547⟩,⟨(R u84 Z1225 84),(R (R Z5365 u90 90) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2275 107),Z6885,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7698,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4724,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1571,(R Z5605 u102 102),Z1571,Z1571⟩,⟨Z2507,Z7040,Z2507,Z2507⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),(R (R Z4788 u90 90) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u30 Z1620 30),Z5647,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u114 Z2605 114),Z7088,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z935,Z4983,Z935,Z935⟩,⟨Z1893,Z6727,Z1893,Z1893⟩,⟨Z2758,Z7245,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1123 u94 94),(R Z5267 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z6811,Z2173,Z2173⟩,⟨(R u121 Z2957 121),(R Z7449 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z583,(R Z4515 u102 102),Z583,Z583⟩,⟨(R Z1363 u28 28),(R Z5398 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),Z6911,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,(R Z7768 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z788,(R Z4856 u102 102),Z788,Z788⟩,⟨(R u1 Z1677 1),(R Z5746 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2640,(R Z7130 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z310 7),Z3947,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1002 84),Z5031,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1977,Z6744,Z1977,Z1977⟩,⟨Z2827,Z7290,Z2827,Z2827⟩⟩,⟨⟨Z467,Z4251,Z467,Z467⟩,⟨(R u71 Z1158 71),Z5304,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2225 107),Z6837,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3055 121),Z7574,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z621,Z4563,Z621,Z621⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨(R u107 Z2428 107),Z6959,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z809,Z4897,Z809,Z809⟩,⟨(R (R Z1760 u100 100) u102 102),Z5821,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2661,Z7162,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),Z4022,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1018 84),(R (R Z5197 u90 90) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2023 71),Z6762,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2865,Z7331,Z2865,Z2865⟩⟩,⟨⟨Z514,(R Z4298 u90 90),Z514,Z514⟩,⟨(R u84 Z1209 84),(R Z5325 u90 90),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2255,Z6863,Z2255,Z2255⟩,⟨(R (R Z3123 u122 122) u128 128),Z7615,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4663,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5490,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u40 Z2463 40),Z7003,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3472⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),(R Z4939 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1827 36),Z5867,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u114 Z2703 114),Z7208,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z361 71),Z4083,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,(R Z5236 u102 102),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2908,Z7375,Z2908,Z2908⟩⟩,⟨⟨Z553,Z4359,Z553,Z553⟩,⟨Z1232,(R (R Z5370 u90 90) u102 102),Z1232,Z1232⟩,⟨Z2287,Z6889,Z2287,Z2287⟩,⟨Z3321,Z7716,Z3321,Z3321⟩⟩,⟨⟨Z705,(R Z4735 u90 90),Z705,Z705⟩,⟨(R u93 Z1580 93),Z5613,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2525 57),Z7046,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),(R Z4795 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R Z5712 u102 102),Z1640,Z1640⟩,⟨(R (R u114 Z2611 114) u122 122),Z7103,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z943,Z4988,Z943,Z943⟩,⟨Z1911,Z6731,Z1911,Z1911⟩,⟨(R Z2767 u125 125),(R Z7255 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4215,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1128 u94 94),Z5275,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2183 u122 122),Z6817,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7470,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z588,(R Z4527 u102 102),Z588,Z588⟩,⟨Z1372,(R Z5402 u90 90),Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z6918,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z7799,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z797,Z4863,Z797,Z797⟩,⟨(R u65 Z1694 65),Z5771,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z7136 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),Z3982,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1006 84),Z5039,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6748,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2848,Z7307,Z2848,Z2848⟩⟩,⟨⟨Z479,(R Z4263 u90 90),Z479,Z479⟩,⟨(R u71 Z1167 71),Z5308,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2233 107),(R Z6844 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4582,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1437 84),Z5440,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2434 107),Z6967,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3430⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨(R u1 Z817 1),Z4922,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),Z5837,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,Z7175,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z4038,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1023,(R Z5203 u90 90),Z1023,Z1023⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6766,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z2872,Z7339,Z2872,Z2872⟩⟩,⟨⟨Z522,(R Z4307 u90 90),Z522,Z522⟩,⟨(R u84 Z1215 84),(R Z5344 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2259 36),Z6868,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3231,Z7639,Z3231,Z3231⟩⟩,⟨⟨Z683,Z4670,Z683,Z683⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5500,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2484,Z7020,Z2484,Z2484⟩,Z3493⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z881,(R Z4945 u90 90),Z881,Z881⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5872,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2719,(R Z7217 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z366 71),Z4094,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1081 30),Z5242,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2126 121),Z6794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7384,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z561,(R Z4428 u102 102),Z561,Z561⟩,⟨(R u121 Z1276 121),(R Z5375 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6893,Z2313,Z2313⟩,⟨Z3326,(R Z7734 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z4748,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,Z5625,Z1586,Z1586⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7051,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),Z4774,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1595 93),Z5635,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2551 121),Z7060,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4951 u90 90),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6717,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7226,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),Z4115,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1103,(R Z5258 u102 102),Z1103,Z1103⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,⟨(R u57 Z2941 57),(R Z7413 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z575,Z4452,Z575,Z575⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5381 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2321 u61 61),Z6899,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R Z7747 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,(R Z4827 u102 102),Z774,Z774⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5725 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2623,(R Z7118 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R Z298 u102 102),Z3882,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z961,(R Z5008 u102 102),Z961,Z961⟩,⟨(R Z1922 u102 102),Z6736,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7271,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z452,Z4236,Z452,Z452⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2217 107),Z6825,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3029 57),(R Z7524 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z593,(R Z4543 u102 102),Z593,Z593⟩,⟨Z1389,(R Z5412 u90 90),Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6926,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z7827,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z802,Z4879,Z802,Z802⟩,⟨(R u65 Z1703 65),Z5782,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z7152,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),Z3999,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1011 84),Z5050,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1996 7),Z6753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z7320,Z2854,Z2854⟩⟩,⟨⟨(R Z489 u90 90),(R Z4274 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u71 Z1175 71),(R Z5314 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2238 107),Z6852,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z647,Z4639,Z647,Z647⟩,⟨(R u93 Z1484 93),Z5466,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2441,Z6981,Z2441,Z2441⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5848,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u36 Z2683 36),Z7184,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4059 u90 90),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1049 u29 29),Z5209,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u40 Z2054 40),Z6773,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2877,Z7347,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z538 107),(R Z4327 u102 102),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨(R u107 Z2271 107),Z6880,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3257,Z7684,Z3257,Z3257⟩⟩,⟨⟨Z693,Z4711,Z693,Z693⟩,⟨Z1553,(R Z5601 u102 102),Z1553,Z1553⟩,⟨(R (R Z2504 u104 104) u128 128),Z7026,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z739 71),Z4783,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u30 Z1608 30),Z5644,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u114 Z2598 114),(R Z7072 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u114 (R u84 Z906 84) 114),Z4964,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨Z2749,Z7241,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z418 65),(R Z4192 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1112,(R Z5264 u102 102),Z1112,Z1112⟩,⟨(R (R Z2162 u46 46) u58 58),Z6807,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7440,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z580,Z4463,Z580,Z580⟩,⟨Z1358,(R Z5394 u90 90),Z1358,Z1358⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,Z4836,Z783,Z783⟩,⟨(R u1 Z1672 1),(R Z5733 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,Z7124,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z306 7),Z3895,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z999 84),Z5016,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z6740,Z1931,Z1931⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7279,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z460,Z4244,Z460,Z460⟩,⟨(R u7 Z1146 7),Z5295,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2222 107),Z6832,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3046 121),Z7548,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z597,(R Z4551 u102 102),Z597,Z597⟩,⟨Z1393,(R Z5416 u90 90),Z1393,Z1393⟩,⟨(R Z2423 u43 43),Z6934,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z806,Z4888,Z806,Z806⟩,⟨(R u36 Z1723 36),Z5787,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2658,Z7159,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z4012,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1015 84),Z5056,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2019 71),Z6758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2859,Z7326,Z2859,Z2859⟩⟩,⟨⟨Z493,(R Z4286 u90 90),Z493,Z493⟩,⟨(R Z1203 u20 20),(R Z5320 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,Z6860,Z2242,Z2242⟩,⟨(R (R Z3119 u122 122) u128 128),Z7605,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z657,Z4655,Z657,Z657⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5472,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2451,(R Z6993 u28 28),Z2451,Z2451⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5863,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7195,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u7 Z342 7),Z4072,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1064 93),Z5219,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6779,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u40 Z2897 40),(R Z7355 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z548,Z4343,Z548,Z548⟩,⟨(R u84 Z1226 84),(R (R Z5366 u90 90) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2278 107),Z6886,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7705,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4727,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1574 u29 29),(R Z5607 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2518 57),Z7041,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),(R Z4789 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5649,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7091,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z271,Z3862,Z271,Z271⟩,⟨(R Z938 u20 20),Z4984,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z6728,Z1894,Z1894⟩,⟨Z2761,Z7247,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),Z4204,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1124 u94 94),Z5270,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,Z6812,Z2175,Z2175⟩,⟨(R u121 Z2961 121),(R Z7451 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z584,(R Z4523 u102 102),Z584,Z584⟩,⟨(R Z1364 u28 28),(R Z5399 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),Z6913,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨Z794,(R Z4857 u102 102),Z794,Z794⟩,⟨Z1680,(R Z5748 u102 102),Z1680,Z1680⟩,⟨Z2642,(R Z7133 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z312 7),Z3974,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1003 84),Z5032,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6745,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2830,Z7295,Z2830,Z2830⟩⟩,⟨⟨Z470,Z4252,Z470,Z470⟩,⟨(R u71 Z1161 71),Z5305,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2226 107),Z6838,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7577,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z624 u29 29),Z4564,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u84 Z1428 84),Z5435,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2430,(R Z6961 u28 28),Z2430,Z2430⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z810,Z4900,Z810,Z810⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨Z2662,Z7169,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),Z4023,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1019 84),(R Z5198 u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6763,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z2866,Z7332,Z2866,Z2866⟩⟩,⟨⟨(R Z515 u43 43),(R Z4300 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1210,(R Z5326 u90 90),Z1210,Z1210⟩,⟨(R u36 Z2256 36),Z6865,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3207 126),Z7616,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,Z4666,Z679,Z679⟩,⟨(R (R u93 Z1499 93) u125 125),Z5491,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u40 Z2472 40),Z7009,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3488⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3824,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z859,(R (R Z4941 u90 90) u102 102),Z859,Z859⟩,⟨(R u36 Z1828 36),Z5868,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z7209,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u71 Z362 71),Z4084,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6786,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2911,Z7376,Z2911,Z2911⟩⟩,⟨⟨Z555,Z4363,Z555,Z555⟩,⟨Z1235,(R (R Z5371 u90 90) u102 102),Z1235,Z1235⟩,⟨(R Z2294 u100 100),Z6890,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3322,Z7719,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),Z4738,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1581 93),Z5614,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7047,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z754,(R Z4796 u90 90),Z754,Z754⟩,⟨Z1649,(R Z5713 u102 102),Z1649,Z1649⟩,⟨(R (R u114 Z2612 114) u122 122),Z7111,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨(R u84 Z944 84),Z4989,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1914,Z6732,Z1914,Z1914⟩,⟨(R Z2769 u125 125),Z7258,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z436,Z4223,Z436,Z436⟩,⟨Z1129,Z5276,Z1129,Z1129⟩,⟨(R Z2185 u122 122),Z6818,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,Z7471,Z3018,Z3018⟩⟩,⟨⟨Z589,(R Z4533 u102 102),Z589,Z589⟩,⟨Z1373,(R Z5408 u90 90),Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z6919,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,Z4864,Z798,Z798⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,Z7138,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),(R Z3986 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),Z5040,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),Z6749,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2849,Z7308,Z2849,Z2849⟩⟩,⟨⟨Z481,(R Z4264 u90 90),Z481,Z481⟩,⟨(R u71 Z1169 71),Z5309,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2234 107),(R Z6846 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z632,Z4583,Z632,Z632⟩,⟨(R u84 Z1438 84),(R Z5459 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2435,Z6969,Z2435,Z2435⟩,Z3437⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨(R u1 Z819 1),Z4924,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u107 Z1802 107),Z5844,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2666,Z7176,Z2666,Z2666⟩⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,⟨Z1030,(R Z5204 u90 90),Z1030,Z1030⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6767,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2873,Z7340,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z523 107),(R Z4308 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1217,(R Z5345 u90 90),Z1217,Z1217⟩,⟨(R u36 Z2260 36),Z6870,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7645 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z685,Z4671,Z685,Z685⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5503,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2487,Z7021,Z2487,Z2487⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),(R Z4947 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1832 36),Z6713,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2731,Z7220,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z368 71),Z4095,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1082,Z5243,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2929 u104 104) u128 128),Z7387,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z564,Z4431,Z564,Z564⟩,⟨(R u121 Z1277 121),(R Z5377 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6894,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,(R Z7741 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),Z4749,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,Z5628,Z1588,Z1588⟩,⟨(R u121 Z2544 121),Z7052,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z725 7),Z4777,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,Z5636,Z1598,Z1598⟩,⟨(R u114 Z2589 114),Z7061,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u114 Z897 114),Z4953,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6718,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7227,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,(R Z5260 u102 102),Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),Z6802,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z7416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z577,Z4455,Z577,Z577⟩,⟨Z1341,(R Z5390 u90 90),Z1341,Z1341⟩,⟨Z2323,Z6900,Z2323,Z2323⟩,⟨Z3351,(R Z7750 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z777,Z4828,Z777,Z777⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5728 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2626,Z7120,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z302 7),Z3883,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z969,(R Z5009 u102 102),Z969,Z969⟩,⟨Z1923,Z6737,Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z7274,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z453,Z4239,Z453,Z453⟩,⟨(R u7 Z1141 7),Z5291,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2219 107),Z6828,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3031 57),(R Z7527 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z594,(R Z4546 u102 102),Z594,Z594⟩,⟨Z1390,(R Z5413 u90 90),Z1390,Z1390⟩,⟨(R Z2396 u102 102),Z6928,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3390,Z7828,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z803,Z4884,Z803,Z803⟩,⟨(R u65 Z1704 65),Z5783,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z7154,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4006 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1012 84),Z5052,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1997 7),(R Z6754 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2856,Z7321,Z2856,Z2856⟩⟩,⟨⟨(R Z490 u90 90),(R Z4275 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1182,(R (R Z5316 u90 90) u102 102),Z1182,Z1182⟩,⟨(R u107 Z2239 107),Z6856,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7595 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4643,Z652,Z652⟩,⟨(R u93 Z1485 93),Z5468,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2443,Z6985,Z2443,Z2443⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1820 36),Z5850,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2688 u20 20) u50 50),Z7186,(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4060 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1051 93),(R Z5211 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2083,Z6775,Z2083,Z2083⟩,⟨Z2878,Z7349,Z2878,Z2878⟩⟩,⟨⟨Z540,Z4337,Z540,Z540⟩,⟨Z1223,(R Z5351 u90 90),Z1223,Z1223⟩,⟨(R u107 Z2272 107),Z6881,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7690 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z696,Z4715,Z696,Z696⟩,⟨Z1559,(R Z5603 u102 102),Z1559,Z1559⟩,⟨(R (R Z2505 u104 104) u128 128),Z7037,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),(R Z4784 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u30 Z1609 30),Z5645,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u114 Z2599 114),Z7075,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R u114 Z909 114),(R Z4980 u102 102),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1879,Z6724,Z1879,Z1879⟩,⟨Z2755,Z7242,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z421 65),Z4195,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1118,(R Z5265 u102 102),Z1118,Z1118⟩,⟨Z2166,(R Z6808 u28 28),Z2166,Z2166⟩,⟨(R u121 Z2955 121),(R Z7445 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z581,Z4464,Z581,Z581⟩,⟨Z1361,(R Z5395 u90 90),Z1361,Z1361⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,⟨Z3357,(R Z7764 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,(R Z4849 u102 102),Z785,Z785⟩,⟨(R u1 Z1674 1),(R Z5736 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,Z7125,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z308 7),Z3915,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1000 84),Z5018,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u40 Z1937 40),Z6741,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2825,Z7281,Z2825,Z2825⟩⟩,⟨⟨Z461,Z4247,Z461,Z461⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2223 107),Z6833,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z599,Z4561,Z599,Z599⟩,⟨(R u84 Z1425 84),(R Z5417 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2426 u43 43),Z6939,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z807,Z4894,Z807,Z807⟩,⟨(R u114 Z1746 114),Z5788,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2659,Z7160,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z4018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1016 84),(R Z5193 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2021 71),Z6760,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2860,Z7328,Z2860,Z2860⟩⟩,⟨⟨Z496,(R Z4288 u90 90),Z496,Z496⟩,⟨(R Z1205 u20 20),(R Z5323 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2253 36),Z6861,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7612,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z663,Z4659,Z663,Z663⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5485,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2454,(R Z6994 u28 28),Z2454,Z2454⟩,Z3470⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨(R u65 Z851 65),Z4936,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5864,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2697,Z7200,Z2697,Z2697⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4079 u102 102),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u93 Z1067 93),Z5220,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2115 121),Z6782,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7358 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z550,Z4355,Z550,Z550⟩,⟨(R u84 Z1227 84),(R (R Z5368 u90 90) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2280,Z6887,Z2280,Z2280⟩,⟨Z3317,Z7714,Z3317,Z3317⟩⟩,⟨⟨(R Z703 u94 94),Z4731,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1577 u29 29),Z5610,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2521 57),Z7042,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),(R Z4792 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z5651,Z1637,Z1637⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7097 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z272,Z3863,Z272,Z272⟩,⟨(R Z940 u20 20),Z4986,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z6729,Z1897,Z1897⟩,⟨Z2764,(R Z7250 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),(R Z4210 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1126 u94 94),Z5273,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z6814,Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z7454,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z585,(R Z4525 u102 102),Z585,Z585⟩,⟨(R Z1365 u28 28),(R Z5400 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),Z6915,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,Z7778,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,(R Z4858 u102 102),Z795,Z795⟩,⟨(R u65 Z1689 65),(R Z5750 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R Z7134 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z314 7),Z3975,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1004 84),Z5033,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6746,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2836,Z7300,Z2836,Z2836⟩⟩,⟨⟨Z473,(R Z4255 u90 90),Z473,Z473⟩,⟨(R u71 Z1163 71),Z5306,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2228 107),(R Z6840 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3057 121),(R Z7578 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4575,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1429 84),Z5436,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2432 107),Z6964,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z811,Z4903,Z811,Z811⟩,⟨(R u36 Z1768 36),Z5835,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2663,Z7172,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),Z4030,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1020 84),(R Z5200 u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6764,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2868,Z7335,Z2868,Z2868⟩⟩,⟨⟨(R Z518 u43 43),(R Z4303 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1212,(R (R Z5341 u90 90) u102 102),Z1212,Z1212⟩,⟨(R u36 Z2257 36),Z6866,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7619,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z680,Z4667,Z680,Z680⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5492,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7016,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3825,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z864,(R Z4942 u90 90),Z864,Z864⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5869,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7211,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u71 Z363 71),Z4089,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1078 30),Z5239,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6789,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2925 u104 104) u128 128),Z7379,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z557,Z4367,Z557,Z557⟩,⟨(R u57 Z1239 57),(R (R Z5372 u90 90) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,(R Z6891 u28 28),Z2295,Z2295⟩,⟨Z3323,Z7722,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),Z4741,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1582 93),Z5615,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7049,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z4797 u90 90),Z758,Z758⟩,⟨(R Z1653 u94 94),(R Z5714 u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2613,Z7114,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z945 84),Z4990,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u102 102),Z6733,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2770 u125 125),Z7265,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z440,Z4226,Z440,Z440⟩,⟨(R u7 Z1132 7),Z5285,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2186 u122 122),Z6821,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3019 57),Z7472,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z590,(R Z4535 u102 102),Z590,Z590⟩,⟨Z1375,(R Z5409 u90 90),Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z6920,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,Z4865,Z799,Z799⟩,⟨(R u65 Z1698 65),Z5773,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z7145,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z318 71),(R Z3988 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1008 84),Z5047,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z7309,Z2850,Z2850⟩⟩,⟨⟨Z484,(R (R Z4270 u90 90) u102 102),Z484,Z484⟩,⟨(R u71 Z1171 71),Z5310,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2235 107),(R Z6847 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u93 Z635 93),Z4587,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1439,(R Z5460 u102 102),Z1439,Z1439⟩,⟨Z2437,Z6976,Z2437,Z2437⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),(R Z4926 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),Z5845,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2671,Z7177,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z4043,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1044 u29 29),(R Z5205 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u40 Z2044 40),Z6768,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2874,Z7341,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z526 107),(R Z4311 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1219 84),(R Z5347 u90 90),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2261,Z6872,Z2261,Z2261⟩,⟨(R (R Z3233 u61 61) u64 64),Z7660,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z687,Z4696,Z687,Z687⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5507,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2493,Z7023,Z2493,Z2493⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4948 u90 90),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1833 36),Z6714,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2732,Z7221,Z2732,Z2732⟩⟩,⟨⟨Z387,Z4103,Z387,Z387⟩,⟨Z1088,Z5244,Z1088,Z1088⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,⟨(R (R Z2930 u104 104) u128 128),Z7394,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),Z4439,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5378 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6895,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,(R Z7742 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R Z4768 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,Z5629,Z1589,Z1589⟩,⟨(R u121 Z2547 121),Z7054,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29747 ok29747)
