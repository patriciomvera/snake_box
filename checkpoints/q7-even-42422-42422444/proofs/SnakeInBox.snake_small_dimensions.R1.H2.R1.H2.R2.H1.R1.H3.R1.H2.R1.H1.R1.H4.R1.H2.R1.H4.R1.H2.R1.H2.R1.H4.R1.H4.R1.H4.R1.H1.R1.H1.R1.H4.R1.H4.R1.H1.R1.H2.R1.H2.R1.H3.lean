import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s33847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 6715425585324827770924) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369674949) (lf 1117015860944126048) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803301) (lf 1103509464806129726) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1253513) (lf 810742494416699403) (lf 1253513) (lf 1253513)) (node (lf 127555698196616) (lf 9372062976718496792620) (lf 127555698196616) (lf 127555698196616)) (node (lf 8117504253868195217548) (lf 1130496974353940492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587536) (lf 7453223273088327909388) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570256915) (lf 1116994970222805003) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 8265060179407863906358) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 1130534358420930582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 7674755355251759988778) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 1144050653854679160) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 9150566957436944203852) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214430625952) (lf 1130511269750145062) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178785))) (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8855256905078282829868) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 9372063008604333998182) (lf 13356277897) (lf 13356277897)) (node (lf 13355938164155175485482) (lf 1130517868967493702) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552835717) (lf 1116987274648551468) (lf 112711552835717) (lf 112711552835717)) (node (lf 102266259734699) (lf 837768493851426868) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448523) (lf 1103512759985618956) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 7453376395475658784780) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 1117009264881107028) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 9150593966940080570422) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120868889) (lf 1130534358689366042) (lf 8120868889) (lf 8120868889)) (node (lf 17249067257) (lf 1044946171204452426) (lf 17249067257) (lf 17249067257))) (node (node (lf 14832378011) (lf 8412526029114077249560) (lf 14832378011) (lf 14832378011)) (node (lf 11732696719070832476190) (lf 8412724220483030745172) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1603338648727339044) (lf 1130511270018580522) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 8855355984270085161004) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 1103473177297993736) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 1130531063778312272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 1035926879402246196) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 8265123228703135580212) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 1103490770289606676) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 1044936278686892054) (lf 8121147495) (lf 8121147495))) (node (node (lf 6715326495144419672198) (lf 123152416636939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 8265096210403906191418) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 137999447474208) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 4228128799) (lf 7822338305145354944536) (lf 4228128799) (lf 4228128799)) (node (lf 17248542881) (lf 1144030862041235540) (lf 17248542881) (lf 17248542881)) (node (lf 65428391780391) (lf 134703462531120) (lf 65428391780391) (lf 65428391780391)) (lf 3244351))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 8412724198492798189612) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 1103496267042521096) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 8559964864919107715080) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1116992771199516683) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 9371972909123995729972) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 882795693226885156) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 126452897759334) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 1026922976736215098) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451407) (lf 1103492970386636836) (lf 69825364451407) (lf 69825364451407)) (lf 3162383)) (node (node (lf 1297054836638023696) (lf 1008889886529028120) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15235375299) (lf 9371981937213971415130) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 134703731900490) (lf 66527500755045) (lf 66527500755045)) (lf 3293515)))) (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8264952087519248678956) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1035953265735155812) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 1130514570298343492) (lf 16712016101) (lf 16712016101))) (node (node (lf 614411) (lf 918828887084204043) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 8043600170231632674868) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898083468) (lf 138001058463756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 828755799320117260) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 112157300195339) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 9150539923744552026166) (lf 12148170915) (lf 12148170915)) (node (lf 778263) (lf 1130496975293464602) (lf 778263) (lf 778263)) (node (lf 2089087) (lf 127555697705008) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501148682) (lf 7527046284777389129752) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1126004372998013082) (lf 9150593979034708475980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181492323) (lf 1130517866820010022) (lf 7181492323) (lf 7181492323)) (lf 3227941))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 8043618180232095678508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638077637) (lf 9372063014101892137072) (lf 15638077637) (lf 15638077637)) (node (lf 15906676941) (lf 1130531063107223622) (lf 15906676941) (lf 15906676941))) (node (node (lf 139271) (lf 819754091852234763) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 7822338320538517733428) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1103469879568367636) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 5903633724897170210836) (lf 2056403) (lf 2056403))) (node (node (lf 12147957909) (lf 1035947767908483083) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296204436) (lf 1035927976967716918) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909840411) (lf 1130496975696117792) (lf 52232909840411) (lf 52232909840411)) (lf 17249018097)) (node (node (lf 10805747853) (lf 9150395792063801491480) (lf 10805747853) (lf 10805747853)) (node (lf 12819325087) (lf 9150593983432754987092) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 1130517867088445482) (lf 128108474179749) (lf 128108474179749)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 8412670155297269645356) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 134699301601288) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 138004279394398) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695879) (lf 1080962874132037643) (lf 1695879) (lf 1695879)) (node (lf 129753983254668) (lf 9150566944242804670516) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174948557) (lf 1130517865612050452) (lf 16174948557) (lf 16174948557)) (node (lf 1040503) (lf 909809594409762838) (lf 1040503) (lf 1040503))) (node (node (lf 819742003734659206) (lf 1117015860944044043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 8412697184591615311930) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1103473179177041956) (lf 15101305045) (lf 15101305045)) (lf 3482023)) (node (node (lf 6375596059) (lf 8265096191712208519192) (lf 6375596059) (lf 6375596059)) (node (lf 17181425824) (lf 8412724223781565628506) (lf 17181425824) (lf 17181425824)) (node (lf 131407277777095) (lf 134704133701680) (lf 131407277777095) (lf 131407277777095)) (lf 3547567))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 9150593961442522431532) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920104516) (lf 1103509461182251016) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454063665) (lf 101164197330952) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940489) (lf 981886982408585274) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 9371981916323250487348) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 138001058545686) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 855785095410728998) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954912905) (lf 1117019159478976523) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515673) (lf 8855473085556978401338) (lf 1515673) (lf 1515673)) (node (lf 105785658228184424664121374) (lf 134701181026340) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293455)) (node (node (lf 1319071) (lf 8486529178191163850776) (lf 1319071) (lf 1319071)) (node (lf 11953868503918561476612) (lf 9150666044325327929434) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621357445551800420) (lf 16443179102) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 9150395803058917769260) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1144039658134257764) (lf 1630279) (lf 1630279)) (node (lf 1974505) (lf 138001863393348) (lf 1974505) (lf 1974505))) (node (node (lf 9887797105876965343236) (lf 981879282806915083) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90068884478223274941366282) (lf 9150404814656219037748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130512367516958732) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 8781415867995595816972) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1144026463994478603) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8486484158687564480566) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 1130507970409906202) (lf 794709) (lf 794709)) (node (lf 1720444884563509310) (lf 1071961177267748926) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12550627475) (lf 8855211858086892765208) (lf 12550627475) (lf 12550627475)) (node (lf 434221) (lf 9150621000632472748108) (lf 434221) (lf 434221)) (node (lf 15369789603) (lf 1130531060959739942) (lf 15369789603) (lf 15369789603)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 837764095804915756) (lf 99517413499043) (lf 99517413499043)) (node (lf 127557309087940) (lf 1130484879457419272) (lf 127557309087940) (lf 127557309087940)) (node (lf 1957999) (lf 1130517869235929162) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 954862086109429812) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 8043735278220454035508) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130494775867523092) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 828747003898052630) (lf 1728691) (lf 1728691))) (node (node (lf 12147925125) (lf 1117012563415990362) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 1080963973644107830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 1103489671583268896) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 2105585)) (node (node (lf 87971266199692) (lf 8043618169236979400728) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325175) (lf 9150611997831264501844) (lf 17114325175) (lf 17114325175)) (node (lf 9003056068993060733092) (lf 1103512761998884906) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 9150539918246993887276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1103486371437723656) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735759) (lf 1130534363923857512) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354318982) (lf 1144013269854748683) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 1008905279691817012) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 1130531059751780372) (lf 132505178579089) (lf 132505178579089)) (node (lf 974903) (lf 101165405290522) (lf 974903) (lf 974903))) (node (node (lf 1677910037) (lf 1035953265466703883) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 9150566947541339553850) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810645) (lf 134701180649508) (lf 1810645) (lf 1810645)) (lf 3260681)) (node (node (lf 10805829787) (lf 8855392002071987912728) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 134705744511024) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661))) (node (node (node (lf 1122313) (lf 810731499300257803) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 8855473077860397006892) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082885) (lf 1130484879725854732) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107241) (lf 7674755336560062316552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940553) (lf 1026922978682372154) (lf 14026940553) (lf 14026940553)) (node (lf 1369121227842879504) (lf 9150666023434607001652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1103490770423824406) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 936849888703545382) (lf 2056411) (lf 2056411))) (node (node (lf 6789122479188201341064) (lf 136348502524010) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 1116994970223198266) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 1103512761596231716) (lf 53332689952801) (lf 53332689952801)) (lf 3227925)) (node (node (lf 15100813471) (lf 1035911484293300248) (lf 15100813471) (lf 15100813471)) (node (lf 14295802051) (lf 8855464099248444571744) (lf 14295802051) (lf 14295802051)) (node (lf 136904835916005) (lf 134706147819630) (lf 136904835916005) (lf 136904835916005)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8043600165833586163756) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1117019159479009382) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545429098570) (lf 1130534361507938372) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11611021453) (lf 1026915279751708683) (lf 11611021453) (lf 11611021453)) (node (lf 102815948431523) (lf 8043618184630142189620) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1130517865075179532) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 101164465766412) (lf 2007267) (lf 2007267))) (node (node (lf 10182836929063844724740) (lf 1026937269984591883) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187621) (lf 9371927874227233570870) (lf 3557187621) (lf 3557187621)) (node (lf 794649) (lf 1130517866014703642) (lf 794649) (lf 794649)) (node (lf 9445881521099734106302) (lf 108863999950918) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073868947) (lf 7527082313574408159256) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705567) (lf 8412697198885266473044) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 138000118186026) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 7822338316140471222316) (lf 11611185285) (lf 11611185285)) (node (lf 127557309087880) (lf 1103469878763061256) (lf 127557309087880) (lf 127557309087880)) (node (lf 69826572574799) (lf 1103512764146368586) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647215) (lf 1008905281637974068) (lf 647215) (lf 647215)) (node (lf 3020201997) (lf 954862084163272756) (lf 3020201997) (lf 3020201997)) (node (lf 12396716473473078771728) (lf 134702523645972) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007253) (lf 7305658333195195957270) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 1026943867054456843) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9372062982216054931510) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241098) (lf 1130514567882424352) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195139)) (node (node (lf 120957017686156) (lf 837753100688637976) (lf 120957017686156) (lf 120957017686156)) (node (lf 140200551866527) (lf 9150621005030519259220) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029942616135) (lf 134702925594672) (lf 61029942616135) (lf 61029942616135)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 981879283881033772) (lf 12282355879) (lf 12282355879)) (node (lf 119860593524939) (lf 1103490769484300296) (lf 119860593524939) (lf 119860593524939)) (node (lf 1080995317645164718) (lf 5903624711100845686792) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8486529193584326639668) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 1103472078725873686) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114783975) (lf 909815091967901728) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619751945) (lf 1080989262411497483) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 1008908578226700346) (lf 12416639129) (lf 12416639129)) (node (lf 8523620447) (lf 1130507971080994852) (lf 8523620447) (lf 8523620447)) (lf 3195149)) (node (node (lf 12819095707) (lf 9150566928849641881624) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9371972930014716657754) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266164902) (lf 138001461477438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511))) (node (node (node (lf 1188963496369373188) (lf 83571944275992) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101166211170440) (lf 1116987273641803820) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 1103472078054785036) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 7453178237092054122508) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 102263641948218) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660497424) (lf 8264979114614571089974) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 117112149942421) (lf 134700241502230) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 909820588183650346) (lf 2056413) (lf 2056413))) (node (node (lf 828750302635278472) (lf 1117024657037197319) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638576050203) (lf 9372062984415078187066) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709823778976) (lf 137999849750566) (lf 123709823778976) (lf 123709823778976)) (lf 3293463)) (node (node (lf 1319057) (lf 1143997876692402200) (lf 1319057) (lf 1319057)) (node (lf 125908377182403) (lf 8855473106447699329120) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175145191) (lf 1130514569895690302) (lf 16175145191) (lf 16175145191)) (lf 3490133))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 15100813465) (lf 7527082324569524437036) (lf 15100813465) (lf 15100813465)) (node (lf 14295801989) (lf 1144037459111002208) (lf 14295801989) (lf 14295801989)) (node (lf 16175145189) (lf 1130531062570352702) (lf 16175145189) (lf 16175145189))) (node (node (lf 106507) (lf 819749693805658123) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 6863008549512073887796) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 134699570036748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153054011731837136) (lf 8560027917512914272268) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10134659219) (lf 1144016568389681163) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653250196) (lf 1130491477735243802) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007261) (lf 909820589526040618) (lf 2007261) (lf 2007261))) (node (node (lf 50031738707987) (lf 1144050653250650123) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 9371927886321861476428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 1103490771497566246) (lf 1859683) (lf 1859683)) (lf 3244321))) (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 9150404810258172526636) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077639) (lf 1117024657037197418) (lf 15638077639) (lf 15638077639)) (node (lf 16175177957) (lf 134703462727750) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758734477) (lf 1116987273641295883) (lf 13758734477) (lf 13758734477)) (node (lf 102266125508770) (lf 8855274923874838855732) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027448519) (lf 1130534357749841932) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 909804096851623948) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 1117009263874179083) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319140) (lf 9371954895824997842998) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120967193) (lf 1103472079396962336) (lf 8120967193) (lf 8120967193)) (node (lf 17249067249) (lf 1071967769371328586) (lf 17249067249) (lf 17249067249))) (node (node (lf 10403094669) (lf 8486313005409049673752) (lf 10403094669) (lf 10403094669)) (node (lf 11732696719070564040734) (lf 8486511196778003169364) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1603336999258325028) (lf 1130512369530224682) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506477))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 9150503889449974857772) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 1103512764549021776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 1035926877187244043) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 8412697181293080428596) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948559) (lf 1130512368053829652) (lf 16174948559) (lf 16174948559)) (node (lf 991351) (lf 1071957876451164182) (lf 991351) (lf 991351))) (node (node (lf 711652314142883974) (lf 1080987064931844192) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653869361651925158) (lf 954865382698156090) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 1103509462792863776) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 6375612447) (lf 8265060162915189489688) (lf 6375612447) (lf 6375612447)) (node (lf 12752191648) (lf 9150666041026793046100) (lf 12752191648) (lf 12752191648)) (node (lf 61029808136231) (lf 138001997414448) (lf 61029808136231) (lf 61029808136231)) (lf 3277119))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 8486511174787770613804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 1130517864806744072) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 828750301493461000) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 1144014369366392843) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1035926877456089140) (lf 12819226795) (lf 12819226795)) (node (lf 745555) (lf 134700241125398) (lf 745555) (lf 745555)) (node (lf 206716307161192) (lf 8781695104366632828964) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84122774184073) (lf 126450951569419) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 9150611983537613340730) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 1130514568150859812) (lf 69825364451359) (lf 69825364451359)) (lf 3211535)) (node (node (lf 10625756950164884619280) (lf 8855446045267516456984) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 1080983764853407834) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 138002266783818) (lf 66528037642343) (lf 66528037642343)) (lf 3375437)))) (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 8412526040109193527340) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8855473108646722584676) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908965) (lf 1103496271069052996) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 954857688062918700) (lf 1155085) (lf 1155085)) (node (lf 32438747488291) (lf 8264961099116549947444) (lf 32438747488291) (lf 32438747488291)) (node (lf 1695823) (lf 1130507969470382092) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7305676342096147333132) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1080976068271767563) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 9371900852629469298742) (lf 12148170899) (lf 12148170899)) (node (lf 581655) (lf 137999044444186) (lf 581655) (lf 581655)) (node (lf 69826438225983) (lf 130854232637488) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 7822194189957278826520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126002723126591642) (lf 9371954907919625748556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181459491) (lf 134701315244070) (lf 7181459491) (lf 7181459491)) (lf 3162407))) (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 8264979109117012951084) (lf 11611185315) (lf 11611185315)) (node (lf 14027366537) (lf 1103458883646619656) (lf 14027366537) (lf 14027366537)) (node (lf 15906676909) (lf 1103512763877933126) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 837768490630152203) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 8265060178308352278580) (lf 3288703019) (lf 3288703019)) (node (lf 16040714439) (lf 1130491477332590612) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 828753600833699860) (lf 2056371) (lf 2056371))) (node (node (lf 14295441557) (lf 119853881704455) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 8855473083357955145782) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 134700912214048) (lf 50033349713947) (lf 50033349713947)) (lf 17249018081)) (node (node (lf 14832378005) (lf 9371756720948718764056) (lf 14832378005) (lf 14832378005)) (node (lf 17114325179) (lf 9371954912317672259668) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 138000118562858) (lf 130307497435301) (lf 130307497435301)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 8486457131592242069548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 137997836484616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735783) (lf 134706147213406) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433759) (lf 1116991672695062580) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 9371927873127721943092) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 134700107284500) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 828753601236353050) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 1144037459715145824) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8486484160886587736122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1130494776941264932) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 4228112407) (lf 8412670144302153367576) (lf 4228112407) (lf 4228112407)) (node (lf 17181376672) (lf 8486511200076538052698) (lf 17181376672) (lf 17181376672)) (node (lf 131407277777063) (lf 138002668585008) (lf 131407277777063) (lf 131407277777063)) (lf 3195205))) (node (node (node (lf 1237127) (lf 126452897726475) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 9371954890327439704108) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104460) (lf 1130531058946473992) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792662138960) (lf 1044936277747367944) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805715085) (lf 981886979388424203) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1080962874132480052) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1130507970141470742) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933496) (lf 882806693175001126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715631349909) (lf 1144040757645852683) (lf 101715631349909) (lf 101715631349909)) (node (lf 2039993) (lf 9150620990736868098106) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 137999715909668) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 15100813471) (lf 1026904285038542872) (lf 15100813471) (lf 15100813471)) (node (lf 11953940561512599404548) (lf 9372026973210245202010) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361843598311524) (lf 16845832286) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178833)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 9371756731943835041836) (lf 11476967587) (lf 11476967587)) (node (lf 6912794691) (lf 9150666049822886068324) (lf 6912794691) (lf 6912794691)) (node (lf 2040041) (lf 1103509465208782916) (lf 2040041) (lf 2040041))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791239) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 9371765743541136310324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1103492968776024076) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 909804095509233676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 1008922871206674439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 981884781439172662) (lf 12550824099) (lf 12550824099)) (node (lf 991317) (lf 1130511268944838682) (lf 991317) (lf 991317)) (node (lf 1720444884026638398) (lf 1044942878038360132) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698111123) (lf 9150359763266782461976) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (lf 3309863))) (node (node (node (lf 873787397950718084) (lf 3539307) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 8855274919476792344620) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362498449544) (lf 1103464381204840456) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129856929895) (lf 138002266046538) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253959) (lf 954862082686615563) (lf 253959) (lf 253959)) (node (lf 3020251149) (lf 8265096207105371308084) (lf 3020251149) (lf 3020251149)) (node (lf 12396644407632502292496) (lf 1130496974890811412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 828750302432985110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295408773) (lf 1117012562409111563) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 1116992771199942710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 1103490771094913056) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2105569)) (node (node (lf 120957017735316) (lf 8264979098121896673304) (lf 120957017735316) (lf 120957017735316)) (node (lf 17114325167) (lf 9371972926716181774420) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 1130534359763107882) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 9371900847131911159852) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 1130507969201946632) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735727) (lf 6272523563778688778248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 837769590141796363) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 8855446060660679245876) (lf 7449485359) (lf 7449485359)) (node (lf 16175079633) (lf 1130534358286712852) (lf 16175079633) (lf 16175079633)) (node (lf 17114800375) (lf 828753601639006240) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768329) (lf 125353386131556) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515703) (lf 9371927876426256826426) (lf 1515703) (lf 1515703)) (node (lf 1810637) (lf 137999715532836) (lf 1810637) (lf 1810637)) (lf 3293449)) (node (node (lf 10805829783) (lf 9150539907251877609496) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 9371954915616207143002) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 138004279394352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439))) (node (node (node (lf 9739988966106397196292) (lf 837753097467133959) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 9150620983040286703660) (lf 15637880997) (lf 15637880997)) (node (lf 121510062301387) (lf 1130485979237498892) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192107217) (lf 5682272791614206427148) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14027071633) (lf 1026922976333217803) (lf 14027071633) (lf 14027071633)) (node (lf 1369155862660497452) (lf 9372062981116543303732) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5704933397) (lf 1130512368188047382) (lf 5704933397) (lf 5704933397)) (node (lf 2056379) (lf 101166210596902) (lf 2056379) (lf 2056379))) (node (node (lf 720660063086346376) (lf 136347495776267) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341803) (lf 1144016568390074426) (lf 4228341803) (lf 4228341803)) (node (lf 6510223393) (lf 1130534359360454692) (lf 6510223393) (lf 6510223393)) (lf 3162391)) (node (node (lf 10805780625) (lf 8855473066865280729112) (lf 10805780625) (lf 10805780625)) (node (lf 15369543875) (lf 9150612004428334268512) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 138004682702958) (lf 15638257893) (lf 15638257893)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8264961094718503436332) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1144040757645885542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 1103492972668338246) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13758505101) (lf 1035922479140667403) (lf 13758505101) (lf 13758505101)) (node (lf 102816082649251) (lf 8264979113515059462196) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 137998105296908) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1044936278015803404) (lf 2007251) (lf 2007251))) (node (node (lf 10182981044251920580612) (lf 1035944469373550603) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3557072917) (lf 8486511180285328752694) (lf 3557072917) (lf 3557072917)) (node (lf 991257) (lf 137999044821018) (lf 991257) (lf 991257)) (node (lf 1153061709118619838) (lf 1071971072872398928) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 981886983952621714) (lf 7822230218754297856024) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823216672815) (lf 8855419056655101018196) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139264549) (lf 134702523826218) (lf 57731139264549) (lf 57731139264549)) (lf 3260715))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 8043699245025388494892) (lf 15369347237) (lf 15369347237)) (node (lf 127557309071496) (lf 1130491476527284232) (lf 127557309071496) (lf 127557309071496)) (node (lf 69826438324327) (lf 1130534361910591562) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 1008905279020367883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 8855392017465150701620) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448525) (lf 138001058529300) (lf 14027448525) (lf 14027448525)) (node (lf 2007221) (lf 891813891356016662) (lf 2007221) (lf 2007221))) (node (node (lf 3691192343) (lf 1035951068658057312) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 8043699252721969889338) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020867820241050) (lf 1103496268653133856) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3219847)) (node (node (lf 1302559) (lf 8855274908481676066840) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 9371981933915436531796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029942616103) (lf 138001460478000) (lf 61029942616103) (lf 61029942616103)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 8855419034664868462636) (lf 15503581351) (lf 15503581351)) (node (lf 119860459299010) (lf 1130512367248523272) (lf 119860459299010) (lf 119860459299010)) (node (lf 1144046262788145326) (lf 5903633718300100444168) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5435957261) (lf 100064618692662) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1026919678201331764) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 1130493676490096662) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114783927) (lf 828753601907441700) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797333) (lf 1117018060974129252) (lf 2214797333) (lf 2214797333)) (node (lf 16711622839) (lf 8855446063959214129210) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701903) (lf 1103489671851704356) (lf 69825498701903) (lf 69825498701903)) (lf 3244301)) (node (node (lf 12819095703) (lf 9371927857734559154200) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1035947768177016922) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 134703329247300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663))) (node (node (node (lf 1188963496839159814) (lf 1116976279532273688) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 127555698213028) (lf 1144008871808679980) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912724033677) (lf 1130493675819008012) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419314385) (lf 693631314737446924) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812111379) (lf 102261695397899) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660481040) (lf 837769593363054646) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1098999269653364932) (lf 137998776385558) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105589) (lf 1044928579018031146) (lf 2105589) (lf 2105589))) (node (node (lf 828750302635262088) (lf 1117024658043895920) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 32439015923739) (lf 8265096220299510841420) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589652128) (lf 134702523793446) (lf 140752589652128) (lf 140752589652128)) (lf 3162395)) (node (node (lf 15100813457) (lf 9150666008041444212760) (lf 15100813457) (lf 15100813457)) (node (lf 14295867589) (lf 9150621011627589025888) (lf 14295867589) (lf 14295867589)) (node (lf 16712016103) (lf 1103496270666399806) (lf 16712016103) (lf 16712016103)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 7822230229749414133804) (lf 15100813457) (lf 15100813457)) (node (lf 15369543813) (lf 9150666047623862812768) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 1130534361105285182) (lf 16175145189) (lf 16175145189))) (node (node (lf 221195) (lf 837764092583575559) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 7527091336166825705524) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132620) (lf 137998104920076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153054011731804368) (lf 828753600296828940) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10403094675) (lf 1026932871938015243) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8486457137089800208438) (lf 12282405043) (lf 12282405043)) (node (lf 680007) (lf 1130493676758532122) (lf 680007) (lf 680007)) (node (lf 1941725) (lf 8781695107665167712298) (lf 1941725) (lf 1941725))) (node (node (lf 10404224882845061103626) (lf 6641602569237720039448) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1126004372998078634) (lf 8486511192379956658252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (lf 3277089))) (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 9371765739143089799212) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027382921) (lf 1144046255204073578) (lf 14027382921) (lf 14027382921)) (node (lf 16175177933) (lf 138001997611078) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891648401540) (lf 1144008871808172039) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266259726498) (lf 9150422829054728552500) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040730831) (lf 1103464382010146836) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 8560199054298754662412) (lf 2023603) (lf 2023603))) (node (node (lf 14295408787) (lf 1008926169741606923) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476296319124) (lf 1026920777712959542) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549304248956256280) (lf 1130493677161185312) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17249067233) (lf 1071971067906211920) (lf 17249067233) (lf 17249067233))) (node (node (lf 14832328853) (lf 810731502924365848) (lf 14832328853) (lf 14832328853)) (node (lf 12819325111) (lf 1008922871877861460) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727093284) (lf 1130514568553513002) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 8043735273822407524396) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 1103475376321282056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 1130534362313244752) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302663) (lf 98965107064884) (lf 1302663) (lf 1302663)) (node (lf 129753983303844) (lf 981883681927544884) (lf 129753983303844) (lf 129753983303844)) (node (lf 132506252353743) (lf 1130514567077117972) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 8781541974282720559126) (lf 8121147447) (lf 8121147447))) (node (node (lf 819738705199775878) (lf 1080987063388209163) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 9150539925943575281722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 1130531060557086752) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 2080595991) (lf 9150503878454858579992) (lf 2080595991) (lf 2080595991)) (node (lf 17181425848) (lf 9372026969911710318676) (lf 17181425848) (lf 17181425848)) (node (lf 108203214782563847118798918) (lf 134703730999344) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309887))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 1008900881645305900) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 134699301978120) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 8560009900915381501960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436088337) (lf 918836583665713163) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8855473082258443518004) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 137998776008726) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284712) (lf 828755801064947750) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715094462613) (lf 1080990361923141643) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 9371972912422530613306) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 1103496268921569316) (lf 8523604047) (lf 8523604047)) (lf 3244303)) (node (node (lf 10625756950164884619280) (lf 9150593950447406153752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1117012562409242714) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 134704134553680) (lf 66528037642341) (lf 66528037642341)) (lf 3391821)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 8486313016404165951532) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 9150621013826612281444) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081641) (lf 1130517868833275972) (lf 16712081641) (lf 16712081641))) (node (node (lf 42334217674757) (lf 954857684640038923) (lf 42334217674757) (lf 42334217674757)) (node (lf 58827831894059) (lf 8486322028001467220020) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1130511268005314572) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 7453250294686092181516) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1117004866834595916) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 8265123229802647207990) (lf 12550856883) (lf 12550856883)) (node (lf 6376022087) (lf 134702523695130) (lf 6376022087) (lf 6376022087)) (node (lf 1720444884563640414) (lf 1044946171204288560) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12550660251) (lf 8264916047727113371672) (lf 12550660251) (lf 12550660251)) (node (lf 483381) (lf 9150611993433217990732) (lf 483381) (lf 483381)) (node (lf 15504023779) (lf 137999850127398) (lf 15504023779) (lf 15504023779)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 8412553061706957799468) (lf 12148056227) (lf 12148056227)) (node (lf 15637979273) (lf 1130480481410842632) (lf 15637979273) (lf 15637979273)) (node (lf 15906480301) (lf 1130534361642156102) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 918833289090400308) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 9150503893848021368884) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416656582) (lf 1103472078591655956) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235077) (lf 119853881704459) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 9150620988537844842550) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 137999447097376) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2105593)) (node (node (lf 14832377997) (lf 7822239225953552613400) (lf 14832377997) (lf 14832377997)) (node (lf 12819292335) (lf 8486529211176512684116) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041039229124) (lf 1103509463463952426) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 954857686116761644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 134702523547656) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058063) (lf 138004682096734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695903) (lf 1116991671687872523) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8412724202890844700724) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 137998642167828) (lf 132506252353741) (lf 132506252353741)) (node (lf 974951) (lf 1044919782925008922) (lf 974951) (lf 974951))) (node (node (lf 18143619768341) (lf 1144037459110920203) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 981886980462428218) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 1103475378200330276) (lf 1843421) (lf 1843421)) (lf 3211529)) (node (node (lf 6375596055) (lf 8486457120597125791768) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1008926170412744794) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 16442441776) (lf 128108608413863) (lf 128108608413863)) (lf 3227973))) (node (node (node (lf 1368199) (lf 774702701744422923) (lf 1368199) (lf 1368199)) (node (lf 15637880999) (lf 9150611975841031946284) (lf 15637880999) (lf 15637880999)) (node (lf 1495237412451287052) (lf 1103512759717183496) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138928) (lf 1071957875511640072) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14026940557) (lf 1008908577555300359) (lf 14026940557) (lf 14026940557)) (node (lf 1071961176664260774) (lf 1116991671688314932) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569875) (lf 1103489670912180246) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410180968632) (lf 891813892429758502) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101715094446217) (lf 131948912394247) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 9371981919621785370682) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 1103509463061299236) (lf 6510338129) (lf 6510338129)) (lf 3178773)) (node (node (lf 10805829785) (lf 8855464059666025971736) (lf 10805829785) (lf 10805829785)) (node (lf 11953940565910645915652) (lf 9372063002007264231514) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 134705745166440) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 6863008545114027376684) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 9372063007504822370404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 1130531062973005892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887797121270329483274) (lf 1008900883591462956) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 90068884532267569981440010) (lf 7527109350565335220276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1130514566540247052) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1044912086343614476) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8855419040162426601526) (lf 12550824083) (lf 12550824083)) (node (lf 696345) (lf 1130512368456482842) (lf 696345) (lf 696345)) (node (lf 140204310388927) (lf 1071964475802632260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698373275) (lf 9371720692151699734552) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 9372062994310682837068) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 9150422824656682041388) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044949476048404616) (lf 1130485978969063432) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 69826572574827) (lf 1103509465611436106) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647175) (lf 981883683873701940) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 8412670159695316156468) (lf 3288703013) (lf 3288703013)) (node (lf 12396716465226540220432) (lf 134700106907668) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040053) (lf 8560009908611962896406) (lf 2040053) (lf 2040053))) (node (node (lf 14295670933) (lf 1144034161180262490) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 1144014369366818870) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 1130512368859136032) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162371)) (node (node (lf 120957017735308) (lf 8412553050711841521688) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114325151) (lf 1035944469642133588) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 16443179056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 8265123224305089069100) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300482) (lf 1103489669972656136) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1144046262788341966) (lf 7453115184498247565320) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1140957193) (lf 918834384642424843) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 9150593965840568942644) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 1130488178931875862) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 7453250305681208459296) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 125351439925259) (lf 2214797335) (lf 2214797335)) (node (lf 12416639129) (lf 8412724206189379584058) (lf 12416639129) (lf 12416639129)) (node (lf 6510338139) (lf 134702523777060) (lf 6510338139) (lf 6510338139)) (lf 3326217)) (node (node (lf 12819112095) (lf 9371900836136794882072) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 8855464095949909688410) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 134706147213360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 1008889888475185176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 9371981911925203976236) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323595) (lf 1130488178260787212) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192074449) (lf 6125012663782550487052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155217544) (lf 1035930177937129530) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11216124826914795126800) (lf 7822257256844736544822) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704818709) (lf 1130514567211335702) (lf 5704818709) (lf 5704818709)) (node (lf 2105595) (lf 1044936279760633894) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 139647037456490) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4228341787) (lf 9150666026733141884986) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401457250336) (lf 1130496976098770982) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227927)) (node (node (lf 1319065) (lf 9150620972045170425880) (lf 1319065) (lf 1319065)) (node (lf 117111747289283) (lf 9371972933313251541088) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257893) (lf 1130511271360757822) (lf 15638257893) (lf 15638257893)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 14027382981) (lf 9150666050922397696102) (lf 14027382981) (lf 14027382981)) (node (lf 1630363545428901930) (lf 1130514570432561222) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11610988677) (lf 94565113888779) (lf 11610988677) (lf 11610988677)) (node (lf 837765199746654370) (lf 8412553066105004310580) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449731143) (lf 1103509461450686476) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1071957875780075532) (lf 2007219) (lf 2007219))) (node (node (lf 10268876947) (lf 116555346771979) (lf 10268876947) (lf 10268876947)) (node (lf 1387137825643986964) (lf 1008906379203444790) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120967253) (lf 1103509462390210586) (lf 8120967253) (lf 8120967253)) (node (lf 1153061709118554302) (lf 127555697705054) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805797013) (lf 8043591147639215128600) (lf 10805797013) (lf 10805797013)) (node (lf 69823216672799) (lf 9150566961834990714964) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731139018789) (lf 138001058709546) (lf 57731139018789) (lf 57731139018789)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 8265060173910305767468) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 138002668699728) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 1026919680147488820) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 9150539922645040398388) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1130507970007253012) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 936849887629803542) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 1035951066443415563) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 9150503897146556252218) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020867820175514) (lf 1130517866417356832) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227907)) (node (node (lf 2214846491) (lf 9150422813661565763608) (lf 2214846491) (lf 2214846491)) (node (lf 12819308705) (lf 1080980466318524500) (lf 12819308705) (lf 12819308705)) (node (lf 57731273252903) (lf 134703328297008) (lf 57731273252903) (lf 57731273252903)) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 9150566939844758159404) (lf 15503646887) (lf 15503646887)) (node (lf 119860593516738) (lf 1103492968507588616) (lf 119860593516738) (lf 119860593516738)) (node (lf 9372026984762097385646) (lf 828744803935240200) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731785) (lf 100062672109579) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 8855464075059188760628) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1103473178237517846) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8560054952304818077732) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893641) (lf 1144039658134208523) (lf 1677893641) (lf 1677893641)) (node (lf 1515701) (lf 9150593969139103825978) (lf 1515701) (lf 1515701)) (node (lf 69825498701855) (lf 1103490771363348516) (lf 69825498701855) (lf 69825498701855)) (lf 3293453)) (node (node (lf 855771900802187414) (lf 8412724187497681911832) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624729795) (lf 8855473103149164445786) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 134703463465030) (lf 1908841) (lf 1908841)) (lf 3195211))) (node (node (node (lf 1122437) (lf 1116976278524854283) (lf 1122437) (lf 1122437)) (node (lf 127554490237064) (lf 9150666019036560490540) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107210014928) (lf 8781343810401557757964) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812127763) (lf 1080966172666970123) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 9150422830154240180278) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 1103509462121775126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105581) (lf 1044936280029069354) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 1117024657037197323) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 8486457149184428113996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1153045214430625952) (lf 138001058676774) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195163)) (node (node (lf 1843361) (lf 9372026936926361485336) (lf 1843361) (lf 1843361)) (node (lf 15369609413) (lf 9371981940512506298464) (lf 15369609413) (lf 15369609413)) (node (lf 16712016103) (lf 1130517868430622782) (lf 16712016103) (lf 16712016103)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 9372063005305799114848) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016101) (lf 1103490773510832196) (lf 16712016101) (lf 16712016101))) (node (node (lf 352267) (lf 837764092583575563) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 7822239241346715402292) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854107422429315212) (lf 134702523580428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011597586640) (lf 7453232280287582666764) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013707411) (lf 1035940071326973963) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 8855392018564662329398) (lf 12550840499) (lf 12550840499)) (node (lf 778311) (lf 1130494776270176282) (lf 778311) (lf 778311)) (node (lf 1153058959936815324) (lf 12348801072) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10404368998033136959498) (lf 6862963498122637312024) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1126004372998078618) (lf 8855446073854818779212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 1130514568285077542) (lf 7181475939) (lf 7181475939)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 7527109346167288709164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15637995657) (lf 1144050653250650218) (lf 15637995657) (lf 15637995657)) (node (lf 16175177901) (lf 1103509465343000646) (lf 16175177901) (lf 16175177901))) (node (node (lf 139275) (lf 1144008871808172043) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 9371783757939645825076) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 8781559983183671934988) (lf 2056419) (lf 2056419))) (node (node (lf 10268876933) (lf 1026940568519524363) (lf 10268876933) (lf 10268876933)) (node (lf 1098977826827436180) (lf 9150611981338590085174) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 1130494776672829472) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1071984262045827166) (lf 2105599) (lf 2105599))) (node (node (lf 14832328845) (lf 8855247886883911794712) (lf 14832328845) (lf 14832328845)) (node (lf 12819325103) (lf 8855446078252865290324) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 1103496269324222506) (lf 125909316706469) (lf 125909316706469)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 8265096202707324796972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1130496974085505032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 134705744511070) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 98963160465419) (lf 1433735) (lf 1433735)) (node (lf 129753983303820) (lf 8855419039062914973748) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101206733) (lf 1103496267847827476) (lf 15101206733) (lf 15101206733)) (node (lf 8523800679) (lf 7674755344256643710998) (lf 8523800679) (lf 8523800679))) (node (node (lf 819742003801809030) (lf 1117015861950873696) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076626847213796245654) (lf 8265123232001670463546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810651) (lf 1130534359092019232) (lf 1810651) (lf 1810651)) (lf 3449251)) (node (node (lf 4228112411) (lf 8043735262827291246616) (lf 4228112411) (lf 4228112411)) (node (lf 140750240546976) (lf 9372062998708729348180) (lf 140750240546976) (lf 140750240546976)) (node (lf 108203214782563847118798886) (lf 138002265882672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 8855446056262632734764) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 137997836861448) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 828753600028393480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 954865381221548043) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 9150620987438333214772) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 134702523662358) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 101166210220070) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349911) (lf 1117019160485757030) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614280857) (lf 1035930175990972474) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523603999) (lf 1130517866685792292) (lf 8523603999) (lf 8523603999)) (lf 3260687)) (node (node (lf 10805829785) (lf 9371954879332323426328) (lf 10805829785) (lf 10805829785)) (node (lf 55531042086981) (lf 1144034160576118874) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 138002669437008) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457357)))) (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 8855247897879028072492) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 1117018059967381604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081641) (lf 134703328510020) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887652990688889487364) (lf 981879282806915079) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 8855256909476329340980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 8560054939110678544396) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1117004865827602443) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8412697182392592056374) (lf 12282388643) (lf 12282388643)) (node (lf 6375923735) (lf 138001058578458) (lf 6375923735) (lf 6375923735)) (node (lf 1720444884563640382) (lf 936853188446388286) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698143899) (lf 8486276976612030644248) (lf 14698143899) (lf 14698143899)) (node (lf 483373) (lf 8855473095452583051340) (lf 483373) (lf 483373)) (node (lf 15369789635) (lf 1103509463195516966) (lf 15369789635) (lf 15369789635)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 8486340038001930223660) (lf 15369281699) (lf 15369281699)) (node (lf 15638077577) (lf 1103463281693196296) (lf 15638077577) (lf 15638077577)) (node (lf 1080994217999302828) (lf 1103496271471706186) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 385035) (lf 918833285130780683) (lf 385035) (lf 385035)) (node (lf 3020251173) (lf 9371864822732938641460) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 909808494898135060) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 1080983764853276683) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 9371981917422762115126) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275482) (lf 1130507970812559392) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 17248952545)) (node (node (lf 14832279693) (lf 9150404799263056248856) (lf 14832279693) (lf 14832279693)) (node (lf 12819292319) (lf 8855464092651374805076) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041039229092) (lf 1130531061228175402) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326257))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 8855392013067104190508) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 138001058430984) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058031) (lf 1103512766159634536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 1144013270459334708) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8486511179185817124916) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 1103509461987557396) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 909828290133966874) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 1035953267681312868) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 8855419042361449857082) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 1130496975964553252) (lf 14832804045) (lf 14832804045)) (lf 3227913)) (node (node (lf 6375858207) (lf 954846691000483864) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8855446081551400173658) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 16845094960) (lf 131407143297191) (lf 131407143297191)) (lf 3260741))) (node (node (node (lf 1630343) (lf 810731499300257799) (lf 1630343) (lf 1630343)) (node (lf 15637733513) (lf 1035922479409578028) (lf 15637733513) (lf 15637733513)) (node (lf 1495239061920055308) (lf 1130534357481406472) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792661942320) (lf 891787499318853640) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715081) (lf 1008908577555300363) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 1144013269855191092) (lf 62125695672337) (lf 62125695672337)) (node (lf 981901281160872082) (lf 1130511268676403222) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089211) (lf 909828290939273254) (lf 2089211) (lf 2089211))) (node (node (lf 101715631349897) (lf 131948912394251) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 1080966172667363386) (lf 16711622809) (lf 16711622809)) (node (lf 6510338081) (lf 1130531060825522212) (lf 6510338081) (lf 6510338081)) (lf 3195157)) (node (node (lf 123705863954585) (lf 9150611964845915668504) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931139) (lf 8486529217773582450784) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404901) (lf 138004280049768) (lf 132506789404901) (lf 132506789404901)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 7527091331768779194412) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1080990361923174502) (lf 15503777987) (lf 15503777987)) (node (lf 58830516477995) (lf 1103512763743715396) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9887797121270128132100) (lf 1008900880973791243) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 102816082665643) (lf 7822257255745224917044) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1103496267310956556) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 909828289194442764) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 1008922871206674443) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9150566945342316298294) (lf 1482805) (lf 1482805)) (node (lf 991329) (lf 1130514567479771162) (lf 991329) (lf 991329)) (node (lf 1153061709118619886) (lf 936857586492899398) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 102815008776339) (lf 6862999526919656341528) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 8265123246295321624660) (lf 69823216705583) (lf 69823216705583)) (node (lf 1035953273856082082) (lf 134701583302698) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 9371783753541599313964) (lf 12148121765) (lf 12148121765)) (node (lf 127556637982856) (lf 1130488177992351752) (lf 127556637982856) (lf 127556637982856)) (node (lf 69826572574823) (lf 1130531063375659082) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 981883680853491723) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 8486457135990288580660) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 137998641790996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007269) (lf 828753600967917590) (lf 2007269) (lf 2007269))) (node (node (lf 7822230218758660702340) (lf 1144034160575987723) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 9150666024534118629430) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 1103492970118201376) (lf 121510733373595) (lf 121510733373595)) (lf 3187075)) (node (node (lf 120956615032972) (lf 8486340027006813945880) (lf 120956615032972) (lf 120956615032972)) (node (lf 140200551866551) (lf 8855473099850629562452) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892455) (lf 16845832240) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 8412697176895033917484) (lf 15503515811) (lf 15503515811)) (node (lf 113263389532354) (lf 1130511267736879112) (lf 113263389532354) (lf 113263389532354)) (node (lf 1144046262788341934) (lf 5534689829625983565832) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 9371954894725486215220) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 1130491477466808342) (lf 16174948497) (lf 16174948497)) (node (lf 16712130743) (lf 101165807943712) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910025) (lf 1080989263955099748) (lf 1677910025) (lf 1677910025)) (node (lf 16711622839) (lf 8486511182484352008250) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 138001058660388) (lf 69825498701915) (lf 69825498701915)) (lf 3178765)) (node (node (lf 10671579287) (lf 8265123213309972791320) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 9150612001129799385178) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 138004682096688) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227975))) (node (node (node (lf 1188959098322862084) (lf 1035911484024225803) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637880969) (lf 1080958476085968940) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082829) (lf 1130491476795719692) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363537) (lf 7305604284502109274124) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1204243) (lf 1035930175722176523) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8043618185729653817398) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 1130517865746268182) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 1071957877524906022) (lf 2056429) (lf 2056429))) (node (node (lf 828746454143238280) (lf 139646433312779) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959775259) (lf 9372026955618059157562) (lf 3959775259) (lf 3959775259)) (node (lf 140752589652176) (lf 134701314867238) (lf 140752589652176) (lf 140752589652176)) (lf 3277079)) (node (node (lf 15100813465) (lf 1116976278525526040) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 1035951066711900256) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145191) (lf 1130512370872401982) (lf 16175145191) (lf 16175145191)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 819749697295401004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15637995717) (lf 9372026979807314968678) (lf 15637995717) (lf 15637995717)) (node (lf 1630361895557480490) (lf 1103496271203270726) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 13758472325) (lf 1080958476085461003) (lf 13758472325) (lf 13758472325)) (node (lf 95669055742114) (lf 8486340042399976734772) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449862223) (lf 1130531059214909452) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 7453340366678639755276) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190675) (lf 1080980466318344203) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 8855446061760190873654) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510256153) (lf 1130531060154433562) (lf 6510256153) (lf 6510256153)) (node (lf 1148555360443678910) (lf 130854232637534) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805797005) (lf 8264952076524132401176) (lf 10805797005) (lf 10805797005)) (node (lf 11732412989545260630046) (lf 9371927890719907987540) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603338648727339076) (lf 1130507971483648042) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375405))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8486421102795223040044) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1103509466014089296) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 1026919677798285323) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 9371900851529957670964) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595533) (lf 1103489670777962516) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523817079) (lf 101165136855062) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985504407) (lf 123154362876000) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 8043735281518988918842) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224362949183415074970) (lf 134700912590880) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3252619)) (node (node (lf 2214846487) (lf 9371783742546483036184) (lf 2214846487) (lf 2214846487)) (node (lf 17248542905) (lf 1117009263874359380) (lf 17248542905) (lf 17248542905)) (node (lf 61029808365607) (lf 138001863180336) (lf 61029808365607) (lf 61029808365607)) (lf 3211583))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 9371927868729675431980) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 1144045712428351662) (lf 675614717204676616) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473609) (lf 1116992772206690358) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 9150611980239078457396) (lf 7449600047) (lf 7449600047)) (node (lf 696403) (lf 1130494776001740822) (lf 696403) (lf 696403)) (node (lf 1144050661371723958) (lf 1044925280483147812) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214797321) (lf 126450951569415) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 9371954898024021098554) (lf 12416622745) (lf 12416622745)) (node (lf 8523604059) (lf 1130512369127571492) (lf 8523604059) (lf 8523604059)) (lf 3326221)) (node (node (lf 1318945) (lf 8486511163792654336024) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 138001998348358) (lf 62129454243941) (lf 62129454243941)) (lf 3260747))) (node (node (node (lf 1187977) (lf 1143997877296545816) (lf 1187977) (lf 1187977)) (node (lf 127555698213000) (lf 9372026947921477763116) (lf 127555698213000) (lf 127555698213000)) (node (lf 8707854109071898132676) (lf 1103475376589717516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153054011731837160) (lf 7231862344203410636812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422773267) (lf 1116994971229945914) (lf 3422773267) (lf 3422773267)) (node (lf 3691421747) (lf 8043699250522946633782) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 1130531059885998102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105565) (lf 1071957877793341482) (lf 2105565) (lf 2105565))) (node (node (lf 50029859659795) (lf 1144046255204073483) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015911276715) (lf 9150539935839179931724) (lf 105015911276715) (lf 105015911276715)) (node (lf 140752589553824) (lf 1130507971215212582) (lf 140752589553824) (lf 140752589553824)) (lf 3277083)) (node (node (lf 10805780625) (lf 9372062965723380514840) (lf 10805780625) (lf 10805780625)) (node (lf 13758931077) (lf 1080987063388291168) (lf 13758931077) (lf 13758931077)) (node (lf 1908967) (lf 138001460740158) (lf 1908967) (lf 1908967)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p33847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3740a98feb80e63eae05d82859f561d2a054c28d05ce3e6c007884104160b6404381d503b2076c0dd80cd0dee0b1403686f10d4e1a7c15480a9050a0cd4131826d05e217443d38f6d0e6e1e54148861519ea018c7ee42859fd602a637880a901c6039c1428d3d1f9634e27f5c2d9010e3fac3d387370ec233a46f58063093e02ea7f5c2d90de20bd43338ce91bce018c1428fcb1bc521060ea81d903b606ec6cc8d0919c236ac69482d3010a018c24f80e301761d8439b87a71b3a0b4c13682f90cca36ba142c2d9010e1bc424c861514b20a443cb873b0ec602ec0718d030a523502007c02d1fa600c401186f705ce3e6c162828d0dea1bcc37886ef04aa095c42083bb014a03340dd81db03aa117c22e83cb04d609b433f800f050a339466d8cd519ea33ec15486150a522962142c6ef00c63f7430a828514f629dc31b8a6e850b185424c86f1050a0aa46828d6b1ade14a43328be2850b34b46858c4b1b9e054c06e8284801f003c6704fe98dea03ac1e54fdd85b2021c6e38d631a7238cc15480e3093e3eba007cd291b3234246d58da501c60b4c04280fd093e14a40074f9b8de63f72146c6f70de60a347cd8fa705ce0b147eec21905493e9e7cd8d731b2a0824032828d054e1bdc37986ef1f4e02ac05b81bb1bae0b1417183bb1f6f0cac7f34fa79bae3e6c6ca828d054e1bdc37982c505c60a940168fd31a4202147d38fd101c63eda7e8c2cf00ca3eba7cdcf9b03763f7414682bd1b66021c6eb82cd1c9a3e940ed8d0100c607546a380e301761d8439b8fd09fc70a9c17848a5914a1e2a7e8c2a71f8b1e9c1784f9b9f6e3e6c7f48c6e9f373f8c1738d95018e375c7e88fdd051a375c15e8db3041a0b341958fc51f353fa61388df29fcf0bc47b3824a9fcb21643c54fe383be1bd437986ef07763f861a983ca9fbf216c3be4fdd851a3f6e37b86f3058e3f6616482e31fab084c1524fcf88be1bc47b684771c5a39147d48e4c9f6721643e94fa9891e019c0e487df81761d8439b87eb0aaa12ca3a0c77d10b61d8a007c1870efa1dfc39d87410ec61f7c05d800f08890a361468df2850b03f403180870de61bc43778fa901760a141438b73030a2d343bd85570e6e1e040f14fa981fa3f527d0c6ab0d3e01ac03683471f410a367de8db3051a01a40638c6f077a351c7d98dd6851b0ef46eb8fbd1b660a341548d731f52351c1388c6f1f6701840718fb3059a021c7e781db03b239346808d211f4a054c7ebc0fd01763f563b087630e6e1cec3c0877d03c615540c34fcf8de61bbc1dd8337066a34046ca81531f9d3f4e0ec8f9c9f530a347de8db301960b9c6ca8dd7055235cc7d483bd1a8e3f441388c6e9fa33f3c0a5815902a6334c680810302813f3e0718fb300ca07843c1873f0e9e01ea7d4cfbd1b660a346eb82a91ae60ab465182e71b2a0834165832b066e34041388c6f1f8a351c0cf81a91f513f16032824b0f161cdc3a580df1f663ee40a9800500e53ee60328153027a092c3bb88370f213ea669080fd038a0194669827118de053c01c80df0ee704f40398773114b21643a5488f90b61dba146cfbd1b661bc437988a514522964146888f1f72021c7d448a59f723ef46d980870de61bbc7e288a5146e29ec1468fa99bae3ea47db4fcd90c221127e5c47708b13f260cf8ca29f8f1de4106824b0e861e4a7e2c55f1c993f0e431882b90ba20aa7e0c79301761d0c3b44fbf8de61bc47d84fbd8de63eee17182a09f733ecc7dbcd47077a37ca7d9c1bb0de61bc40de81bf1f6502ce05b80b31f6b08341254f9b9f3634027d9cd011a423ec6085819a9f5f0bc405d8fad8f4e3eae42c87609f53038c17887a70e6e1d8405d8fa79c9a3e96378849b092e3e8e7168f6d1c753e8637986ef018a031c1dd48418de61bbc05f80c107751d263a488409f3f08fc7b54f9d8de61bc40cd4f338d7e3cca7cdc3371be53e6637b86f50dde0eb433f8687094a197a7cbc6b907f6153c27d45fb8d6a17ec3724f958d7e1c423d8c85d0f613e4e35d830506493e4636b86b50e5a0d5c3744f8f842e00ca7c6c6cb0e210d9e09483668f6f21843db43678d6a0c1c1b383249f17183433e4f8989c614ba7c3c08108713e1635a836b0dd1212642486928fef21543fb47fd90c21ff27c1c7fd10c2213a7c0c6b50c1a1b923a3c7470f720cca7bfc6f3070e0e24189829e8f6721543d94f7d85c60a727bdc2e1053d3de62a78629080e11fa42fc70d0cd6217c430883a9eef1c843734215842a084c1c54f75870e0e2c7b9c2131ee30b8c14f4f6f87560e1a22ac3dd08a93db625383dd08b93dae35d835d064500060038001059e09347b4c2f51ecf1e2c42c87a687171bcc1c54f658dde1c9c3834f63906e1dda7b0c30706453d7e0648032842f085410b86b28ddb1cb43764f5d8daa1baa7adc54b09113d6635a86ec9eaf1ad436986e89eab1bbc3798b729ea71f4c7a8c8590fd5115625384549e9f317c2948c669e9b0f5c23884a108a93d2e122823500653d2631686a90d363d1e2a987069e8b0b941504f43887e18727a0c6e30b423cfe428881190ba204279ec6a90d3618b479dc54b0e0d3ce635886a303ae07641a24f37887e14ca79ac4c109aa0342799c6e30e1e213c798c86110bd3cbe28b8513174d3cb627384e900653cae10c82e104c53ca62aa84e30a59) (ReplayFast.packedGroup 6 0x412642687d6a08f0b8c6ce503583b63efc37986ef07760cac17c87a70e6e1d843c580bb049e40d2822c6f3208a09ec6ce82e3057a0a82822c1db00d60cdc0a3503d810227cc37c86a90d2e10b430984fb2079410e0ed806b0de6199c6d482e3054a00b40a1503f8102076c05a800f051a1bdc37a86f30dde10bc215867f207e19946d782e305420eec15e833704f540fe34f86f50d2e1b9437c86a909f640fa70ac69f0d4e176c16986f90dee1bd4354869705ee10bc215867f09f61b9470a90418cca40fe4f9903d976e148460e4e15a06e38a470a8d91093a0f3c81dca7f082a1e4c40487d885ef021c81b869f0d4e176c16986f70dea1a0c17b8a7f0f161e3c39b873f0f4e1d9481c86671c42346471e849d039202ea81cc6f3182e2da414482f485ef021c16986f31b12341c6c684930cce072460b8b6901760a2417b503780ca019c6c250358302341a819c841016940c6126902b840e0a92420c0e3108230266a083bd1bd529fe106824c9083038c2838d35077a377a05ac00f051a210405a8c0903b63efc8158d0b1b3229fc6e790310a0e370a818cd79205e1bc4353869f1eda109c6e385d30c2a14a45ed502f8b76170c6e984271b8540761e9841494ff35e40ed902b1b3208347df8d0b01a6029c16e8065189603740708d2d1b960ef413c827f1b9e015453f873b0f1a09342e184231b8529fe80687970fba29fc7e58dc70c2a14a41488449054e406e22f80a49f971bc47e54c09816a302462580dd20393026007828d1082406c81580b501a636dc0258d791b32083480682dd00ca1bdc37a86f30d4e1a7c34b827704e219fc2e98dd31aa616bc16285bb014a09343c7873f106a30246e5866314e2190c816c28916d1302623d84771b7e371c2ce86151811406e67280b503aa373c69680e501ba372c80d8c4aa04f1bd41e5501b884a405e2878dc2816b0a34806800f1af20b7403286f3016a032c0dd81db03b20754685808501761d9439f878f1b6e405c6e985bb049a081c1068ff1854a366205ac841001e35e414690272056366405a8ff1203502d610682dd00ca1bc43778fbf1a1602d412685bb0b86374c6e18f6d1b8e18546e7852917ce18dc3088be2816b3efc685900d05ba01943c7873f0eca02d405d502ba01a35e416e80650de61bbc17182a1057a0eec15283530656081c13c827b04961e4c3a1842d084e1f646df8dc3079e40a62e18414a04f1bcc04280871a1636647ce82e3204700b4152501ba01a0b7403286f30dde02ec3b2873f0f1e4084195901b077636dc1718d99041a09342dd8dd3202f09cc13b9016a0430194379824b1f6a081c6cc901f85c60a927f8d0231fe240660cf8d2c90830a34806800f1af20b740328fdb190a3ef40418d99203e408480c80bb1082409667281cd1b9d408e0de81bf1a163efc6725021841a020c16e80650de21d8c3b2873b0e7e1e5c3c7824d0b76170c6e98dc31eda371c30a82910562354c1398db6a03f321406b901d9a5a406e1de8db6a033020c0dd81d50176035c696500d8de2126424e8c779b8e3db46e14a7f893e12842518dc71b8618541e98529089521067df8d0b016b07246e7400f851a1bcc37782e7001e3f6c42080b503760eec1a9833d04ba36dc37a83cb037602ac16c808700da322415682f10f4e1ea439b873b0f2a1d6453f80f31ffa03440ce84a1011e001c01f82910c2a331253fc6f70dea1a0c53b86670cca3904134900d1acd29de3778a7114fe29da05ac28d1082003c7ed8fbd05ce01b437986ef016a07541de83bb067a36dc6448fdd0916124c24f80d101e638f253fc63b14fd02d637a83cb05b2021c7ed8fbd05ce1bcc3778265066a09ac1dd81db016a405c7ee8c7718e631ec7f68c2ca02f34b46a98c4b1fda33927eec087055a036400640b58de202d424c849f093a3f7480acf6d1c4921060078fdb1f7a0b9c14686f30dde367419a88410775404e68a8f6d1a2d404603980050279403e17b80baa01b0364020900b811e0bc4804c759200f216c3d440a989420342007c00f04ca1bd4054900583aa0f2a801c84d0ee940063ba8ff7909a1d927b1cf63027902a61738fe9001e3e6c036828d0dea1bcc37783bb01a20f2c19e819f01520a9c7fb42f78ed20bdc7ffc7430f593fde7fb8ffd9ff6346c0e68cd49ff707140e48cfa9fef3fdc6db4ff9801210527fbcff3091600347fb84a304ce355a7fbc0df0dee1bd4378826704d2097461b8c5b1aae19fc63584a11e9e19942dc8bdc801b0b4c37882f11f5e1e9c006806300ce1cdc6708cf30f2a3db4148861519e93fce04280871a11355e07380df18c502a610880550dee1aac35486a70d2e02940d483250226091c7af826907ee16b2007c2e71f3601b414686f70dea1bcc37786ab0d520b1400780a907760cd419e8fe9079603440cf81a90226355c6ce8ce91b6e343c16c81c51fe53fd631d8a0c9fe7021424586a90d4e018c7d780e701be379c627804b0942128c0528f5f08f60f8a7f8cd0b038a33927f7cd09038a33826abcdb71aae0aa46ce4fd78fba111a054c2e71f360a340dd81db03b20754420808705b202a46a98cdb1a0a34946b580e3093e3f5c0a98d5704d630fa054c28d05ce3e6c42082d9010e07540ed81bb015234b46728dcf093e3fb47f78c4a9faf018c7eb4fef84d636da7f6c0630076)) (q (ReplayFast.packedGroup 6 0x306c2df86330c7617043418fcb09423d3463e84591b020ab4021845f05ea40240494c2590b61d622e0c6f30de21bbc5f58b770512060480745bf801e02d460d828d0de23db46c285b91b2216fc2e04c1b81ce03646c48fcb18f91706146800f0de23db46c2849d206e02d416986f70dea306c17a87a70e6e170452c8be31fb63f2c3414c1b8552352c1398d7c8b7f1bbc33386371b123f2c7ed8c7d055a29ea2aec28d001e076c7df82ef06f6210417b8ff3016a1bc42dd85bf1eda157471b82a91ac609cc6f145bf851a170c10680b505a638742df863d05221e5439b87a705e60bc433380d91c423f2c648463d851a170c05a86f30de21bbc31e86330c7630947e58fdb1922297c51b80d91835309605a86f70dea1bcc37886ef0d0638845f58b7701ce306e0c08fd08b7f0a342e185bb1c5202d416986f70dea1bcc37782a9055a357c64882751f961a0c7108d570926199c2df863b05122dda2dfc20d00ca1bc45f185bf0e6e257e3d382f892570cac7da48418de2341c68b85c31eda34521bdc2f703b63efc17780b5001e0a3437b86f50de21bbc30a837b1a0e16ec2e18d1f1a2a346c42084230d062f8c2af8c249083199c2118d1886f70a3417b82ef001e0dec30a8d8d0dee1bd437886ef0a522f9c31b8be30c2219fa2e0c7610f2a0a44149820b0302352c05d827501be310a1bdc28d05ee076c7df8ff305de02d4155837a8b7f1d843ca80bb03020a52295cf31101d0dee2dd85bf0b82083430a82d30dee1bc437782910f2a1cdc3d382f30c6e29ec5f38f55058a08ec295837b0442304441ac5a10f1b1a4c7e6880e8ed70ddc5a642f783b63efc7f982ef051a02d4169800f0de21bbc6ba8d0900ca170c6d18f6d0ed636946d58499039214a405d87610e6e1e9c17c86370c662f9a177c1db1f7e0a3405a82d3001e1bc417b8f6d05de18e46ba8dab1a12369424f873b9b5614a40e4808900ca1cec05d876b81ce037c6d48425188d1cee04480650ec61d9439d873f0efa1e3c1268017030d18e60ed86f30dde0b8c15082a510820eec1158337084e09ea177c1db05ee3efc14680b505a6003c177855d0c2a192468386391b1919260438065041a29fc148878d10b61e5a31cc28d001e02d417b81db05de157430a84990506021c16986f70de21a9c34f81c90a5224ac5ed8a590ba60b1413982750c7202ec3b2873f1afa1e3c53f463981be313a2aec08703b61bc47b68fbf1a2e361c71981c9093e3f4407380df1c62109462f42ef810e1bc47b68fbf05a60a9c15482ad0c72199c33282ef0aba345c6c38e330392019453f849f1f81190e7fb878e8abb1bc424c86150c861574032876b1255157624c86150c86021c2ae873f0f1e29fc6c484231b21158e0fe83ca8abb1bc43b28835017619240e4855d0386158c5e681fd1a05190e0438c9b1ad6363471e805500ca03b40528a7f08be11ec3c68e110e760f447eb46399f7e0b4c31c84990c2a190c41a873f0f1e257c6c6896d80ca29fa4afc6f70dea1bc44b6867f0bf2257c60d8bda92db1bc44b68be3183729fc3b5c5291a0d18e615680870de23db41698c951b0e38cc0328a7f093e1e343c7873b0e7e1df43b288350c860a243788f6d1f7e345c1698e33093e072405d818501c603ec69c81a91989111e15482a7010e40dc16986f10dde199c3e982ef0512306c5ed876b0c7203b47e584470176406e0c085631a35111e04390370ec61d9439d873f0fba1e3c53f8d851b0e352c1e9844700aa406a3b5c087206e36247108d1914fe12743b5878ea05b1bcc8168c1694eb18d45f04a6f8dde29bc53a863514ed40d60de80bb012240ce3b088590ead385602b80a490831bcc17182a120863f6a3e9c6f30dde2db431a8b6685ef003c81b869f0d4e176c0ed8fbf051a02d416986f90dee1bd437986f120663f6c7de8ff305ee32046ba8da301b212743a18c4701021f4c3418da90cce2f745b49035208e0ef40da47d38df21bdc37a86a90d3e1a5c217842b0cfe36bc37284fb20811d0e01b8ff900ee09343a5801b0e6e1f4c20a42f783b63efc8198fdb1f7a3fcc007869f0d4e176c14680b505a61bc437782f7108238543a184a108b2132482282ad14de29d431a8a70a08b40dc63e8c91185a29fc24e8ff89c2b020470a42f785ee039c06c8c98a067003c34f86a70bb6076c7df80b5051a40cc8218ff3208a413c6ab82f6a09f1d0c7e5c4a11f951d0e16986f120961d0c06f8c3718be3d3c30a8bdaa097126424e8e1c8e8740dc37986f10e86361468a8e1d14fe18543c78b6717b61dae39f818120951d0e3b58a7f0f263fe43a18c5f0fb240723b5c6f30de2341c6c3861507a62d9c5ed841503021d163ed80bb0e8a1daa7fcc78b0f261cdc3a1874b0fb23fe2822c00f208640dc34f86a70bb6076c7df828d016a0b4c6ba8da3188e127406f9045209e033c7e58da507a610543e987d90e6e1d0c3a5879300ee001c126504f83b63efc6848ff30de61bbc1dd832b049e36ac3c781c9209b1cfc825c7650175411637b86f50d0640fa821c1db0de61bbc17182a107760af419b8278a07f355c16986f30de23fcc6848da31b52311c24e866717ba2da40c0903d81761d843b287370e7e1d2c3eb8ff99ff201da819c00f0d3e1a9c2ed81db1f7e0a3405a86f70dea02048198e15207e1a0c821903d2089) (ReplayFast.packedGroup 6 0x17046ba8fdd010e31f405d8fcb0ec2362439b866712bd083e177828d016a0b4c00786f100ca083c81382f7019e0b8c1978f6d08ba00bc1e68fd30c7a33cc670849d0b8640ea31ecff30de23db403282d31b3a377c687820d093a170c0e2824d1fba1e3c644873f1f961d946f380e701750cbe10785bf1bc5083e22385bf05de0a3405a800f0dee1bd4353869f06d2083c13982710cfe174c1978cf518be38dc33285bb0c7a27ca197c27104e61bcc3788f6d0e860cbc5378fdb046e3f2c53b8b69071a2b9253bc6670cca3902197c6f11eda1d0c60b903905a60cbc33287d3051236ba3a1c5bb0b8638a2197c6ef183e2594816863f188e33848228fee841f111c2df82ef016a003c14686f70dea1a9c34f820f0cfe174c1978d631ade305c33285bb058a353c8168a6e865f1a9c34b86f70b5e09f43a1832f182e0b1453b86650c6636bc1548a6e94ef29dc15482b71b4632046d785c301d2012c60580a50b3a11e46d04c178de61bc437782e3054a00c47eb49fd86a60eea197c20900ca0b4c37b837b1c6e0cbc1268a6f0cca1e2c162873705c61e9c17b82f501c634e23a1c6f11eda38dc33285bb181616742108e08841f16fc177828d016a0b4c3788277041e3db467a8d6318be037c01d832f05e201943d5873f0e9e01cc31ec153077a34e2197c2a705523ef46d2420f84ee177403285bf05de0a3405a82d3001e1bdc37a86a70d3e176c6c0863d1ac6357c61f9039093a170c3a186831ace199c7fc860b0c2609341278c0b183a083c1978f408e8730fc6af80651f961d0c63d463d851a02d42df806505a6003c104863d18be0dec8258e1d01be305a31ec28d016a0bbc2df8d81001e0da422386f70dea1bc462b85c30c6618ec62d89fd0d0612bc250900908ba020c15b802f0c7a3f4c42049fd8dde41044fe4c57816a40e4104800f0d3e1a9c2ed8065051a0b4c126878b0e6e1d2c62b8c5b007601cc820c153077a34d281cc0df01b2355c7e58c2c98af0a3424e878b0e6e1e9c3ab80b50de23fe481c8fcb09423d34616845918ae020c15b8043208140e614680b505a61bdc37a868318c6199c17a9039054e3ef4623504188be024a6c0c06505a6336c61a8cf30412037c24e85c3182f3fe412644478b7e0bbc00786f30de21bbc2238c1719ea41046704c17888e16fc17780b5001e0a3437986f10dde1a9c34f8c171eda176c6c08d7520830b8c15282f70062409c7ebc45d06a63f3606683ba9b031aac34f8fcd068e411c6c04fcd8de23db41b483531b020b8c6d185c3165204ec4f84d818de23db437986ef0776033422e8031054a35166d18d258a1e36aa60bc6f31b4a361c17182a1054a0bdc153802d1a723f4c07181bf1a2e02147e8849f1c65111e2df8d251bc6003c1778d25204e0bdc067828d016a1bc422e802f1fa635f434f86a70de23db42ed82830dee1bd42238683095e3f2c7fe8c172012389424f8fdc982f0a0c24e8fdd1911111e1698d4519e6170c60b8649088e0ab46394d4585060b4c6ef8d0f093a170c0e28fdd182e19242238c889a4b021c2df82ef016a003c14686f70dea1bc4353869f077a349433f85d31b023f5c7e68d45037e38dc07190411eda127471450098de23db422c8c9108ee38826c0c6f11b0e36447b686651b0a16e460b4d25810e16fc177828d016a0b4c00786f11a4a361c66f8d271eda157424e8d849a4b02d413b8b8f04e6021c2df82ef051a0b4c00786f120860aa466d8d631a4a3db40df8d5f093a41025c7c0e301be30ea2dfc0b5001e0a342df8d81171e185480480e301be0ef46a28277187540261468b8f0c2a40246c085bf0932022405a82d3001e41040df904305520ef4692cd4504e63492821c20d05223f163ca87371f89351637b86f50d4e1a7c33f85d31f9a3512820c2ab1fa12e3e8048d810b7e01941468499011202d41698b8f1f7a41048218d29037e02ec3b2873f0f1e4114623827704e236bc6a785bb04120932822c065037e02ec3b2873f0f1e1d8439b874b1fda054c6a7807304e6001c6d785bb0499410e1de8d80a0833ef40718fef877a34a25c7d0091b0216fc032828d0932022417780b505a61bdc1538fdb171e0b1413982711b5e311c33280df201e06fc7f7819f1a512e3e7ed82a7201236042df828d0932022417780b5001e1bdc37a86f30de21a9c34f82e3054a0bdc0168fd320823f4407180df187609dc33f85d31a8a19942dd8bdd182e10fc0518b8ea08306fc0e28d02a01336042df828d0932022417780b5001e1bcc8048ce105c60a8415282f7054e00b466b8fd301c633540de8fd0a013022416986f70dde0a0c30a820d1fae09dc1398c3519b60b1406f82a90c920a4453d86370f2e3fde80382f49faf1bdc37a86a70d3e19fc2e98cff1f9b19942dd8c169b030bbc67485091bd5352e1548c7a96631bbc59a8b310c6e2ca22dfc00f0b7e35f231cc03900e517060e68d8c8b7f003c2df83bd1a4d16fe146800f016a0bbc66f80630932022416980e3037e02ec3b087370f4e15746c8866505f115760df827704e6310c7f68d4a85ef1bcc37786ab0d3e07541de834707750bbe007828d0de61bbc0ed82ef05ee0b8c31c83bb066e377c2e18d7c86f7361c2e18e1c85ef0bbc0ed8fbf051a02d4169800f0dee1bd43788ff305ee0dec420855d1b0e3db481b8d85093a))) (q (q (ReplayFast.packedGroup 6 0x66c0cf802d020a322c65e808301b200fc047875910b61ea417882cb059a0a946cf48dd9f7e1bc4353869f0dde1bd437b86f311f223741e283c906d60d740e8819b033e00b40fe82c705920a94132827304760b942e9867f14f6304453d86f1072a2c4c5998b1d164a2ca459885570bc23c9a53dc6f10de63d545a68b7116b22d845b385570bc2392247cc6ab0d3e236e1a9834485f72a841798d11166a237468582d10dea1bdc1e282fb1a123fcc47c82c51a0e09c41068c370522037c7e242fb8dea0bcc68883c506ba0bec37782e51a42236c53d8c11871a2bba59ac2fb05e61aac34f825915f70d4c1a148db9a4229ec7aa42fb85e6344455086f515f6341c17d83c507920d4c46d4afb8dea3e6c47c897586a60f1247ccd110dee237416282651a1d237637786f31fae28c217dc2f30dea0f141a9836b06d20bea46dc6f10dde074c0f88cd51a360cb459a8b130aae2c7217dc0651a160bcc68882d115421bc437788f912ea236c59a88dd1626340c3c588590f4e0bc406980d105f6348453dc70b1a3525d647c8d0b05e634441688aa10dde1bdc3798395065a29ec4ba8c2719aa050401682a51a120b1432482730476347c2f08c1091f3342c1798d1105a22a8437b86f3146223e457d8b71065a33540a0802d054a3424162864904e608ec68f85e116c1340e03286f31f6a092c8158d0885e72a8480d8d0b05e6341c1678065015a3f6c05a8f630dde1bd43798d031f423fa41e581d50776034419584a9094a345c68c808901ce410c1788d090f560a9442682070f1e092a681cd07059e01947b186f113fa0ef406681bb1a0638a468d80e31eda345c04484971f5d0bce0568f630dee3e6c17982650589406e7b186ab0d3e1bcc7df901b03b23f4c4fe802d068e0a941798db69faf29ec1ca8a1e95430e3c7eb90530de60d741c88aa0a0a71bd41e2505183fa0f22827c2950f321e5c426885b0f1e1ea4823ca7f208b16dc820c2f90cc2195281dc6610cad3f5e15386f31f7a3d8c81d8d091a1e0da41de83371fae26e46818cd502a630da81dcf63054e3ef40ec8cab13fa36da816c6c90ab21c427fec6f31ff9406e37786f31ec640160ec83ba9ffb0a8c150802d01963e727f7c03d00ed3f762f08f409faf09c468582a91a093efe0eb8fbe9fa300dc01c8c8b034632f27b1c2eb016932ae0ec8fbf0d561a7c37786f50de602d417589fd07760d1c12e83cb0cae067c7cc82690b8131c60a9814f1956067c6384f4f88f602926f3c6ef05d6129433a865a8edf1dbc42d874c8fc3342430a8d168f233d3c61b42fb891612a4252901b1f5e039c71e8e310a523462056c7910dde1bd437980b505d602b480283ba815b3ef43c882f3016a0bac7d086ab0d3e1bbc37a86f706560d1c0ed83cb015a12ac32f865b0b9209fc2128686815b3efc7f98d91206e0bec06980ad01b2039c6f38e29095212946ab8d891932346471e8e311c423ed402580a507a614a43c9845f10121f842224e298d4e1a7c377865f0cb617e42eb4de79a9636a26c8c2cd059e35d217dd0371f7e0bc43d5884d0f1e0bec6c88fb51af9364681b8d751b46093c12585bd041236bc13a8d4e85f70bc43d5884d0f1e1d3c81b8ff305f63ed41258c471a7b001c03b42fba06e1bbc6838d851a7a198432d848b05f63eba69ecd3d1b1236060798d4b894a034269ec48f201e0bee0e48d8c85e702d417586ef0dea1bcc1e581d50776097419e86570cbe19847cc8675095609a41378d5705e60bec3d5884d0e7a3514166806305d61bbc32f84ab0952021c60d8ffd039a3f4c7128c671ad638cc07b820b007629de1e9801c85e7355c67082cd05e633cc3d58cdb186a019c426803b0e9e01da3c8cfbd0dde1bd437b8791016a0bac1de833713fa03340dd81d90cbe196c7f986610bf21a1c2578d3d04d6173c5c782fb0f5621343a78d4b19c230d466b8cfb059a018453b900e9a972e3c0318d4b1a52350469a82cd0936403a6a5c0631ade0b348078a771a96319a6b7c063188e352e0a9807a94ef126c24b8c5b14ee387269ec6f10d4e1a7c66f8d751a4e36342eb8063059a038c7b6900f092e361a177c49b092e0bba19bc6ef0de6076c19b83ba982f04147e947919a961e4405a82eb077a09247de86a70d3e1bbc4fe8c1704ee033407380e30cbe34f46afc4250bad352e3c880b5077a3ef45c78c1785d60b3c12480650d4e1a7c37789fd019a197c32d86610bf207642eb8ff30822305c8078c8994de315e24b8daa93fb1bbc37989fc8c8301ac0ed864098371bbc32b865f0cc2122c8074c1785d60b3c03286ef1fa2122c32f865b0b6e19847b48a7e8f2302d417586ef0de606ec4fe4641866e0502128cf6300ca1d9c3c880bb0c820942605c8590f2917062e08d4b190129de3788f6d201233cc01b815300e529be3788da51eda368a4afc2e30de60a841538fd08e8702ec39fc6431f691cde6708cb3188e18f60a7813c8c73037c06c8c2c8b830adc1568d4e8b7f1e0c2aec84d0e9d111e3788c5f1eda316a197c0650c710bbe6c38f6d1b09083e2878d8c816b083c00785bf1b0e0a3405a82ef065e305c6ba80870de23db46c2849d0d3e1a9c2ed8c1b19be111c16986f70dea1bcc1de8d27037e1574006867f1b220a2433285b916d10cbe3788f6d1b0a127466f806318360b4c81382f705c6) (ReplayFast.packedGroup 6 0x346ce8d4f04ca00ec17880730b82053c0d48cb2801b41940628f9b1fe606ec1bc82f3051200327d2d065018a3e6c7f981bb00c236cc7268fa501761d8442c87a720da412e15482f0a04f1bc424f908c8e9f1bd40ef80c5019a1bbc065874f0cb6409a7aac1531ea91d3e0ef80c50dea1d3c813c00f079138b68258e2d092a38ea3a7c74f204e428415490a6a1531d8405d50a7818a35ac1328deaa14b1eac17c50a39f9637e2850c0c50e9e3e6c6d55027818a1d3c7cd8dab0dea1bdc062906b0d0e3e6c81382c71f961d3c33082cd018a033406586ef0cbe173c8328f9b1fe606ec0308e251c661254807502783be1bd405683c88e9f031406680cb0de21bbc37a86f70e9e127c24b849b1f4a197c83585cf21021a1a3a7c66120ca03147cd8ff3037601843a78fad1adf41e41688d9e8e9f03148328f9b1fe606ec03090270e9e0b347d6474f818a076c7cd81bb00e233840a9874f1add409e0ef9026a13f083467750138de2125c24d90129f5b02ec7d682f8a13b374c2e48dc2a1371bc424b849b1bf23db46fb5099a1320b7416f8d7ea133365416d8e04a11b127480ad0151c65031606281d303b6418a830c5291b8d3f063eb84149a4f02ec586c76110b21d2c03b476b86ea2d4a1d1c5c314fd077630a8b4c818b077483281bb019601843798cd519be33ec04283a320c21dac67082a50062349c68082dd161a033406285b70b86106c6794d2783ba419466a8cfb019a032c66f9061074602140dd80610dde197c2db87d519de0b3c6724cef9f8209323b5c1dd19f6418466f83a320ca335404281bb019a032c03086ef05aa1dac680865f0b6e2c36126879310121da405d87d581be33923b5c1dd19be0b5467d906120ca335437886f30faa33d429486150ed51f561d1906519aa02140dd80cd00c21bc47b6845d19e60f341eb85c319de00f420a87d50fae216c42687390eca007405d80fb01ba03546538cd7035231ca1d1c0cb0de6081c10682a519c107766938393027241940f481dc83e306ec378878f109a1f041d185590abe07c45865011a022093a693cd27211a07a46975097859e033406586ef0cbe196c2db8661049a40467b382f89a4f032c09c908d1a4e0bdc80882cf1a59404606680cb00c21bbc3798d2d01be425c6a3865f0cb616dc33082f90f5621343c7824d14fe404284bc631016942560048076a1272174423c8470d25349e84681e91a4d1d3e3a7884d0f06424c0f2508da11a054c06e81bb03c1424e37886ef0aaa15641b489daa1130184844509186f20e7a847c55d0f5542363c1884d0e9e054c06e908b80c201ea844c03b00e5421e0a980dd059e1dca842c5b70cbd420e32f8dd6a10341bc70e507f810e02242878a6ea0fb0b446cc502b80e240aa83dc0611fd541e616b82cd1b750a160308284a0ef173c32f5075806e00e463e81a3196141ce030803d00e90bbe37882eea0e30b7c6d9506f899211626a7cf9b1b3a09946a74c118de237e47b68c10a0db35cc1328df2a0d7033406586ef0b96197a815c0dd171e34b2808d02b1a511dce030877910121e4c1258017000e1dca3bcc0610ea61de48085069893e3e92321c643049d419e41b87c2a0cb07440ec90638dea0f22830c6f1092e126c67a8f6d19e5417e6dd832d19c941763b4828f0f3b20243ce4fd58de6354c7ea8d98a0b734841bc8db2a0b311746e347cd909a1f3282bc213058d415608186408fb71f1c3ed5033a06602ea3a0c0bb0e8206127a8c0bb09723d443b050439b320de46dd501b8b7e0782595cb2b072a307a7fbc06101aa3fda801c14f19753fde04780751fdb15743ad4fd789c615542974fc5810e0a3a7cdc6f316611eee42e87ba9eab018406e81bf03c204f4801878298e31be47ce81050372022c7df8c71194e056466b4f278fe21f1c3af4ce983ea06ca598c21905c20a92594ccfb0e163402142c28500e92a8635f86e294f7218c3ffc85d0ffd214e42a885291bb1da405d47f59a223efc675464999d23efc68742fb90ba1fd2179c6f10dde1bcc55082f305f63efc46e8dbb19d6018c53d8d2f01c606fc59480cb019a37fc3248d9f054a3e6c01882131afe11746ac82cf1bf2022424b900f1fda37643308c530cb609dc70286651c05192607186ef010e0b345988e050cb6197c33085b7201e192424d8d7f0b9e37da598c49f1ea92ca67df88dd19d629ec69781bf00c636ec37c86f10de6066c0168027005e04140dc8b291b3e2cc47938e051eaa122c24c845d1bf13d56166808701c602ec80787631bb2199442d8e030f2e09b4148820d1afd3c9e6758b610956340e6ff8c118a1e37da5b0c6ef0dea1bdc068865b0cbe03b459ac5f90d0d2cc66dd8d9f059a021c07186f10dde033c22e8df916620ba46bf8649041a16dc14886550f2e19847fb4b319b76367c166808701c638141768499201e3764332826d1c052ca67df8ceb037e038c03186f10de63ff415282bd0146033c16582e51ab211647028df9011212648078fed1bb219946298b2584ee380a53dc8dd1f7e33ac0318dbb0de21bcc0e8819b033e00b40178105191632f404180d9007e023c3ac875710b621643b1879514f60a9406782cb05ca11747028df9093202ec589c1cd1bfd29ee64580831b76367c1668291041a082c6bf8d5904ca376247ccdbb0de21bd437983c903a2)) (q (ReplayFast.packedGroup 6 0x604035828b0e7a37fc1758a77866e37aa3a1ce3d010a123453b8dab05aa1d0a53bce3d091a02144af8dce8e7b021400686f70de60de46d58f9b05ca0a8485082a51b1a38cc103821305b635ac01d873d1c7a129485b473d80c21bbc070848d19de02ec2db87630cbe216c255873914ee3892145c06b001a018437886ef0de614a481a828b21020bac1dd832b067a1cf425290c10cb6197c7b686610b6e361c6e380df059e404239ec06b206a0a2c84082eb001a0cdc29486f90de21bdc83e84a908b2117406883d71fd21222145c06b206a14a40c18181010a003403086f10822126c85c90bf095e129486090a31bf2035401b845908ba117c1e680910eb61d64426885b0e7a1d8c00e828b0175430625286a70d3e1bbc37982eb1bce0eec32f833d0bad42fe294806b206a1be437886f720fa12a422c845d08be0f5c244808b217e0b2c1759009214542fe37b852920fa12a437786f5217b196c59a865ea0fb37e4175907ca17301ac00686f10dde42e425290651b4a367c22c82eb0cb642ee26880d0a17301ac00686f90de21bdc85c84a908b2428422e8d9f07ae0bac19b84891fd2034285ccda51bf20b8c83ec3371bc540d62948181010a003437b86f306f240d483b8f9b05ca0a8415282070426428470e907d094642de06890ad81da0b22850c6f305ca0a9401886f10952117283ec0610dde38747188d870956038424882db0cbe41c62db8ceea06b0de42948181010a003403086f10822126c5868ff1095e03cc25290651b4a42ac22c80d5006e034422f8091059640ca7f8c49b0a52021400686f90de21bdc3ea84a908b2117422f803107ae12247f880eb201203441728da88fab01843798da51c623e6c17280e10fa92c3624d84110a52021403086f1161a12bc25290651b4a34a4855845901ba00dc22f907d2069419625286a70d3e1bbc7cd82e50cb6197c33a85d6961b126c29480850df21bc437b86f3161a12a422c845d08be00c41eb848901163fc480490ab20570b941525009810a3ea60708fa89fe31bcc16582d11fe12c3603086f31a72369406e8f9b05ca1f561528d8704260b6c0f6cd63018b02ec01d8b0c801b419400680df1a16003407080d501be031406680cb0de21bcc81581d50faa40240f69061214241c46ff8e331c9a0de40ee5071a14207b400680d501c203343ea90092056075437886ef0de642b45a68b53216e1c2c83850b781960334062800d01be1f54830902b03a6142468050ada14240ac0ea81d306f2142467550a1818a40ac0e98f9b19c214246d550619822370a0f6c00d01aa038406687d5201240ac0e990ad03da142471941ed8faa40ac06580cd018a003406f80d501c241848508f9b20ee0754840837903a642b4379861502ae07b44dc50619822418471050b59c9a143c68050b38a52373a858cc9b1f9638f2857cca31f963912851cdff1bfa322c29490a2a15b429c6398fcb19ed42ae6d58c811b5214a47e58da48fab40ac0e9800d01be1f542878dcea0c332146e78fcb20c140ae815800c8887110c80b50a799f614a467a50a19c9a14a47d1506fa01a41ba846c0611a4d420e38583a09f471bc47d150818de237dc6ff8f6d0a5237e283bca6f0a5236aa838c6151bf141be6cf82d91c092ca67f986f10dde1bcc8378b53031603f4594506f86f241b66928ce0a0d7117c22c5059829e01d2825c45f096540f629490278a1e33d23f0c2f30fc2348280bc6150895403616b90709f4b02ec7a8c76110b21d2c0308fee9a9f1d2c7f78e109a6b11746d2474f8ae23d42006c0c5019a032c006874f1b76076c0078ce51b9e304480b474f818a003406680cb0de21bbc37a86f70e9e40346eb865b20d630443438dc3092a41bc6e3474f818a3e6c0068d9905ae419468583791fe606ec06680cb00c21bc405d876310b61df43cb874f1b863db46e38c111bae1854697c295002e0612608c6ef20ed110e16b83790032006c0c5844305291d3e83280c51f363fcc0068d9905ae06ec03080bb0eca21343eb80cd0de21d3c6e98c11082a0f341e990589823033406586ef0b6e16e4841474f801a03141368db6801b41940628f9b1fe606ec06680cb0dde1bd437b800d0cbe196c83585b70b9e198434384af18220b443a781d31a5e340c83280c51f363fcc16881bb00c202ec3b1885b0efa033468a8e251b4633cc1bc80fd0316403c29482ad20123872697c6f50dee1a1c06686f11a5e389424b90809a5f1bd437b8687019a1bc424d849520de38ca3a7cc1105a21bd406686ef0196003432d86f7018a41ac343865f0b9e16dc3a790651f363fcc0dd86f11a6a340c24a906f1a71340e030903c9823003406280cd01961bbc32f85cf0e9e30446978d351a82076c2878cd69823003406280cd01961bbc32f85cf03a607546818cea801b1d3c83280c51f363fcc0dd8061001e35bc0068d2f1a2238146cf8dff03a6353c67580bb01fa1d8c608885b0a521df41bb818a801b03147cd800f1ade1bd47d28d4f001a0f226a7c499204d0036062800f1f3635bc7d290651fe606ec03080bb0ec221643d3800d0e1636ac6f58265209635aa006d065018a3e6c7f9800f1ade06ec03080bb0ece20dc3e181d307420034670837919a9003683280c51f363fcc0078d6f0376018405d8767106e1f0c1d0876110b21e9c3a581d31f4a) (q (ReplayFast.packedGroup 6 0x37e41dd832b0306003c6c341818ece20dc3e1818083db03142948e3b20d2072404281ed1c1b037c6e34d6b9ec637e214ac66716ed07b603086f31f360a946c3821305ba07b20c1c0611f69060671d837903920b6484140c5810a003403086f10302060c0628f6d09521164850845d1c4a117c6d583cd07ae384401e82951c7a3f2c64d80d51a9e0b2c1748dcf1b1a0ab4106828f00ee15743cc4d4f89521bc422e802b0dde2cd6819865a852b021403080e1091e0a5416582eb1bfe071c6934295891e0384377865b0cbe19842db84b51ea61e52062c1830302021403086ef1c660314252829505960ba417582e51b9e36346ff8dab01be08340e38b351c4a353c220904e9a9f018405d876110b210746a74b35894a1bbc24a8cef0b6e16f432a86751c910a5606284a5030638cc0c08085001a01c437786f30cb619d46e78b611b560a540e38ffb1bfe0cdc1dd833d04fd0a5616680df0dde197c2db80610f5a38946088d8d041a29fc677878f088221343cc82948f5b037c24a8d02818b060c719808500c21bbc71e80e1091a031406782cb05d20bac1728dcf1b1a37fc6d5820d038e1eb2145c6550cc20aac80740c5818a0a2a53bc2f91ece3ed23e0c48d00c240723cac06108290a2e377817f8cb6197c37a86f7166903160c18e331c7a030c2558e2507a603146ff817f1b560a2c53b8ffa8e873ed43c58ff90e6b21642db87a705273fa432b428b8dde060c71983d3091a03840c0808500c21cd420a85b70cae1984149848d01761d843b1885910b61fac3cb828a8e6b38cc24680e1010a01843eb884d0eca02ec149c2cd1b9d05fe00686ef0de60eec1958e3d01c202140308f9b054a363410382131ad600ec03b874b10b21cd400e817f0e8503160c184ab1c4a0f4c061848d01c2060404280610dde071c0628dab05ae02ec3b087630eca216442d884d0fd61e5c3eb84150b6e195c330828b896a117c21f846108c60a4c7088c9b054e3852062c0610de63e6c1528d8d04260b6c0628d6a8307021437886ef039214a414580cf05960ba417581830f2a42046fc8dbb1afe117406f8e0d079a3ea470185b70cea19523cac183095e0a2c17282e90596033c29481c90302021437887951eda11647e5845d079a38247dc84c900c21bbc32a85b71f521f046c24fa980c2126c8268fa89f73037c06a8c849f5301847e04e098a5207240428061215629bc06a80370936349a3cac2e505d20b2c06780611b4a371c6c380df041a1f0433a8e371c1a387420e8e09007a01dc3a588590f2a3e96155828e9c1b037c24d85bd1a051f0610686ef0caa16dc1268cef0f1e158442687c10741060e14582eb0596033c29486f1030642046fc8dfd08b2117c804418385160ba416580cf0a52072404280610de21bbc0c18fb91eda116422e845f07ae3ea42db86550cc240f46e58e211c1a037c24d8fa4a07b0724042806101c2124481ac0bb0ec221647f8c7eb09693ea60e480851fe2372c71080df1f513fc60e4808500c203842489009213e36127dcc0610dde38c46e38d8701c2124410687ad817633bc3b085b710b219543d3866105560bd2145c5290392021400680610dde0a2c252865b0cbe19842db8b610e8236946e380df059a0be43d587ad109a20243c7876914fe02ec6c3849b182238723a0c6f11fe10a2e00686f90de21bdc81e87410dde40f432f865b051640d429481c91bf241f485380fd1a73003437786f307760cac37a86f70d0e371c2e582cd1b0e0bdc1068fb91a7140f61458529095612a470e907d207940d629481c9010a1bc437786f50dee42dc32d865f206a1164850845f1b5229bc80486871b32172c6c850359bf238c46d280e1092240d285bc085091612a46fc8e311b4a038481acf9b1b0e257c6e3428b9a6a0a2a7f8c45d005640ca69ac00d094a40d4068806d00de38a25b0c6f3054a00a47f8428b801a1be437886f7051612a43a0c45908ba00ac5b0428b83060b5c69a8529039206040428061214e38c407e80e109221d020c1c529039202143788183051612a4856c02b08b934d6006806b1a6a1294068903587261bd407983c8a0671bc485d84589fe31bdc37982a1054a034410990ac9a6b01ac0c0800d0df21bc437b828b05ae34d4254845908ba2d861eb8b610911378e2aa84b89a6b02142948e3101c20724030849101761d8c42d877d0ec221643a5806b001a061407b8005161b01d439ec14b02850a2e29481c9010a060c8508a6f1fe22c320c1ce3109221f520c0c18103060a2c69a8de3018e0bac39e8dfe9bc733ec00686ef0de6378c6ff83bb06563d546044fe98cc20be26f1c6f306f21cf46d58029054934d60c0808500c234d46f184af1fd20b2c17582e52146367c84d8dbb01aa00dc1569033011d3fa66f184a5001a1bc4377865b1fd2116422e84d1005603427f4cde3094a1bbc32f85b71a6a14a414581830302021400686f3214e37e46e383bb01be0cac7aa8d3905ee3e6c6088da51c3a0b347d4c49b1a05378e69a80850df21bc437b8de30952116422e845f07ae12240458fe905960bac8518fa921013fa637b8de30de212a422c86f908ba0f5c244802b001a2d826f1cd350a520a2c0c1800d0dde1bcc8538df905d60eec1958f551a720ef46f14d358a521bc43798379206a00a401580c701920a9469a428b8306) (ReplayFast.packedGroup 6 0x36646ba82cf017637cc39a87609ecf033c04286ef0a0e36346ff82db1be616dc2de86570c2239227a9c6f10dde1bcc1bc870b16a53d4625284ab1c413d362528e3c83bb1bc43798e251b5639347b6837903ba38ca6efc4ab1bbd39161e990169c331bc437786f316a615645a3476b8de21bbc379876a9c23062c00280769c13071c0e48dfe83031d9442687d70ec6216c3be87c10f2a06046fc4e05891e3812321c64301751f5671e84971c6111163ea84449c0b1bc4248848d202937ce03080bb0ec221643a58077000e33ba3b5c70b0ed5378e1bc81889b4300640c34181838e0314042801907a6062c1bc81809a5f003403086ef0dea1bdc37982eb0776196c32f832b0cc21a1c2db85dd0b9242748088d8499471a9c34f86ef0596196c32f85d70cea36241678dca99230cf41dd4c098de211725bbcfa101a12da62ff85d08fa71bcc3e98b6896e701840388d991aea170c81f464585d2191432d4b6f85d230420f2c07b0b7e07925b6c06120e11f56030909486f70dec84f46458cbe172c34343759fc60a8a19bc0610c890b6616c8e1d1b4612348328e2085b3104424a848f1b4a4194718429585a20b6c6bc41ed8dde1bd437b82e50cb6197c2e48b610d0d060e03086f31b0a368c1729030830310446d290650fa9031637880c50302060c7b68e2503da0dd414a8dff05b206f460442d99c9a0cdc16c849d010a018410686458b8633ba14ac375010a071c1bc829486eb035407090b0852b393416c86f11eda389424e806101761d8442c87571b9e340c14a8e3d1f9612841768c9a852b1bbc37a86f70de612bc333868316ee18ec5b741ed818a060472686f103063db4712849d010a36ac7cd8d8d05ba170c14a81ed1bfe071c1ba429583020a521bac6f11eda340c71241838302060c14ac0df1b9d060e0c08e3303060a546ff4337801e363214ac0c5016907b600680610dde1bcc7cd82e31f7a363415283bb054e0b74103832b04961e2c42c87a705e2373a0c1c0c50302393424c808500c2071c16f80bb0ec6216c3be879703063e6c6d5861506f234ba0c1c1811b1a03147268499010a071c0308dcf0306199c3328e3d1c9207b42118e2483db1a9c34f84110b86176c1ba87d283070b7c7d64181818a06040c1829503da0cdc06a80e1001e428a19bc183018a060414a81ed051a0b6483481c9010a018437880bb0ec21d943b48859109a20243ab87eb0fae20e40078dbb21020e8c6fe833721450bb615682ec8747157c3338645074218cc6f143a18de20e8a0f6c1c9010a0de470c82d720d2018405d83a10ece1c2c0f64741899603421d1c795079a1554825845a874341a416b806101761d8442c87570dde1bd437b86f31bae0e84257855f0d062ddc3348df304da39421d0c6f1215e391419bc2ad09420bb68358d72852b060470c80c50302060c14a82ed0de2033c22e83cd059641a40e4808500c202ec3b2884d0fae02d4062828d00c242048148d7e85db0a0c1c982ec852b060470c8183018a0a5437881811eda0cdc834808503920a3416c806101761d94426878f074602d46bf4337816a37da14ac0c50d3e1bc40c08f6d0d4e176c0c181c9010a003437786f306f20b5c14a870b16da2dcc3198b770e820e84070833687431c2c834806107411d062508740852b0a5406a80e1215d0a566ca820d05ae1bc4834806101761d843b1885910b61d2c3cb828f1bae1f0c15683d7194611e422d4183818a060c14a8f9b001e367a14ac0c503060a3483481c9010a0a5464882cb05c642046bf8dbb0b8635ae06f8d0299230a540628183051a06046b58c911a4f0b4c16e8d7899231bc437982a50062116c22f82a1054e3db483481c9010a324219bcd890b863882146c28d1c090a560c186f103023db46cf8295018a36cc6ba82dd20ee060437880cf08b2117c8048e08852b351467083371b39060e0c080c520d2072404280610de2060c06782cb08ba0f5c14a8f9b1b42366401e80df1a4d0a560c086f10306033c22e803105961bcc14a82a31c22386606f80e11f723f2c6e54e11818a1a7c37881811eda1a9c2ed845d07ae116483481c9010a018437786f301761d8442c874b0f861c2c708837516e62db43198b77099a15545af4e118df21bdc706c0a309111f0e0308fef1c310a5606287c31b65060e0c080c520d2072404280610de235ac0c18f9b201a02ec14a8f4d1ea2368214acf9b1b5236cc38586ef0dea1bdc37983750d060a546cc4d6b801a1bcc06980df01aa038485582a5005203442508dca830703141c990990de206047b690690392021403086f301761d8442c875703061f0c15082a5006235ac22d4d73806e024a6b5c45f054e324603080bb0ec221643ab8095014631f464885c31a051f0e38580c50d3e1bc40c08f6d0d4e176c37786f320ee35d42e1837516d9060e04286f10de636cc15082a5054e00c4109845b1ae6117c7e7803b0126328a0c0c529030235ac29481831b4a060416580c51c7641a40e4808500c20de43858dc701be0e8605d876703db20dc3e183a08307060416580c50a5238ec83481c9010a01841718df91b8e1c2c06f80bb0ece20dc3e183a1030214a417183751bf1060606285291c7607b46d282d920d2072404280610302383405d4181818a14a471d81ed1b4a0b6400686ef0de61d94426878f0302))))) (q (q (q (ReplayFast.packedGroup 6 0x622149cdbb038e005c6e5841120ca03f607e8d98802f381400b418186f20cb457b40ff8de231da00bc017016a12bc37a86f7002e1a0c0c080c501fe0a4c70480170ad34264042806101761d8442c874b00ee021403080bb0ec6216c3be80c5000a061a149cf9b20de15a40e382928ad31bc41468df71b3e199c7b68be28527021403080bb0ec6216c3be876110b21d2c7cd8017030203140be81dd0ed60a4a224c2a7088b021419bc0611f5d0a4e82d8d4482031bc437786670e162faa07fc4af0dea1bdc00b86830302031437886ef1b76370c6eb8f6d1b8e373c38580ff038e021403082df01761da440488390ece20dc403876310b61f743b088590e96031438585690c8e12c422240ff97ce18cc5f54017830212bc00686ef0de6005c17583bb01fe0ddc19a8dde81ff03fc00681011a5e364416781ed1b09040600686ef0de60bac1dd832b010a01842558d851c4a0b3c0e4895f01761cfc6d140ff801a370c25581ed16de34bc7e08d98802f060425780c5010a018419b80ff1f360ddc6b784ab1c1237dc6d180bb06f21d8c42d877d0f2e062c00b8fa481ff38240c084af066e0a4c0628085001a018437886ef01fe37dc6bf8f6d03da0b3c6fc8d9f017608343b18b6d10b6197c32a877d0fba0304330900f054e0ab41548c8b1ab20154052845f08920a240c440ff895e060419b8631018a021403086f10dde1bd437b86f305a202ec3b1885b0efa185c34385dd0e6a0de45a68b530316005c08080ff108e2d2c2c486c70b8a424c40d48478b922db46c24735895e02140308181066e0b4405d8765109a1e3c14981838896003437782e503da197c2db81828c2f021403084af03020cdc16880bb0ec6216c3be876110b21d2c70886ef030212bc19b82930cb60b942254293810a018437780cf095638246c28df705b602ec3b0876510b221343d3878f0c2e16dc14946179b0a018453f8182866f18c40628085001a018437886ef0dea1bdc3798dbb1b86071c7b684ab03da371c5b78d99208635e414a820d169a2d4c5b680bb0c2e19545a587630d0e1b1c42d85dd0b8a1df440d818b10ba040407f8846830312bc06286f10d4e1a7c37786f50dee10440c08683066e003c7d385db19d62f746bc85c314ea2f6a19bce09030232447cd906f018a12bc37a86f70d062d3c19b808500c21bc405d87610ec6216442d87eb0fba1cd41468d9f0cce391425a906b1bf11cd60c08c911f3641bc042806101761d8c42d877d0ec221643a580c5095e1bd437b8683169e1cd4708c3791a891cd637886ef0e69324625786f50dee06043418411018a021403086a70d3e42642ed8c910176071c1468ceb1b753246208869f0d4e176c84c84af0dea1bdc34187610eca2164426874b0f1e1cf467590b500d63242675c66717b9324600680611b2a42d403b807b000e052c125832b028d1cf6208869f0d4e176c37886ef1b7635e46eb8dcf0c8b1c2c2e18be083030cdc25786ef0dea1bdc0c082eb21790606257833706ee38240c043778dde1bd437b864483030cdc042800d00c21bbc0c0907901761d843b1876510b2216c426874b0efa1e3c6a283791afe37cc7da807b0b6e0cac0a5865f018e04ec0a38cea81fb0214030907901761d8c42d877d0ec221643a58283018a003437886f3208623a40c580f7000a03f403a873d19c906061bb8181052a0b3c6bf418186ee0cdc04280610dde02ec22590a105ca42140c0444b810a018405d876110b21e9c3778d75208a37ca1bbc5071b9d0cde19b844b001e38241bb4be39bf218545f14377818a0cdc7cd844b001e41bc042806101761d843b1885910b61d2c3be8c9106ee3516062808500c238425a7c6f10dde1bcc8218dd7169a2d4c31a8b4e992312bc37a86f70d061bc43778d9f1b321cd66d9866717d61c2c6d5444b866e033c00686ef0de6112c7048c911ff5112e25483371f36033c00686ef0de61cd41dd8335067a41b422582cd1a4d112e6938deb0896409a693cdcf0a1e33925b9cd4519c11cd625480cf018a021403086ef0e6a41e405d87610ec6060442c885b0b6e1fac3be86570cc212e42b68de31bfd1cd619b8f9b0a0e36aa19bc411095e0314353869f0dea1bdc39a86830bb61d0c19b81c7051a2f743338b731b752f7637886ef17d62f8c31d8bdc96e701846bc8fa10b863fe219bc735016a1cd43a183370506349c5b98d8c9a4f0a0c3a180c516e635fc7a98d9496e7021403080bb0ec6216c3be876110b21d2c062817d1be601dc2e18005051a416c0c547c39b763d4c6eb4743a132349c7d343378dee033c379817d095e1cd43a182a1054a084c16480310822021403080bb0ec221643a587eb066e12b4378845b08be11e425a86670f851d0e208869f0d4e176c37a86f70d062dcc6d943379af23f546eb8209066d1cd6067800d00c21bbc3798735016e07247048d8d1b9e0eec1958f670e8636aa7b3c0cf0de60a941508207054e3f9a39ac0cf010a003403086ef0de63d9c1dd832b0a0e36346e782cf01761cfc39a4fcf9b223f0616a8d788897021403080bb0eca21343eb876310b61f743b088590fd6031437783d30f82112c2db86571836198414484b90ad638627d4c5b720751cd606786f30e6a0a84153806101761d94426878f1f5e3e8600686ef019e1bcc1dd832b204235e239ac0610dde) (ReplayFast.packedGroup 6 0x403408280f7005e0384257848b002e0bcc0308183095a116c22f8251074241b404380bb0ec221643ab87eb096a12cc2b585711c320a2404a876b0c661f0e7e48d468ed71bc4377855917c1094600b818308221a7c35385db201a01843778e4d1b56363467d8ccd010e170c106832d029e094459743a1a01a038403083a10e7e021c3ef473f9b66170c6ba43a188221a7c35385db201a0384030873d010e0e8239ec6ef1b6635d4670870b065a2cba1d0c0bb0ec21d9442c884d0fd61f5c1d0473b85b635d2323c03920b1077600b81830952122c0ee8d171c663efc813455b9f661d2a222c017001a1bc43798d11088a367a224c017001a1bc43798d171b4a1116811819a83bb005c179843f02fd060e0e581cf19f63efc68d417f8112018437780c5017616dc3b0865710b219847f840c580c202243a287c0802f003400b80d301ba037c07080c51a5a372c05a82eb094a0ef45bb40c5802e037c062817f03061f0c6e74183818a005c06f80e102fe372c37886ef1b76375c6cc8dcf1f361c2c6bc873d1b86060c5f085bb0846374a0c1c01701be05fc07080c51b9636647cd873d0892370a0bfc17f094a005c06f800d01a61bcc37880c501c2060c6dd837911d203441748d790dea077457b83c50e7e417a0eec00d02fe129400b80e101be060c6dd83790de6031437880d311d20344174873a82ff005c07ec0e101be372a00bc445016a111407e848b002e003437786f305d60eec32f865b065619840ee817f1a9e097405c855b0c2e0bbc6c6461780c229da2adc6171b8d05fe07e84450dde122c175817e83bb0bac245800d03060b640ee8d4f18ae3692222c0fd018a1bc437786f3088a156c834864706f22d345a9863f1c99191e07e855b20d237fa2adc0fd09160034323855b16de0ba46a78d351bee12546fc455b81fa156c84d8dfe8ab7156c37986f1018a11141bc88e9001a1bd46c6873b15ee0cb41e28cfb0e7f0da40a3455b888a0de437980c50de21bbc5a980fd0ab62d1c37a90508e771aac34f8afa8e6b0ab4514464781fa005c37886471c423db43ea464781fa005c24d8e3c8c2f125c6e7444581fa11148348e4d093a12642b4c6f12029112e1ac8342888b03f400682d91912126c6d542d9891642840f682d88307372c6cc82e516c103f60c180fd01690bb67b685da85bf01847b341dd9b520b8c0ee40fd8306005c00686ef0de60bac1dd82ed088a129432f825d0dde060c1758017001a1bcc1dd80fd05be0b341768445094a196c330808500c236340e48fac888b362419e837719ee3d442878f4c85db03f416f82cd001a1bbc0c186f305d60eec1958017010a01847da87930f16202442c87690f4e02ec17c81c90cc23d3432d42df801a1bbc0c186f305d60eec07e801703ba129416f82ed18220cf45b942ed81fa003400b818305d6077425282df1bce1bbc32f85b71a9e3694353869f1aea175c6c8873a83bb003437786f307760cac0308da91f363ef41528d89054e081c1678fe6830703f4062808500c21bc470481831f3635bc05d876310b61df43ee844b03ba0bb4222828d1bee3db46fc8da1202d1116704856885db077422580171c12021403080fd03063e6c6b780bb0ec6216c3ee876110b21d5c06286f1088a37f41468e451bf23f2c25082ed191511160ee8e09010a018407e81831f3635bc22241dd8896005c07e81831f36031437886ef0dea1bdc6d98d9f1b52367430b8da303ba1c2c211867f1b5e19945f5461783063e6c6cf844b1c12021403080fd1ade02ec3b1885b0efa01b4062817d001a1bd430b83c91652059c0a346179f360ce4836444b802e3824042806101fa060c7cd8d6f01761d8c42d877d0dde0ba422586171bfa129432f8b6f0b6e340c6fb4617818a15a60428de288970ba47cd86ef1b52129432f8b6f0b6e340c6d144498d4e1a7c21185d2830738240c18568888702ec3b088590f4e1bcc677820706e9062615182a7201d060e704808500c206240c1907901761d8442c874b088611246fb841d1fde37d2224c08500c2111605d876310b61df40628de28887005c704808500c2060c83c80bb0ec221643d381891ea203f43778d89041a2db48204183802e38240c48f51001a060c6fb81ed1b3d060e00b8e0903123d4407e808500c20b4405d8765109a1e3c0c141898312110c83c80fd018a021403080bb0ec6216c3be84451bc635fa222c765109a1e3c3b088590f4e129403086ef208d110e83c80fd002e021403086f51b1237f410681c7088a33bc15485bd1ace390413983c48313104407e8017031212948328ca31b3e071c225418981fa005c3798d891b5237f416d82e50542071c22440fd81fa062405a42df85c62d820c4c0fd002e372c042800d00c21bbc37984a505d62d841dd865f1b320cac2db818920c235e416a8dcf0392190a0c4c00d05d61294377865f0de60eec6f386a70d3e10442eb83351b6d03f600b8dcb018a02140308dbb038e06246eb82df01761d8c42d877d0f2e1f7407e8dc301fe185c7cd84431b31185e6dd8dd7018a1bd437b8dcf0e16185c211867e8c2f1bc43778be70d4e1a7c5f5863308460a4e2e98be081fb36ec0e38189018a03f439e41899b76071c0c480fd9f3603f20c4c0171b9612946dd81c7018a02140068061052a02ec3b1885b0efa0a4c6e181ed2086)) (q (ReplayFast.packedGroup 6 0x21643f58555096d0626378800d00c21bcc0c4820f03360774017810508ba116c24584a108be349c12880fd01760bbe0438ce120fe36aa07ec76110b21fac07e82858cce12d2128c0611b6634043ee8cd2841f005c66a850f1a35062600b800d00c23efc6858ff31a42037c24e80bb0ec21d943b48859109a20243a587eb0fae20e40c48c09005e0f5c689803d1619062600b8d21093a342c06f86f50dee128468c86831a360e8c080417f80da1bbc25482e9166a0dda062c01703060a5437880351eda10f400b800d0de6031407f8d151b0a037c7df819b020a1dca062c035052a01c4378800d0de603147df819b005e117412884a101fb33dc2878e3c818b0a54038843d002e01846908d0b1a0e210424e80df1be63fe4009824c80e31bc47b68017001a018437784a92142302401783d71f3a344c6858d151a0e3fcc684803d01be01dc3a588590ec21e2c05d8a7f091e16dc2de8d190caa19d468f4035802e0bcc03880351f361f847df876b00e200d47cd87e10de21bcc006819b020a07747df900d00c2031467a8cc51b4a00e40a78087050a02ec8348e32818b01c401a8f9b0fc21bc4379800d033604140ee8fbf201a018404480c5041e02ea062c01705e63e6c07e80610ec221643a580c50c2a191c65940c58ec221643a580610c8e334a01ac017030601c40629099006a1bc4379800d033604140ee8fbf0fbe01c484c80c5006a05fc0c4820f892e126472641899ffa022437886f3001a066c08280f703ba3efc03080bb0eca21343ba818901120cda0c4c06119ca32dc1d08d7882ff1bc4379800d0336041407b8fbf0eee1cda01ac0171a421f846858d171a2a341c04484990306037c00b82f300c21bcc05d87610eca2164426874b0f4e1e3c01a8cd5065a190c1258633040e062201ac0df0de600d40168374806b01bc00b806102fe42240398d05006a00f4109803307aa344a0bfc00d00de01840a58141065634f412540c580e203147cd87e11f7e005c179817f01fa349430a90b481fb18f468040c5802e060c0389099018a3efc1078071213203147df82ef0d561a7c1a581dd082238b407e8d271ffa0cde153833685df02240bfccf50a1e38ca07ec0c51f7e07742088e2d00c205fc39e87c3010e0dea062c4111c5a005c6908d171a0e060c2e18089002e35ac6854071802e003437886f300e2031407e806d06ee0ba45b78d1503360344082828a81fb005c0c180fc83db184434340fd80e2031407e8fbf001a077437886f30336009c08287ad05ca0a5403081ed1aea41d466f8cb11b1a021c0a782ef1fd507b603880c501fa3efc00681dd0de21bcc0cd8027020a1eb4172802f052a07b43b9841b0faa083404380610b6e2db453f84970f2633ec6668809065a053c3bc47ad852a003437786f50dee197c32d80d105161a1c2e48d850f5a1dce679877319850a2e37c881a83db32cc3b98ce081fb0a5400b8d171a0e005c0068d1503da342410680891a16037c03086ef0306346c8098b6d05150316038800d0df21bc437980fd0336009c08280c506ee0ba4068881b81e603b40dc40c580e203f47df87ad03ba1bc4379800d0336041414a80c505ca05fc3efcd870fab33d46628773865a053c3b947ad802e060a0eec0dd01be40647dc417f87a6125404482951f7e018405d87610ec61d9442c885b109a1d2c39c878f02fe0774107c20f19bd077637886f3001a066c08280f71f7e0184106801d0072329c1968fb482ff1bc4379800d033604147df8cb319c207746ba40fd80e2005c3778d0b1a2e0b4404480fd05d2197c2db81830f5903f600b8d0b002e341c06282e51a12083424a808905a2037c03086ef030602ec67787610b6e216432a87a71fd103162088e2880e3005c00680610de21bcc067848b094a12ac07e8183018a3efc0cd802d020a0a9440380711c3a33cc66180890fa901c637980cf0de20034062819b005a0a9440381051f7e005c0c184a5019201c40bf85b70fbd201e83c8d6f1b311f7e3ef8da91c62372c04387ac82ff1aac34f86ef0dea1bdc32b82630d0e09b41a240718de6033c378800d018a066c01682a5020a03dc7df80170306129407e848b00c20a54038808701761d8442c874b100e05fc6c38cf503ba3312403c0fd1b1233dc66481dd829e0cba0bfc48b052a005c0c184a501fa018437980cf0de20034062819b005a0a947df80f7020a01c404382f30dea1f7c0ee817f0b6e118c6938c1b07920a240cf81fd1c32326a062c0170306129407e84ab0916030c06780611a16345c68c8d1505a202240bf80c508be118423185b71a2631d402b80a5054e306a39bc0611a0236cc6ca81cb065a3f1c39b47778de21bcc006819b020a03dc7df801705e6018404484990c2a35d46598ce1029e0cb409e8777106e1d9c05d80dd01aa34a40cf8c808f87005c0c186f10de600340cd810501ee3efc0308db31c9a1cdc04390690eee20dc3b380bb01ba03543e147e1802e1f8239fcce11eaa34a239ec69f0d4e10442ed8dab0e7e1cf239bc0611a02334c1d08d9480e3122c067806100e211246ba8ce101120cb405d90010e6d1f7e070848b019e0184062844919ea33143eec0870fab00e40a78fea8ed7072c6808cf50c7b185467043a1865a18f2128cfbf0d561a7c1a584110d4e176c37980cf0de200340cd802d054a) (q (ReplayFast.packedGroup 6 0xcb40f8824e802f17e46af8686800b0a540e38085000a361c6d28065041a0de4831801706f2361c14a81c70166216c3df800d18be01a40e386f5078a42440b7832b065a051c67a40b781ce124405d40b3810a1df40d480b71989005e6d28dc70de21bbc37b86f3058e325415680d914520a3c51b879710b61d8c05d85611c650016353869f0dde1bdc05984a520c603cc002813d01fe005c025810120a5005e0798295038e02140068c4300e21e44633820d20a6005c0b3885b0f7e01ac1bc81c7010a003434b86a70dee42441958141005a008407b818b0efe20dc3cd828f054e0aa40528c3f08f609cc1ae85ad048d03fe1bc8295038e021437886f70de60b1c0bf80ff055a03645148885146214a42208d8d0176083482e417f801a1bc437987910e6a30b209ec37901e61bc400686f70de61aa46258dcf0a52414c13882c51aa628a41588c85009602940d4842b1f2e32dc6df84f5167d001607986ef094a0a540e3800d0d4e1a7c37b8c471b3235d46d58065092e14a48298005009604061388425085e0b142eb80a509921952002c00d188e021464080d901761d843b1885910b61d5c3be80d9010a061c13880050b82023a062c767017502ce0598d7506f204f46c640b38166031483140fd8fd612ca062c065052a071c06280fd06f204f471e848d020104f637c86f50a5215dc70c4101810a373c07380bb0ec6216c3be81a9016e333207ec04b01de0a540e380850dee36646d58da901ce125c05d90530ec209c442c82c50fd609dc0528daf08be19a425a40c58df21bc437b86f3058e1214062837901fe03f46e58e3d055a14a451440ff8dee0b1c37886f3190a326c2948a290b8209c482940fd8de21bcc2318a2716760ab485940c58dee0b1c37886ab0d3e1bbc3798d99190236ac6d4852908c628ec59d8b830b820e54138834315fd02ce14a81c7010a00346218c63188e312c03280e7091a0de410680bb0ec6216c3be8797051e0ab461680b3035230c405bc0fb030902ce1bc80b28157003437886ef188630d4637879118ce0cb405540b38dea1be42be800d0de21bcc3c88c6718c630ec2b88b46815b1a7c35385db001a1bc43778c4318de316c3c8864518cd02ae3858b1880e31aac34f834b001a1bc43798c43186a314c3c88180806b175c32b40178efa14a40068de318a5003e00782d705aa35fa007c73b1b3d003601a8017001a1bbc37982e707760cd47cd86f500e20f2c0cf8fdb015a005c01a800d05ce1bcc37783bb067a40940074071806a040400bc035001a1bc437786f300e2005c7df819b005e117406780b2802f01c400780ab016e00d400b800d0de21bbc3798d071a16031468482e307760a94195803105be1172062c0171a16341c0388035016a003c05580b7006a003437786f305d612a41dd865b0656198430b407180e200d405a8035001a3efc37786f305d602ce1dd82f706561bc4379800d033603dc7df800f01663d540e68d408167335c0e18cfa80e3003c05580b7006a005c00680610dde1bcc6838d0b00e23ef417182a5054e0eec1038fb680e3005c68b800f015602dc01a800d0dde1bcc3f08d0905d60eec1958617016619843c9865b0cae202425284ab0b6e1f6468c87c11a29003e01a800d018a03fc038817f001d01c6062800d0de21bcc038819b005e1174067848b09521d0c07e4071818a00d400b8d071a160b3c03880b4818b03fc01a80c5001a1bbc37982e707760cf419a8f9b0dea04f40c48c170796067c7ed81dd03c202b665580ac83c302bc00b82f3196e36646428039029e0a1c7fb41dd99ca0b346704189802e34241668d0a827b00d4062800d0dde1bcc17383bb066a01b403086f10dea06240cd8c1701ee0f2c0fc80d1091604f405d80870112112209ec035001a1bbc37982e707760cd419580610eca21343ba81dd200604f20eec035001a1bbc37982e707760cd400b8648831300d40628101801a1bbc37982e707760cd400b8d0e818b031407fc1dd01be005c68540c5806a003437886ef0de6031416583bb065603fc7df819b05ee00b407b82a51f9e1cfa07fc0171a0e0b3c68540c5806a003437886f3018a066c016901f006a02d407f848b0de21bcc062800d033603dc0138035182e3efc37782eb0cbe196c1dd82f701a20cac145873f1a5e125469c8cf481ff00d40628f6301fb1bc4379800d033603dc0168fbf006a018437783bb05ee0a941958c710e7e021c05d87610eca216442687810eea078409e8cd6818b005c6858d171a0e031424b8d1a818b005c68b8089006a003403086ef0de602ec4af87650fc2342442682eb0f1e24ac1dd4035802e003403086f10de600d46888dbb0fea3efc0cd81dd005a00bc0628df91eda117422d8df7019e122c25484a108be1114152906f051a37fc04381cd01fa02ea062c017006a1fd468886f10de600340cd8105197a053c0ee8fd105e602240628d7f1f36367c4038615051a03fc589907a81ff122c24a8b6f1bed031600b80350fea2c4c01a8dbb002e1fd468886f10de600340cd8105197a053c0ee832f0e9621643b082cf0112018405d84971bfd00d600b800d006a03140368f9b100e05fc0c186f11eda10f400b800d00c21bd437b86f303123e8c07f8d1514de037c0cd8087005e117422d848b0942117c05d8e210d0615a43b086670202) (ReplayFast.packedGroup 6 0x10415b876686830d0435283488ed3157403b407b80c201ea0f0c06103c11d9e041900a815b0134056428581ce0a123b2c0671ff11d8e07084b28ec3020c7fb475d8de63dd201ac0cf00690b6614182d88eb306fc8434757891e1e523a1c0831ae51cfe3798f6e80ef018403b407980c201e203ac06100e9061604281848127020c0494291810e0a420c3c085030d10560338414811f020c047424f80ca093a048c0830121025604180948e7b2154424473b90aa1ee239cc85510251cde42e87e48e6b21743d0471f909a208a38ec84d0ee11c6e42c90a88e331f243de47178f921ed2376c7c90f491bae40688048dd320343fc46e7901a1fa2372c843105d1a5e421881c8d27210c3f34675908620522d9c8610b65192643088288c8f218440c46458f8e209a321c7c70fe118f63e387d08c7320244124617906e1fea30ac8370f09007642d801c8bf7216c3e545c190b61e1a2dac84b0d2516ce4228692803b1ce400e407381ba018403945b19ec627f22d7c6d50bf516b635a8f768ad31ca47c0453f8d6a3d7229ec6b50dd914ee35b85ae864f1aec193426380da098a29cc6ef0e3d140e377871c8a031bbc38c43878de60e1a27fc6ef0e2d13f6377871a89f71ad437244b78d7213f224cc6f10a751126378853c888f1bc429f44458de214e20a0c06b0281051e0358146829301ac0a4414580d605120a1c06b0285110e35b85ac88831adc2da441b8d6e16c21d1c6b70b650e8635c850287131ae427f43858d7213ea1bdc6b90a010c9635d832486531aec19443238d760c8a1bcc6b50dcd0dde35a86ea86eb1ad437443378de60e22197c6f30709060e0e38182801b003422342f982ca415217bc6bb1ec10bce0368f2a85bf003463742d7801a319a14ac00d18c50a4e0068c5e851f0034625428d801a310a145c00d187d0a1e0068c3a84a3003461a424d801a30da125c00d18a5083e0068c6a841b1c9438341f185d6352a0f2c15f03c501ce80d807283c315cc0f241dd8e663cea0c5c2d101c60bc20c4d0070f2d01ee06f807a830301bc20d40bb90121f1204bc6ff0789018e264847e801f21643bd4005a0a600147df800d001e317c6fc8dc719ea09ac138829500c6361c6b1832d0412092c3c988090eba418c0cf8c95008b020c06c82b70082023a007c17d05e63efc355869f0dee022405d826b04ee09c41a5807120c6067c164819d1ffa003c0c080450b8223e404486f10396025c7d78497088236341968a18812f1a9c34b86f70b5e039c06c8c7d1932327c63d832d085628742ce8c8c808b003c37b82c900e21aac34f834b01121bc46bc8cb7190a354c6cc905f008a0ac4104824b14321e4c21f88090eba025a0c0c07119be339467f8cdb18e6329c2e0820901b200fc047875b0eb2213442d87890f1e1ea4114824d0bbe0bd205dc00d0dea314c1e48089033a067c7df800d189630d431c8c2d18620b4403181cb007e0604047875910b61d8c05d849718cd060600682a7055a3ff4623417f805e103a09ec00d189d02b637c86970d5210ac27d813680e3018c0328cde800b00340028071186e09ac6874071800a003405680050dea01c413583c480e304f41bc80051f3600340b7807104ca313a038c00d18961bc437b86f3187e0b14038416f801a1e4209ec0051f360034623826b1b3904060e980d0816f00c420740ad98a609ac6ec4005800a345c04480ad1a36003461b84250a0e3452056cd111a0e0a5468c8d110306342c0328d1b016e1d8442c87a701ce003461b86f5078a0be433482771a3d00160028df9020235fc0428e091bfe125c2948dd9001a314c34b86a70dee09c409e842b1bea16cc0568d591b76003462986f10dee367c16282a914ae1674592413d9b76003462982711ab2082416780650dde1bd437b8dfd01ce33bc2db813d05ca09dc3438656827b36ec0738d59001a314c6cf82a9201e19a45924101801a314c6ff8529020209dc6ec4101851a36ec353869f0dea1bdc33f85d31c0619945ee40ff85ca197a056c42520c902ae33484b8800b001400686a70d3e1bbc37a86f7078a02ac62f8d871b8e38ec719870b04ee19fc2e98e370cca16ec60f40ab8dea0f148318005001a1a9c34f86f7020202ac6218d8d04ee19fc2e9813c8157040407f86a70d3e1bbc37a86f7015609dc1a9867f0ba604f472486650b762cac3e940ab815a0d4c055816703a601bc0a3413d8de21bbc294870b17ba2f9c3198be08203003434b86f10d4e1a7c37a86f718de3654726816f04e214a413b83530cfe174c2d78e51027a0cb468081d3020104f65888b150bbe2c3a080c00d18de01a40a340ff9bae373c294870b001a312c6eb8d790de21a9c34f86ef04ee40bc1494071855228a200bc0650499001603886f7000a0b9437982a520c6081c14a86ab0d4e1a7c37786f5019a074c32f865b069616dc00b81d3001a310c6338c3500ca093419681f080e31bdc00282e50de60a8415282130592418c075802905060a540e3808505b2034425284ab206e00d407f80710de60b9415082a7001a1bbc6218d5708863ea480740ff801a01c4625403589561294353869f0dde1bd437b8687006902ce032909680e309dc82940058dde001406680cb0cb6197c35586a70d3e1bd437b906303a60d2c059801700e102ce0e985b7052a35d46d58ce100ca)))) (q (q (ReplayFast.packedGroup 6 0x2240418719123620544838a6f08da226c1f3862b12a12216100896b0112021c3f18649110924ae23a89690d6a0224041872912561c1a587c1fd0af52c362cf8aff8e7220b257dc7290e0d2bde311868694ff03b405248158c5a1fa6537889a8e33150c27284b688eb258c38c89510112020c40688310dce20544838a7f0e32254440a8907101a20c437586e70fd211d4044808307120f942364815902a2144100896b15421c644a88af7123617742f289650c4a1324343872f0a3a24f257bc71912a2203441886eb0fd211d42a783fb06f5205638c89511056205253fc91b07ce11b229ac55f0a6929de272837a943b08044b58089010e188c50e4a758c06110a537c391071e230c47b8307032a0c940d983bd070d23e60ca81b691d31cc433f485b90b621aa38cc7190a2e24f238cc7e90e3229bc48d88f911d129be20083a091f31fa40fb88f8865308fc1944a578e5e1c1a47cc369010205ea43bc72f09a6160238cc5490e32246c40186e50a4221dc101820112d6022404388f9143b22144b248f989a6070242cc6e50c3d211620383a28fd31fa4422892910b224f408a80850112153447c88c3071a23dc379873303fa1c1c35c86b7123625443ef84e110021fdc2c084f7098e0f9c48347e990b224f43f48965143a226c1c888f91185287638286fd040225ac04480870c56258c4a8863510d61794415883d12bd23e609a8129123623a629088768fd32114494808501121fa4313883111361bac1c887df11f12116044808311d221144b2892b8c461fa4312862712a220c4483889b0dce24aa474c8e910b224f450e88f70a82215250ec5410de20e34461873313fb1aec38348458dfa23a442c893d0a8208044b58089010e258c31a886b105620f424c895f0bca254431588451135257e417866a925711b41c883e711f3230c09a891a91d31394289891a910b258c435c6350c3921860fe83c690b3216428e891a90bb151c42a485b8c921f8a42cc12b0a4621da42ac195093121362a883849097155c2984475810a022426e84e508e9211e39883ca906f17ec3f648238e621c1a100c72704012016099837a86fb16442c780328403080440186e50dde20141be870712c61adc411437d8402200c3728825100a0804401869306fa24f404480830c5220dc483480586fa153449e47d98112021c30e44d98d2a1c1a100c0850112201426e820108eb14cc494420188ea0df449e88050d4613fc328865309fa1c644358085010613ac276818109b2112422b84cd0afa07543ec80d11cf639dc100850f028639ca26cc6a309fe13f40ec84d8900b0214044884712361f7c494847506fa24f438c886b0932063c26c84ff0d2a201226cc6530ca203440fd84d90af9212632980d0908f1ae440241fb83f607ac068480588ea0df449e87190dde1c1c40286271252226c24c8845871e065447b4843826a0c9a414c12b096d11d61be893d0e32201449484751052111223ac47512362114254865905d6210c27e484589fe210e369851312d1210611f8322907311ac331861c90531a8c27e84ff05d61964252857688eb0df449e89650d72139422288290d7a1b4c4b488410dc6214439b883908ea241a420c5e512a210041c2447586fa24f4377870708ea15da41cc089010620de235882f895e15da414c4e5088a13f427f82eb09521962402c08501121fe627185328e33021404485410a9224a43ef891a86fb201437780850112258c1be87070d761ae434e86b71186246c4a8838d101a23dc418873f0dd606543ef892886fb1fe40428089010e20a441988310e321bac2a389290a661a4427e839306f920a64b187f90112021c30e88198c6213fa1bec37d1031209e349880290370c1c19748058ff20224041880512ca1fa431286230c4e20c448389510dce11b41f3891b11360e3c1c888f711860c1c1d581350a020cbc19382e504260a7a402c7f9100a206a412c963104720344a8481d8112020c3fd481b8112021c40a89510c56226c4b1861d0c6214041c78819875623da40ac80d12c5204e1ae82f6901b022404387e6900b1fe4044808310621b9c402862d11360e3c47b8809875613f2403c8531059201648387fb896211aa3fcc6d30a2e25a23fac5470e0d1fc626c80d08fd30224043862312a2258c3f3c5870c3d1f9639987068fc30c0c1ca837c8fbf138429947dd85c60e0480247d981d603423ebc45908ba0f5c7ad47d587a61f4e20a855b00ed1f4601e87cb81be01da05dc8dd01760e7a3e4c54d037115fe75385c31d4115e63168486838315fc37f857880e7070403947c78aa21c1a3e2c73d100214b23e1c65109fd1efe248871a8f7b01ac0ed80d08f731c9427e47b580ea1eb67f68090820301ac08047a781aa00dc03a47a58c4a1c1a3d0c3a901a107c60ed806b03e11e6e211827e8f33119c048479782320e44047467b8ae6078a33cc67b0cf21c1a160c2c10e0d1e5616785bb0cca3da400b479385d619723c8c6fd07951e3e01682468f17048c11680328f1313d408d47878ae6278a3c2c3d5030106161b881848eff0efc3834217842e091a3bec03b00ed1dee25181808ef3134c343477789921a1a1edc0ed1e9d0f661ed83d90d651dd60e4871a8ee71c847ab47718e4a3cea148c0df059a00ec154820b05221da43cc476b8e523d621a4c2cf01b2) (ReplayFast.packedGroup 6 0x1e8e3d1888d0c261454436836f1eb11e8e04280891f2e1374272853311211e7e47283ab12211bb63cf88c90dda20cc45f87a3115e18b444088c7101a161c4168d251a351e8e45d8833117e0224041846b0fc619243d149078c26241a45dc833117e1e7c4648d1f115e12c468988ba9a3f1bb43cf88c90cd218b444088c7101a161c4168d1b856a1ce42d04d13895e20e638286fd0aed20ce3cf88c90e0a1bf404480830c52231c457883310621b9c40e846b105e22ea419c79f11921bf404480870c3a30dc4358631107208023d1c80d118d1e7e38280890106189431188c7115e22fc40688310dce1bac68f846c8ddb1bf404280890106021c3cf88c90c4e18943118881118e22bc45f880d106620c437686e705760e3c235846d115612bc2ce86110d0a3c3476684a9032a11623cfc6fd0112021c46387a304021e7c30e886b0c6220e23cfc7a304021e7c46386fd105620f433686310c6a20e662f88d08f471e7c46380890c66344c61b479f918e1bf404180870bba349445f862b0c522204457879f05760e3c11088ab0f4608042f188cd06d63d623d1c629115e1bf40448083010e163420d83e508da1f8c324861d10d618c468d88d08f3f022404180870f3e1e8c32486e7107134962ee85df0bca080469288cc9a3f021404483e507ce22cc68f83849a4f0e1435184fa8bfb17f4692c6d51895347e26e84e50a6622da68dc6d91a330eac2804c7d876231f2689c82b107a19b2688c6b1068d343e18383869a1712a417286588ecb001c3b24d0587ce2ca2681c6cd0d861b246104761806e1d82680c4e5093133fe2ca803299f70e345b14cf78e621a0a67ac2191ef5190608586408caf084413146558caa033c32b46478b0a246c31b864699e707d439383c6906f123c1e784670086036c28a851907d220dc2594cdb8a2a146428d8ba898d71b042c28c6b0dc5245628985171229237666d86e2841b1bbc106479d9f8a1e7446e4cef810602247434ceb81ae0242672c6ad06f5326664c893a99c30adc049496d8b1a110a16ac2d512d9337e1c688fe99b716cc42745d98e62319a2eac5d90d42175266bc67904fd3356391870699a71afc3864ccd8c5a383264cc6d919311f4e2a18706803b2284465822512b5006e00e8074800f006c00387d28b5b1b4c2d643eb87d617ec3a64cc98b0a167a662c62b1ec9330e36b835706ed32f63158706996f423c17a4cab86d632aa658c6d3196132ce037806b00d2397c2858e6e99631c847c24cab80d601bc653cf190a163afa651c1551cb9327e0a98ed6993701b4034827e993301bc036864b0bb132461d583c8991b18ac2204c8b80de01b4644c58d0bad3216036806b07620d023b2c765002d02e620a80b9002d1da625987690fdd1f0e39187c298fb1b6c2804c7b9e8e029263bc3e10d6505860b081428d031a0437e8684840b0814267857c98eb06d43e48105033531ce26781fb18a531c6372880298df0d4c1e34c6b90a220442cf4c678de61c1a631c64b18bf1b6427f4c5b8bca2a823bdc4370ef610ea347c68f0639315e2c3859e98a715342be435186a23e4a5a7c6db07622d3a627c1d5154d1a2e2ab8c4f0d1a1a2c30c8fc30e19313e2ab89511875312e1b58376988f1c14621c1b50366014c0524c1f8b1a307a61fc635161b161c58686189877155c2964c378c66162430c4c358c5a028c1634c3187e61014019417f804205fa616cefd1d360ab47844c1f8be6110a1bac72d06e9306e10183ca982f02040bc4c119e621c3a374c6e90b692fae2a9848497c718c42804bdd8e0a0b1a5edc3951e652e0e2c385a096ef10fc2964b73887e187a5b7c4e5088d2db638281b496c304e41994b4f8e4e13f25a6c0370fab12543ea47478e8e2192297c5570a5d1d0e01b80751fda1d0a5a5c1f5078d086e10d821d0d65237604382cd11b92d1e04484970e3515ce2b685731db12cfe363870e96770754068429d84260a7259ac4e10a5d2cbe2f285a516573cfc3714b298b0e168a592c8070c352c66336874910ad2c5653d852e96270aa47e24b1180b204da3c4c0470f112a9e17180d08edf13d403a876f023511f623e80a50c4e136a00ec01d0e9929be02e8032946f1c9427f4a1d8b261b743594189859a0bc40c48fc492d712742dc841492d3075c085814892cb186c4b1c39305060cba4a8c6eb10d2200c37286350c321a24386463f874a0c3419745618ac218fc386493d8aa6028c0dc492b954e0e4451b492995360e44515491b8b0a1682323c5c70c8e203a41ac5851069241e1b5853c8fd304a43f44825825e1fa61af83248e5715241c244758c6a1c3a100c201127a153423a89690e562c3a100c2010a22246a100c089010a08044b587e91252212c40186e50aa2209423a8969143a100430388f7870a230e35684428fd311d44b486b50de2151c3f48884902b13947cb47e98fd22594100896b0dfa20544a88a1d0dca258c4338635040225ac23a896906d618241e2837907261af438748158fd225942a3820112d6022404388150c5a258c483886b10621b9c044808308da0f941f3891b113713941c2481588ea25a444d8391071e230c47b8361032a0c1c3ae82f68fd31fa42a386f112551fa62a386f108ea25a435a881512ca1ca438386270fd120562a386f108ea25a435a8815110b1cb43834815910a)) (q (ReplayFast.packedGroup 6 0x1ca43078afb08e61a1a57dc6b515f534a642c884a9a4b1cbc2be4d218fbe3e0c3714aff8e462bfa42cc58710b2200a68dc6f31046122434e84d10f420e1a68bc69d070d12fe25f84a919ed31ce1718c73154d341e22885450146345c68d81b7093213b4164821300b2341a68dcd1708a2064c0518d1b0591347e08b89b89a37084c11c8d06910b1ad44424d17814615140ca81b509321ac47a483c1070d31f60ca8c7c98eb31d468a4bbb8c662eea68ac5890c761882689c73d105a187a684c2130745341e15280c7006533be1fe83a2899717d429d43ff87fe122207ac4cb01e933ae435863519c31b94666c8670e1d31f624c869b104531ee4298aa098eb1cf44164c6b8c6e2cfa631c6050a752bfe26c84fc92ff08ec220494595fe168249cc6bf1e81239611d82c891470b943404807900e21aa44fc50309fa1b646854897884209f2441c2e50cb5215635f86c515251da607087689073153463a481d8de631ea3c5c23d0f15078607081e08ecf03643b346478bbe191a3cfc5e118d5079606e81e4850b124c142404180823382345c6350d1511f6076847c8f33036c3cc4795807e023a29ac4e30a691de639787788eef18943bb47658a8e344a385c543110519c601f8cea8c3b154c666416183a605822bfc36d06e910462ef891a86530d741944351810a1bc40448d171eda34540438d091f36341c8508d210d4e1a7c45142bf8e4e31f2150c12906a102c63918c62815f189c31280a7015e030c052892f004a116a057c6270c4a029c4978458814f22ec44880a4802b015412340138c3a1bb40448083103a0afc00a8ea30026222404180890f3e029c05880af054e18ac4ac897f1d25004e15f80850106022400a8e79010e3a3475186ed0dfa189c3118cf519de004c067829f0542084c1c08e811d3e104475385030afd104604480830ce219342558ea5040216f47504013857e0054041808701123a343138cf519de1bb438287010dee029c009870b082219cc33c8ea71d4a3a4c1c887948e17020c04380891d1a189c0428e790dfa030415083810d0b07e41e4457f8e16257411288a68823020c04484111d4201bc37e88390c221a12208c083010e0224746862719ea1044677808901061d9472a8069107215fc10085f90ba920e631380850106022473c80871d1a1bf47a282e5070203440e883c88ecb029c05880af0112020c3b285bd0c223a9200ac6ed0c3a20e444486ed0c3a20e415f879f08be1c14041808710aa227c25084a9094e3a2c04180871d22225c05380150006020c04380770e9618447d9896b1d1d227e15f87050dda1e7c22f861d1072215449c845890ab02140418cf510aa033c25484a7053e0a84018821d08b6065424c8e751cfa39dc35188a290ab116422b803107be215415148979ca63a2413b86809123008c012888d853e033c22b47a38b861d9215fc6ed0c3a251444680ed0e0a1bf4075857d103a0afc044808711223c0c7808ed50ae21e8a448c0c10e0a1bf41508d130722227c44b889107920eac2ab88a6911b207415f88890f3e117c05280531c2a1c1404280890c460e4447288991a26203444888310dd614cc3ef84dd06f62232689c19508910afe3cf80a7016202bc0448083010e0a9c3158627057e25647818ef912ff203441882f50dce1ebc23586430ada12e24a2c6ed0c3a1e7c22f89450186116404c88bb127125163cf845f10720294011802508b6115c067829f12732394497c705123f065424c86b1071524763088434907320743cf845f0e0a1bf404480830c56189c4ac880d10621b9c236846b07ce12bc48f8839128a0e3444f88fd110624bc22c8557095225fc1d58502903b0e4440e48bb8182030c14f803108ad228e2e185db0401227e1c8881d0f3e1c1404280890106228c44f86231132203441886e70dd611b429883e507ce224444d888c91471e7c38280850112020c315862712b2203441886e70dd611b429883e507ce24bc44d891e903b25bc313889c8fc70224794892c8c3b1bb430e88a312821f8c288891c8fc718743cf881d124a1f8c3fe8705010a022445d888312ee212c4964925871a23ea472c38d0722221a45dc7050dfa0eac45d84fd0d461a9439f819d096d2356352832e91770eac37e83c891471c1437e8b0e905f227431589548f470e4444b461d8f3e1c1437e80850112020c1c8861d0f4618ac41788310dce1bac40e846d08d60f9425788d507ce20e448b838509ba13942998924905f0224043880d10d625723d1c7050dfa02240418087114e21ac41886e7103a11ac41788968c3b0e341c886fd0f4618ac44383ab0112021c28184fd0c621af436c86d30c3a0804451882d0bc61fe642986e28f470e343cf86fd010a022404180870f46187c41886e70dd62074236846b095e23543fc88ba91ab24e4463c1fd18a522ee38283e7107223bc492891711070654680486d8d4a1cfa3d1c6fd0b12161c10088f30db220223cfc79f0c5618a4436479f8f3e2414316839111311e7e3cf87a311061894444c391113d220e3d1886d872222223d1c6270c5a242a3cfc6fd07221e8c3168909101a20b44298907121e17941c686e315421b143cf897511a91e8e37e8889113a2034416883110a61bac3d188a30bca0e343718aa1110e1af436286c1114e220c10083ab06a60974419c30d0685) (q (ReplayFast.packedGroup 6 0x3fd4509435b86b60de25e9c6c117a529365268391157131de3528c4a923f151c48f489187be31da446c5890c761862053c88d1122029c0ca81b5036e07d409b4d878722293215cc82d10621ce43738d05057211b26bfc547032a319c34d84989af30c341d283869adf1b744194d6b8d4612626b1c729094212a47c5488d805a00bc4464d4f8b1a17bc29d4d4187c20f5c53a4d218942346e25486829a0f30c42214ccd89da066424c4c7d8942115a5e9c5e10dc52f3e1db86db09f92ece2888bf2973f0f74253845697371ac41c348d58de6151c63e489f84760b120eec8d509f9049e683889f03ba341c09341dd9a0e0774683837e97330f7c0888f5f08b92d4e2a7847109420e1427384e508b91d9e021876695d73cb41c284b707ae2b86092803295b7157c2964ac588ba128424448058a9e10244024aa786a60d0244fc0a30aa614e441c819b036e06d40fa8b11059120e6016802f054a033c22e47b383fa20e23b8c38d16b114e606580cd1ac5133e39981fd098e314a226c38d16e10e0e0178025026d08161c68b5283bb028c2a98731097e0b2422e8fd9005e0f240fa81e91622066c0db4127824e0e0c14b80a309b20a0c21e8d4b040a077447280a3050614e43b884cf0d1621ac2268ba0899f2ecc2c385e50fce20b439c84ce8ee30a0c5d78ba70fce20c43758f288a732e6c5cf8ac51731113644f8aea83bb028c26c82050fee10f40ee87710fce1134435851d17e9113628e8bf083bb0774226886b105620f4575851d1791113628e8bd283bb14745e7412787060a5c05184d9024e1bcc2a9843d1a9622141028bc717862e743458ba8824f0e0c0ee8299052e028c1418d4b11ca354c3798553110a13647b6843d024e1dc430f8587182621ac60a41278de6154c44280a3087a2f5c5f48bed10d620b441587b3107a14e42ee85df17be0b242ea8127044209744ec8b17022e0c7617f831c87070e0c14c829701461364102844d174a049c49ec523139d049e0518553024d1fde05188e4889b028c26c82050a3a148422644d9805635fa226c0a30aa624fc4f0812783ea24f40da8127023a063401983d7089a1d0430e44cf8b420ee611082c887071bcc2a98383110a2efa1c1c2970de6028c2a9888512e208142888c0086ff0a5c5538d1b097e42b20eec2970de60a0c21e837f0d6e361c1dc84d90706133c3fb81dd17791fde21e87710c3e16243fb886b1a811fde6ac8ae48be32bc46a78ad4899f1adc3798ab115922b1c56581dd19990e0e6a980a30aa63db421e88c5157217c457683fd0c3a0e0c25084cf1add13662a986f311090ee61bf8d871a950dfe14b86f3050610f41dc837f09b21fdc56d8ae110561dc441e8ab515762afc55e8aeb8bca14e2570c61f0b0e2b844358adc95b72b0c5648ac715962b162f2886b0a72227e324883a8fef154c442477189c2028c2a9843d105a20c43fb86eb0fbe05f40db811509ee0f9430e84a108ba00ac01780251ad514e631a8c3f0cd60f94257861c89b31bcc0518553087a2b6c5628ab915d62bbc4428aed1af21afc2f2838302fa34821c1c1b503ee14844d242058aa607f43998205036a314c0c680a886ff0ee43798283087a0dfc26c83830a7236543b88d99156a2aec55e889f150d36666cc8d9d1b3f14745664d9d8b0e187c41688530a3a2b4c54585e50d8a1b8a6ccc4e10146154c56f85870c3e20b441887f70dd61f7c0be81b7022a13dc1f2861d0a22131c56a4d9595862b245638a89113f161c2f286c50ff2187a1c1c2970de6028c2a984a91a16117436c802b005e00941ef83e107ae18746b5838307021acc37d889e9ad706dc0da813701e6079e0f380d089b30dfc55c851315d90ee614b80a30aa60a0c1dc84d9154e35ac4588d1a9ad7154c6b584cd1b1b1cbc2bb4d6b8aa61bcc57d843d1ad6216428e88b91a3535ce28e8ad690b32b7c579885915a935ae2a986f315f62bfe6af8ac8954f1bcc05185530952117401583d70c3a134433b80d10e0e063434e81b503aa0e1a26ccab91ad635ca1dcc6f315fe13641dc838108ba2a9c0db81b5005e00946c4c1f3026d2b8e0c681b48be335e42f88ae29b0f154c6c2c6f310471adc4114d7f819211726bcc7c3157114e61db85389aeb17e433e4d738de6154c57d87c3099a1cbc3414d1b8146154c67b84bf08e2134468d8d6f831a03426b5c4a90cb611741eb84c90c391dc639287710d2a13fa4afc73312bd359e39384fe91bb162436088dc8a731b6c29c4c758b121b1c63a421d843a084c29d4d63854a00c422e4bbd95622ef455c4ccd9ab2357c3458ccd159d357e28e8ac09a8335645744d3d8bc6350463dcc7b10c93336363863b1a2a34f43728393199934f627085890d8e345441688310e7a1bac17e8d3d0fbd35661fe8c1e9aaf17943364d538952196a5decbbd157d1fe63fc882c9a9f2b243458af290b3216469a4d4b8e4e0eac44f4aa788ba00ac5534d3d82fa0e1a2f8c5f10b1a34f26a3c82b1a8b20f43354ae395a22bac5778ab9158a2b8c2ab8d3514f6350636386370e192ef655d868b15652ed65da8bbc9a7b1b542e84bb58c6e2ed269cc6350c762eda1bfc6b50da61c8427f84a908ba0f7c1f0837e9a6b138461d47c395a2147457644d98f861c8c26c4d2f8c221a021bfc6d30de61acc1bf84fc87731bcc1dc8afe9a5b) (ReplayFast.packedGroup 6 0xe446ac8d4b0b5e18d4345843f14860d5c50b86c909c60bfc38688632126162428c8a3f13121b542bf45af948229f421f872d0b5e29c26acc391120e29e26a5c5510c52121c1c283a10d5a1ac40d1875d108934be28b839a9653154459445b5825616d257dc6dd04ba16342fa85d28f1b188c2a886b70de63de424386790886110435686af0f1a1d721cdc39b1b8523de3118afa87370e6c6e74893874a0c341a5883306aa050a1cdca6507362bac449839114ce28f41cec43f0739224e2b083910e5a29a241fc4431b4211021cdc40115d613642a8839114ce18d441f8a3d087e18d4449889506e223dc50d839b0bba178c531858d08360904117896d9e5a0e1247bcd790c7e05f41418f4310621bac79b885389ba0e1241fc6bf0aa218a47bc84af12da20fc42988f692db34bc3358a630bba25b26a0cb19154134be31b85e30cd52bae2a886231b0923de37185dd11ed1fe63148d588ac31adc3148c7289b3154438584d90ff21582538c5570d161834538456188b600c40128aea873b138c2af89510a590e6e31a86cb15423ccc4288857109e0e6c1ce882b0e923cc443586190cda19ac2b0858b01ce1e72696c55f0e190f8635683e095b7138c56d4d25861a0edc1c34d21861a0edc19740a78a8e247c053862905c5346e31f83a51b3134261eb845a8daf352c39386d699ef1c141c24b2b8c16110a3fcc54f080e2cac1c243e18a9e101c1bd862909b21abc2c883e10bde117408284a10ff12cae314854f080e1ab435884e7074611743ae84a10912068c1d04b2982560e82580c62718cd2ad63128c7294a705f41c9871114f6212a524c6dd0b2a1aca42cccf5065d1fe62a7880500660f5c244878d83460dea2f7c38b1ee20e1a057c5ef015e2924341c6b90c4a153c2ec45ef8e1602ba2edc591045e14ea1bfc6230b1a17bc22142b987ca2ca2093c54309ca017402c837a815f02bc15c8ab91b0e049c59542b985720dfc37986251a590ae61bf878d08b212a415c44d18c7622347e18b3e897f0e44529437f8f1a0dfc311881d1a8212fc22e44cd9a120a7a239cab1157e2acc42c8ab686ff02bc3c68b2b0d060dfc580878d0c4a1cc41bf84cd09b2176c254845d006233dc3fc84d108e62ad434e85d899ef0e9c172832f0d3a31ca3fcc6250cbe17e43ebc7310d0d176e3c6862506fe133405784d91eda10f43eb84a109a211cc22e85d900620f8434e8695156a0e9c1978cf50bb61fe255ac0d1053e0ea419747d78c4a33da1bfc62506fd1a0e5958625099a1cc4057878d087a2ac455e8abf156a161c09386831566155c30687d71aea2ada595c78d1493292422c4b0187222942524c4a1095234ba3fcc3911492294c3fc8a4a90b3155c306481d8c46350422d47f98d7e17843fc888c8faf18647e18cd28f872cac62b460d911a3f0c6d940af815e1336391878d07561334281812709521162266c7230756140c0ee84a90ca636bc22e41278c4a049a057c78d099a189437e80af08b2128446340af8f1a13343128459095202bc15cc4a1057116d60fa81b88573183434040af899a189c3e1843d0f1a133431380af0c46189422c845b07ae00940188247019e0a7c6b982b90fae18fc2da86bf1ba613846df839109e51fce17f8b0089e7161c51e8a1b07ce0bfc2d984f30fe613da3ebcdcb1bad0ae63eb82b915aa2ab45088ac910b2155c1f382af1dc10ae640e8d5f1b7e2aac1f382b90fce0abc1598e7e903b28246df8a068faf367c56f44cd8f1a1f5c3c684cd103a1cbc46344cd899a34843e14d098b2234223e1c7c31a3629961c88a649a37147468ac39114f11336266878d0faf1bcc69687d698e71bcc7a347d79ac61162387c4e10b1218ec363888d1a2a20b4431873d1b6e1c3a341c81d0d0513363c68da3103a13343eb481d894236aa3ebc72f1b521a0e2a58d251a36136422e87d7004a03ac40e819f0d3a0e2c1c381eb18e513366d1872f0f1a36a426686830952028c3eb4da98e5e23526d1c78d1b521adc6a0845b0aa6176268ac58909c21ffc41590930fbe368c68a4dd990d236ce31d86c70e1936a63c6843d1a4235cc6d985131bae16d66ec84e10b6a0e446d445b58b0e200c37586e50fce0e44141863f14460bfc36585b49bb30e4452e4dd7872229b26e9c51d1b9f0e4452a4dcb8a3a0e445304d6f84ba35ba6d9cd73087a144c56f8ac915aa21642c384e11a6a155c14188010dd618fc4348a911f1a1b2c1c98db30e7936fe27085870d7e34d42ab880110061bac39e86e510d20bf43f389631f2935ce6b98dbf1b8f0e445404dc3872229aa6dfc3910a3a29aa6ddc39114bd35ce6b98af29aeb18c46ba4d218f1a1cc4690812708b10dfe1bf8c349b6f0e4c6d9c2fd065d049e0938c349b5f00c414f4dab899a11626d1c2831b4536a652e8d3514d1369634a86990ba1368e0be892f85fa0e2a46acd2108b11e3646a86270c4a24ba36bc3ab03b913ce2c3831b1a0a13cc3c64357861a18fc1d286d706ae33d41a142b987ce0ae2666c5590e1924be38280a7125d1ca62c286c11fb9102e302868685c71514666844f032a247c24c86ad0d621d741c383a305c611e4205829f036a1ca40148c4e9b431abc3ae4d9d8dba0d1a6c4ca7907222bb2394c09b036a36240db435b8e520d6a6ccccf5106535d62648d7486b71b5c307835a9b2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c11a80a706ca2ae41b6851f13490236053808d01ae2b041b28bd081af02340d28235014e181c1b28ab106da147c4ce408d811a035c0d38215128e182c1fb41a78e5a158206bc08d034a029c303836515562b5c21f835706da2a2c4cf8d730abe04ec40e80d70b8d023604685610e5a0692046c08d034b08540a6c3071f3d023605382350c0e0db4387878d029a023428c89aa829b0d5c2b98aa9150e266c40e85c7087e04ec06bc9691d9102363c683570de621043ca881d11ee171c0d3817d034206944b4852f0dd621a46d9883f0b3210fc06b8f211d463b647578ec90bce02340a680f91042223c08c48418d1610fc41fc51913311e5628c89a68e1f0d8429e4365860e0d9442046d589421162306c6351a810fde18386291b5206441228b99088614ec1fb8f4a8ae72aa45588ab9087e2ef2122c131048a0c9a053c391046a0c5c1bf8573014e0db428885191315035e2ab868b0c1a035c28c899081af1cb42b086e10b321bcc40e88f70b8e3c840d381a50342179c7518eaf1db2208406b8c250f290db61b6853c8d132314300c057036d17c63758dd8814f0dfc05386d30c12312a27dc4050835029e6e1837f0e5a15841ab82350ae629941c88a3d148e286c17f84fb014e295227dc72d087e1c3c27d8a628b8f188c3008c771b5115ce304837e89f71b5427d44ef907a20ec4158f310e1a1c4c344896488e708d4053437f846a029c10a429b8c6a1b2c38640a7832a151c0538448842b08d410a829b15fe2ac2159c8570d2e171a14dc37f046a08542398abd09c22bb414d8aad087e284456a872707562bbc51d880315e21a4c37284b1186e11ac57382b30db22f8c7a1437f842a11cc576829b155a10fc56a8235157a232c35b8af30be2155c69a8623107e18344018ae70d260dfc40e85d907ca06842b9846888e70a6c10a823510da11cc28e83ab0a462abc4cd44738536085411a886d111a147411a8aa911622afc21f855708e62ef42f9837f0c4620fc20283f302fa2904277884b065e1bac1c988691f29223628e8ab890db08d45558ab315a210fc270888d10da2bbc40186e5116a2b4c61b8acf11731b6440448b587561c9c3798a52911b08d455984e115a22aac21f8ad71ae62b4445c8623107e05f40c888b510061b944468acf06fe353c1178c3094770eac3118603147610141f984ef03b920fe30186231b5220fc1898315186128ee1d586f30c4628ec3018daf107d294e6d78a3a90db21b452c467d8ca2130c33e4a4f9af20e946d74215842a08d41c88a510a2229a2522c2570bad085611a82151b9e0e4428e8a44842b0a6c28982149497163420d492f850624ba387c4e10e1e0a0c63a4a398c46353a10ac235165608541c883ab0a462abc4c5488b8c46110210aca39165608d46c3843f097e1afc2ab868b0c1a0e445278a4b1116188c301837f1a9e10141f98d27148213bc10a8a53065d28e611a839114712cae11a8b2a95df367c2994aaf86d233ca297c52f0fbe2abc21f8aee85c72e241718bd11e6e3002462c1b3118a06da6dfc4b11b6f18d43354daf83420f226d5c05104f936a62f7875d0a7514be270852e9b4709042204b998b22163c6934b25964a1b8a595c391148d2ba629189d4931318d479945ef8d5e16442f7477b8d822ba2171cbd109c22ea214dc235053618a4171876485370ff414d44ef843a13ba36fca41065d05d60fa81b312d205d2277cb991a4d13661c88aea8537158439385530c5208d43fc84ef090e027c14d863f0dbe1364034860b0ef51c861b4817889df163c59544d98aa618a424384d9013e262469344cd9af20e940c6814306810a6e26680c70536349a26cc6ad0d6213bc1d181910eb908d62008234873722e46934235846a0e6c390855109b13686369880887370e6c1838135047e0c9a1cdc39b1b31367e0be8ac49b3315441d0812b119e2b5428c89a89b0b1624319861a846b1c2c11a4d758bae174412d865a846b08d42a883850d5a181c26c86fd08851e362ac8555159508d61cd82350f1a0f840958135119e17c26b9cac115562b4456b839d15a52e66063829e919f145c28d899e918b07e405248b595822aac79b8ad0915b07540d945f195da2b24556843f0be11e362a8862907c2182c22184410d5e163c3ae81a3090d0f862a883a0846b0e6c2a8862306fe08d430184430d5a16442c7837b08b60494099813500663d7c06388b5119e22b446288b91182197c2ab863b087e3c8a11ac6230aa21e341f080af108a0c1c11a8245026a1d745cc837a873710041cd4d6394820e1a6afc5191325356651f84b69a971c9c1d581f5079134be28c89d89a4f29040198cd5832217ba521cd2503223494521818d02852bae7eb8a5c94830c4c18a803287370e6c5208ac590da2022520c55114820dec0ce839b14eb1c9c6484487958a121a538c2410835296639383ab1efe0cdc172850094870c341db86db10b20d2a520c39b147f1a8c404c727101128ee35b862319a90e6e385839a9433188c53a4a1787ae115a4cac63519a5262635b86f3062616443594885887e1a2a2d7c39114d113663038d26873713641cd84010aa20e8409583910a32265226cc4011a5e0e6c2a886f309b20e4452c8a5d06ae221439688f7143218a452d86cb1476156431a84b110be177469344d99a5e0e6c26c855715d6) (ReplayFast.packedGroup 6 0x1ac4483822d0b5e154425b8385025604cc2f3852307e221e452045e792e20a6a2d7c22d02ea0c1c0d3851d14990ae60ba86b110b90a6e1f88032846b07d411a422d8a2e069c2a8858702ea0c3417e86b1120e217414d8a2314ba1b44271873d10021464575822d13250a6e483817505fa0c1c1868587034e1ac442e83910aa22a443688ac909c61cf440085191fae26a4116c17d025633a20bac29b045a29942d7858705362084385822d0bce05d431f8d790cde0a0c67a818d11261af436e883314aa29ac531855f0c760ae43864833872208b20bac5510722146c4c6812b06d205d22d7c22d0536241c2d745938b2633fa031c62507f6018a410c22d0536299441081a7029a08b414d8dc3106607d411a8f2f0a2617942c38a47172e08942af85a10a562652410c1a70536179c0ca83871af220cc1d4814903ea0da460b47098b2a2912116c83b045a208414d890710b21c2c38488cf1b3207d41fd82351ae5216611e883b90420a6c41d8ad1174a1fa429089e090772084116829b10762acc50488138a42267c0fa8813046a2b4a429c195070d20ee410829b0fd220ce289851b13911ff61f288528ebb146c4f3422d8536179c4198821053621b41168ad71a96233a116c5510b0e0a6c09a83270e3212dc1d082210eba13741f2817d0b46203c3fe88591e6e08b41fd8b8a845b1e7c09a832704420c942a8829b0bce1b0c1168273165e20ea42cc51b10b121b6410829b029a2eac56b85210fd2279a419cad1127e300c0a68551106520fe1fa837a907732644a14833826a08b419348218536241c56a829b120e069c09a83270aa2251c2f3822c8537145c14d481b8bca31ec4ca48138c6a20fa3ebc3531a3517c61a984d88a5f189426487d689b31cc41e242e38c760fda14dc8130a4e241c14d85e705c619bc31f8d7919ea05f40c688930dba206c2ab852f0be21bac26c45f190d20e4453c8db314e514be2ab8aed15ce17c47eb42e39026069c483829b10660b8c0be88210aae181c7eb839310060cbc37282830a5d0b8e2ab838707160e4c141902d10c62194415852f072229e4511858709c60b8a297caed1522161c30f852f087e20ec57848339026241c14d883310da05f4410c52709c62082436caf30a320eac55789a890771a0c55648338e7e206e6e38af29027069c483829b0e1613364198a5c853708f40d3851d053508f609a84cc845b08f411684171e5a0fc41bd479587ca2ca220bc22d047a00ca1f1c6dd04ba164c17bc4170bad0a6e0d387e9127a22440d383e30f2a148c17b87e9138e26b42ab8f6b06ba08843ae83251706067440788471e620a6c4e847958fd217947b5835d0eba0c940ce8847097f148c4e843e387c614740d343ef8a4227e21f1c1a7029a0f8c25f8abe87c71fa457441a7920e02340d3886c86cb1cc41e441a7920e1e5453481a710750b8e17f86cb0e7908d61b48846834f0c1c35d81a7120e05343ca8c011162204c110875d02fa0d9460287e717120b8c11a8d0486cb0c1c3ae817d120e22c45e88c010b0e29a44a38c070cc218d41b28473087a10fc2ee85df06ba08b411e8b8917f60c9469385530346164c20b83ef09020f8c25d86a31ae90bde18387e90bce0bda3cac511034d13361ae8324834f241c5288795120e2ea40a68bc7060e179c3f488b1173a069c58482f78c7e0d3467a84cc834f155c35d8bbf0b0e294417b817d034e0e4c40d82830a5e2f0c3f38b7f087e34a2297c63505360ae67e1861a834f05f42ab83070d763e3443187ff109610fc5bf85530fce2f0c31a852f055e0aac15c835d034d1f9e3988ab485ef155c18386bb177e343c1c5875d07260a0c17b8f8d0a5e0efc431863510562f0c3f38ab5087e2dfa458c307112306543ae8f6a90db29b45d8886d111b0e4456f486d811a241c5f983070fd2147c4f748598fd2275a420c0e7031120fe2f2847290670e44564447388e620f4408882b17060abc1fb479d859a1e723cac391157905363ca8833029a144c4838a6910770e4456a48338f2a291c0a6882787222aca3cac5110f29208641085871a2920861c88aeb103a288a3cac5170f2919be1d586db14860d54337481d8b8e20020a6c3ab060e206c0a682131ed51e564838a5107222af418387e90f291e9626b86808f2b336c4e9478f8e461e923b2c61104f91d06329868501a111a641384688e230e44566470f982220ea374c6e909ed19be18688591065181e36484e30abe2c5438845ef887e2b6a2f3c02d19a9171e17f86d10e7915ce02c878e89df14ac5c142b98aae1a2c31a843d0e2613bc3378863095e204415c84808ac307d41e5452f87ee3f0c38944738b0e19b415582b5128a0fda22ecce107ef161c30d437f87f62ca21b6c4a9112211721b3c4bb0e810d963ef836198e218621abc551032a2dba191c43f08d108d63fe880e842b014c09b408d842a11cc0464215842a023418381950eba343c1c582f70d6e08d210ac08d032a0c1c3ae85ef042908d62a38195077e0ef46338c4711761d9210ac62919dd069e0d18324829b0eac40d81a5053d0236046814d1b420dfa0d2c2e501af1c9c28140a7821e0512046c08d0dc20692046c0a7011a035c5688c0118062f34183836713c20d5c1b08b1d06461d742af813b12d23afa06bc08d01ae08541838235177e1fa428f89f681af)) (q (ReplayFast.packedGroup 6 0x76c0a34c9b81be32dc03b4c9980ba02dc1234c91871a289a645c05d048d047e1858033023e0c9263dc54918ef134c6c64a69825e0e224c5c1350e3120ce419898d0a3a262a528ca5114d2147c4c948338a461484523481d90662072543c6bb150d31d631a8307170531c631a87c30bce118433540bb839e124405d4c6f847e24ea631c63510e9316e3988a390c0a1a1c33f8441094a197c174842b04f9305e2f18aa08a5731ac295841097c7173c21b4aef8bfa0dac3048cc305e609ea533c34d1f2521fe07384911f5d21d62c386750dca2f8c2d0480b8c6a299c1e445d99a8e18622d2c05d14c114a631385d889ef14a476542fb90220bec2d2831b09ed074614b808c8153074407980a88f6b06b4383476f81ce0bd425a86430f5d1d1e01c80fb01ba061c57780748e2b11943da457f8ade070c0f2457580721dba1b7c4f507d10cb62a18d00817b02f465888750a2e318a0efc4010c56307a0b9c6c90e8e40b205ec87500d601a405e817302ee145c28c887b065a32aa0b9cc1110ea0dbc05e806b00d2156428c8511195632cc43d8921119605cc0ef857f165215d4405873707ca0fec486846f07221d822bfc511124201bc03484af08660fec60b890c86df15fc608836f130115fe43a851910fd02f638a80bd10ea145c28c89810afe21fa5cdc85d162b06545cd471590ea1c542ac8cab16291c5662d8715182232ac43a812b18c7146443d4c5b98c632ac27288750a2e316a631c55910e9316e43a8b150a3220a443d4c4b9d7e327c7344c4782561c62608c51710e920a62a88828926b1a8c42e40bd90ea145c05e890716291c5643a855912690cb62ac887e817b241c05e836910f6146443a40bd90ea01bc0358beb017a304465340bd8d463e5c36d88df0db2259c4bd8875019202f4037806d00d6243426d84b11e2e3bc475e832d0b863c3c38a8f1a982f01bc03484af096210e4308897a9433100450c4c118ab22602604c1f50e412fae3088c9a928f3bb42878ef292770c147b5487597d60da449d8875128d2fae49d894717d621d628d887497d724ec4a3891500d601a40958176927701bc036806b195624ec5f585071d7124ee49d8beb8a1232aa49dc61306d601bc0358ec11d7616f42fe893a97c70fdc110828305892f3631388e8977b18ac67283a29733039c3ce4b15922a248428889468c8f1b1c3234a558bf22c522bcc0a30af1111e2a3844687c717fc1f1452f8c2214ba031c54f00c5231e39988c6908b18a4422404181b201020c9c5470325164631585909137150c44d416182060582241c6f314a912062418705090129ae535808c8afb1c942a0857c972f110c2ed8c30971708842d248498ca221225b7c44f08892cbe1da83b301a129c6188830f0dba322c2c683e3186229c44a54b2b8aae3e3204cc0990591032e06580cd0cb52c563278680961f03a40524b098b1e0fe42214aff83fa211a0d8c1b112d205c257ac6af0d420d12577cfdf0e991f260fe87c895d71b742eb4ae989ca13a40cd45918b2208cc29d4ae5865a3b0a10ec21d05492b6e0e8819a957306e40da810516212ad602d81369563157c2ac8bd0955f164444a4a91806606446b14a87860a287253ccd5f14d129ae379899c912b188c631419383262252533c3931e6529960eb81428f33010c3cc42a384260a8a0a0c1d702160502531c1d9033529861eb803294bf116c2c783d7074529661c8838d1455284e1c7838d1425295e1c68b5094ab00c401686f103363f4c0668a5398120012526c3470686076c0a14a4585d6197a521c4ed0a8e23dc24c845703263d7a51ec4e309be2e7251dc18f0931288e36e894b0d65286e2ac8b5c93b7139447b49d7868e271e08786b2824714ec357858f0b220c9c091803286170c24185803292970c3c4a543db80ae0f6a4d6ca6b0aaa297a4a5c31100651d667798e691e0e3afc3ac8ed683c3057c0f049359296155449a49a58aa23cb40198125096d26762a68a5692cb028c5f549458d620d0a4a1c51d15e924fe2ac855f13ad24f62aa89da83e71cec4324107820e042435941e783e6079a2bcc5530af123de2a3844491770c0417f8af8916b04140da48b1813206d244ac4ed0931224e36186e28ef71b8c550877a912331ec66947a1874e1e8243cc54d0fc921b6267808c9043144c41048598a36274241dcbc30a2a27ea419c5130a36262a410c51b139d207652885151325204e2a68733161d1fc62f085e515c91c462a683fb098e0e8446386fd091206a40e04447832a111a386c2b70ec119be35183848bcf161c30c45af8e66134c46344f387222a3a262c73303fa0e94637439b94fa089457843079022351214dc6c90abe138c58a870c834f13143f841758b0e20720a6c72503fa3242046c14d011a05d453081a705350ae62a884b685370534046817514c2241c5f987110fd208f628d89dc845b31c479b41a7860e1c420bac517011a05344838a6d111a0c1c11e81a6829b05d4183822d029a2994568414d845a05d418a83130d6205342a884b7070a04cc15c8391112a0a6a15cc14d02ea1ac42a884b702660e14116830706260fc41cd414d8b5e069c0a6822d02ea0c3434e82fd0572161c1c88a471436295453586c509c213cc84987e710a2316c53345af834e05341168175060e2824559881315ad08b60ba83150626) (ReplayFast.packedGroup 6 0x2ac45f64121824204b401948db81e63a4a188c31111b537f611f8dfc8e8f06f43a34dd3807a3872666c6c9199930fe2288c3e882b036420a4c5b8c46316a521c02d14851fde31687f68fa71cc43e9483f8a9e20fa5b7c54116dd370e6e18dd299df00dc67748838952220a3d2c6110f49340e3708d029dbf189c1644edd83ae3ec276cc6ef0d3e1a9c32a85d709561bc47b6865b00091d0639887409487008452141a587660692697c5171a5d3b5e06f87d48cfb1c8c33e4a49861e292276ac0591f1d34463518d109d9b04cc09285929d93152c31484c707fa11fa761c63115f53b0631387c698e70234576c62d18e52b464098ad10a2e241c57648198e4e20643d84ebd83d20f2275dc1f907953a2e3988daf8c46180c6d746d3979a3a2c72a45698da615a275cc64b057d3ace109902a9d5f1bc43fa4ea989ae1e1621d878508713a9e0968ea588060e22751c25f043d176e30585da9d430fc41c24b1996321b8a4bfc60b12fd34a63058d289d3f097455341f783ee314a74ac62d18cd32f635b8cbc9d27129459d489f8c56227a748ceff1d3a0ab47854c239d22307431d8c229d2318d431b8c189d1f30846148633184d3a36313823b147203fc44f49fd835e27f2745c4a509b2211c0798b3a860f18d41838c568e1f1c3c3354e898a9e0e12661c60919853a1e311853a9d073b4c75b81531ccd3a061738262845b10fc11686189cff012c0b84e7b84421ca2679c355076233ca51ac38d146907fe0ff83ca8c7b010c1f4863d01211276033849c9cf32bc41c68b749cef056c3c4474782b21d1a694c3fd1a512c461908b109ceb1ccc63343f78c6a0fda5a5c355169539ce36c84fc9c3b38742bf457581f615d2737c1b500a606ca731c05900aa06da72fc0ff148a0cba3e9c6270fa5102e37f8705081539765588c069b4702042ff82808e8b1794799449d9bbe12743a24b9786fa106a3d8c4b10cd51a3e40887b10d1e168246dc3a51af2042c46d46538e46194a2edcb970bb60df46188da29cab1cc431386869bfb3e7c3058dfc9ca70f9c2cf44fb8b1a17cc27d4e51927601645334e4d8c4e1de26e7c62d0591277e4ef8dce9c5338a474a8e8305523a3a712c6fd07892dde5ad838d15a527262ac8bca938327044f2851113a5270628b8513139125464e089c30a3a27121a2c6a30d620d12430c73310c114c621f89510a6111a621f846916ed38360368e24892b12547064e498c560e8a5c5c32707ca2e2a722c6271c831cc43e34e3d871e2a6a71dc62d0119259631689649c6f1abc35083429c6718ac11d84ca9c6312440e7871a96770bac59d4e2d80d22692684c4791a1138a67148efb05623b7a714c2b7055a3b723dfc0e50f7d389610883d89c4300f429b4b4783862d1a70ec7830aba271a3a7c1c30e9d29be2e48cd2938f03740edc15f00e905260ed8148914b04344e3474f89221d3a127c8a5049d0f661ec8a6e8f4700ec29bc0e100ed02ae07380aa85cb0b94254865f1a16115c22c8723006214dc1528b01053d0b7616e87a299c311c46704e198d0e03c41404e138a42148c5d04add8c4e2b72708c2c50149383673181571d6529460ab815d02be3aa2419c83314a128ee2a38a3a9c0b26d41c689a09bbf0f3c4b545c39c9e389c2e18d8e9b270174207474381aa1d0a67cc0570d6e1ae41eb8dde816f1adc35c8023016d33c6285850719f124fe49f8cf08b77364c2dd85bd1c55364e6c985b91b05380e79384b49bff28e4131827c91cb097413f420d8a9a0832296c62b11c90626073818886c310fc1b0852c9bfb1abc20d4df984d6175a6d4c4e3087e171c416861899cb153c2038ce5108930fe2758444890b122424283e5087a30fa0ccc19905321b7a0ccc0330332358a56ec23705892b6635a86b90d762bc46d48bc283db1bec38081ec8fe31fc456c85e315b937de07080df1b9137d60ca8d789be7039c178401784120b3c00b4de798d2378e1398c4c9bbf11e42074dd9883a108c7094dd781c241ca0f7c1ef0af5374e35b86b50d722ee24f6c5e313d9373e5d185231399372e4d4822513dd277e28e852113bd371e28e852113c52ee65d88bc30bbe2ee2329c6530cfd05ee1b481f502f5370e35b86b91b86178c2f28bac9b871adc35c8bb7975e17845db4daf89ae1a1a6d4c11713f536063278d809b43193c33f493f8a161424711493d927e24f44f34d9f8dba0d2a277c4ef08e92c962c486330bc62c926ccc36b07891f1e35c87c69b1b1b646b349d786860d1c0ed89d70285361e42b86e29aeb1c9c1d583c49ae70a641c54d5f8c620afa570c05315c1353e11d8d4b8c5614ea6a3c54f080e0e126a2c03721192c3e018802900461b7a3e9c6b90de21f4a4b6c55112d9012e0258b0e94a7294c1eb800496ef138c5bb4d358c6a186a694c6290881349e23b805314fd346e08281090931217e2ef86370d8e217a68ac2e51b01343e38181b29a0314ac4ff4cff93ea14545dc49458d4625123d1c49d0f450fae01e83d108ca0fac677c0d500ed33a627e865499470d4c12e827a8cb70bac32d449582be328a20ac2ad059a0bc2113c38d044d0f4e1e98495082933862508a168313082c15481888c7b18f43af467b81ca19ea532c10b14c93356026813699a7129c1ee8180899716342654cb38dfa0b12655c6270589329e2a08498993f))) (q (q (ReplayFast.packedGroup 6 0x1746d5404f809e009a1a3c5130a3627520e0c54d03f621da027c5dd06a61b4c65188e5009e0d4c12e86dd07c602041a381c1048d080e28b875c824f139409341c1805a0c3c526402792e2009c2f085e50382145c5fc41c1804e17941a986dd04ba0f8c1a384170a2e2dda0bcc5170a36278a09fc353040602040bc813f12b618040e0495b875a256a4c0c51b0a26272a4bdc38d16c9009e013897186a6158a229c3af076f1804463434f888a2dbc463845318f9009e28b8bf10bc62fbc0138acd082e0e345aa4305861a34941db8a650695009e36e82a1060a009c1a7825d1499085e040812b02f5049e35c86f1024e085a4b6c1250039259e54e838f1415105e1d283531add0d1e1828a67082e040c1a34961875e034220bc417127502ee33582d101ce02ea4a7c369129d256e101835692af028c2a981b482e704ec0b948df91be12da4a9c73320a1253e3998c1a92970da436949319d820232490cce90a01247e2e284b6922b40ac163490d83a6051a47fc5511ab2067456248ad8aa21c6425b84e9017b02f40db41d983b222b2342c3ab01af1c9c1e4868503d21ee406b401d803a3c82276c01d09d923c600e8ed491bf007478048dd803a3bea090c01d0241236e00e8efe91b3007468348d7803a3b32465c01d11b51b4e00e86d2918300745cb4593803a164a1ecc01d07b1169600e85a4917b007459d4199803a0662452c01d14450df600e837c91430074570487b803a25b2424c01d1b0120d600e8d148dbf007436f480f803a2cba054c01d01511ee600e88488bb700742ed47a1803a2a420f3c01d03cd048e00e81228f3f00745304765803a1e823a0c01d13490c2e00e830a834f00740d346d7803a252a367c01d0e810d9e00e8366882f007420b4697803a290232ec01d1ac5192600e8c308c8f007462741fb803a07ea068c01d01a1180600e8f348067007401945c5803a3cb2295ce9510d914163168f6488e71a3472944118c6211ca1facb15088d0b9600e87b9146d077640486950d461c9c1d58e730a0607745628541088a083436b862505c90d5e1b483c2803700f406e801a8193007448f885d053213b2063c6fd18bd02f656d81b880d70fd474440698206050a014c8a502850076483801c803f1ccc10183c6803b01ac0348c09003a204c05e401d80de00a41ae801d003e10a42c2401f922a180200ec01d003e01be1ae8562803b304400e406d8e622bda014c06d00d20d7413f401f803a007c0378069086610e41f2860b0bfe22f43cf88c0803f007400f802880571d2443f866a805301b4035806900520d4c553827f04f20e9430585ff04420e34478402980de01a4219843907ca182c2ff88d70f3e236200fc01d00de01a421c860b00d201bc21c85ff0052177421983e50d8a007c42b869710a2204417f802b12ae253c4a988dd0b1218cc28285c48057315c6648960803f01bc03486e30bba10e200ec06f00d21804208895b0052031c4bd8221003a10cc4ad806900da09f42ff89670bba180446583e51992203c324801f07f6337c48680c9005625c422b8c3706ae10fc498401f8056007c458840e88231804465806d00d2182c13e823b07222282063c601018e0d4c46f836900de01a42cc802912f610442ff8438805301bc0348029123a18443b28e55191510464b386cf11960bfc43d8dcf082220d440b84dd0e2e0c7408a811705722482063c60111960324063806d00d601a413f827917d6177430585ff044225ec4ad89671236203c798852b11be0e3447f8d75130219743238c6a8a5701b4035852a8c0301b4035806906ba09fc13c8beb0c1617fc110897b12b6259c30088df0a572a9c64283930a562602300c96712f601a4036835d04f2088406480c700d618041c983c50e4e260432e86478c6e2b94323460186ba1804450806d00d209e4110852b130235d41c788fe8ac71ccc2b14a77826a210c35883888c0301b4034860091eb150c53b48f191e21ca447a4e7f826a0f826e7c5e50bbe259a3b2c06d00d21d92458c0a31b9d20962ff84368c0308dc13c4585826a0e24358832485671614159435f8c6619aa184c1f9116105de02d8600825f0da40ff411f825e0d7c08f806900d605da08fc8250d620d7c184811e94d325a473f411f9d4e047c1f88a6886130c24412411182222312786cf0d0cd51e2e28b8513148d009e017802714ce1e2c49d4ac196620b123c6c78d1e1e2b0279dc6fb0e0615da795c6fb07953c9e6b383ba81fb15c407e4f238a920e82790cf2d06f5270666d89c09e372fcc60a8c13181e1a2c5eb4a699e5a29a2276c4ed09d600ca543c3df150d19ee0df867a9e33124c33384b88f731c943dc857b11b615da58cc6e310a220ac58c82a90c352c963608b249e2f3cbc6028511178521662898858968f12a422b4775810a1dd207ec48d01ca2d1c07e4cb781be32dc3e84f0f8abe2b5a5fac55f17e93c36230861895030eac1974a7d94da29f4540852b14e53c0e5398a7d0bbe29b2747cc231d1d3bfe31586031dfe16446184f018d62139c2748417108521166a386ad1089395e0aa8e569dff110c1be82430881341e2c88d069df708ac11c80329df3301428f8bc29dc318246a746ab8c0a08ec445410d821a052210dc6af0d4a1aac358821b166240ac2e94e9396a238761c68ac88da31b243688b389563) (ReplayFast.packedGroup 6 0x178c4c887f90cba04a408e87910bb504fe0d8866f027e048c42c88130bc60d8c0d8813102462644461840108310d8e0d883630cde197471987f902621a7c09b86df0f911a7e34f86df94fe231a34fc1fd0a9a22d43e441118e0a1bdc3598107022119be1b1844b8dc227021b1c44b03610c9e3008c528363204c0d8421f84ae087a0d8c1b10246085c19341f383e611d2194c5c5105108f647f8a748363048c0bc85e502e3145c11e412f8c6a3332094c1f5036205c40528969025e1bfc462410d8fd20d8c094808103ea0f0c0868170861725bc406895882630ca47cf8dfd02620c2a1e3c147193e074c1e3430b87e60c2a10fc299043d197612084fa8caf2c7c28e8b06880f18a4203464d845e090427645598a36269a264c513175d0ed6569851d15750c9e79785e5047d086e200888a8247048c2ee8e550bba048c10d864d0c4e132426b84c30fa62f3439886d5076a1f1c522800485ef17542e9841d0cdd086e09185dd04363952090c121096d086e091864d0c4e177426b832704362734451873111d2154447887c7146e1a7c0ec8125015a102c13282f711b904867508120864f048c32686270de6390211bc559154d086e313823705922b7435d840b1662086c21285d5064e419433b89fc876b0ed44078a368c9b048c2ee8e4d12cd110e2898a9088172b0413e4197805e008436f865d052e065c06840af815e11221dac7230c4e17743dc867e86f7130c32886808247048c2ee837b0c4619f439186ef1d16203c411865308160f240f489e286f716bc013864d011a048c1da837b06ba1caa1dac64d0246009c2f0837b06ba26421bdc5dd0cae136403f8443076a1ee211fc51312b5048e11f81230c46154450c840106f61ab456d837c824708fc31185dd0ef208fc31185dd024608d411f86b70c4629ac4e4c6e110660e4446fc38f152e147454d48ad8abe272211fca2118f61774510823f011a19340138a0f115a04d446f872a94470d742c24a218b5e193411a891d93be178448e4a1396361474582491d9c26247246fc5e11321195e140827f0cae0ba41738a408c9b02c42ee88df09a6193246fca210aa2284c09a88de942728842ee823f011a009c5078a23119e145c52c48ad87c238544564585826a16141928a0188060fc4185492b942624aa4a5c94b071e0e345004a238aa22ca409581f51c2a06e2411c6231045193652a81c10c9a1a02510c5af12cd2856591851d1615259e3708235138123a62ee8a230c9a23a2395c72b12cd283e06080bf03f20eec1b249b380b200ca43bc51b136507fe43b809703fe1a1a221c3b508851abe1b48da2888717741d9824593c61a0211fc4c907f6018c40a8442824708fc0918e870d5e09124dbc80f148926465178a0c931f0da44c744f389e628824c7c551025607d40dc8a69036525fe5518a0e8197032c1dd494b95060e4450a48a38bba252a395c38d072228b2013cb4f004d079e0f381b88833277c2f184be866b0a0419a827c827f10042a48418804f04fc013844b8802154420cc5dd083610641c244418e56106c20cc4e709d22b9209fc13f1146009c22085e30a2631bc20c8ab6888304fc45180270a2631bc55d413f8896052c09f85e30882272a461c62b12fd1106220844b827e0e341c885e31146009c2ee8419131e112c4a78a2e889708ec505441995f6177436e825d191212ac32d8ed914e2112c20c413f8a3604fa220c14b1146009c35b85dd0dba163412e8afb19123b6406584ab0052196c74f413f87220e3422088a3004e1adc09f8991136e26ea220c8a3004e1774519862b047611041c684051416230c4dd49b78c56153473a498f931e08ec4db4a0d941a0e3c0468a9e936f17743158441080a230c4db4a2f87220e340468a2e95ef28cc507808d15470e3c55144bf9b8e12fc5d34a3387220e340468a3295cb0904117803288873db421844198b1a1b7435b8c890ba610642214ae182122ad220dc41b08821ab467b48d98c562362461c5dd0c5616446a58ac50d420c42221c6dd0196196c0148d9e86f7008420688c30bba2c2435b84430d5a1a9c350837a95b704941c448a39146009a505c08106b20a02451c5dd06a601b450584d8853f228c14f4ac58bba19241be84428c9f145c5a042618dba193c13085d29523145c5d548c38bba110429d840d06f9101e20388c31a8d273642385dd179a395446584d89397144c28d89cc923b277428e89ca8be30fc43a0404f8a821c1a013c027009e0cf61d285f0809f009c027835315fd04b601080a4809f1b84096804f14ce04d44e0404f8bba009c1a986d3025a013c19e86738a36381219ec5e10a3626dc1c7898e83ff232c1e5412d9522009c39885dd06aa247408f8ac5075a0ebc369812d03fe12ac7c3412d8bba19cc25288cb01a203c470c827f067a09540b8812d048d24761aa8a91009e009c2ee8ac5075a0ebc50581ff095614bc0408f9903da09fc48e828106760cfc0bf8e0c958b009c1aa84d89523009c2ee8a9114161a02553cbf517912a760b0834095230d4c01385dd148129860f483c694831cc4712867e83ff1cc40ff80d0946f1cc475e4a238e6217746d080d094170ebc1d689e28877100c21d804d0741278e26184d701a1269622287030d65256e28b8ba091e3154435688d7096d21de38286ff0cfd0dee478837a8ebb)) (q (ReplayFast.packedGroup 6 0x14ee063835310c202343058281012e389403e853b0bb62bd401781031dba2312319c0c70c16282a1f7ca430c6e18cc1f7453b874610b429d40218aa2008409980bc8b6b15442da412d825a1eca2ecca8b15a1163e0fe854d188513ce18683a50c7e33d4516440d861e3a8a205cb311a96164480f8e36843b0eb41d2821c880b215c3a4808d12b22bda128c3a5203d031e20d80c681ff1c9c3e340c7818e01bc091825101fe1014205872713fa103471985d9071a250a206c6b70c56194a205c0c701fe101431582510246195c50a84cb1542284c42b8d3d0c6e1d24335856d058a2c740d2c283164903fe55784051956069407f4405818e0944037808d1295094635b854d0d4e1ccc202840b0c561f947b28c6714be0942205c0c700de102c0a6894a88171a9c0fe8733018e01bc09184f308160e44568880b1525102e50f880b1449101639980c700de1adc02789fd0dbe252a1fcc38d15f1044e20283f30f41031e06381130802256a089c113018e204c31586e10c16102c1bec08113810876305821c8227031c315811312b60fe4206874105320b12089c58f1026031c1be8e33113e0bcc461862b0592022c44f82831c66048c36286e3109e1edc428873707ca044c592870908da11bc21f84b117951c265c2851d16f9044e31582c9013a227c14c86f30d8a01bc35b8ad105fe182c2ed83f31a9609ec18a81910f421ab43bf8393035e044c199458f818e18ac35b86531026031c379862b0d6e38cc44f82c905320bcc04e870918ce2064724858f0f421dfc171411d823a06ca40cc60b07e609ec1df87a08e1318ac07f82c90dfe06b41e58369097d194e7b282c9035a29d207fca3901fe32aa1bec0c7005e0df43058d4a818f204c04687090d8a01bc09186e310ae1d2432980c715ee0e341c88a5912b2280c5148a270b6e221440c892a818f194c046806f0246222c44a897f12b22a343d884cb125618c4063470990260234362806f02461bc42a388230e122bdc37188570e9226744ac47098a8e1bc44118813011a1b1403781230e12106457b86e310ae1d244acca0d071a0e4452c8a2f146225645134709824601bc3628813011a151c3788823005e182c3248af70dc6215c3a48a8f0e1228341c6864e941b2b44445889512b22832547c08d12562a341c6839114b228c46df8c90951b2b444458dbf11291c2636c8257112e1c22128c25100092a2e1c88a0295130e3c54c43b3876618024adc5511c92256c5de437d8c560df404e82c8950b0e3451448199922296451786d910311b7e04681fd0a9a06545b68e6f0dbd06960d286850549280e1c68a30933b100420c489594060e3c54a40ff8c062f3472a84a501fd1a9e31186b7133a1a9c44a488b9c7a28222ecca8b151e2a145468ad10bb22a22397c39316c1194e44586050c462abc62d865300da10ac397404f8e66013a014c02914ca033422b844880ab2a7405e8055014912261b384888b97172c5f1443986ce10e253cc98d14f12a9e31186030ef12a8e4ec843f1389140e25285028f1f1bbc3c74a9f971a2f5c21f8c0e8903120422780d0953b398c46245d98b1218cc21f84b10bb121de28b8876952f14445c44a9197662ec2541c513174929de60089e18a222efa4c6c5170a36263247bc431086e128453b44ed8a362782228c4ed08a223da20dc4010c16106a239c2631d0211ca51dcbb10a3e2fca516ca2d070d279e21683848ffb1ff423f494392862be2327c5130c9d06260c4866c93ab275428e89e690b328ec068483b90b220ea53ec9ff02762ce2052c0bd014a02fc0cd4a43948634e45da4a7781e2136a521cbc517762f02456c8ad148529a65db8bc2948b27ec4fa8d0113dd0a862ef89fa809f1bc4027410d99ea09fa037c06f054204321bace8f1e3d0436086806e86bb291453e4325839a3b42037c06f06ba29a41ba832494e32a741e14a69826a295648389c094973be44fd4a459d1e3a42456c8ad0aaa2f82521c8ad17f9290672e85551561288e0ce849886eb1a941ba8a23138107fe39881fe84a3032c05a41bf837a06fc1268fbf04a128760468a1c946f0f2c46583c4946735e41d28a2d94ca0d02510c1571d6d28764de838f1325032e17580ca943309fc74083c4941f2f5c2af8c148e1f18d43874a01819e3f324fec6f10a8e32f2220c60b080211022c9ca1d0b2622924f1c8b1186a18744b2821300ba0f5c2d287a1032620e24e6c38d15a111ce174850085f711cc17d49cb8c56176a09cc51716f5044e09c81129323144c28b8ab28ffb334c21945b38b0e167c3fe85b292d3030c3088ea892cf266c28e899e92b704cc092837c8f3f18743cf896485c738cc11d862b058a0bcc305827a85130a2417149598c661ec2498c2f304f123e64f186869117181444548e98dde1c8c760469f81aa1a7a45ac6f312611fd637987f48a57154c29548a381ce3c62368c6c30da1086e301821a908713e4570483f8c2239323f4c54711f11f262a28c3e8f7f1cb46cc402f805e290a3dcc4e7107d1cbe3028dfe8e2b0144716469f80861c522bac15d0ae919be0e187be8cbb272c67f45f58e5e2c0220cc5f514950d8e02d840e83632a846318856827f29dc5008842826316044e041238362177409f808106d204a44a78122825308ec1404123827e0da40d8813103ea0204091802715ee) (q (ReplayFast.packedGroup 6 0x26c0d1817b04a207e668184050dc505ee13f861104f208841c984951489027e195809f0eb2340c371878d10a21a3c11b412780d206740fc81a9065a0344245817b024e2904456878d0e5208de11b897a824f39a47798f071d320b3c06f80831a89043e351844a80433e444e082550bb2008204fca4118962912010c09706a600841d285510366120425b402184aa1764010405f8caa29041ba4021812e0f0435c833f067609541d287c70aa2008402f85c5003a1acc1f88596804309541a9809f0502049c010409f8aa209543088719096e13a42e280bd013e18ba04bcf9106a60f0c04b810f128a0d040b084b71381043e7c889c106a6025c087834504aa12dc2ecc13306ad043e7c889c106a6025c1e181d30286043c0b084b68b5f009c7994595953e3c6a2c7c8131381158645880288a430a0c6c2451d99a6276a267c4f307f10086123801500410dfe36e837e89033ce457442458c220912128c2c70592084c128440b8c2223e21ccc39906ad0c3e1cc830f06ad0e660998ea4855f196c25484450326050c688409b87f61394205825506820eb41d7836709320abc0d1809b09010e5e1cb839910fd11461d78a6088971ab435889d6881723d42728805024a1144019440989c61f12035c06b0e82102409983a087ff2bc42ef8ae687f30fe4508838f15490fe61c88a3487df02041c543bb95aa144455e43b5972a0f9c5e3438b8bfe239209cc5130271016602c824686ff36740818a4c86f70954115827a86e7017c1ab423985322c3a02fc09d047201f4201813300bd0c3e016830f04aa29321abc5f110f50c962a9809f07fd0bde0c8838a847b08ac11c896d11b907167f68cee81af01bc06b41b78a2e2a0a06bc12301ad0476393811081eb064408e40d781ae03d41fd80d701ea06dc2bc8b530c3906de07a80d70e2218cc07a837f01ad026e03f809a82f705ec1928eb082f707140e48ebe81eb03d4393811102f6112a07ac0d702f603d411e855303ea07a431680a3059230d4110823904560d5c428881117062b443478115036e0bdc0c881d106ce1e7a1abcaa10dc61b1436742f790222e0c568868f071a347c5a1423d81ae03d40518553036a08f406b80f50146154c31682c907860da455c423d8fba30d207ac0f502f607d417b40f582f6023411e85d915ee03d41c98989125503d60bd835705ed026e04d80f486072a24503423d8a5e035a0bdc4cf01af035c0bd8813060608f428b86c30dc621443b888bb0aa220441fc86c50dc616cc42743038e4e044417cc813089505ee06b87270222204c467411186d2158206bc81305f2035c088817b042e080a0bdca150d8a1b8c428817b13aa148c2908baa8223145c56b40d78a2e04442a88aa110a2204442786bf01ae204c1818373076a16cc1bd87f2876b085c1a54373842e233a181c551163e2b4c17f85b317fd0446550884f0f6e215c3a488510d7e0be437080d710260c0c08885230a3a0dcc0bd89511b7e273a0bdc36903ea02041e5817b0dfa045435782210d1d0dce25f865706d207d404082ff07861cbc3904111954221441b981110a262dea088caa110a204445d2837b9542215c3a4885110561afc6384373970e04445d3430385f20a9c06b88130606204c06b83b51542215c17c836903ea0f2c37e859486070dcc1da42f990260be44c7863285f3204c04682f905f70e443c542f991be102a17bc6e110660e4417d419b85f219040d9412d8b1e04b40cd40d785ee18441bd80d7101e01fc3d2864b12d10bde1f785510e6208d42d7821d05ee1f4c3138ec111aa00145008f63016a0eec32f81d90bf2049472a80ad041d0bde1f785af043a24ac1f785510b5e087411a86bf1542213c3db861112961b7c5ed839506061a2431883310d02092447882f68dbf087436f8391130e148c51546df932e148c54d468997b60e34568838f1b2916be63d83ef8b5e189c11a87090c2239545e6863107de2a847998857072621d41b281e9106a21246558e7b0d110fbe4ea86df0d8a0fbc43a8d868e1320fc2d746df8a422c2a2d7c5af011a08d44e446cf8a2e2c8a357c36901020b1435789308d4f1afc31a8b188d1327c42918bf68ca717dc36946518e9a01e2319c98d0be70e4446745db90a2215c41587491e190bee4b3852305f516566318ad086e70dcc568458d8c22395229dc5f919450dce2c3806f10aa14ec3718f410c6a183442888570e8a20ac3a48d350cd60dcc10588408a7726ac2908abe89cf2964445421f8b2a087a07fc6ef01fd01ae273806a8037018400d44fb81ca1d3a189c6510d9d087e189821e860b1b6c18244ed8de22692265c3f10e29106e0da81b9020a298a20cca3f10b910366b58d668817282428e8a0487df300c28e8bc0869f15341a7885887630e345a04111902204421a5c51709d90bee5598521133d097e31a8f0c843b1cc445a411187ce0bea063c339050100a6063806f043a163420c85f309f6132c36e8d4b102602340148fbb081a0fcc35b86d702221922052c3550ac100a638286fd0dee0fcc36e858d0d6e2d2c45286d71086044434480a50c9200a412f834a843b106c10e42af89ca288c47a421d818e182c1a982af0c56230c44f8591043a044c20542af8c1618cc06381230dc214ec1d683a507620ebc7dd8c5b0caa0edc4ef84bf10660fbc78282af1dc5) (ReplayFast.packedGroup 6 0x3ba40758e850f323bac67784211ccd03ae77280f11de203a473387a31db60af47b940d39c423baa055c0f11de2034c25984611dd601fe0df8ee6800703c47788ef3092201fc74280e901d6399c77380030156076c77a8eef083e049c77540039cce018476980f11de2124406987eb00061dd40a58e8314ca3b2a001c0610fde1fac2ae866f000601d20edc0f11de2228c0558ef714de3bd203fc0f11de23bcc24880d300fe3b4c0778e671dce00dc03b87690eaa119c3218eeb037f02ac20f8ef480ff020c0788ef11de612440df807f0cdd06fe0788ef101a61d2c3f584b308ce3bac2108e67006e076a03fc06100fe399a0d0c1f91dc906760a78eec81e303c40a7879b1dd9053e2838ef282833344667870681b309441e240c1847600a205fc8b11d6630d202fc1bf050d00be37985391f39007e06c81a116d6007c398802f07520e9c313840a805f036400f86270e6206845b586f309b20d940178bcd04e63b7c0cf8d170f6900be017801f06ca06845b584a512a607a418988351cbe0cdc34e805e805f007c2c680d8803f00bc60e81a116d6036400f80bf0182033c14b8337186a254c0ca8b9109b62fec5ef84b1053207d40ce819f13ea050416182c718321164712843f1d8e09c4756814f1ce10a6660e802f01b202fc4a98bfb03422dac14b8c3517220cdc0ca8bdf14ea30844428c18817f00bc60e81a116d603641598655053202fc066818d03d2254c5fd89571722136c25882ae853300bc60c895305321ac41598c21183a2fec14e843d05450a66159802f03422dac06c832f070e214c14c819117be0b045c8843f05721ccc14e42c18c5a0d9c192879e857300bc0d08b6b10a62f7c159843f053a07f419342b3805e007c596806f15ce0bfc0d08b6b01b21c9c60c89210d4a1a5435e893515021cfc5768bdf050606445c884e3087e344c2c389cb18190abe0d08b6b005e06344a98bfb070e1ac46108e8f10ba3c942ab8bde853b30840178c1d03422dac5fd868b17362f7a017cc1d03422dac37980d9003e2cb41c983a707520eac61086cb053a303435b862b1832308c23a886310ce20ac3a4887917f60abc1418ceb1a6a160c21e8c19053e2e443d8843f0bba2f7c01788d8855f227c06c42a383422dac06c844717be22145c8829f86ce259214ecc1d03422dac1d58c21003e2cb4365839300de2b9c17f80d91832308c2c3847508ba218c141882b2126179c26e829d186a2e4214ec43d03422dac21f844717bd062623a88670e92117427781890e1d06861c6829c81b329cc1c8829c803f0a7400f838d16d5007e1a9801e80bf02341b281a10a51007e1d280d900de1b6c6bc86f3067a007400f819500bd0a760378ae681b318fc3eb8299054e0cf4188830d1af20e943798353169e0d0c74786551be23c441e286fd07863c2c168819f05923a741ec826701b23c5473682f1211e1f4213cc6c90c6a34b2137c06f15a1098628a8511133d09561ff8ade848f1b041598bd2848b138c2af87c4848308ec2b042378bc234f431b866b0e8a0e5c6a0423386d6183c369420f824624e20f9c6cb03e60cc20e0c1230c1906d612182330065018e54b8b7e80ab06e40da810519a9008611680d70dba154402a838500de035c2cc86a918f62ca4010405581ae09742fc806311e2174c57584ab04c20f5410784e509d213e420184210e8207042a8827d0456023402a420f8bf2035c12e88f115d61ae43ae83d5114a1084107406381ae018c35683fb11ae0e22031c3fb0d72097474486a90d621394031836d05d908b601380d683ff184410981ff09a60a7a10dc15502ae39920ffc08d054507e6109806f048d05ee2c38f37045a200440187390d26167c331832282a30da41e5412982461b8a093c48d08c21d8a086c0390fa9012e073900f206a0a9c22f804a81370b0454e407d94a201f40a8815b1cb501f65288e571cb100761a9809f0d6e0074087856302f61004426401d813e0d4c12a825d013609bc133807d003a158c0bd401d9a5200a466183530882100410d85c50aa200744608b4f00be041424c409b813e026c0868cc30b1d04361a9860b025209542cc84f10802043409380271cd63bf4789803d1e12037c03b874d0ea617ec7ff83ed082a0f344508e9a824f330c1a984ce8137096404f8cc306a6049c4e08733013505ee66189c0824f027c12a840102f6049c12085c5071105ee20084410c1623d412e825519860d4c1408241003a1c140ff8b4f00bd049e6728028813f008404f83ad08a5027e1a988610041026e22883b680433e444e08b4f004201f41a9809b07c6097436b837f0aa2027a04dc35300423e442a8809f0d72049c519810f14e20e4c1d683af13ce09ec04d87310a5e211c76082450096067414e8631065a0fe40138f1d185a3ccc4d6409b86a600842a881270d72043c4f3807d01360dec1ab409b824e0d4c0108f910aa21ae408789e704f6088404f8a71075e01a41d6839314660454187829d0d7a07e4196809b055e068c0bd835c83f30d4c1fc80270dc63c74428878d0d1e1caa093c127004105ee01381f8824f095403e8356813f1ae403e891f04aa043c25b4021969e0d4c1c58020812f372c4c940219f2227047c88353004209fc30885dd04f2088404b83a5075e0eb41c986b9021e0ae408a80690aa2049c3c8809f065a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b9a001c0030946142475b80d100163bbc0eb84f701a501d600182d105a63ba40f88ef6807f3bcc0e180691d5615bc05380198072271c2df81e48023018406e8fab01c5003e07d8eca801700440ce800b08423baa005c19d00163b2c77981c900d23aac07d804b0f121db400781870a4e3db2008cef3087a399c01f80df1dcd002e779809b1de20064742843d033e3b4c03a85091d6e075c0058eeb08f2036c22b400b81ca15b402581c303c61e0c38e8781087a01a475580031cee002c00880db024e19ba04dc0191d0a3bcc23b84a108ae01d61ee809a803310f400c80751de500660ce8425003101d673380d5007f3bbc0348eab1cce00e402580ab1de215b424880750eaa190c259845f007d036e77784a7013501fe7338ef100d23aac025803900ea1d54321856d092201fc04d40d380d23aac0e981d701a63b4a055ce67007e01a475580390096117c23b812b1d0900fe2838b9f1dd9006601f827f1dce00fc73380190156017402585a90ec20a9c15681a0815703ac01fc0691d5600fc07d8ecb01f23adc0408a64807f01a4755803f009602ac73380e90f4d02ae00c84211de203c400c83d70212117c216810f1dea036c33180aa81b73bc4776848f01b601a4755803f009612e43f787ed0e3a30943cb41099de23bb424780db00d23aac01f80910ebe190c08784b281e33bc406d80691d5600fc0258eef08c602443ad871d023601a4755803f1de23bbc23180db01221d7c321848d0a2212ca074c0e90ec100667788eeb009601a475587990eb61c7406d84f50f12006407840eb9cce3b6c025870d1dcd03a63a6888f07220462071c03d138d029e2158e6680d3204c053804b01c6117c07484771d0a03ac77580430256399c2128eed00d2025c084412b8f4e03543d640e3814e03a4250804b0006136c0718e85025610bc0b1412b814e03a4250800309b601a40958ed303561dac0c2816913810616250800309b635f46bd8cd682c7399c3b082a71dce0adc1568edb03fe3b92095c0eb1dd6029c07484a10006136c09584370ed601a41be412b884a04ac733414593220eea071c661014e03a425080eb1dd635ec6be8053035e349c0d481a308fa0a9c76986790e0e3b2c0de8ef50cee3b9c0428ef701c60b4c65b849d037d03a607481451d0903a603480e9012e03ac7338eeb1dde012c34f414581d63bac03480e9012e399c0d48ed30257374c779412785960342084c50b1d6d03ae08480a79de63bc403485091d6e025c73380eb014e3b4a075c50902c23ada053c1c303c1025e081804d02c603aa034c0a71de201a404b8eeb1136067402584271cce375c3aa8643021e049c7778cd308aa172422f8ef709261d8a04bc069083e0672034c12b1dea029c778804b012e0514200819d08420614034810f13ba27942f2802102f101a63c280cd1de601a42848eb6830b1dcc29f851d03090516778804b1dd6226c21884551dde11844e1810f8ada3bca04bcef5014e3bc40258d7b0a9e3e5c40a83fb080e10ec35185c5030a3bac1bb806f0c3a29e404b8edb04263b9c7728669055a3a140d48ed30f1e1e1a04bc59d02e2025a077c0ef13da27ba077c5e10541029e0958109028a3bbc44d8eeb01de012c0c28773014e3a1423289c30a2e2712053c0ef0212226c0c280031af635f402981af14fe0e14474810f09b6029c25189471d6d06fe77684251ccd0616025893d1de505160778109113611540ce4109883a0672077c12b07f635ec6be8e890212043c0a280e8809703bc769804b03b5050e212809b8a0e3bb2025c04b1de201b6212819c809701b40778ed303523aac0a1806d01de3b4c0df81fd01363bd47698eed091e019c025409b80da03bc76981a9085a184c1f08cda80973b9c0cf8ecb010a06b40d485dd0cd2026c1e08ee9038e0b44025409b84f63b9c0738eab1d9603ec6bd8d7d0136117c77981c9030906fe03680ef1da6052c0df8427035210841f081fd0a7a27020dfc06d01de3b4c0a181a91d55050e0ae8e66821701bc00e406d84a201b475b81bf1dd610844a3406d837e3bac128814b085a3b9c77a866904f603bc7698051095e05840a185ab0b4e08bc6a78401158a042c14c853d00da0a7625f8a4a85330ff42a688c482873a140a580ef1da606fc7758251085a3bd40b08eab007e074c2108eed091e3b9c334828708be050c01684cb02fd0a1e06d8e03012109460778ed303b7399c510815d02c23aaa0dfce8503b6399c71081bf0e99076e74281db084e20dc77641db9dea3a1423380db1dce19a40ed84b509223bca0edc7ed037f30943cc40ef81de055475b4185810a3bd4773827b0cd2012c25a82d1059a1fb47748ee51fbe084c15e81851ef903c6233863c81df03bc0ad8eaa81df040c0a5806f1afa00740a240eb80de04da074ceb70a123bca069c7471d95000e0788ef11de615b4001819c81572d1c77b400381e23bc47798491000602ac77783dd01d63a140748e671dce0b4c0ed8ef70fde2d1c2ae847901a503ae779800301563bbc0788ef1092203ac3af864303b63b9a075cef3000602ac77783dd01d6399c0778ee71da60b4c1668ef71dca2d1c22f8f6d008219c42a28edb1d56346c10989b281d702ac77780f11de2124477381db0fde157467740ab81e23bc424880ab0fde1fb42ae8c251dce03c477882d1059a) (ReplayFast.packedGroup 6 0x1b663d82f880b7041437089c100da0d1c02d85410246045463b883a822b2a8442b87490dc2270431a895e820b226c2008105065a262c0ca8672820b226c1f2805b0246315c33a88571125030e1c6887680b70d2c410806d11361004061805b0a3627e2061c51b13d5016e38c889b065a04141f883e500b6139435c86f10246035c55086d70b262144408898b032a2b441c68cc916cd01f608a812d00de006408b80c30246050c09f814f0aa206cc532807c827f030c2a8801f025a177c0d98a65027e2fcc03ecf23118e10ac03e4143824604b40a181fd029f14646024143803e04b42ef81fd0a322fca09fc5190259030e0618a691772035c2f18bac825b03bc4f989e90257179400f412786aa0fba08cc2cd04162c4a07dc6230d6e29aa062c907008f26f40918127136a04644278f3110ae1d24428882b102203144dd8047137e26f443989b90b0e18d44ca8b8307ee355c07d85650ace1a9c1058b98824f04644278f3110ae1d24428882b018a26ec02389bf137a21cc093812b137218d44ca886b038218642b285670cd6039c2c5879c825726e406289bb024e046442b874910a220ac02389bf0c6a21ac155866c824f04644278f31018a26ec02389bf137a10f44dc851704f202ec4d88ec90a8211143268028818b031441f8127137903160628986824f145c05d4119808e26fc55089bc808f26f402389bd00de02ac1c88241130d043e4228028821304fc2c28e7f026a0c7c5c5402f8de200ba035c55100d503ee2f2866a81e308ac10f402b80562bc2075ce13147503a60138aa081cb18145e68e55094a1644398862b1b5e236c35580e514a6027c65e40e58e6236bc72a8bcd094a203c746409f894a0d940cb81ad122900fe0728ad5007e2b4c0748241159a035c19e83530ca6027a072c03f15a608cc074403f95a203ac01f8f9115a900fe0788acd01d603a43708123007e18b40d880e481e303a47198acf01d603a444f8cc305062c9456a40eb81d203ac56680f115aa38cc44f81a5159d03c607480eb159a227c11d8aee81d7035c4838ad481d30234273409f969e2b3c0138ad70ef62144415872904421b8401f88b1017628241448ad0807f2b54555809f169e2b5c35f803f15a1027e2cc8ad5004e0d4c11a86111bde027a072cb4f15ad00fe5698027007e18c431a82bf15ad00fe2c386e30bb600fa071c6b7198903766bc83a506a638941e1819f059102ee06e8b55017601bc27382e304820dac5ae40dd81ba241c5ae40dd81ae02ee05d861100de139c05d80dd16aa0d6c1208b5c81bb02ec1ad8b5d004e038c06e8e55179a2d3c3188b5f1e660e4c394836516ae07a442440e3817601bc54d822514560d4c36940bb81763e445ae40bb96b6009c19588ed11de2d645a78b5f03822a8431a885711223ccc3a480ba81bb01bc49440cd804e0064061801f022e03ba061c027177101b60fe857d09aa01b44078725079101b606e8b4f03ba1c9406780c3019a07f42be84bd0a06129403640dd81ba231c0c783b312a503763928541194e112420684eb1e7a2d1a06dc08d07f10366305840681a70e444c940c5872201bc0554047808e26d2055c0d3120e26a406280ab1341034e40982611335031637080d701a6268c5688587018a269c75c89ab041e088429d40c581ae03144c280d915a2161c09186bf154206c43e1885110ae18b4415874904be2662062c0d702462b4437082a7018a26ac20882be81a726a406b80d301b32d3c4d540d393522f4c42b874910a220ac568858702461b047a0822101ae21c443780c50c760a9c30d8283195618fc4d38237132d03164d4898501ae009c5508851102220ac5688587170608843538353134e13cc29d89970512268a055c441119d029e55189f681430ea41e4409b852e0b0203fc6c909be1ba203ac635031101b6793812d0d460d3a034c297074e0cda025c3a500961f240cc404b8c52090c05082c8808f2d3c06b402b8056145c569403f95a2048c3e1402b929e156200cc7f104a9003e0db8a76801700640078a4700de2acc119836b0bfa00ac3048ba1001635d41d8402b803217f41b5872d001e291c11985ad06f2002c3508ee1174100665d480190056035c5d0402b9752003c52380c1001e1fdc523401997520064015833d168100ae0078a470c4e1cc41c68ab3069a299c42381a901b100665d280270656244c48b8ba7169e2eac55081c10c6a215c44885af0e92073c168866b0922039c0629067073e0e340378ab280172e8c5d58913122e2e9c31b85df001e002c5d480d70b5e34f460b8d41048e073c42b82cf0055003e037882680172e8c2ef86370d8e01bc3df8ab307260e340c48ba480073bcc0018eeb033a107477880191cce038403f400380d23aac00c8e670072012c32880691d5613d402580191cce002c77783d10072000c76985fb111e0fa42328e85033e003c3c44019833a10840368ef1033a002c77780691d56012c775804707a2118427a83e90f9e185c2138ef50246043c29240118702407a001cef300063bc42b880e500163bbc24b80691d560044775804707a2118425987ef0f9a0dba008c14f1dda000c7798ef10ae2070c0348eab08420064733400380163bbc044803f1dd63bcc24b81c30006004403a40039de6000c03ac1431ccd000e1658ef300063bb42878eb700ea)) (q (ReplayFast.packedGroup 6 0x2d3c12080d71585013e027890717d9013e0278dbb024601445ec87f700a203045ec405180a2088406b80dd040901460288851112501464088b8317cd013e0378aca809b013415882b71b2d01366a682ad1aa1012e37d83c88067074c41a402f96220c842b9402980660f2c014802f009a0d5a023c12d053a247407585df003d00ce1e58733120e27041e5802f0dfe0142017c22b04f60864659402987961ccc52a401380de02ac0098029071a1c2c023402993ee00a44e2802f13f6204c4f289d9110a27fc39386ef014e004c03780ab07220e344c980470aa232f45e789ef135e138c0ba8f28805f004c409806f01560e3410e80468053004c03780ab00521a0c02d402993ee00bc4f7858713f600a44ff80131026279403780ab1f2e1374354812f003a21942e389ae805f204c3fb8a1c8053004c2a786b900de02ac28280d28027274c409851113c900460578011025202bc36286bf002600a40378b4f11a100a603788a8802702bc36082010d7e1b141c6801311c622e44694013871a02bc3608201082e02bc35f8b4f12050046428882b0022012c185802900de004c02780af1bea035a009c731019e004c6bf402990a21ffc0578085011201bc0198029067a035c0178926806721443ff882b00de02bc041803301ad020e0428087124e033c4aa8683120a3cdc3468b72806720ac406833d022900a63ff8085011200a4041838d0065020e3ff88e7071a00a2025c06f009621444158737015e020c12080fa81072324444862b0112020c04387f7121625bc236861f07ca162460f820080971adc42887ff010a022402580e911fa1cc43118aa701762d3c07f890281d301bc428838d00961adc41580af0dc20224043802b154e03a415f8eb90c62045410085890c4103a6428838d007e1cc437687ff010a0224468884b1d5e22da025c7bb009603a4037811f071a22a408388d0823f039447e40e980961adc3ff8085011203a447e89030e62188c55380bb01ff212c75788ea81d301bc09f404b80de012c09f806f110e0e44455404b8c561c9c03787ff010a022407f89fd00520e3447380338fbe23aa014c0850112012a008c03310a200a407480af01ae00444aa4107810a021c3f04011815e035c01482a710a203a441786b7002221e442887370112020c4a087fb0fee2422074c0af01ae20ac39b80890106021c435861f1b0a1f6434682010c6236344ae80e90e6625343fd87f7122103a603788d1071a240c31586b70ffe021404485330fea24da014c0af01ae21444158089010e03a44358d850fb208043188029113225741c787270db2346447940299056021c6c282010ff202bc014822100de20ac3ec8631010e3614100808910d6041c45388810e4e1b641c685010756221a083c82b0fb21cdc39a80890106021c15d8667072211ac45740e981d22272025c8b30fbe22da019c8511056012c406803301d30e44137403390a220ac025880d0ffe22740198df5098a1f8c4a0403390a220440258033009f20ac4068114806700440578027010a02240418e51069a24ec53382310442246c2d082010b0600cc76781a31d2d00ce36e86bb020e2a1c019404b80de2144074814315a2214407486b70ffe053c4928391105e22740258941009e047a025c7ff0e6e021404480830ff6212c484804b1259058e11d80dc829f2d3c4bb4143905602bc0438b250fb23b0c10040e99056255407487d91abe2572074c0af0112021c40380e8823f02140448535125904564e688fa819f23cc1c688be805f1f7c48c40118112020c04386f30de20d440088c81005e3252008c35109061bc437980a3022a00441528005019e116208ac3511f7e0bba057c907015d00be41c802e815f25cc03788cd022a0e4c05781fd0e660224043838d12020eac1d483a5074e260c47086cb19d625f40d38c52822b254c057c115120e02bc2888922815f241c0b1887d023e004c0a180af022a241c0b1887d023e233449980850112212c1c6890110061b94043814e82c70454057890712660214044808700de2334009851f124603fc4c1884b10061b941c68901029f08744be886b12e5050e07f8982822b241c4a440af822a02ba09fc38d071e220208ac72d0d6a0452057c06f119a050c4b9806f0a8e252409f8983011a06546fa88e10d96053c057897c829f06544c180850112020c04386610c6a053c675890f0726028c1fa8337110639f20a7c0890106021c42d87fa827f01bc09f88cd0832050e1c68900822b01bc08a413f80de004c35a87271d5d04560098eae821f0eb44b04109a0ae0b22082c0330d2e35ca036c21b00d9031611c808c818732e465d870680a30e84028891e80db39840af8eb480b70e3406240219026016c03786e1028a008411f806d00520e4411d878a80db1fdc17d402181ae016c0db858700de1b840a2802119e6110c1c8820f071a1e2c11080dd0c9d016e10b802180420be4409806f0dc205c4467810f072208ec53c40218042204c1a5402190261b84082802100de233c06b82f901860c14690821906e50086010805b0406206c28d893c8043161c17c812300da05e42a88021022a23a41018d031542083c428884f102216cc0848319119d045603686e1020b29e403785f280db161c37082f90246152403686c30dc63d04428884f102216cc18c806f0055) (q (ReplayFast.packedGroup 6 0x31c131406d80ae016400a8011083a005c02486b70d6a1ae422f84c7097611ec06a806d1b82354401d87d51e2e177c08a406d823200ec3e5874d184a01046478ed70b6e16e432c8ca080af016400a805708be11c423d8d611b8a051c649405780b20054008841d002e012435b86b900da03b467c80571c3635846e2840f00761f2c1e6874b0ea23ecc30a896b1c72129426d80d10ad607ec0dd81e51a6d01b602c80150022107400b804901aa01b46b08dc519261df47f6804480db1c0c35b86b907ae04341b18177015206e2024c5dd0d321a5417485d10091016620e815a809b30f42ce8c54809701346418c79055231fa024c6b50d6e1c04170825304b20b140918f0300b237546b882a91b61005e00885dd002a09f2008c6990d2a1a7437d86b50d36004425084a5098213b427f80211482391c72585ff1d1d00460ae804b002a0044024806d0852009c08f807301ee03ac7d98fe5002e352416a8d4c80e703ec3a58fb31fca046400bc0171b8235dc6de83cf00e5005e00b80a70a0e362a08fc01502ba0044024806d04da37742838de881f7271c3e58d2a81ef03cc32340eb8e961f2c03c406d9ba235b421b8e2701be00ec03b874b1f660f4c6708e34809300440ae804b002a108c20e8dd11ada009c06f80770e961d347f28c25002e363c1738d6d1ba201240768045193901263de816880230054008841d004e05742118dd101be01dc3a685c10e96302c2db804b1ada374419a827d05e63a046d6820705520122008c011002a16dc02584371ada3744380833504fa0bcc74082e7058a36b401680b708720f6c154814908be075403680fa80230054025815d085216dc00886950df613fc08f40118b6e1c0c34a879305ca232c0088d331c46374c70340118d6a1aec35c81450d6e045466d89c10a0e104c6788e0f1ad234fc0758149044603dc008415d98d2108c0ad414d98d202e61368c4c814f370400b8d828097053400a804b0bfe35b2025c14d009617fc634404b8096053405385ff1c4d029e01d80b90852374470080df05a2029c72340b9829a012c41240a7839e029a03cc077138e01e406a8d2b02ba06a465a4073841202e2025c015084631a46ec8d6d0076374406f80770e9a309470087030df61c04025814102ba01cc02285751a8632740cf8d1c8097012c0b081699c8e142467e40a78936029a0afc0df0a0e37020adcc590a0e31920abc0211481053637d869509fa195400a811f18d237446b68e011c8e393c06f803b05a2073c24f80a6828f071402040d581be0354641411f8caa1ad4211813f1c56141c72541199aba141c6b44049844e0462013c11f18aa012461e40158df6005401382650d2a09cc34c841d0bae1ad4010801f02861954252865905d613f20a1c5bb0b85009e0b88026807b33042de8cae804f053400a86b50d7205d40138c55007a30bc0ad8cdb03fa30e201ecc490d6e1ae41328b11005e310408182a7059e30cc0aa8c3903521d9c615402782ea1adc35c8157004e0994588802f02060a9c6718cdd059e05a2013c17502be05740ab87030d6e1a5437d86b50d721a6c65f8ca5195200f41de81d3004e20ec532890d0932050c27e8ccb0bbe283a013c027028d05d635b86b50d72004c116898082d305a43d5855d00f61f440ab8cec82d3037c178414d802a1c0c35b86fb0d721c040a684231bb231a46e8803d01be05a40a082651b1e0b3c3e587531ffe0da47f1802e82d305a40b8c369002905a60a6842318d2057435a814f8042004a0a6c43704e600520a1ccb506560ce40a18cae821b1adc35c83d708e2103a00ac015189a376c0a682691bda10746ee810d0b6e16e46f88129894a0ba432c410d9bb610746ee8db501be1c0c35b86fb0d721c0435d81291b260f5c6f0810d07a6030c3ed83830eaa052c03d41299b6a037c6ed847102522d346f0414d802a376c214827e82870b3c12787ca80b31a5437d86b508e63a3a00ac1390e061adc37d86b90e021aec6da8c4d1be20b4c01e814304fe37b410886650fa2326c3a582a71f66005402c8ddf190e030c6ee82ad0946366c17084f502ba079c4e84143989a04e41348003084636d406f8df105ba377209fc0211d1d04e637d8a368253376c23d8c86823f00f401d8d5a822b08fc54841078d6a1ae44e040ff96f22dd431a8b7081f731a43a18c9c81d70d646f440e98caa3a3c6f840e387223c0a06ece33113e148400f40638272018a069c1f503fa23fc65889c0819f035c39540c1973e23da00dc6110da50046008801a815f004471840ab802213ea053c0112119027e008871a81070044807405b80223eba028c04f00a2016c0418cb117d1020e308804f00a2016c0418cb10c4e021603784cc8107013c028805b0ad2020c63d808501132d44043c06f1c39021602787231169020e3bc8bd10a222e7202dc083010a01bc04380fb00b60c0a043c6230c0619f474580e3179a39542c8880f013e236a042c06f0d0a2d3c06b8ac3071a2d22041cb4f01ae2f540378ac70722090452d40518042013c0288cb117ca020c5a883ab029a03140428b1705fe202435186a50d7a1b64540801f050616246c2882d0e7a0e6451e40858db62022041c38d00a1016e1c88a8480a332c40378ac900de1c9c028803f0222148c055405180de0144503806f03fa29d4544405180de) (ReplayFast.packedGroup 6 0x462a801518ba1184380870308fe00243348c69000e31041678065189a09cc61e8019185e005c61c80fd18c9006635c86bb063613d45544017987a00240038c4103520d246154015802a00240088c610cd231a42ff870100021c0c3fe4015802200045cf8432800300446308009000219a400c8c688003002400a805d002e30ac012800718820b3c0088c6101ce1adc35c82f50f523094013822b0002117c231817f0b4a3172000c701002e0044630800901ce0054615805d004a001c62082cf05ea1ea461287af0c86009c163876f01260a14246800118da31742db8d0a804f1aec35b86b91932117c04a40258d6e0a9c15681f91889005e00a8de7002e00446308cf918ba123400a8009000e310416780e70d6e1ae4334876f05ea117c3d58d9320920f5462c85bd07a500666f18014802f005402e80090d6e0a9c0fc82ab18890056003827d083e056a004c0111b9231246fb80090ea218540038d770d6a005400b8db5029e05940b58ce30cf634aa00bc0111b9231240038d771bee005c1b48db4802f005435a8013196a00e4004874d111e1d2c030801719c603e4289811a802f29946da80171a1d0056004874d184a1d2c0308db5002a32d40ac8d2b002f0ef46dc82db015e373200ac14b0d6e1ae435d8383002a320c01b8799012236f422f8362802b052c35c86bb042a06a40818d2b02a6338a004c6b70d721aec7108dbd0efa33bc03b908b1aa2320c01c814b196a36d4017838301460d8a003c007002200546e48025002e0024154803b1b4d002600880091bee001c35b86b5002a006471f8025002e1df43a98fff04ca372435c87010d76009c16482c505e60cd41ac80cd1bf6331c0c581a91a75009600880151bc900661368de4802b00240038015004a00cc00c803b86a60bca00cc26d0096010400c83690d6e1ad435c86bb025a01f465681a900a604dc691810302a6336200cc1230d761adc35a80190d720894609866900920d6419c80cd007604b2024c1230d6a1adc35d8019044a304c33486631baa0ba4131802d06d21adc35a86b90d7601f410a8cb4808337446b682a91b5900ce012826d002a00440048df7000e1c041a982f3058a009c6e88d6d006636b201dccb519c606a40a98d2a804f1adc35a81231e05009600a8011001237dc003802505e6009c6da8d551b3600ce3be82cd0ea63ffc6f94027802a001c01282f31aaa36d41548d9a804b00840124015800e005413282691bda048c012cb4f0d6a03a200ac265042209a400386fb1431002600482651899002600380b918d2048c35a86b7189200446308669182625e435d801901ce1c041408c3d009a0e6c11282c9058a33e41798c5d066a0ce42468c5118660b440e58082800f00240a685ff0022001c00a80090b6e1c0471f80331c9e173c71384351bda09940124007802a00240088027000e17342e78e3f1c9e00ce0198d6d04ca37b2019c03b0cce0b4c15a8c9a800f00440138df704ae005400485b70d6e1aec2ff8e3f1c4e369421a848f0c620f9464580071ada00ec3e5874b0e9a3ecc2e083d31c6a33e467a8dad1c520a445868228804f00240a64025859235b467c803b0f9638d42ad87c0802b00242ff8dd08013005400482651b69005600a8009189200446e485b71aa21e8c3a9825d0c72009a00ac009189200446e480e10bba16dc38086631baa173c6e08435002a09946a887a300761d343ea8c251b8a33e464182c919ea012c04740159b6a00262db8011002a002433286691c86173c00885dd1c3e10d46fb801700761df43ea874d1c5e30942548cf9192e010422f8a16801300542db801104ba0094169803304ca009c6fb85b7103e19147d9875500ee1df400480171ae21d5c2e78d5c8067009416985b7002a004412e8de5006637c440f86450b9e3ecc3aa8ddd0a6e00243ab40258b6e0054008825d004900ce2db8026804b37dc01280278bda035c2f440258e3e429200bcd6504ca379200ac01118c219a400887030df61ad435c85771e2d004635b86b50d72005400885dd002e0094624804d04fa009c2e58c6d0cca13246094027802a00442ee8017004a3124026827d0d6e1ad40918c130cca04a463640258022177400b8437002a009c0248d511b7a167403c87530c7209f402b8d510b3a128c35b86b50d721c046698181022a371401284c709aa0fac64180331c21015e38186b70df61ad435c85b704b617ac08a860103de2602024c0110bba005413e8015002e009c06f801100ee1d4c31c80490b6e172c02b86651ae2385c2ce81230bd5015e2db85ed0bd2097406b40498022005435a86b70d760064380803300420b1407140458bbe04aa019cdc30bba0bcc505851502e9005e20e805900ae01b405b801700e6057c6e640178e02005402283db058a00442ee841d01da1adc35c806d02fe02dc02b8059002e012434c86950d6a01ec01d87cb014e1d4430a8e23127e15fc6998101006602a426085d1008d02a60b3828080f7107402486b90d7635740538039195a2ad40d4814b1a4601ec3a886150afe35a2022c06d016e015c02c80150022107400b804901aa01cc0228d5d18f200dc0534045816e012401d87cb0e9a30940538045191d029e2ee86b70d6a3b5c2db8dc304c6145450580ee80e700540088017009217746e08d5100761f5428585b719c6)))) (q (q (ReplayFast.packedGroup 6 0x395401680ad03b1009e00686f7058a3e6c16488b10dea0a9c147813d05160a3403282cf0412009c02f83c9171e02d402d80b305b1009e37883bd033e0014126845920723824013400d8dea044437a800d04ce09c41e583c51d7602d413a80351179003609e80290496001421e800d00ce1bc4153828f05a240e401786d508b20a5424584a90306020c33382de805f1be437886f3000e028c61a8839162202f2014c6f90de21bd437b86f3054e0ef420d82650336017c05182bd051e01c46c880b5171e0b5c014866111aa020c24b8292805301c4377865b004f122c02d401d8c0e309a00bc027005200bc60786f3000600745f98039006e30542a980a3002e002460986350d160a6c21e817d00d20a7a01cc037003a16547228114806f009c019c0d314e900be014806f15be00bc00e84e5022900be42e8cfa80031cc4000401d92e22c9c39981fd0a9a01bc6078adf05fe009c00e802f182630543658953072611d4432873b0666054409d89ee804f2d8c1c68026805f0eac06983c8805329b4037888c8003189c000402780de2b7a009c553014600243798013065e031404d40138c5a152c009400180023aba012c0010419007600085f480330004639401780021f9a00ac0011491004e00087e4801700043834007920e1c442a783fb07420364035813507f6004c003800b002a033c1fd806b0016005409a801307f10056018854f014608f4164400b826a001c009862d0015004e40a871100260fec71d854f0f720052009c7110026153c3888815002e0494046801900120b0200cce3b03a20b1a00bc3fb1c76153c0188015890e004e051808c8017033c06d400780420fec5948f910e2201bc1a98b4f003a1bc45208dea8007241c0108001010a01bc564800b0442000c5f48627058a0b241c68b510e621bcc14b87b50142102a001c00b000e2f5c0378ac90442021400185dd0b3a166c0228ca3162e0bfc1c68b5101e20c6c028808500fe0dcc5ce400380de2b2452b8051000e2f5c0018b8100260f9c5ce86c9042e0dc45f280750726254c6978bd0802701440038bd700062e045f28307095e12c44638bd08017002c4098bd08017002c0fa80118a32004a005c08500a2000c5c0800717ae01bc564800b162e0e345a88be500222fa42588c750bba0bfc00a801707860da4697401787260efc0f9824904fe0204014401580de2b2417f81110792004c1c98172802301bc5648b170de602140038bd700062e047228b9d1a0a205c38b831d022e08d4009400b97ca000c5c0800b17d212c40378ac9000e2f5c028838d16a231d420b8044801700040378ac9071a2d440428731149e14a2003c06f00020214315800317023a4c37980e517ca2fa443c8bd1096208ec719852d01ba007c045883110561b9c41e846f06be0f942ee8c8c8007001c00a8b5100222c5c1ca800317d2002c00087310c4a154c38380a31dbe3f6c05f824b04ea2f32008c00100062fa431285530e621c1c0088a5d01463f6c4ba40118022005600080030fce2fa2005c38f14b9000e0018bd70fee0212001c08716a2000c37e800b1056001c5f2886d0b0e34d40518283058d002e04280a30c5a0b1c31680a3001601142ee80070aa60a0c00a8b51052e2f942c38d35105a1ce400b80090911005e31680a307ca0ee42d1401586e202fc59885d51eda259420e85788017002c0444011871e2d42005c83d0016028c042400b8016000c37e80070aa612145f2400b800e12bc6db8be4801307a45714007809e022439380038a5600060008003085e001c2128da50e021bec33f80810d6a1ae441d865d028609ac6f88db50cca37b2001c0010102000a003c001000e09c400086b50d7200242128f3b06f900260048007000209dc0084009802a177400380010d321a546fc80170016000404086b70d6a002403e4017801600542ee800700021adc34c86950df61ad43808687002e175c040807c802f09ac00040158016008400084250842005c2ee86fb0e021a1c35a86b909ea00545e18d510cd2359200bc5dd0df61c04343802100021ad435c8dbd1c1619a41be81f715b1005635b86b50d7213d42ce8bb08017001c000827700021c0c35a86b90e021aec0058015059201544e0881d03d6012c41a8f3a802b1ad4010800b00261adc35c8015002e00640128cad0b3a14545d840258e061bec35a86b9035215ec4e0401980021c0c37d86b90e0205040d480971a86055467e401580021c0c37d86b50d721c042158015028206a4098401780021ae465f81a9012e34c40aa8cec802b0004003826b00421c0c35b86990d2a1bec35a86b90e0210ac21086870bae011c00f8581035200f2008ce470a0e389a003c00700020204083400782723cea000c001000e00241b480070002004479581f509863cac07986fb078a043c1e340119bd2142467340098d6a1ae426989c0800f07b4000c00706d20002003c0110007000c38186fb0d6a1ae4098400383fa041a000c011000237dc00480070016379400182cf0e061bec3808f2b1bd2124400a874b19de01dc64380390352030a00ac0610eea027c68681cd14ca339a005c6fb022100060058c2f002a000462a8009000e31041678065002231846328491015630e40d48c2b08ce010c143400b8002315400884f518c21ae46328f3b0ada002a00ac01118c2) (ReplayFast.packedGroup 5 0xd6021803900b201e2012c14f0a3200f200cc0290013154c05180090032255c03483c106ce278a010c553014600240388069061203440398074801700d40108163118601dc1f280e5004a16dc09f800f0b121fdc03f81130c920e4c00582830c3620c437286e710ce0c8c59f804280ef1fdc1f9807701ca00942db86550c5612bc11d809900fe044c3b28e81095a107c44b4081808a12c401e4025804a230a03fc60b0b210096315802507560314089403580da01c403a803500061ab41ef862b020a06d40bb83a280eb01c40368074802b0054090406580ca003a03ec04d0c6a010a013c06b004d01ee2af8555007901e6270817a80ef149c22d40038932000a03ac449000501ce227800280e30654001406d8a8e000a035c5430005018e378800280b71b24122404f805a016a015c033003b00ac00e80630006204c027803e80c7204c01f8063188e019e28c814e809f003c02780638ad60512027c885000e013a015c001005501560268043025e003a018c30105fe00c2020c0371b5200c2016c00100ad002e18a82f6800300040074005871a0102000c0010c222f32000c0010b1a1cc431384c309ae26dc1b2800500163af40d6883517b9000607280170b0e1cc405885f71c9a2f343bb8631005a0004001815700aa0d8403140658b0e0a0c5b940219c66007a006c0210019005e010801680c3008407f405f8042036a02ec0211435016e0108e78803f008400f405980420ed202bc02107f101560108a3c80a7008453e405180422dfa027c021155901360108b92809700845c4404980423012023c021164101160108c28808700845ca404180422de201ec021180d00ee0108b38807300845e3403780422cf2018c02115f9008e0108b44803b0084579401180422cda007c021006e00844098c010022044401081f50076204c37f80f5003a003c5df85b5013a0ca2007c4f1001d0076010803d000600ec4098039004600c40628105072605f400e403d804200f401d88131802010404e87e902662782020c03b019200f60108036807701bc0108d88806f00dc5b84039804201bc5688033089900de03789cc806b064c001402f89ca000a016c0051c8900a60c68191014618b461a81090135009e222800280370cb4001400d966e2ccc4428b02800b1bcc37b86f50dde1bc437c8003001a22c4162800503ea02941e483cb14021f7422c81b302da05ba002c00d0dee0b147cd82c911621bbc37a8813004e00a400283c5003609ec05a85ff0ca9001637886f50dee09dc1de80051a1223540604029801a1bdc013806f058a1be437786f50de60f2c1e48fe104ee407c05a85b10196)) (q (ReplayFast.packedGroup 4 0xac001838d0046204c28880ba80570c5c0064029817612c401b4025801200b2010c00b009d006608e814f0a3201bc00c8813007d00661c6881300661c9c05d811100cd004e037801c801b015c005c81300130234001c033102600240108001001201d40018393001201c4034800f003210f45cf8d5309a2007c01a86a30d5a2da2001c00900da01c41c386b100050026000800f0012004c00680190092002c6bc80108017013421f800b002e161c012869105fa30ec1c386eb072621a45954009801a0022009c00d00120064006800f00260e740254013801e002c00b8587110a198427186c900aa218c4159093125e34d2006c01902fa000400680490052012c007855f0a6100360058017003205f4000801300de00ac00785870052003c00682ff004a18d414d4025809a10fc02d40138016005c009802510061b94032863e804b004c00c85ef001d004e00c8557000205f4009800700aa29ec7c44013861a00040c8817d0032002c00b8025074a004a012c30d0aae014459a88030dd61b94434800f009a01f41fb89630e2500660008019004a00f401a802f0a2200e201ac06d0005006601280190086002c00b800f0b0e10fc6bc803b00de00ac17f807b0da21022012c07102fa00640218081008a002c00b800f004a00d403d879508d1) (q (ReplayFast.packedGroup 3 0x102006c00900de015c005800900de00740178829029e0e3428c80ba800b002c0018005005e01ac0318015000a018c08540058006049c1a9807b1bd6042a000c06f00020032001c06f1026009400c881300de017c037801d027e19540138813001e007c005800300f6004c0318cd3021600242c4800b00f6004c21e86190dca219c416801b14ca1b34018873d000a134402e8395002204bc023400580a61434762400380de00740018005000601bc00e8813027e007c00785891b66218c415861b0506227c00b8c3500420e340114027842e002a011c02900ba217a009c02f004d002e005806f00ae008c00c80128047) (ReplayFast.packedGroup 1 0x48380191026002c003800d00120014000800300de003c02b801d03be005c2c3838d00c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33847 : (runProg 6 (evenMask 217) (s33847,get4 s33847 0) p33847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h64 h69 h78 h84 h88 h96 h100 h111 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s33847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z802,Z5193,Z802,Z802⟩,⟨(R u100 Z1752 100),(R Z5848 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2703,Z6594,Z2703,Z2703⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4191,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1022 84) u88 88),Z5312,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1972,Z6056,Z1972,Z1972⟩,⟨(R Z2927 u88 88),Z6953,(R Z2927 u88 88),(R Z2927 u88 88)⟩⟩,⟨⟨(R u1 Z405 1),Z4415,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),Z5457,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6232,Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z7673,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,Z4730,Z615,Z615⟩,⟨Z1487,Z5730,Z1487,Z1487⟩,⟨(R Z2506 u108 108),Z6420,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5219,Z864,Z864⟩,⟨(R u100 Z1848 100),Z5868,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2745 u61 61),Z6636,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z292,Z4246,Z292,Z292⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5336 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2007 71),Z6098,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z7016,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4582,Z470,Z470⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨(R u44 Z2258 44),Z6292,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3291 126),(R Z7840 u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4793,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1577 u32 32),Z5768,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6464,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),Z5265,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨Z2842,Z6684,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),Z4294,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,Z5390,Z1121,Z1121⟩,⟨(R u100 Z2061 100),Z6142,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3020 57),(R Z7255 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z540,(R Z4659 u117 117),Z540,Z540⟩,⟨Z1388,Z5544,Z1388,Z1388⟩,⟨(R u126 Z2377 126),(R Z6340 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3324⟩,⟨⟨(R u7 Z713 7),Z4849,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1642 96),(R Z5785 u117 117),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2631,(R Z6506 u88 88),Z2631,Z2631⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z5292,Z961,Z961⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨Z2878,Z6762,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4363,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5407,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7543 u111 111),Z3071,Z3071⟩⟩,⟨⟨Z573,(R Z4694 u117 117),Z573,Z573⟩,⟨(R u96 Z1433 96),(R Z5573 u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2415,Z6378,Z2415,Z2415⟩,Z3382⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4885 u117 117),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u65 Z1704 65),Z5831,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z6546 u28 28),Z2668,Z2668⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5201,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5853 u117 117),Z1756,Z1756⟩,⟨(R u84 Z2707 84),Z6608,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5319,Z1032,Z1032⟩,⟨Z1976,(R Z6064 u28 28),Z1976,Z1976⟩,⟨(R u57 Z2939 57),(R Z6972 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4539 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5471,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 (R u43 Z2196 43) 44),Z6248,(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨Z3211,(R (R Z7695 u28 28) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z623 u14 14),Z4773,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1497 u94 94),Z5736,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2518 57),Z6432,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z5227,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1856 100),Z5872,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u126 Z2815 126),Z6648,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4255,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,Z5363,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6110,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z7038,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4631,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1340 u94 94),(R Z5499 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2310,Z6304,Z2310,Z2310⟩,(R u126 Z3301 126)⟩,⟨⟨(R u78 Z689 78),Z4797,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1582 96),Z5772,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2602,Z6476,Z2602,Z2602⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5271,Z917,Z917⟩,⟨Z1895,(R Z5986 u88 88),Z1895,Z1895⟩,⟨Z2851,(R Z6704 u111 111),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z329 71),Z4303,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5395,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u100 Z2068 100),Z6152,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7280 u111 111),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4667,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,Z5560,Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z6350,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3335⟩,⟨⟨(R u7 Z720 7),Z4861,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5817,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨Z2645,(R Z6514 u88 88),Z2645,Z2645⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),Z5296,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6022,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2897,(R (R Z6845 u28 28) u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z361 71),Z4390,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5411,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z6196 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u108 108),(R Z7588 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z583,Z4703,Z583,Z583⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5578,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2425,(R Z6390 u111 111),Z2425,Z2425⟩,Z3388⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z4889,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z1734 u36 36),Z5835,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z6558 u28 28) u111 111),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z5206,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5859 u117 117),Z1765,Z1765⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z6620 u111 111),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R Z269 u14 14),Z4223,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1046,Z5325,Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6076,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6981,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4551,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5483,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u43 Z2243 43) 44),Z6260,(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7740 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4781,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5745,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2542 121),Z6444,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R Z5231 u117 117),Z895,Z895⟩,⟨(R (R u100 Z1865 100) u108 108),Z5960,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2825,Z6656,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),Z4274,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,Z5374,Z1082,Z1082⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨(R u121 Z2963 121),(R Z7178 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4642,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1363 u28 28),(R Z5503 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6318,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4818,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1586 96),Z5777,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2610,Z6490,Z2610,Z2610⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,Z5275,Z943,Z943⟩,⟨Z1902,Z5994,Z1902,Z1902⟩,⟨Z2859,Z6712,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4311,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1137 7),(R Z5399 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,Z6164,Z2072,Z2072⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7359 u28 28) u111 111),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4675,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1423,Z5564,Z1423,Z1423⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6358 u88 88),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3355⟩,⟨⟨(R u71 Z733 71),Z4865,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,(R Z6526 u88 88),Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,⟨(R u84 Z1010 84),Z5304,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1951,Z6032,Z1951,Z1951⟩,⟨Z2905,Z6869,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z367 71),Z4398,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5415,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2136,Z6206,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7592 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z593,(R Z4714 u117 117),Z593,Z593⟩,⟨Z1447,(R Z5582 u117 117),Z1447,Z1447⟩,⟨Z2463,Z6398,Z2463,Z2463⟩,Z3415⟩,⟨⟨(R u96 Z794 96),(R Z4894 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1740 100),Z5840,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2694,(R Z6566 u28 28),Z2694,Z2694⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5214,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1797 100),(R Z5864 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6628,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z287 78),Z4231,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1054,Z5332,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6084,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R (R Z6998 u28 28) u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4567,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1293 30),Z5487,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u44 (R u43 Z2249 43) 44),Z6276,(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨Z3259,(R (R Z7751 u28 28) u111 111),Z3259,Z3259⟩⟩,⟨⟨Z644,Z4788,Z644,Z644⟩,⟨Z1569,Z5762,Z1569,Z1569⟩,⟨Z2560,(R Z6452 u88 88),Z2560,Z2560⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z5258,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5970,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2833,Z6670,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z316 7),Z4286,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1093 30),(R Z5378 u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2055 u36 36),(R Z6130 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7220,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4651,Z493,Z493⟩,⟨Z1375,Z5508,Z1375,Z1375⟩,⟨(R Z2342 u111 111),Z6328,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3319⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4822 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1595,Z5781,Z1595,Z1595⟩,⟨Z2619,(R Z6498 u88 88),Z2619,Z2619⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R Z5288 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6002,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2874 u117 117),Z6733,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5403,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z6178,Z2076,Z2076⟩,⟨(R u121 Z3055 121),(R Z7476 u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z557,Z4683,Z557,Z557⟩,⟨(R u84 Z1428 84),(R Z5568 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u43 Z2407 43),Z6368,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3373⟩,⟨⟨(R u71 Z745 71),Z4881,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5827,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2664,(R Z6536 u28 28),Z2664,Z2664⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4034 u117 117),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5308 u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨Z2916,Z6926,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z389 1),(R Z4406 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5424,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2171,(R Z6222 u111 111),Z2171,Z2171⟩,⟨(R u126 Z3198 126),(R Z7637 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4721,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1461,Z5586,Z1461,Z1461⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z6408 u88 88),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3428⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4900 u117 117),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1746,Z5844,Z1746,Z1746⟩,⟨(R u84 Z2699 84),Z6580,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z803 96),Z5197,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1753 100),(R Z5849 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2704 100),Z6596,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4195,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5313,Z1023,Z1023⟩,⟨Z1973,(R Z6058 u88 88),Z1973,Z1973⟩,⟨(R Z2928 u88 88),Z6957,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u65 Z415 65),Z4419,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u108 108),Z6236,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3205 126),(R Z7675 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z618,Z4731,Z618,Z618⟩,⟨Z1490,Z5731,Z1490,Z1490⟩,⟨Z2507,Z6422,Z2507,Z2507⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5220,Z873,Z873⟩,⟨(R u100 Z1850 100),(R Z5869 u117 117),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u126 Z2809 126),(R Z6642 u111 111),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z293 78),Z4247,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5337,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2010 71),Z6100,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z7024 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4583,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1336 u94 94),Z5493,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u44 Z2261 44),Z6294,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u126 Z3292 126),(R Z7841 u111 111),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4794,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1578 u32 32),Z5769,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6468,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z5266,Z909,Z909⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨Z2848,Z6686,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),Z4295,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5391,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2062 100),Z6144,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7256 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4662,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1389,(R Z5547 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2380 126),Z6342,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3326⟩,⟨⟨(R u7 Z714 7),Z4852,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5786,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨Z2632,(R Z6508 u88 88),Z2632,Z2632⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5293,Z969,Z969⟩,⟨Z1928,Z6012,Z1928,Z1928⟩,⟨Z2884,(R Z6783 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),Z4367,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5408 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6190 u88 88),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7566,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z574,(R Z4695 u117 117),Z574,Z574⟩,⟨(R u84 Z1434 84),Z5575,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2417,Z6380,Z2417,Z2417⟩,Z3384⟩,⟨⟨(R Z780 u14 14),Z4886,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,(R Z5832 u117 117),Z1706,Z1706⟩,⟨Z2671,(R Z6548 u28 28),Z2671,Z2671⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),Z5202,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5854,Z1757,Z1757⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6610,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨Z1034,Z5320,Z1034,Z1034⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6975,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4543,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5472,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R Z6252 u88 88),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3231,(R (R Z7696 u28 28) u88 88),Z3231,Z3231⟩⟩,⟨⟨Z625,Z4774,Z625,Z625⟩,⟨(R Z1498 u94 94),Z5737,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2525 57),(R Z6438 u111 111),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),Z5228,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1857 100),Z5954,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 Z2816 126),Z6650,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4259,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1078 30),Z5366,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2022 71),Z6112,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),(R Z7097 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4633 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1341,Z5500,Z1341,Z1341⟩,⟨Z2313,(R Z6306 u88 88),Z2313,Z2313⟩,(R u126 Z3302 126)⟩,⟨⟨(R u78 Z691 78),Z4798,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1583 96),Z5773,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2605,(R Z6484 u111 111),Z2605,Z2605⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z5272,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R Z5988 u88 88),Z1897,Z1897⟩,⟨Z2856,(R Z6706 u111 111),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z330 71),Z4306,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z5396,Z1129,Z1129⟩,⟨(R u100 Z2069 100),(R Z6158 u111 111),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3031 57),(R Z7322 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z546,Z4670,Z546,Z546⟩,⟨Z1393,Z5561,Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z6352,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3351⟩,⟨⟨(R u7 Z722 7),Z4862,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5818,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨Z2646,(R Z6516 u88 88),Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z5297,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6024,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6846 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4391,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5412 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3121 u108 108),(R Z7589 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z584,Z4707,Z584,Z584⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5579,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2454,(R Z6392 u111 111),Z2454,Z2454⟩,Z3390⟩,⟨⟨(R u78 Z788 78),(R Z4890 u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1735 u36 36),Z5836,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),(R (R Z6560 u28 28) u111 111),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5207,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z1779 43),Z5860,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6622,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z270,Z4225,Z270,Z270⟩,⟨Z1047,Z5326,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6078,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6986 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,Z4561,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5484 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u43 Z2245 43) 44),Z6264,(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7746 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4782,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,Z5750,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3505⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3809,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z5232,Z897,Z897⟩,⟨(R (R u100 Z1866 100) u108 108),Z5962,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2826,(R Z6664 u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z311 7),Z4275,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u30 Z1084 30),Z5375,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2052 u36 36),Z6124,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2964 121),(R Z7192 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4643,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1364 u28 28),(R Z5504 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6322,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4819,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1588 96),Z5778,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2611,Z6492,Z2611,Z2611⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),Z5276,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1908,Z5996,Z1908,Z1908⟩,⟨Z2860,Z6719,Z2860,Z2860⟩⟩,⟨⟨Z334,Z4315,Z334,Z334⟩,⟨(R u7 Z1139 7),Z5400,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2073 100),Z6168,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z3045 121),(R Z7413 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z551,(R Z4678 u117 117),Z551,Z551⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5565,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6360 u88 88),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3357⟩,⟨⟨(R u71 Z736 71),Z4866,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5822,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,(R Z6528 u88 88),Z2661,Z2661⟩,Z3642⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3993,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1011 84),Z5305,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1952,Z6036,Z1952,Z1952⟩,⟨Z2907,Z6901,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z369 71),Z4399,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5417,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u44 Z2140 44),Z6208,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7594 u28 28) u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4715 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u30 Z1449 30),(R Z5583 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u44 Z2472 44),Z6400,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3422⟩,⟨⟨(R u78 Z795 78),Z4895,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1741 100),Z5841,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u100 Z2695 100),(R Z6568 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5215,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R Z5865 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6630,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z288 78),Z4235,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1060,Z5333,Z1060,Z1060⟩,⟨(R u7 Z1995 7),(R Z6092 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z6999 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4571,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u30 Z1305 30),Z5489,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u44 (R u43 Z2252 43) 44),(R Z6284 u111 111),(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨(R Z3260 u111 111),(R Z7762 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z651 u69 69),Z4789,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1571,Z5765,Z1571,Z1571⟩,⟨Z2564,(R Z6454 u28 28),Z2564,Z2564⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5260,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5972,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2836,Z6672,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),Z4287,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1099 u54 54),Z5379,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u100 Z2057 100),(R Z6132 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u43 Z503 43),Z4654,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1378,Z5534,Z1378,Z1378⟩,⟨(R Z2344 u111 111),Z6330,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3320⟩,⟨⟨Z705,Z4823,Z705,Z705⟩,⟨Z1605,Z5782,Z1605,Z1605⟩,⟨Z2620,(R Z6500 u88 88),Z2620,Z2620⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z5289,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6004,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2875 u117 117),Z6749,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4354 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5404 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z6180,Z2080,Z2080⟩,⟨(R u121 Z3057 121),(R Z7491 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4686,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1429 84),Z5569,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2409,Z6370,Z2409,Z2409⟩,Z3375⟩,⟨⟨(R u71 Z748 71),Z4882,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5828 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z6538 u28 28),Z2665,Z2665⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4042,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z5309 u117 117),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1963,Z6048,Z1963,Z1963⟩,⟨Z2921,(R Z6929 u111 111),Z2921,Z2921⟩⟩,⟨⟨(R u1 Z392 1),(R Z4407 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5427 u117 117),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2183 u108 108),(R Z6224 u111 111),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3200 126),(R Z7641 u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4722,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1464,Z5710,Z1464,Z1464⟩,⟨(R (R Z2503 u108 108) u111 111),(R Z6410 u28 28),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3441⟩,⟨⟨(R u78 Z799 78),Z4901,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1749 100),Z5845,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 Z2700 100),Z6582,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z804 96),Z5198,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1754 100),Z5850,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u84 Z2705 84),Z6600,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4197,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z5316,Z1025,Z1025⟩,⟨Z1974,(R Z6060 u88 88),Z1974,Z1974⟩,⟨(R Z2929 u88 88),(R Z6961 u28 28),(R Z2929 u88 88),(R Z2929 u88 88)⟩⟩,⟨⟨(R u65 Z418 65),Z4531,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5468,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 (R u43 Z2191 43) 44),Z6240,(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨(R u126 Z3207 126),Z7687,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4768,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1495 u94 94),Z5733,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5221,Z882,Z882⟩,⟨(R u100 Z1851 100),(R Z5870 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2812 126),(R Z6644 u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4249,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5338,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2013 71),Z6102,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7025,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4623,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1337 u94 94),(R Z5495 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6296,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u126 Z3293 126),(R Z7847 u111 111),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4795 u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1580 96),(R Z5770 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6472,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,Z5269,Z910,Z910⟩,⟨Z1893,Z5982,Z1893,Z1893⟩,⟨Z2849,Z6688,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z327 71),(R Z4298 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5393 u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2064,Z6148,Z2064,Z2064⟩,⟨(R u57 Z3022 57),Z7277,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4663,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1390,Z5549,Z1390,Z1390⟩,⟨(R u126 Z2382 126),Z6344,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3328⟩,⟨⟨(R u7 Z716 7),Z4857,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5787,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨Z2634,(R Z6510 u88 88),Z2634,Z2634⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R Z5294 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R Z6018 u111 111),Z1931,Z1931⟩,⟨Z2885,Z6791,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z343 7),Z4379,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5409,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z6192 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u108 108),(R Z7568 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z575,Z4699,Z575,Z575⟩,⟨(R u84 Z1435 84),Z5576,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2418 43),Z6382,(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3385⟩,⟨⟨(R Z783 u32 32),Z4887,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,(R Z5833 u117 117),Z1712,Z1712⟩,⟨Z2677,(R Z6550 u28 28),Z2677,Z2677⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z5203,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5855,Z1758,Z1758⟩,⟨(R u100 Z2709 100),Z6612,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z266,Z4215,Z266,Z266⟩,⟨Z1038,Z5322,Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z6072,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6976,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4546,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5481,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2200 43),(R Z6254 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7721 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4777,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5741,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2535 121),(R Z6440 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5229,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1860 100),Z5956,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 Z2818 126),Z6652,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4270,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5371,Z1079,Z1079⟩,⟨(R Z2024 u111 111),Z6114,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z481,(R Z4635 u117 117),Z481,Z481⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6308 u88 88),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u78 Z693 78),Z4803,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1584 96),Z5774,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2607,Z6486,Z2607,Z2607⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z5273 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R Z5990 u28 28),Z1898,Z1898⟩,⟨Z2857,(R Z6708 u111 111),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z331 71),Z4307,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5397,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,(R Z6160 u111 111),Z2070,Z2070⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7351 u88 88),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z547,Z4671,Z547,Z547⟩,⟨(R u96 Z1421 96),(R Z5562 u117 117),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6354,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3352⟩,⟨⟨(R u7 Z723 7),Z4863,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5819 u117 117),Z1659,Z1659⟩,⟨Z2649,(R (R Z6522 u88 88) u111 111),Z2649,Z2649⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3983,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1005 84),Z5301,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6026,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6847 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4393,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1177 u88 88),(R Z5413 u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2128 121),Z6202,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3123 u108 108),(R Z7590 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z586,(R Z4709 u117 117),Z586,Z586⟩,⟨(R u96 Z1439 96),Z5580,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u44 Z2459 44),Z6394,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3412⟩,⟨⟨(R u96 Z790 96),Z4891,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1736 u36 36),Z5837,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6562 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),Z5862,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2735,Z6624,Z2735,Z2735⟩⟩,⟨⟨(R Z271 u14 14),Z4226,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1049,Z5329,Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6080,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z6990 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5485,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R u43 Z2246 43) 44),Z6268,(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3255,(R Z7747 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z635 78),Z4783,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1566,Z5752,Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z899,Z5233,Z899,Z899⟩,⟨(R u100 Z1867 100),Z5964,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2827,Z6666,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z313 7),Z4282,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u30 Z1087 30),Z5376,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2053 u36 36),(R Z6126 u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7200,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z485 78),Z4646,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1372,(R Z5505 u117 117),Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z6324,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3317⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4820,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1589 96),(R Z5779 u117 117),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2612,(R (R Z6494 u28 28) u88 88),Z2612,Z2612⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z5285,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u69 69),Z5998,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2872 u117 117),Z6725,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4327,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5401,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),Z6172,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3046 121),Z7428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4679 u117 117),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u96 Z1426 96),Z5566,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u43 Z2402 43),(R Z6362 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3359⟩,⟨⟨(R u71 Z739 71),Z4867,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5825,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z6530 u88 88),Z2662,Z2662⟩,Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4022,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1012 84),Z5306,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1953,Z6040,Z1953,Z1953⟩,⟨Z2910,Z6919,Z2910,Z2910⟩⟩,⟨⟨(R Z386 u88 88),Z4402,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R Z1205 u20 20),Z5421,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2151 44),Z6212,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3195 126),(R Z7595 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4718 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u30 Z1450 30),Z5584,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6404,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3425⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4896,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1743,Z5842,Z1743,Z1743⟩,⟨(R u84 Z2696 84),Z6572,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1845 100),Z5866,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6632,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4239 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1070 u69 69),Z5334,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1996 7),Z6094,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z7000 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4575 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5490 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 Z2254 44),Z6286,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3261 u111 111),(R (R Z7766 u28 28) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z679 78),Z4791,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1572,Z5766,Z1572,Z1572⟩,⟨Z2576,(R Z6456 u28 28),Z2576,Z2576⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z5261,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨Z2837,(R Z6680 u111 111),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),Z4290,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5380,Z1108,Z1108⟩,⟨Z2058,Z6136,Z2058,Z2058⟩,⟨Z3018,(R Z7252 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z514,Z4655,Z514,Z514⟩,⟨Z1384,Z5540,Z1384,Z1384⟩,⟨(R Z2345 u111 111),Z6332,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3321⟩,⟨⟨(R u7 Z707 7),Z4824,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1638 96),(R Z5783 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2623,(R Z6502 u88 88),Z2623,Z2623⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z5290,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6006,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2876,(R Z6754 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z339 7),(R Z4355 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5405,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z7510,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4691,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5570,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2411,Z6374,Z2411,Z2411⟩,Z3378⟩,⟨⟨(R Z754 u111 111),Z4883,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1698 65),Z5829,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z6542 u28 28),Z2666,Z2666⟩,Z3663⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4043,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5310,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨Z2925,Z6931,Z2925,Z2925⟩⟩,⟨⟨(R u1 Z398 1),Z4411,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨(R Z2185 u108 108),Z6226,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3201 126),(R Z7650 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4723,Z599,Z599⟩,⟨(R Z1473 u61 61),Z5712,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2504 u111 111),(R Z6412 u28 28),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3443⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4902,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1750 100),Z5846,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u84 Z2701 84),Z6584,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z5200,Z811,Z811⟩,⟨Z1755,Z5852,Z1755,Z1755⟩,⟨(R u100 Z2706 100),Z6602,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4199,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,Z5317,Z1027,Z1027⟩,⟨Z1975,(R Z6062 u28 28),Z1975,Z1975⟩,⟨(R Z2930 u88 88),Z6965,(R Z2930 u88 88),(R Z2930 u88 88)⟩⟩,⟨⟨(R u65 Z421 65),Z4535,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z5470,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 (R u43 Z2194 43) 44),Z6244,(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R (R Z7694 u28 28) u88 88) u111 111),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4770,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1496 u94 94),Z5735,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2512 57),Z6428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),Z5224,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1854 100),(R Z5871 u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 Z2813 126),Z6646,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4251,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,Z5339,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z7026,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4627,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1339 u94 94),Z5497,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7852 u111 111),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4796,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1581 96),Z5771,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2596,Z6474,Z2596,Z2596⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,Z5270,Z915,Z915⟩,⟨Z1894,Z5984,Z1894,Z1894⟩,⟨Z2850,(R Z6702 u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),(R Z4299 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5394,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2067 100),Z6150,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3029 57),Z7278,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4666,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1391,Z5559,Z1391,Z1391⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6348,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3333⟩,⟨⟨(R u7 Z719 7),Z4860,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5788,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2635,(R Z6512 u88 88),Z2635,Z2635⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z5295,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,(R Z6020 u111 111),Z1937,Z1937⟩,⟨Z2888,(R Z6808 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),Z4383,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5410,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6194 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,(R (R Z7578 u28 28) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z578,Z4702,Z578,Z578⟩,⟨Z1436,(R Z5577 u117 117),Z1436,Z1436⟩,⟨(R u43 Z2420 43),Z6384,(R u43 Z2420 43),(R u43 Z2420 43)⟩,Z3386⟩,⟨⟨(R u78 Z785 78),Z4888,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1729,(R Z5834 u117 117),Z1729,Z1729⟩,⟨(R Z2687 u36 36),(R Z6552 u28 28),(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z827 1),Z5205,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R Z5858 u117 117),Z1763,Z1763⟩,⟨(R u84 Z2710 84),(R Z6618 u111 111),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z268 u14 14),Z4221,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1044,Z5324,Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6980,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4547,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5482,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2207 43),(R Z6256 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7736 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4779,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5744,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2541 121),Z6442,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z5230,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1863 100),Z5958,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2821 u117 117),Z6654,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4271,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1081 30),Z5372,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z7160 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z482,Z4639,Z482,Z482⟩,⟨Z1361,Z5502,Z1361,Z1361⟩,⟨(R (R Z2318 u46 46) u61 61),Z6316,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u78 Z696 78),Z4811,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1585 96),Z5776,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2608,Z6488,Z2608,Z2608⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z5274,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,(R Z5992 u28 28),Z1899,Z1899⟩,⟨Z2858,Z6710,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),Z4310,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5398,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6162,Z2071,Z2071⟩,⟨(R u57 Z3033 57),(R Z7356 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,Z4674,Z548,Z548⟩,⟨(R u84 Z1422 84),Z5563,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2391 126),Z6356,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3353⟩,⟨⟨(R u7 Z725 7),(R Z4864 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5820,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R (R Z6524 u88 88) u111 111),Z2658,Z2658⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5303 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6028,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6866 u111 111),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4395,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,(R Z5414 u117 117),Z1198,Z1198⟩,⟨(R Z2131 u107 107),Z6204,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z589,(R Z4711 u117 117),Z589,Z589⟩,⟨(R u84 Z1440 84),(R Z5581 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2461 44),Z6396,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3413⟩,⟨⟨Z791,Z4892,Z791,Z791⟩,⟨(R u100 Z1739 100),Z5838,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2693,(R Z6564 u28 28),Z2693,Z2693⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5211,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1794 100),(R Z5863 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2738,Z6626,Z2738,Z2738⟩⟩,⟨⟨(R Z272 u14 14),Z4227,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1051,Z5330,Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6082,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),(R Z6995 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z456,Z4563,Z456,Z456⟩,⟨Z1288,Z5486,Z1288,Z1288⟩,⟨(R u44 (R u43 Z2248 43) 44),Z6272,(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨(R Z3258 u111 111),(R Z7749 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z637,Z4785,Z637,Z637⟩,⟨Z1568,Z5761,Z1568,Z1568⟩,⟨(R Z2556 u117 117),(R Z6450 u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z5234,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5968,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2830,Z6668,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),Z4283,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,Z5377,Z1088,Z1088⟩,⟨Z2054,(R Z6128 u88 88),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z490,Z4647,Z490,Z490⟩,⟨Z1373,Z5506,Z1373,Z1373⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,Z3318⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4821,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1592,Z5780,Z1592,Z1592⟩,⟨Z2613,(R (R Z6496 u28 28) u88 88),Z2613,Z2613⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z5286,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6000,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2873 u117 117),Z6731,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4346,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5402,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2075 100),Z6176,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z3048 121),(R (R Z7450 u28 28) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4682,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u96 Z1427 96),Z5567,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2404,(R Z6364 u28 28),Z2404,Z2404⟩,Z3372⟩,⟨⟨(R u71 Z742 71),Z4876,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R Z6532 u88 88),Z2663,Z2663⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4031,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R Z5307 u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1954,Z6044,Z1954,Z1954⟩,⟨Z2912,Z6925,Z2912,Z2912⟩⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨(R Z1206 u32 32),Z5423,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6216,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z7596 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4719 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u30 Z1455 30),Z5585,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2501 u108 108) u111 111),(R Z6406 u88 88),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3427⟩,⟨⟨(R u78 Z797 78),(R Z4899 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1744,(R Z5843 u117 117),Z1744,Z1744⟩,⟨(R u100 Z2698 100),Z6576,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5218 u117 117),Z859,Z859⟩,⟨(R u100 Z1847 100),Z5867,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6634,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z291 78),Z4243,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5335,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1997 7),Z6096,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z7003,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z469,Z4579,Z469,Z469⟩,⟨Z1316,Z5491,Z1316,Z1316⟩,⟨(R u44 Z2255 44),Z6288,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3263 u111 111),(R (R Z7767 u28 28) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z680 78),Z4792,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1574 u32 32),Z5767,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6460,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z5263,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨Z2839,Z6682,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),Z4291,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,Z5381,Z1112,Z1112⟩,⟨Z2059,Z6138,Z2059,Z2059⟩,⟨(R u57 Z3019 57),(R (R Z7254 u28 28) u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z525,(R Z4658 u117 117),Z525,Z525⟩,⟨Z1385,Z5543,Z1385,Z1385⟩,⟨Z2346,(R Z6338 u111 111),Z2346,Z2346⟩,Z3322⟩,⟨⟨(R u7 Z710 7),Z4825,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1639 96),(R Z5784 u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2626,(R Z6504 u88 88),Z2626,Z2626⟩,Z3608⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z958,Z5291,Z958,Z958⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R Z2877 u117 117),(R Z6761 u111 111),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4362,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5406,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6184,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R Z3069 u107 107),(R Z7520 u88 88),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4693 u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u96 Z1432 96),Z5571,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u43 Z2413 43),Z6376,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3380⟩,⟨⟨Z758,Z4884,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R Z6544 u28 28),Z2667,Z2667⟩,Z3666⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4046,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5311,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1971,Z6054,Z1971,Z1971⟩,⟨(R Z2926 u88 88),Z6951,(R Z2926 u88 88),(R Z2926 u88 88)⟩⟩,⟨⟨(R u1 Z404 1),Z4414,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),Z5456,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u108 108),Z6228,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3202 126),(R Z7651 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z612,Z4727,Z612,Z612⟩,⟨Z1484,Z5715,Z1484,Z1484⟩,⟨(R (R Z2505 u108 108) u111 111),Z6416,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3446⟩,⟨⟨(R u96 Z801 96),Z4903,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1751 100),(R Z5847 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6592 u111 111),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33847 ok33847)
