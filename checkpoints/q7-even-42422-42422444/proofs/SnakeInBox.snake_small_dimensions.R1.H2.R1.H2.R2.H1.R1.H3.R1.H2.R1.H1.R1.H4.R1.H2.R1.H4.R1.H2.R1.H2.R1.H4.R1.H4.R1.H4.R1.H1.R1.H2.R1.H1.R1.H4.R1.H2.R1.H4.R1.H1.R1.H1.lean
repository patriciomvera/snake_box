import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s17043 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 981870488727535644) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 8781541966586139164680) (lf 26940786663433) (lf 26940786663433)) (lf 14698569923) (lf 3522875)) (node (node (lf 1302667) (lf 7822338316140471222316) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 7674737329858134196246) (lf 16040468655) (lf 16040468655)) (lf 6510338139) (lf 756688302966505483)) (node (node (lf 100615582834835) (lf 116560447144020) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 8781587035567761784900) (lf 4094074925) (lf 4094074925)) (lf 7047258185) (lf 12214952032)) (node (node (lf 12819095707) (lf 1026932871938179148) (lf 12819095707) (lf 12819095707)) (lf 129207314784459) (lf 958517) (lf 83568655663128))) (node (node (node (lf 1409359877) (lf 100066833006632) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 6272586616372495335436) (lf 128104447402121) (lf 128104447402121)) (lf 52232641372183) (lf 3424597)) (node (node (lf 3288604689) (lf 94566053838892) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 7010555469509138186272) (lf 1466419) (lf 1466419)) (lf 7181475939) (lf 1053925885017407512)) (node (node (lf 88520954912905) (lf 125356540362852) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161584323) (lf 8781650092559614853200) (lf 14161584323) (lf 14161584323)) (lf 130857656139978) (lf 125353654517832)) (node (node (lf 2885984291) (lf 1053958869091172436) (lf 2885984291) (lf 2885984291)) (lf 100344827939107644646129676) (lf 3195139) (lf 7527028272577902870556))) (node (node (node (lf 92919001391241) (lf 1026913080728797224) (lf 92919001391241) (lf 92919001391241)) (node (lf 6862972516324592599178) (lf 8560289126291302236172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8120868889) (lf 3408231)) (node (node (lf 12013707411) (lf 98961818452020) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 8560199067492894195748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 107598678076773038304280612) (lf 918826692289069096)) (node (node (lf 120409073868947) (lf 116554004594760) (lf 120409073868947) (lf 120409073868947)) (lf 116561924366530) (lf 909415) (lf 116557561659476)) (node (node (lf 55528894341157) (lf 1035947767908532314) (lf 55528894341157) (lf 55528894341157)) (lf 6375989319) (lf 3227927) (lf 7527082315773431414812))) (node (node (node (lf 95118293082253) (lf 810742498980167724) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 7305631311597431685142) (lf 97318390243469) (lf 97318390243469)) (lf 122060489244826) (lf 3187075)) (node (node (lf 99516071190675) (lf 981883682867068980) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120606761) (lf 7305766433879904206896) (lf 8120606761) (lf 8120606761)) (lf 131407277777095) (lf 100067638861876)) (node (node (lf 86322065875085) (lf 1035953265466703944) (lf 86322065875085) (lf 86322065875085)) (lf 7047028807) (lf 974931) (lf 1053967666459263076)) (node (node (lf 88859811084653856798556166) (lf 999883787524096026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436448841) (lf 3391789) (lf 1035913683047874588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906485001322524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 8560289124092278980616) (lf 3288670245) (lf 3288670245)) (lf 6241820741) (lf 3162439)) (node (node (lf 1695879) (lf 918828890037256236) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 8781559988681230073878) (lf 12819226791) (lf 12819226791)) (lf 14967062734) (lf 100065759813656)) (node (node (lf 1253401) (lf 12214599766) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 8191291226307494019142) (lf 12819325111) (lf 12819325111)) (lf 7047028777) (lf 102263641784378)) (node (node (lf 53328528793629) (lf 1026932873280389196) (lf 53328528793629) (lf 53328528793629)) (lf 8634004080183119200394) (lf 974951) (lf 954846690329395224))) (node (node (node (lf 2483200005) (lf 92364748685352) (lf 2483200005) (lf 2483200005)) (node (lf 792726454291169416) (lf 7453205258689818394636) (lf 792726454291169416) (lf 792726454291169416)) (lf 8120885333) (lf 3391835)) (node (node (lf 10805715085) (lf 1053936878858616876) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 8191237162221244547104) (lf 12148170915) (lf 12148170915)) (lf 15504023779) (lf 810733704162213916)) (node (node (lf 84122707067016) (lf 102262635036730) (lf 84122707067016) (lf 84122707067016)) (lf 15235342531) (lf 893035) (lf 9329115208)) (node (node (lf 12013838499) (lf 1053962166686400598) (lf 12013838499) (lf 12013838499)) (lf 114362968260804) (lf 3260681) (lf 8412471988117571960860))) (node (node (node (lf 352267) (lf 1026913080728879144) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 6272613642368306118676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8120770585) (lf 3441003)) (node (node (lf 12013756563) (lf 1053941275965325364) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 7674638259462424887334) (lf 105015642841255) (lf 105015642841255)) (lf 127558718603460) (lf 92367030124551)) (node (node (lf 8043618172539877081226) (lf 116556286296136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 98530627489893313900199942) (lf 131407411994831) (lf 9328918614)) (node (node (lf 125905424130211) (lf 1026940569861783642) (lf 125905424130211) (lf 125905424130211)) (lf 14027448519) (lf 3391773) (lf 810733701276532764))) (node (node (node (lf 918820095555379338) (lf 1053942379906416684) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 96768634421388) (lf 7010555464011580047382) (lf 96768634421388) (lf 96768634421388)) (lf 6241869909) (lf 3416479)) (node (node (lf 117110136283283) (lf 98964100350004) (lf 117110136283283) (lf 117110136283283)) (node (lf 171531867324440) (lf 7453376415266868084784) (lf 171531867324440) (lf 171531867324440)) (lf 9076870068535266394310) (lf 98965106901044)) (node (node (lf 86321998758028) (lf 126451891093576) (lf 86321998758028) (lf 86321998758028)) (lf 4899512329) (lf 679987) (lf 126453166309478)) (node (node (lf 100616656707747) (lf 6493992579054663139336) (lf 100616656707747) (lf 100616656707747)) (lf 101553310987325458780586000) (lf 3244337) (lf 8043699236229295472668)))) (node (node (node (node (lf 1204363) (lf 774711500656181288) (lf 1204363) (lf 1204363)) (node (lf 3288670217) (lf 8781316788803793485836) (lf 3288670217) (lf 3288670217)) (lf 14295908548) (lf 3342663)) (node (node (lf 7600842271574581133446) (lf 981879282807259180) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 7305703371390492999706) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610177917086) (lf 918817896196046872)) (node (node (lf 1677910025) (lf 119858982027354) (lf 1677910025) (lf 1677910025)) (node (lf 1450145) (lf 8781650087062056714310) (lf 1450145) (lf 1450145)) (lf 15638249640) (lf 102263642062906)) (node (node (lf 10625756950164884619280) (lf 1026937269984608340) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1679437) (lf 991337) (lf 8634058094784834912280))) (node (node (node (lf 319495) (lf 92367030386728) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8560027917512914272268) (lf 1400875) (lf 1400875)) (lf 8120885321) (lf 3408225)) (node (node (lf 11879456905) (lf 100067638706228) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 8191291205416773091360) (lf 12282388627) (lf 12282388627)) (lf 15772475619) (lf 85771235885084)) (node (node (lf 32437673631771) (lf 1026922977675739194) (lf 32437673631771) (lf 32437673631771)) (lf 46734412161093) (lf 893029) (lf 1053954472319729740)) (node (node (lf 15235080355) (lf 128649974775894) (lf 15235080355) (lf 15235080355)) (lf 114362968211596) (lf 3260685) (lf 6862963500321660567580))) (node (node (node (lf 1400971) (lf 8634103139577201721384) (lf 1400971) (lf 1400971)) (node (lf 33538124898341) (lf 7010555462912068419604) (lf 33538124898341) (lf 33538124898341)) (lf 51133398212635) (lf 3408241)) (node (node (lf 29139004465171) (lf 918833288083767348) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505322647) (lf 8560226090190170095654) (lf 135802505322647) (lf 135802505322647)) (lf 127558718357668) (lf 810742500255236140)) (node (node (lf 15944730714125) (lf 126450683002952) (lf 15944730714125) (lf 15944730714125)) (lf 113263053914246) (lf 131407344681134) (lf 119856096346202)) (node (node (lf 125906229502117) (lf 1053967664244621408) (lf 125906229502117) (lf 125906229502117)) (lf 14966972619) (lf 3211553) (lf 837755299040804892))) (node (node (node (lf 385055) (lf 837764096744439852) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 8781442895090918227990) (lf 7449485359) (lf 7449485359)) (lf 6510321741) (lf 3539325)) (node (node (lf 117110136348821) (lf 1053941276905127988) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 8560199074089963962416) (lf 105015911211163) (lf 105015911211163)) (lf 9076870067985174806694) (lf 1026919680415924276)) (node (node (lf 4228128799) (lf 954875279242330188) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 2023603) (lf 774702705234247704)) (node (node (lf 6715398561535624495238) (lf 8560036922513145774088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14027423888) (lf 3473717) (lf 918820093944234012)))) (node (node (node (node (lf 1597587) (lf 7527082322370501181480) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 7305586270103599759372) (lf 92919941079177) (lf 92919941079177)) (lf 14295793812) (lf 3490125)) (node (node (lf 3288473613) (lf 981879283209945132) (lf 3288473613) (lf 3288473613)) (node (lf 97318390276241) (lf 8781559990880253329434) (lf 97318390276241) (lf 97318390276241)) (lf 6510223393) (lf 83572212629528)) (node (node (lf 204809) (lf 125356540199008) (lf 204809) (lf 204809)) (node (lf 5033730115) (lf 8781587038866296668234) (lf 5033730115) (lf 5033730115)) (lf 13355938164705535475786) (lf 9060401224)) (node (node (lf 10805813401) (lf 116556286394452) (lf 10805813401) (lf 10805813401)) (lf 42336231399437) (lf 210014640652382) (lf 1053925883742339096))) (node (node (node (lf 1368199) (lf 954855485751328808) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 7674737324360576057356) (lf 129204227498147) (lf 129204227498147)) (lf 8120967253) (lf 3424613)) (node (node (lf 1543675923) (lf 8633913994989921583156) (lf 1543675923) (lf 1543675923)) (node (lf 3557187621) (lf 8560081973902582349860) (lf 3557187621) (lf 3557187621)) (lf 15772442787) (lf 810740301231980584)) (node (node (lf 120407194837147) (lf 1026932871938015304) (lf 120407194837147) (lf 120407194837147)) (lf 97926681079912863791333380) (lf 7315693613) (lf 116557561462868)) (node (node (lf 1351717) (lf 1053968763756265558) (lf 1351717) (lf 1351717)) (lf 6376005711) (lf 3244303) (lf 8633850931400998748188))) (node (node (node (lf 42334217805837) (lf 810742495758942252) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 8560226080294565445652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12765570287955624935450) (lf 3506545)) (node (node (lf 46732801155093) (lf 1026919677798563892) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 7305703380186586021930) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 61029808136231) (lf 94567328907308)) (node (node (lf 85837127663780156267462668) (lf 125351037239368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 44535120453701) (lf 1657385143260479568) (lf 119856096542810)) (node (node (lf 1026919682631049378) (lf 128650914381920) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 16040845519) (lf 3162407) (lf 918820090991411228))) (node (node (node (lf 1187975) (lf 94564443029548) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 7453367393773962166294) (lf 4228243495) (lf 4228243495)) (lf 6241755165) (lf 3473791)) (node (node (lf 954862087519248530) (lf 12214796360) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 102816283967642) (lf 8781695110963702595632) (lf 102816283967642) (lf 102816283967642)) (lf 8121032807) (lf 98965375615028)) (node (node (lf 6375596055) (lf 981896875395989580) (lf 6375596055) (lf 6375596055)) (lf 99740291233317385855918090) (lf 135255098540210) (lf 100065759461400)) (node (node (lf 2751782949) (lf 7674728314962298044424) (lf 2751782949) (lf 2751782949)) (lf 6107586579) (lf 3227961) (lf 85768350122012))))) (node (node (node (node (node (lf 155659) (lf 1026906483659112476) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 8191291192222633558024) (lf 57727649128487) (lf 57727649128487)) (lf 14698569875) (lf 3350935)) (node (node (lf 1433739) (lf 918828888426643500) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 8191246163922941165590) (lf 11745452199) (lf 11745452199)) (lf 6510338135) (lf 756688309610414104)) (node (node (lf 100615985504407) (lf 1053958873251922004) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 8560289157077627813956) (lf 4094074909) (lf 4094074909)) (lf 7047258153) (lf 12214919288)) (node (node (lf 14966579355) (lf 1035940071327137868) (lf 14966579355) (lf 14966579355)) (lf 120410416439491) (lf 2023543) (lf 83569326751768))) (node (node (node (lf 4630585349) (lf 100066833203240) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 8781343810401557757964) (lf 97318121808009) (lf 97318121808009)) (lf 103367511432038389123694614) (lf 3490133)) (node (node (lf 5436088337) (lf 8634103141776224976940) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 7231916398394055458848) (lf 3959857203) (lf 3959857203)) (lf 6778806339) (lf 83571944390680)) (node (node (lf 720660063086346376) (lf 128655075246186) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235326147) (lf 8781695128555888640080) (lf 15235326147) (lf 15235326147)) (lf 130857656139946) (lf 126453166161992)) (node (node (lf 2886000675) (lf 119853210615894) (lf 2886000675) (lf 2886000675)) (lf 100344827939109294114897932) (lf 3326211) (lf 756690505076899868))) (node (node (node (lf 92368641532038) (lf 92367030501416) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633859947400709554314) (lf 6272586620770541846548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8120967241) (lf 3424615)) (node (node (lf 14161191059) (lf 981883680853655604) (lf 14161191059) (lf 14161191059)) (node (lf 12148162724) (lf 8560226089090658467876) (lf 12148162724) (lf 12148162724)) (lf 107598678076771388835266596) (lf 92368305569832)) (node (node (lf 6862900449933387776138) (lf 981901273039798344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 125358017388738) (lf 909391) (lf 119855827861590)) (node (node (lf 55528894275589) (lf 1053962166686449754) (lf 55528894275589) (lf 55528894275589)) (lf 7449731143) (lf 3277079) (lf 7822230220953321111580))) (node (node (node (lf 112711552868493) (lf 981884785868357676) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 7674566193072293806102) (lf 96768634470564) (lf 96768634470564)) (lf 122060489179290) (lf 3219847)) (node (node (lf 117108257235091) (lf 1026919677798645812) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120606745) (lf 7674701315354766327856) (lf 8120606745) (lf 8120606745)) (lf 131407277777063) (lf 837768496066019380)) (node (node (lf 720662262378037388) (lf 1053967664244621384) (lf 720662262378037388) (lf 720662262378037388)) (lf 4899528713) (lf 974899) (lf 125353654681700)) (node (node (lf 10847144904496058220550) (lf 1044949470611832912) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 6510223437) (lf 3457325) (lf 85769960620060)))) (node (node (node (node (lf 1138823) (lf 1035913684256079900) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 8781695088973470040072) (lf 26940786647049) (lf 26940786647049)) (lf 6241820693) (lf 3211591)) (node (node (lf 1433759) (lf 954857685445673004) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 8191291199919214952470) (lf 16040583343) (lf 16040583343)) (lf 14967062686) (lf 837753102903230488)) (node (node (lf 18143619768341) (lf 125356540198998) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 8560226107782356140102) (lf 12819292335) (lf 12819292335)) (lf 128108608659625) (lf 981886982677020730)) (node (node (lf 53328528777241) (lf 1035940072535146572) (lf 53328528777241) (lf 53328528777241)) (lf 8634058124478226456714) (lf 974935) (lf 981868287690981400))) (node (node (node (lf 4630683653) (lf 92365419773992) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915957412) (lf 8191075021639542636556) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 6510272585) (lf 3473755)) (node (node (lf 11879456909) (lf 100067638313012) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 8781532972581023940640) (lf 12148170899) (lf 12148170899)) (lf 15772459235) (lf 85771235688476)) (node (node (lf 87971199107208) (lf 954865383637680186) (lf 87971199107208) (lf 87971199107208)) (lf 14161633475) (lf 7315742821) (lf 981896878281670732)) (node (node (lf 15235063971) (lf 119854821228630) (lf 15235063971) (lf 15235063971)) (lf 936861435992506508) (lf 3178765) (lf 8633832917002489233436))) (node (node (node (lf 614411) (lf 1035920280117837864) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7453205263087864905748) (lf 1417261) (lf 1417261)) (lf 1794139) (lf 3457387)) (node (node (lf 14161240211) (lf 98964100153396) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 8560081975002093977638) (lf 105015642841239) (lf 105015642841239)) (lf 127558718603428) (lf 92368037412904)) (node (node (lf 1286173) (lf 119852807929928) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 131407411994799) (lf 125353654517846)) (node (node (lf 125905692565667) (lf 1035947769116541018) (lf 125905692565667) (lf 125905692565667)) (lf 14966989007) (lf 3490077) (lf 8412526031313100505116))) (node (node (node (lf 918828891648401546) (lf 100067101835308) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719403) (lf 7231916392896497319958) (lf 3288719403) (lf 3288719403)) (lf 6241869901) (lf 3441021)) (node (node (lf 99516339658901) (lf 8634103146174271488052) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 7674737344151785357360) (lf 34638576050203) (lf 34638576050203)) (lf 9076870068535266394278) (lf 98965375336500)) (node (node (lf 87971467526284) (lf 128650914381896) (lf 87971467526284) (lf 87971467526284)) (lf 7047094345) (lf 13651122103079349665842) (lf 128650914381831)) (node (node (lf 100617059377319) (lf 8560027915313891016712) (lf 100617059377319) (lf 100617059377319)) (lf 14027440332) (lf 3260721) (lf 918820092333621276)))) (node (node (node (node (lf 1335435) (lf 774711501327269928) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 5903633720499123699724) (lf 57727649128457) (lf 57727649128457)) (lf 14295908500) (lf 3162443)) (node (node (lf 1187857) (lf 94564443144236) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8781532969282489057306) (lf 11879702701) (lf 11879702701)) (lf 6510338129) (lf 954846693215076376)) (node (node (lf 204823) (lf 1026940574022533210) (lf 204823) (lf 204823)) (node (lf 12752126112) (lf 8781695123058330501190) (lf 12752126112) (lf 12752126112)) (lf 15638233256) (lf 102263910498362)) (node (node (lf 10805829789) (lf 116556286312532) (lf 10805829789) (lf 10805829789)) (lf 44535388921925) (lf 893021) (lf 981868289704280088))) (node (node (node (lf 581639) (lf 918826689403387944) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 7453250294686092181516) (lf 58827831877675) (lf 58827831877675)) (lf 5839069209) (lf 3514795)) (node (node (lf 14026940553) (lf 837768491569725492) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 6494001601647080685604) (lf 12550824099) (lf 12550824099)) (lf 15504007363) (lf 1035913685531148316)) (node (node (lf 50031738724379) (lf 112155958018120) (lf 50031738724379) (lf 50031738724379)) (lf 55530505183301) (lf 893005) (lf 116557292945492)) (node (node (lf 12013887651) (lf 8053850198) (lf 12013887651) (lf 12013887651)) (lf 1695823) (lf 3326221) (lf 774704902646890524))) (node (node (node (lf 1663115) (lf 1026913082071089192) (lf 1663115) (lf 1663115)) (node (lf 33538393350181) (lf 7305703368091958116372) (lf 33538393350181) (lf 33538393350181)) (lf 52232909840411) (lf 3441009)) (node (node (lf 46732801122323) (lf 954862083492184116) (lf 46732801122323) (lf 46732801122323)) (node (lf 855784546461073558) (lf 8560289140584953397286) (lf 855784546461073558) (lf 855784546461073558)) (lf 1892455) (lf 837764098019508268)) (node (node (lf 18143888187405) (lf 128649974693960) (lf 18143888187405) (lf 18143888187405)) (lf 126457193447558) (lf 131407076245678) (lf 1035947770123173978)) (node (node (lf 810742502202319010) (lf 125352379449440) (lf 810742502202319010) (lf 810742502202319010)) (lf 16040714443) (lf 3244321) (lf 8412553052910864777244))) (node (node (node (lf 647215) (lf 918828887084433452) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 7305766419586253045782) (lf 3154468903) (lf 3154468903)) (lf 6510321693) (lf 3359103)) (node (node (lf 810733705035423890) (lf 12214517832) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 104466155454634) (lf 8191291214212866113584) (lf 104466155454634) (lf 104466155454634)) (lf 1908841) (lf 1035926879670681652)) (node (node (lf 2080595991) (lf 981896874993303628) (lf 2080595991) (lf 2080595991)) (lf 50033081294923) (lf 1859795) (lf 810731501582188568)) (node (node (lf 8486285992611741450374) (lf 7674638242969750470664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1728595) (lf 3522869) (lf 954848889352650780)))) (node (node (node (node (lf 1597603) (lf 810740298346299432) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 7453160222693544607756) (lf 128104447402149) (lf 128104447402149)) (lf 6376054855) (lf 3244369)) (node (node (lf 5435957261) (lf 981879284820557868) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 8781650062872800903194) (lf 11879686289) (lf 11879686289)) (lf 12986944728738600452128) (lf 1026904287253135384)) (node (node (lf 88520954929301) (lf 128655075131488) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 8781650089261079969866) (lf 5033746499) (lf 5033746499)) (lf 13355938164705535475754) (lf 119856096297032)) (node (node (lf 10805780625) (lf 8634103163766457532500) (lf 10805780625) (lf 10805780625)) (lf 44535388872717) (lf 210014640652350) (lf 6346436651858344083484))) (node (node (node (lf 1630343) (lf 954855486422417448) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 8781541968785162420236) (lf 129205167038635) (lf 129205167038635)) (lf 6510256153) (lf 3457381)) (node (node (lf 1812127763) (lf 837768494790950964) (lf 1812127763) (lf 1812127763)) (node (lf 4094074917) (lf 8191210142822503530532) (lf 4094074917) (lf 4094074917)) (lf 1876069) (lf 92363808899079)) (node (node (lf 102814874558611) (lf 1035940071326974024) (lf 102814874558611) (lf 102814874558611)) (lf 117111747289283) (lf 7315497005) (lf 1026937272601968724)) (node (node (lf 29140078370853) (lf 126451891093590) (lf 29140078370853) (lf 29140078370853)) (lf 7449747535) (lf 3260687) (lf 774704905868115996))) (node (node (node (lf 80999653353768227677749252) (lf 7822230229749414133804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8560289130689348747284) (lf 97318390292645) (lf 97318390292645)) (lf 12765561280206010400794) (lf 3391859)) (node (node (lf 29139004465157) (lf 1053941275965440052) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989974220062870) (lf 8781541985277836836906) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 108203214782563847118798918) (lf 1026915282369413164)) (node (node (lf 85837127663781805736230924) (lf 126450683084872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4899528773) (lf 1657385143260479536) (lf 125353654517856)) (node (node (lf 1026919682631073957) (lf 1035953266674679908) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8781650092566125297862) (lf 3227943) (lf 85767678918684))) (node (node (node (lf 1302673) (lf 1035922479140896812) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 7674728322658879438870) (lf 7449600047) (lf 7449600047)) (lf 105180088500219139439820828) (lf 3506559)) (node (node (lf 10256524826167014998022) (lf 112162400632908) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094124085) (lf 8191291221909447508030) (lf 4094124085) (lf 4094124085)) (lf 7047274569) (lf 12214952008)) (node (node (lf 6375858207) (lf 8486484170782192386124) (lf 6375858207) (lf 6375858207)) (lf 120410416455883) (lf 991349) (lf 1026920780799967256)) (node (node (lf 22542605918217) (lf 7674737322161552801800) (lf 22542605918217) (lf 22542605918217)) (lf 14698586323) (lf 3277113) (lf 85769960734748))))) (node (node (node (node (node (lf 548875) (lf 1053928081825988636) (lf 548875) (lf 548875)) (node (lf 2751782921) (lf 8560226073697495678984) (lf 2751782921) (lf 2751782921)) (lf 981901281160872082) (lf 3547567)) (node (node (lf 1695883) (lf 8412634126500250615852) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 8781541974282720559126) (lf 12819226795) (lf 12819226795)) (lf 6510338127) (lf 774702708119928856)) (node (node (lf 711652314142883974) (lf 116560447340628) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094009373) (lf 7674755370644922777670) (lf 4094009373) (lf 4094009373)) (lf 8121032777) (lf 12214952056)) (node (node (lf 14966841503) (lf 1053954470105055308) (lf 14966841503) (lf 14966841503)) (lf 129207314768067) (lf 991351) (lf 83570937364504))) (node (node (node (lf 1409392645) (lf 1053942379637981224) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 6272613637970259607564) (lf 128104447385737) (lf 128104447385737)) (lf 6510272597) (lf 3408215)) (node (node (lf 5436219409) (lf 1026915281094344748) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 7305703374689027883040) (lf 12282405043) (lf 12282405043)) (lf 6778806307) (lf 756690508633669660)) (node (node (lf 720660063086346376) (lf 102260353335354) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624729795) (lf 8781695136252470034526) (lf 13624729795) (lf 13624729795)) (lf 130857655943338) (lf 128652189450312)) (node (node (lf 11208532131) (lf 1026940568519524438) (lf 11208532131) (lf 11208532131)) (lf 112713566560397) (lf 3482023) (lf 8043537106642709839900))) (node (node (node (lf 92369178402950) (lf 981877084186689576) (lf 92369178402950) (lf 92369178402950)) (node (lf 8633913991695816810634) (lf 7453178241490100633620) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6510157849) (lf 3359083)) (node (node (lf 10403111059) (lf 98962489540660) (lf 10403111059) (lf 10403111059)) (node (lf 12148162708) (lf 8560289139485441769508) (lf 12148162708) (lf 12148162708)) (lf 107598678076773038304034852) (lf 1026913083346157608)) (node (node (lf 8043492070650799079562) (lf 116554675683400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 125358554259650) (lf 909359) (lf 9060483158)) (node (node (lf 88253503491431971867082756) (lf 119854821277786) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7449862223) (lf 3326231) (lf 810733700605444124))) (node (node (node (lf 112711552966797) (lf 100067101638700) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 6494019608349008805910) (lf 96768634470540) (lf 96768634470540)) (lf 120410617757850) (lf 3375485)) (node (node (lf 99516339626131) (lf 1035926877187604532) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120508441) (lf 7305793455477668479024) (lf 8120508441) (lf 8120508441)) (lf 128108608413863) (lf 98965375221812)) (node (node (lf 87971467575444) (lf 125352379449416) (lf 87971467575444) (lf 87971467575444)) (lf 5436416069) (lf 811091) (lf 1053968765970890854)) (node (node (lf 10847144907794660253702) (lf 5903633718300100444168) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 6510223433) (lf 3522861) (lf 7822338307344378200092)))) (node (node (node (node (lf 1204359) (lf 1053928082765594652) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 6272559594774731063308) (lf 57727649128485) (lf 57727649128485)) (lf 102762974726246480931749908) (lf 3227975)) (node (node (lf 1695903) (lf 8634031084182186917932) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8781587010278994346006) (lf 1450033) (lf 1450033)) (lf 122610177917086) (lf 83571943997464)) (node (node (lf 2214797335) (lf 128655075131478) (lf 2214797335) (lf 2214797335)) (node (lf 12819292319) (lf 8781587036667273412678) (lf 12819292319) (lf 12819292319)) (lf 15638249700) (lf 102263910301754)) (node (node (lf 10625473221738958618640) (lf 1053954471044661324) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8634058123378647646346) (lf 16577781943) (lf 83569326866456))) (node (node (node (lf 73735) (lf 1026913080728682536) (lf 73735) (lf 73735)) (node (lf 1044931881915957384) (lf 8781370831999322030092) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8120967255) (lf 3490139)) (node (node (lf 14026940557) (lf 100067638509620) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 7674737335355692335136) (lf 12550856883) (lf 12550856883)) (lf 15369789635) (lf 954848892238331932)) (node (node (lf 87971199090824) (lf 102262635151418) (lf 87971199090824) (lf 87971199090824)) (lf 15235375299) (lf 7315742797) (lf 112159514951756)) (node (node (lf 11476983971) (lf 125351037239382) (lf 11476983971) (lf 11476983971)) (lf 114362968260748) (lf 3195149) (lf 756690507358601244))) (node (node (node (lf 1155211) (lf 1053934678895755304) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8781370836397368541204) (lf 26941055131685) (lf 26941055131685)) (lf 52233044189259) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 918833286473154612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8191246172719034187814) (lf 100617327796375) (lf 100617327796375)) (lf 1044961022799544484) (lf 92367030124555)) (node (node (lf 18143888236565) (lf 6443155528) (lf 18143888236565) (lf 18143888236565)) (lf 98531217821735768226848774) (lf 131407344877774) (lf 9060679766)) (node (node (lf 125905692598437) (lf 1053962167626055770) (lf 125905692598437) (lf 125905692598437)) (lf 16040730831) (lf 3522845) (lf 8633886960198017777692))) (node (node (node (lf 7527046286980976582794) (lf 837764093523214380) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 7305703369191469744150) (lf 3288719399) (lf 3288719399)) (lf 6241869853) (lf 3473789)) (node (node (lf 117108525703317) (lf 1026919679140855860) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455804051498) (lf 8191246178216592326704) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 9076843046387410583718) (lf 981883684142137396)) (node (node (lf 2214846491) (lf 954875277631717452) (lf 2214846491) (lf 2214846491)) (lf 5436416009) (lf 2023651) (lf 8486258962213521129496)) (node (node (lf 127005875314855) (lf 6494001586253917896712) (lf 127005875314855) (lf 127005875314855)) (lf 114912791199888) (lf 3391797) (lf 8412634117704157593628)))) (node (node (node (node (lf 1597579) (lf 774711502937882664) (lf 1597579) (lf 1597579)) (node (lf 89464347790445215167578120) (lf 6493929530858903093260) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 117112082825364) (lf 3195211)) (node (node (lf 1140957193) (lf 1053936877918928940) (lf 1140957193) (lf 1140957193)) (node (lf 11879702697) (lf 7674737332057157451802) (lf 11879702697) (lf 11879702697)) (lf 6510338081) (lf 83571944112152)) (node (node (lf 1677893641) (lf 1053962171786805338) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 8191291228506517274698) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 112159514787912)) (node (node (lf 10805829785) (lf 981901275053113428) (lf 10805829785) (lf 10805829785)) (lf 51132727140427) (lf 761917) (lf 83570937561112))) (node (node (node (lf 1122439) (lf 8412634124301227360296) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 7010555458514021908492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8120885273) (lf 3375461)) (node (node (lf 11879587985) (lf 837768493180338228) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 8191102056431446442020) (lf 12550824083) (lf 12550824083)) (lf 15504007331) (lf 85771236081692)) (node (node (lf 85231410240267290920763402) (lf 981896874993221704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 55531042054213) (lf 892973) (lf 116557561380948)) (node (node (lf 15235113123) (lf 1053967664244621398) (lf 15235113123) (lf 15235113123)) (lf 5436465227) (lf 3162383) (lf 7822194192156302082076))) (node (node (node (lf 1155085) (lf 1053934679835361320) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 8781541973183208931348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12765570287955625001034) (lf 3457393)) (node (node (lf 29139004497941) (lf 954862085102796852) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 8781695105466144456742) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 61029942616103) (lf 94567328710700)) (node (node (lf 85837127663781805736280084) (lf 8053768264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 126457663250566) (lf 7449944113) (lf 1053962168632688730)) (node (node (lf 1026915284316102818) (lf 1053968763756265568) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14966972615) (lf 3277089) (lf 8633913981795782049820))) (node (node (node (lf 81605370723245044590002182) (lf 954857684640268332) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 8781505945485701529622) (lf 4228243499) (lf 4228243499)) (lf 6241820749) (lf 3383707)) (node (node (lf 954848893111279762) (lf 12214599752) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 104466155454618) (lf 8560226095687728234544) (lf 104466155454618) (lf 104466155454618)) (lf 7047274597) (lf 1053941278180196404)) (node (node (lf 4228112411) (lf 112156629188684) (lf 4228112411) (lf 4228112411)) (lf 58829979623499) (lf 1859763) (lf 810731502253277208)) (node (node (lf 1384489) (lf 8560081958509419560968) (lf 1384489) (lf 1384489)) (lf 6107603027) (lf 3178809) (lf 954848890963263516)))) (node (node (node (node (lf 873787397950750854) (lf 8412526037910170271784) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 97318121824393) (lf 7674521151578461880332) (lf 97318121824393) (lf 97318121824393)) (lf 6376054807) (lf 3260753)) (node (node (lf 3288473609) (lf 1035922479141093420) (lf 3288473609) (lf 3288473609)) (node (lf 11879653521) (lf 8191093047033168429088) (lf 11879653521) (lf 11879653521)) (lf 1859683) (lf 1035911486507892760)) (node (node (lf 84122774184073) (lf 12214796384) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 8781695125257353756746) (lf 13356277955) (lf 13356277955)) (lf 13355938164705535279146) (lf 9060483144)) (node (node (lf 725166411895472272) (lf 1026937271326900308) (lf 725166411895472272) (lf 725166411895472272)) (lf 100344827939109294114947140) (lf 210014640521278) (lf 6641584557038233780252))) (node (node (node (lf 79790579942186610048679940) (lf 954855488033030184) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649251) (lf 8191291194421656813580) (lf 102816082649251) (lf 102816082649251)) (lf 8120868937) (lf 3539301)) (node (node (lf 10134659219) (lf 918833285130944564) (lf 10134659219) (lf 10134659219)) (node (lf 4094074901) (lf 8191237164420267802660) (lf 4094074901) (lf 4094074901)) (lf 55531981545509) (lf 92363808899083)) (node (node (lf 120407060603027) (lf 1053954470104891464) (lf 120407060603027) (lf 120407060603027)) (lf 125908377182403) (lf 1957999) (lf 116556286296071)) (node (node (lf 55528357437477) (lf 128650914381910) (lf 55528357437477) (lf 55528357437477)) (lf 5302214727) (lf 3162391) (lf 6862999529118679597084))) (node (node (node (lf 81000833945388945089052676) (lf 810742496698466348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8781650059574266019860) (lf 97318390292621) (lf 97318390292621)) (lf 122610245001371) (lf 3252619)) (node (node (lf 46732801187861) (lf 98964100268084) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7674755355251759988778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 108203214782563847118798886) (lf 1035922481624170540)) (node (node (lf 88521223397525) (lf 128649974775880) (lf 88521223397525) (lf 88521223397525)) (lf 40136939708425) (lf 1657384043480219696) (lf 9060679776)) (node (node (lf 1368103) (lf 1053967665184194660) (lf 1368103) (lf 1368103)) (lf 1712209) (lf 3408169) (lf 981870486714122268))) (node (node (node (lf 1433745) (lf 1053936877918814252) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 8781532967083465801750) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 702645114081869848)) (node (node (lf 84023517438318590189256710) (lf 1053954475205410892) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124077) (lf 7674737355146901635140) (lf 4094124077) (lf 4094124077)) (lf 7047274537) (lf 12214919254)) (node (node (lf 10805829787) (lf 8634058123372137234508) (lf 10805829787) (lf 10805829787)) (lf 120410282221763) (lf 958565) (lf 1053942378564239384)) (node (node (lf 57727112241189) (lf 8191246156226359771144) (lf 57727112241189) (lf 57727112241189)) (lf 14295916739) (lf 3359035) (lf 981870487116922908))))) (node (node (node (node (node (lf 548883) (lf 85769960816668) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 8781587002582412951560) (lf 57727112241161) (lf 57727112241161)) (lf 1744981) (lf 3178821)) (node (node (lf 1302663) (lf 8633995055385167888428) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 7674755344256643710998) (lf 16040452267) (lf 16040452267)) (lf 6376087639) (lf 810731505138958360)) (node (node (lf 819742003734659206) (lf 119858981978198) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 8781560015069509140550) (lf 1564735) (lf 1564735)) (lf 8121032745) (lf 102263910105146)) (node (node (lf 1318945) (lf 112158239883340) (lf 1318945) (lf 1318945)) (lf 8043708269824413548682) (lf 8121147495) (lf 918817893310365720))) (node (node (node (lf 4630618117) (lf 837761897721184296) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289417) (lf 6493974566855176880140) (lf 128104984289417) (lf 128104984289417)) (lf 5839167561) (lf 3359067)) (node (node (lf 9731940489) (lf 1035922480349102124) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 7674728328156437577760) (lf 12550840499) (lf 12550840499)) (lf 7181492323) (lf 774704907143184412)) (node (node (lf 87971199107220) (lf 102261024423994) (lf 87971199107220) (lf 87971199107220)) (lf 14161600707) (lf 129207784521898) (lf 9060679752)) (node (node (lf 11476967587) (lf 1035947767908483158) (lf 11476967587) (lf 11476967587)) (lf 114912724033677) (lf 3227913) (lf 756690505747988508))) (node (node (node (lf 106507) (lf 981877085797302312) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 8781343814799604269076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8120967193) (lf 3391851)) (node (node (lf 14161207443) (lf 1035926877187407924) (lf 14161207443) (lf 14161207443)) (node (lf 12148048020) (lf 8781695104366632828964) (lf 12148048020) (lf 12148048020)) (lf 128108474179749) (lf 1053934681110429736)) (node (node (lf 8043618172539944263818) (lf 1053958868151468104) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 56630687899719) (lf 7449960551) (lf 6443155467)) (node (node (lf 95119098552483) (lf 8634103167064992415834) (lf 95119098552483) (lf 95119098552483)) (lf 14027448523) (lf 3195163) (lf 8043591149838238384156))) (node (node (node (lf 774704907479523466) (lf 1026920782142144556) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 95119165653132) (lf 8781415873493153955862) (lf 95119165653132) (lf 95119165653132)) (lf 6510321755) (lf 3391869)) (node (node (lf 117108525670547) (lf 1053941275965521972) (lf 117108525670547) (lf 117108525670547)) (node (lf 171531867422744) (lf 7674728336952530599984) (lf 171531867422744) (lf 171531867422744)) (lf 131407143526567) (lf 954862086377865268)) (node (node (lf 87971467575436) (lf 1053968763756265544) (lf 87971467575436) (lf 87971467575436)) (lf 44535120437257) (lf 811059) (lf 126452897874022)) (node (node (lf 10847144907794593103878) (lf 6125057697579801018376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6510223377) (lf 3178801) (lf 918820091662532636)))) (node (node (node (node (lf 1597575) (lf 6641602578033813061672) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 7453151215494289850380) (lf 57727112224777) (lf 57727112224777)) (lf 117112149942421) (lf 3260743)) (node (node (lf 1695919) (lf 954857687056285740) (lf 1695919) (lf 1695919)) (node (lf 3288703017) (lf 6272613645666841002010) (lf 3288703017) (lf 3288703017)) (lf 14966964382) (lf 83572212432920)) (node (node (lf 2214797335) (lf 12214796374) (lf 2214797335) (lf 2214797335)) (node (lf 1564849) (lf 8560289158177139441734) (lf 1564849) (lf 1564849)) (lf 128108541542568) (lf 1053944576715079738)) (node (node (lf 87046200935750735069642768) (lf 116554675699796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8634058124478159274122) (lf 991351) (lf 83570937479192))) (node (node (node (lf 188423) (lf 1035920280117641256) (lf 188423) (lf 188423)) (node (lf 1044931881915941000) (lf 8191093036038052151308) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6510272537) (lf 3178845)) (node (node (lf 10805715081) (lf 1026920782679015476) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 8781541979780278698016) (lf 12282388643) (lf 12282388643)) (lf 15369789603) (lf 85770967367708)) (node (node (lf 1269787) (lf 102262635233338) (lf 1269787) (lf 1269787)) (lf 1613893) (lf 7315742765) (lf 1026932874555457612)) (node (node (lf 12013854883) (lf 126450683084886) (lf 12013854883) (lf 12013854883)) (lf 112713499443340) (lf 3244301) (lf 6641602571436743295004))) (node (node (node (lf 1269899) (lf 92367030583336) (lf 1269899) (lf 1269899)) (node (lf 33538393350187) (lf 8191102047635353419796) (lf 33538393350187) (lf 33538393350187)) (lf 52233044189211) (lf 3375473)) (node (node (lf 1220629) (lf 8412634130898297126964) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8191291208715307974694) (lf 105015642742935) (lf 105015642742935)) (lf 125909249589412) (lf 92368305848360)) (node (node (lf 18143888236557) (lf 125351037157448) (lf 18143888236557) (lf 18143888236557)) (lf 98531217821735768159698950) (lf 131407344877742) (lf 9329115222)) (node (node (lf 125906229469349) (lf 1035953265466703968) (lf 125906229469349) (lf 125906229469349)) (lf 13893198023) (lf 3178785) (lf 810733702887145500))) (node (node (node (lf 918828892453707914) (lf 837764095133827116) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228259887) (lf 7674638250666331865110) (lf 4228259887) (lf 4228259887)) (lf 6510321749) (lf 3506557)) (node (node (lf 117110136316053) (lf 1035926878395613236) (lf 117110136316053) (lf 117110136316053)) (node (lf 11584825526706189451290) (lf 8781541988576371720240) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 9076870068535266164902) (lf 98965375418420)) (node (node (lf 2214846487) (lf 8634031101774372962380) (lf 2214846487) (lf 2214846487)) (lf 7047028745) (lf 2023635) (lf 819749700382326808)) (node (node (lf 127005875298467) (lf 7674593206973476683784) (lf 127005875298467) (lf 127005875298467)) (lf 14027440272) (lf 3424565) (lf 8633995046589074866204)))) (node (node (node (node (lf 1335443) (lf 6862999535715749363752) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 7231799293808627335180) (lf 97318121824421) (lf 97318121824421)) (lf 117112082825364) (lf 3457357)) (node (node (lf 2214731789) (lf 94566053756972) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 8781541976481743814682) (lf 11879686313) (lf 11879686313)) (lf 53332555735073) (lf 981868290979348504)) (node (node (lf 270361) (lf 119858982223962) (lf 270361) (lf 270361)) (node (lf 4765294659) (lf 8560226109981379395658) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 116557561364552)) (node (node (lf 88521223381137) (lf 1053958868151566420) (lf 88521223381137) (lf 88521223381137)) (lf 44535388921869) (lf 1711431637323710524) (lf 1026904285978066968))) (node (node (node (lf 1237127) (lf 918826691014000680) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 7305703363693911605260) (lf 102815948431523) (lf 102815948431523)) (lf 6510256201) (lf 3391845)) (node (node (lf 14027202705) (lf 8412553066105004310580) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 8560036937906308562980) (lf 1482805) (lf 1482805)) (lf 15772442819) (lf 774711504212951080)) (node (node (lf 102815008792731) (lf 112156629106760) (lf 102815008792731) (lf 102815008792731)) (lf 55531042086981) (lf 7315693645) (lf 116557293027412)) (node (node (lf 8338730055520019054755) (lf 125352379449430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5436465223) (lf 3211535) (lf 774704904257503260))) (node (node (node (lf 42334217707533) (lf 6862999537914772619308) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 8191291198819703324692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12765570287955625000986) (lf 3482023)) (node (node (lf 46731190542357) (lf 98962489655348) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 7010555475006696325162) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 57731273252903) (lf 94567328825388)) (node (node (lf 85837127663781805736280076) (lf 119853210615880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1035941177349128326) (lf 7449747505) (lf 119855828107354)) (node (node (lf 1026919682362613922) (lf 126451891093600) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 16040714439) (lf 3195173) (lf 837755300651417628))) (node (node (node (lf 1187979) (lf 94563771940908) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 7305793441184017317910) (lf 7449468971) (lf 7449468971)) (lf 6241820701) (lf 3408255)) (node (node (lf 954862087250813074) (lf 128655075131464) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104466155389082) (lf 8560289146082511536176) (lf 104466155389082) (lf 104466155389082)) (lf 66527500755045) (lf 98965107179572)) (node (node (lf 4228112407) (lf 112158239801420) (lf 4228112407) (lf 4228112407)) (lf 99739700883462732043010058) (lf 1728691) (lf 954863186761908248)) (node (node (lf 26940786663461) (lf 7305793433487435923464) (lf 26940786663461) (lf 26940786663461)) (lf 6107619411) (lf 3211577) (lf 981870486714236956)))) (node (node (node (node (lf 872488965) (lf 810740299956912168) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 8781325796003048243212) (lf 128104984289447) (lf 128104984289447)) (lf 5839052823) (lf 3342673)) (node (node (lf 5435957257) (lf 1053936877919010860) (lf 5435957257) (lf 5435957257)) (node (lf 797232803100295312) (lf 8560027928508030550048) (lf 797232803100295312) (lf 797232803100295312)) (lf 6913040483) (lf 1053925882802143239)) (node (node (lf 88520954929289) (lf 1053967669344944228) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624713411) (lf 8560289163674697580624) (lf 13624713411) (lf 13624713411)) (lf 13355929156955920744490) (lf 9328918600)) (node (node (lf 1335331) (lf 1035944470581657684) (lf 1335331) (lf 1335331)) (lf 100344827939109294114947084) (lf 210014103650366) (lf 6862945485923151052828))) (node (node (node (lf 79791760533807327459983364) (lf 92365419888680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167022243) (lf 8560226075896518934540) (lf 129205167022243) (lf 129205167022243)) (lf 5704851481) (lf 3359079)) (node (node (lf 10403094675) (lf 954862082686779444) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 8560181053094384680996) (lf 3557072917) (lf 3557072917)) (lf 107598678076773038304280644) (lf 92368305455144)) (node (node (lf 120409073885339) (lf 112158239719496) (lf 120409073885339) (lf 120409073885339)) (lf 125908377247941) (lf 909419) (lf 116556286296075)) (node (node (lf 55528894308389) (lf 1026940568519573594) (lf 55528894308389) (lf 55528894308389)) (lf 7449731147) (lf 3211543) (lf 810733699665920028))) (node (node (node (lf 81000834017446539126980612) (lf 810742497369554988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 6493974572352735019030) (lf 95119232770189) (lf 95119232770189)) (lf 122060489244874) (lf 3449251)) (node (node (lf 86321931657363) (lf 981883681256456244) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557105689) (lf 8191291210914331230250) (lf 3557105689) (lf 3557105689)) (lf 128108608643239) (lf 1053936880133685292)) (node (node (lf 88521223397517) (lf 8053850184) (lf 88521223397517) (lf 88521223397517)) (lf 5436416071) (lf 974947) (lf 9329115232)) (node (node (lf 10846892702916925472774) (lf 1053968764695822438) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6510223439) (lf 3195179) (lf 85768350007324))) (node (node (node (lf 1695889) (lf 94566053642284) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 7453376400973216923670) (lf 11879702695) (lf 11879702695)) (lf 53332690034775) (lf 756688302966505479)) (node (node (lf 10256777031044749778950) (lf 116560447062100) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124061) (lf 8781541999571487998020) (lf 4094124061) (lf 4094124061)) (lf 8121032805) (lf 12214919264)) (node (node (lf 10671579287) (lf 981896877006602316) (lf 10671579287) (lf 10671579287)) (lf 129206375243971) (lf 958549) (lf 100065759658008)) (node (node (lf 3288670247) (lf 8560181037701221892104) (lf 3288670247) (lf 3288670247)) (lf 14295916691) (lf 3391803) (lf 8634058096983858167836))))))
set_option maxRecDepth 524288 in
private def p17043 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3fa5e4c51b060e08c41794bc78c5a19ec31586450a7e14645e2c55f0b312f0e18482ad05e52f06032816a977f2cbc2cc4bbd893e13025ddc4dd0c3e18d2075c0eb05892ee605f8142976f14fc2cd4bb587f61042192c32506ad2ece3198648976301941344baf8c5e16942ae4bad87f6104a5d5c2a705f12e862948ba097530fec20b42c7839e0b1a5d3c62f0c8a147a5d2c38108c92e8e19f84ce974314fc28e4b9f895614825cec38108bd2e6e1978410973304fc2304459890211625cbc4af095a00725cac63f0cc92e4e1fd845e972312ac2654b8f85460bba5c5c5ad0c1528d6138827b146916ae2de85aa970312c42904b7981320e64013805e85d702641cc802705d5292e0bf80c50285199e258855080b7016c333818e816302c45bc417782ee03ea194c09b004e0e6c02f42758972292a09ac329064e15e2024c04904ea04d25bcc22700850b0e15282c292130ee42da4675803e0d9c1cd803f17160172338c4ab099106360c6805a8cdf12c4293466d862e0d22334c18f00ba199e2d685d08cc70d841a24661863a0d42168c2d1059615e232fc3d506a90f2e1e5848e8cbb0a8c176465787360172326c01b06850a2e14585528c97149c25584b903b116c618b80328987131c1a24377814e010a0c6c5b10baa06321b5c0ad074e01aa1b0c323064215e216dc6190cd5045608a802c85a70b4c2b882da85d7011c175434b89e60d82085c16f021500f61b6836a805b00b401e403f805a00fa0efc57d098500c601881de80bf011c02f4235809208d2019c0330695016e023805a869300cc1a4434f80660d3a1a6c0330699078e01881e283c300c40f041e58062079207ec02f01f903fe01780fe81f700bc07d404b80960dda1bcc04b06f10176023805c8c870f8c48442c18b020b02206c57f081913162be84c4897f15f425f44c18afa130231cc65f0c8518ce32f86388c2719a433345e18cd217822e4c6690b9117e632e85f88b6b19842da46058cc2184a300c6050c0117ce30285f28bcb18142f245cd8c0a1732316c6330c59188e31986228c3318cc30c45cb8c66172a322c6570c95185e32b86168c77195c31d463f8cea191230fc6750c7d180e301861e8bf719342fd45d58c9a17522d0c6630b41175e33185d68b2f19c42cb466b8cde165a333c6670b2d199633285968c5f19b42cb45a38cd6165a23dc62f08f500262d180088b4316840044611806218420b9c0bb005e05ca5aec05116b92d7e0288b5e870f014c1c3406f809a01ba035c04d00d507c601c81f08713014c1c4438d80a60e320f9c03903e50926028824884830144120424380a2090a122c05104892cf60288b3c848f01441234107806e041a034c04d00d101b6026806c820b00dc08240cb809e032a0a2c04f0289050e027814286a700ec1a9435580760d521a8c03b06a12d2e1928b4a949712dc00e45e38cae178a514c4ab0a4d283e514814f029a283a514ca2902a2292a59fc26f01420a421abc03b06ad042e05c810b01f5010e01a8042819b040406641d5834a075232dc051167d079e01881e68c2b13ec1f842eb85d6017a2e0c5c1032118461398b788c13198c30a438b80a60e2a03ac0750c1203f21c7c053071d16d62da80748ad719a432d856a8b6f180c30842eb970201d209ac2eb00ea16dc09a4b8d834a074a5c5c5a70b5d17fe23383f708fe115a2e9c6690bfd17062e085d280cf0134055826100cd18a633b86690c512e260f682d4970f162c241859c8bb719742ed45a78cba169a2fec6750bf916b633185ac970b19cc2ce4b418af62dcc339c597168219ca5c1cb2f0c69177e33185de970316d433085aa96ff013403345b98b7201d2306c65d0c192dee30480748b7716ec03a45c18cba1702304c5c10cba16e22ddc5bb0b8603ea2dec6610b7905ce0b980fa8bb319842ec45c78cc218222dbc5c70cc616da5bbc18d00ea2ddc2e74147809e051a0e2c05116f500a615f802903892df633b86478cd2191a5bdc28504890526027814896f3068c0ef4149818a05222f3c29100ea179c5bbc6610b69011601a80448cab156c2d2c5a50ca906c60278148835f06bc0d8857896eb01040954155826605525b9c5850b3917b633485ec96e303ac5b5c2a50589126e2cb849b16d6199a5b7c1ab00392db615382c496d719a43184b6981da05925b3c0ed08252d9607782c496c715041a38b0c8c43197c31046278cea189a5b0c2f505ee0acc12145ef8cbe17ba5afc28504812d76141824296b70cfc1d44b5987020ea21f8c5990ab219cc33a864e87d70fac03f83f0835306a40d382f896af0bd417c8051034e0a141214b5580a60f3c192838e817b02f4079436186d628141b089fa93ff005c0eb436b86d60d7c4ff4b538c1e170e32685c296a314c45a7c57d098a2d362cb86390cbe19aa0d5c1a9035615e25a5c03b079e0d425a4c48109352d1e1e583ee968b00d405882230085122e01a822500851226245808d09112d0e2cb8627168319d43324b3f850e091259ec1ad04812cee29683750a3918de33486369673095459bc5970bc6195c3364b358aee15bc0bf818105ad2cce235837508b52cc62338456965f19d433940cb81960512596c3fd07fe0072595c46708fe2ca61fb8454921314cc238839c91e723d44798443121123d6216843111e92c9e1f083e5130d) (q (ReplayFast.packedGroup 6 0x1fc664e87f108e2201a64ec47908e6261a3f6cc9d08e211cc3f64c9d930211e44014c0f8b1a303a3e0c7c1119a11e43e447c188e211cc3e04c399872090a64dc19902d530e62578c389933033c1604c978cf632562a385890b3125b618481ed12d932361808c8c9927023c00d8242992310dc43f4c8f825e0bda646c1c118e5322e3198bbc99132d7416a4c878906166245fc443117d32162ba8b569907163416c4c81860e2e1263fcbc3061231ea63ec54711dd31ee5ae8c2098f310a421c89ac98ef0ab418482f4966f0c244b6c58d18411fce59b82568fcb31dc4b687e508e21fca4b6c47308f225b263bc47508de11dc3f54c758e5e0b02526c1cd04c5291e1178c1504d128465238a4d029e2842639c4a10a5631c65a684c098df0c4413449c3938626a621689a898db0bfc3df4c6b81ce0072634c58b090e2e12633c38f078e0ec2632c0e30199318e24189a498c313fc280896a98bf19243198bec98bb15ec2be88ec8fab110c21889b0801f003c3ea4c5b852e09a2625cc4b11d1316626484cf039a144262bc63f0c9d315619a88ca8fab02241c747cd8faa1f320fcc1f909b906d60da81a70995314e16b8c5182fe03140a24c4f89fe156a626c3d30aa1312e5f488e0989304bc17a4c47893e13d42988a8e988b19442ac4c43852e07341344c418b1215042cc4c3f8942055207ec42d0886250201ec0fd007930f624389ae884f257c21389b2971f0bec5c74c3b85ca1dd261cc1a7099d30de2bd857f11a930d62a08bd68fa30bec18187d096f700bc5bd47d585f60c0c3ea4c3397661302618c437087225aa617c0dd10192e562948b94985b06b41418248977710dc21c842512a92e9e29584a1174d22de29889dc8f9722dc17f87ca917310dc21c88ca8f9b22e417f87cc972b2e545d041758a6214a4475405b812e016a024c175009119f627a8bba8cd3025c33444db8b12136a0aac5310cf9045617f81548043008408a4be98a7e2fa25e3c529178d195e04d865688b3119c22c4675813619d25a4c467169130ae10c8b8c86330ed418c4c0d83063032602c18318092fde0128bf697a714ac5e94bd589ea2f52085c02f02151b6e29d86da967b0a0c59e4c2987160e241fd831f082d309e09f8462984b0f641438090984704fc6094c21855a0b5233ec1bf0cf9196630c8658983f15d427641e78aee0b620d1c1a303cd3076181830510c1214e2808852983716341a949db8a0213ec28289da92cf150429f89668697163425484e881fb03f41a5403d81fa00f450240fd86c603f2416c85312ca141c41648538a1214144294c1989ea140427f8968982f259427c8960982b029c0344c1387f61182608c183177105562368154981f15e41b08393896a007218cc3190726012a5aec1ad16b930361e8845d0919302e25b837f0a41153e010809d005915362a6808f0a9d302611d82629777127c5ea854117751cde29b84be8e67302439b842d0e65302621c84290e89301e0af80688cd300943344c0588ba05120c6c09703192fde0a9809700b919a60a9866896171324307c573082d136e2a084da8b87043c0b7819086df04fc5fb40fd86da0dbc58540038c1e18342e185b9000603f2601c4a10a5613024f8c4a9099507de0fb89f09803144c28884a9099d2ffe24f84be8987003c26149f58b0a16624f2c3810a41199e03283b089df0c6c02544d9838214e42624111807600dc01a89fd02222a0a26bc4ed0cce13ba089c11313c9135626b8b0f09aa2c4226bc4d709b22c920fbc1f713e92ff609f816497f712a42764bf9811201e41f74bf7855a0bd25fac31706b60d2220acb2d08292fce2a484b109d12fc61d28b77863e0e1a139c17116ed06be0d781f083cf09cc0f34bef825e0dc42314bed894212fa5f4c52909022fa42b2856117d714645be859897d312042948bc714852f76035816694930e041d743a38c5e185c1d14a4388ce120422a42db88e20b6c321466f80a601443374a258c66194a27ec76909fa1b3a50ec04d00a2099a50bc04d00a207441334701810a01dc029804d0e010e661f08558872f0e5c50e8393142d0e5e1cb839914f51d86597859a8dc301340278bdc8d2714ec34946898d120b8c37046df80a6014429387610d8e1bd40e784ca8db7014c02885370a5a1b6c51486de941b11e4236872a8e5f18ec2f846e7819e05a2356c4a109810546119814d80a2290c0a6814f02a229220a6ca43009a0144506814d14491a4e02980510a5e14e4397467d8a06130206bc053009e2fa206ac67d01aa1a1c06e869281ab035c06a86e68cfb19f435480d90d592fa61fd8464803f007c01646fb8df61c125f3c62f0b4a156232ac6550c5d2a3e317863b097d290e0268051009e2884547815314852f96322851a97c719cc2cd473180a6014429485330a621cbe3988a290e5d2f8629485350dbd1c061f783ac8df71bec3804bdf8902115a37dc4430df52f760cc816697b70134027816684ff0a0c0d681f2842f09fc0d2821703e50bb629782330cca17f417641b3836606d42bc4aa9892612645544bd9815609740354bd78b12166a5eac53117792f4e25081de8c5318a422b4bd180a20a140484075805e01d25e7c4b3179b16342bc423580fe01f42a841a184d606841268234979701fc021410782fe03140834325879e0c925bdc16f16f6) (ReplayFast.packedGroup 6 0x2cbc2408443188223dc63b8bc3025e2d742ff8c210b1a26e228fc0ed193513ae2c681ed0952142c275444d801e0e845ad83af07ba02b4228851f0dfe013429f844d0c9e2cbc4fa848310c6241a226c48d0ab213cc26484a90ea6113237fc755047a245228fc4810a3e1bfc18082bd05c6218c3b780ed0a7e297237fc48108ce16043328b2f0dcf14fc4fa46598602334228fc2e310c61df4076841888b716345c443a18742255c4e284311345113e1848c20889b15cc25784ad18d6105a1d0c51f08b6113c226833f0a3e116c294858107420cfc663444d8a3e116c007844d089e14a42c08cc7074318bc3328645165e189c4c3853f06ea2cec1d0851904620c1c2b282f7025e2cca226c581089a113e18088a0889b2d6c1d780ad08a20f74294853f089a0584227858b13651136226862f0b4a156427984c9190a1342228c3cd07dd113e20b85731972132427983f0847b013463b8bc302c230e420b823d165911362268b1b089e2a62226c44d08a22a6a22dc5290dfe0cbc19f845b0b2a0c0444188790a7e0dd41f08505073a19642ac445b8a521604171877906ea11ac373862f0cca0ab43228b2f0c4e116a3bcc8fb0f0e2f0c18480ed033205ac5ec83128dcf0dd42358b950c5e19941188645165e1b9c17946ff8dfe0c04171886511fa1dc237fc00f0b021bfc17187790c5e19943228b2f0c4e14fc4fa8487128e23ec1ba845a928f2f0c1188b3b12e91de6235894711fa1e1a37fc3af009a0b8c170886310461bfc3bc80ed082e15cc59681c91745218e63b8bc30612057c61c827d0625147e66689d8891b150427c8558871707bc0c2c4ed09d60f5c1a8400f80a6003c1e88c0d091a0126045818516c1003e28f838b184601244e1800f10c5270e1b88be888b3119c22c451f80920e2c4e18c230a5e0c042c08371177e2d5422cc6650c4e18bc322848108b2290c09785650ac2147c5c28231194d2efe2338b55922e2cae21689069387308c007491187ee121c5e3845488b7116c4884947922211ac47d41ab8356074a412c2e30ef10e2e611800f11e62472007cbc3001e0e2c649838c801f0cfc0078c77178604ec61c807d011e08f41c7832b07de32c222dc53f17420e8428c8231060e159417b812f08b51b9e18383a08b370ab463d43a18a7e14642af859a84af16042d1862f0bde178c160825700aa1b9a024c049074220921cfc439073d20964cb895d087a27621d0cc31073f251c22189a085b70f8c02c839e8093012461183a105b6270c412832f19962034239890d1152277463089d583822d3a4e8c58d18fd270e1d089d885b70e840248c23199616041b889d9104a0cbc19f805705b626324d8c53511510e861d0895312c7227c4e881c109fe246c1848bc316ba30842c689b113aa187e24f8bd50c6a2cbc30f88879882106c26d43a18092308c66583fb08c204bc2c083710f220e8402b8825065e0b6c221893c904b2ed402447ef88e611c43f743a180ae0e823c8c3fb078f0cfc2084049878e0cbc3c8804913b222a44ee89cd06020704630846716a10f1e3c88049078e209420b89cd019e24341b884670b0222a44ee83010382168c33285ef0c4e32ac1604825921a0dc44e683f30b02119c1fc8cb2878f1e444ec404980920cfc0d4c31f071901261b889d903520e2c1c6808f07660f1c00d897d009227323b5c6650b1215042418bbe8093090c2c0805700920fe618088a880af14cc29a8886809319ac30c86650c4e22a43b5898d07c612045218459073e2b7c2b083f900ae01640248b84835327644e688250352105c06788a90a6a0c042c086650c4e168c2f78371148615a416081b9199e2e8a0d4c00f16aa014c1b883f30ade15cc2bb83fd099e0e3c04783d318722cb40d281a905e613c4097830708b618b433d8c3513bd209623389cc8f2316046668825121a1e4419789a908ce334418085a30c661ffc26c844312c51ffe27f850512c51e46666882508220b8c3c887fe921b14d429888a28fff16041f9856f0aee1ffc1808c8910d11ffe1b889c319661204521862d0cf62dcc1838c7b0a62247a3c8c4670ffe24543c888fd97860c240768b5d082e15bc6104825999a16041b8882507160e344be808f0036090c5e188fd10d2245429983010cd618b4595890c99a3110c43e4825867e0b84208833f001e014c2b983fd099e0e3c0478c39178620940e48b2c999f0cfc20b800f0aea12bc1968caf071e02fc04683c719620512666c7d512b932265e18309191125f6238846712f91ffe23984670ffd332e18187b986021ee21d0c985100a0e8444f4953885a110c4a94cc98602070464f4c638902318a663ccc708d6119c4c34cc7938a11c44bf4cc58bde330e2b382c099830c043dd4c7b98f60bca65fc58d096a15e265ec9c908ce274a65dc0ab16fd32e62438481136532de40089c508da201a400c46708e6200265ac8cd08d6237a659cb43148532a62b9856f195132c6029801d063e0ec40b08416995f0be417a828504851f1e3e387c908da237a3e3c46708e61f1a3bdc2e30ef532b648c8467122532ae2b48a42995307bc2784ca7860e0bda652c48713590e8623c83a0993f168c0efc5ef0c660b0464f81de99430fec6504ca3888622f2650c411063e0d0a1d0c66b00b2172c30c83a102b2327e19780cf082d327647484730f9d))) (q (q (ReplayFast.packedGroup 6 0xbd418386590cee184c41188b088b3119c225888d16a911361978418887f03644468755139a26ac2508483122e2f0c1188b5d089e16344e58547049e3252128c76f01b210e41284253885a111c3c5425181b2111c12880eb0eed036600780d904a60be6156892084a7003c06c899d0afe2774452852f13a611bc17c89c9087e23b418086650c4e251c0978252887f03ac21d879685f30364007813f04a731dc49040d981b2094c12bc2ad1239094e06c88a1087e23a418089d9111a1d842be825311ee184c33286770c7e113448e89d113ad094e09f8c77123903663b08c910ec210fc12b82ad054211bc446857d11620c040e085970cca17cc31382c1019e03642b18253139a1e644a381990b3d094e2be846f0602245c17c84590a2e094a2b1c1c1060215f42cb85f30582033c09f816503321dfa12bc76108de10fc446857d04ae158c47889cd060219943138947025e31dc4914563911a12842b18bc304622d7417c8c77025e2f0c118846f11c2251c31586450a362cdc63e4563911a11bc2be88b90602199431382f904620bcc48b42f98afa11bc18086650c7e128429f851a84af04fc63b8923027e0be411882f5060e11bc446857d120a0c043098257174e19dc2b1837113521672482c13f18ee22c221fc761120a0a9c075843f0f2924164828251854e03ac1d18250920b1d8415380eb08761dfa446c5390a5622a23b0c57d133222344478b6111aa0c044828c770ec2264a5b0c2a7074603ac482825197862d7411e424f96fa146a126c4ff0a7215f412786130cca31cc328863f0ab609345a6424f849e194431b86470d5a09445a64b5798be2d325aac57d104619ac31685ff122d223629c852b11191d86097813f16aa2652327c7610c9d0e8e00b83a28eab0fec024459f825e05922b0cbc50a350bce240846705e60be4183812f170a15845984253890215fc30982530cee2f12129c48108ce184c33286770c4e18fc2cf89470a360c1c3aa424f8942156c127825318662d32486c52912192d562338b43968617fa12bc1c104ad2d36250851a809304fc5cc84650092109a59dcb4d17d92cce31784a117c92c6e2be8c72873b0f841ce499780fe123a1cfc39f12ba10f44cb4b15934225ac21b89d895370a3c2ad4943888610e44a14a9986e20cbc1d44a5d8c4e115a521c483188127d63168c969387184c33b8598937310e4221887493630f441c449a988fa309a266c4a9099925be02a816a9103220429d852d111922064b7852f110125fe0b28169015201aa4bec4a91799251e1fa8bde913f227c296852f1105227e4c2853b113d251621e84410f0510fe21f895e922b0c04488c28f175d23f6170882a91f70a3c12a4823860221aa410c2e11046110c410482385c2208a47bc46f08d2271246fc86911a7232c45fc8e9086e2352434c863117222fa431c8c5087a234a32ccb87121d01260408048884f0f44247400f801e03f62138bbb01fa1962159c2b305e5109e4348863084d22f62338994912306640b28107024d21a64c7899908622512431c429087a25323bac04f002632ba32cc9930856252211ecc77061204dc08282d2801f1de432c800f07f6308c09f846507a208f2007c00f0cb20cfc3c387748f1b0f8c1f288bc8f0f1e1c221842b11b91e1e4658781885a230232ccbb50cb11df628284fb11dd1de6153876f81e20b1234fc3e30ab11966007841901da03c432c876f0d3d1dd646f88d7119a239c65a837512211dbe3b787738eea10d446b476f888e10b43b94757851a0c4a3a9c27d01560a7a34fc8f111c223441ba8c4a8cb3106420885730aee0ff45d18b5702c209ca17bc2f505ee0144159449b809e014417b43f9888e10b42218780874704ec65743a1874210d4224894c87431e0c218878c856b226c2ff889685670acc15a801c86e712bc0db427398ce0eba121c27d0485003e00783fb027e119461183d1082208f619f831f0711003e244800e80af254c3cc844512d5003e11e833f00ae08f41d085810cb2003c139875306e611c43328b2f1356120c2c5853f0b310dce19f897e84e70cfc2c0827306021de2139c48108ce18bc3328645165e189c3b7400f8cb208f419f83a1001e25f44e6833f07d60cbc2c0814b09020fe43328b2f0c4e1d5c1f183a309362c540238055012e061c1b9816702d604bc07684570ac22e142cc827b022e1a7c1394757867e263232cc23d067e19641d0444d894e151c5e48bd6847b113411e86ff8a5226c211ec44d0dfe08f43a9c301113508f637f844d0742160411e89cd0a7e26ac241858b0b3219dc6638612847b003c1d78757047a245a37fc44d0742003c3a9830107f21bfc3bccbe906ea22223a9c48108ce160431786650c8a2cbc31386ff0ea61dbe29f85990b3e157c2b083070a362cc43aac231191d1d4e2338581090226341f1849b022e106407687988dff0ebc20884190ae615dc0b08b57174511361d0800f089a1d4c37f80578a52015a37fc3af0a521bfa3a9c75310c60ebc02b852f0ea91d4e294853510d111361d0844d0cb319643a98301085a22423a9c581135214fc3a989f50cee184c238842d12e51d4e2c0848312e611c41f1862f0b4a16442ac46598ea60c0432c875597d2110c1ba88728cb319643a9c48108ce16043328b2f13ea14fc24084670b0219943138b41060e) (ReplayFast.packedGroup 6 0x1c24357818716e604542e486768e3310b438e45ff8112021c24785ff0e231c74216871d08561c9a2ffc3fb0dd21d342ff86af16ce1c422ffc3fb08c200340a585ff01e51c46171869482231c7408886f7885a110c38c45ff8dfa021c01b8035001a17fc1848143033203b409145ff807200dc16945d3826617fa088c1110ded16f638e848309021d0a088c089010e123c38e874d0e4e04441a387670b1a1c0a088c4830222120c01d8039006e00d454189fd159a1c0c10282d305d20c1c18485f5170e1c442de85d90cee05cc30885d3171d1d160cc812a8e3b1d143ae84310e391e2630784ce8cfb2dac0eb45bb8b1219f211ec52b04790d9e2958b4c83c314ac5f6403f8b023172016c02f0b75000e017800280470d9c011803e800300b400081e08f0f15f4309477f839a27c23bdc5290a6626323bcc26904ce0a4c124428185020a7a3bbc04d00a60eba3bac10105b11dce2c681ed0309029e053806a895b12b419e84c88ee30c74264476f820604aa224c4490886111c34744498d32112438f47618aea15b416b475583d206da129c58504a513b62c684ec8d5b0fec1ff81b08cf712bc0e584ca836b06d4124465d82fa06c21d3ccb9074e271232bc01d02760bda072c16b02ce039432b4659854a2f3a12ac23304a9195e027801c88eb11d44cc847112e111d62378475130d18a6029862884fb09f4122428184fa0a04291464984fa0902082c17f020918ae0138656830306040d84629863e00721c6c38d095a0c7c26745e785f619722cfc2850491167619583868b0714f429145618b0230da129c58b04a5146614481f2884f109c232447f8362059222bc9b108c91136418883d086e213a1fcc58d081215e21d0c3f9074110fe16c80c70af10aae43c843910e90aa615482ab003910261578408881721fc4508437111d0496080812488130ac400e43a7890626aa1d1c15f018a048a17ccb8713550bce596801d01ce104a15ac06507590a9e2bb82d4818704e423240c18182030c2bc42a18a7e0fc212bc30113a9094e2c489ba849f07040df8814849b0c741a9423d89421462024c3370091077e067896e826f18dc62240d994ba199202bc58b090e0fdc314859880930cd449f400f80ae003c02480d9001e015c02480fd0eaa0e8c3ad848912322f0c5ae813681b30ab448c404980ae003c02480d908ce11bc4e3875513350366007805700920364156891e81b3003c02b8049136a003c02b8049114608f4475830101b21d544e389dd0af611fc0ef423d8ef203620efc90d056903ae09f8c7681b3003c02b804913ba10e44cd404981b208f4156857700ae003c0248cac81b3003c11e890d055a0a9c2bb80d900ae0124075857b1226242c0ef80ed03320594127812f168508f602b80eb0eaa003c11e846701b210b44d2423d849a2f0c5ae80eb0eaa0e8c3ba8489026f31dc09b844f0b1a15bc5e18309047a0b4c0768199006e105c0b5831304fa2f64055833b074e0e94048854d18360f6a126c24d001e03ac486875501b2015c2bd8913121611fc15a824f90ce0c04457424d8ede03aa0efc77b115d03ae06c8057001e31e4216899081b3003c02b82f900ae003c45280eb11da0c042c0852f01b21d544e48cbd0902184c31786650cee191431382f3046214fc2b040eb854e094a02bc0eb055a015c48d805701d60a842bb81df049e104c20880cf01da0cbc12b824d0ee2112443c425783be03ac2bb841301da093c02b82a70ee5093e02b825701d5077e0ef80d900ae03ac15682a1049e1134480840908160932127c0eb00ae0ab443241df80ae03ac15382ad1159015e075857703be093c20980ed00ad093e0ef80eb055a036421c8902849b07041808c7517a5077e0ef80eb055a0a842bb8049049e10fc2b184a10a5609342338b2a887f093c07585770092077c15689b90afa2cac233843e849f03ac1538786849b15f466441df81d60ab4435857d01d60a8415382ad094203642bb8049116214ac0e0830103be168c233891681d703ac126824f13b2003c4b1424f88ae128412680fd0eaa003c48680eb0b3a2f0c1188b5d089e160c2c6859f1126226444e84870a8e093c2cc459f801e03f4486845701d609342ce8bc304620704250853f0a36192431984ff0d59167641280ed1121115e126891d049a03f43aa89c501d622840e0800f121a2f0c5ae844f197216344eb84f5177a2e0c64a443587fa06121c9c4b307250ad61fb866b18d218b41838c4908ad03ae15a824d0afe1dbc15a824d10c60ad412680eb128a263c21a87888aff235c21888c48ad30cec20b42b5849a23a4129c76f01b1093615a825308ce09342168569090222542c2857d0a7207041808b850b4619ac18386330c5a0bd409784570aca16442604569856a09341298467089a158e2218459885a21da226c57d087d0946067844c849b0ad4128842d11b6094c15a8251085a2174233853f049910fe2c88c8c814b09bc05285e684a70ad421f8755085a094c0768413120e15bc63f443f856a250c15a813f18ee10b421c88fe856b10fc233844b01b22234128857d08b22f0c63b8b5d025e113c2b7858d0902158c2bf862d056a2cc40e083010aca15a464f457f8cf619ac18088a9192a229a2b1c48111e2237447789f50bfd116621f82510ac604bc4588459121d158e233888d0afa)) (q (ReplayFast.packedGroup 6 0xd840638b2d080904661108118829b0874189411989ca2f2c1ab411586c20072089c3d90aa103de0d2821903e502be057804281eb08640ea406180c205aa079c41316ce2ee2072c119022501d613f821704cd001e03a8003000e0d22064c0c9028503560fb80e5040e03540fb80e5040e27a2072c1f7041a083c0fe89ec81ab080c4f3400b80161a0a008c6930dc60bf4368400b8476135c00585050e49002e11d80f517c20354008800b09ae15ec279850509f203cc07b81150e0e240422386e1060219ac31180e50e45045627984d70a0a13e408a81b90022002c2bd82fd0466199431785fd0c7e178c105828d0aaa146c2b382ed05de0c1c09985bd0d5504564f8872281ef11a438b40f389ae141436a40e589521aac2648717065e0fd406e840c81ab03d407980e500161b8411d87250022061c38a83750daa135c154844b0af6035407b862f0c2e1aac16d871e81ef283435540f589ae13cc079850709f21afc3bf872281e7141426b40e5801603bc3184011831e004206ac0d5060610ea06ac6a9060a1b42040c081085210e43a440818e6a10b439c401181ca135a005c4d7009a013c2798081056e1a0c11d800b01aa004437686f501ee141c27c81630d721bcc35484a9029a080411986d08023002c04084d7002203dc072c5050e3500463418a1701aa08ec15b808109ae13cc28384f901ca004206ac00b01020354480870b01ee18c206ac00b0d0608ec15b8081010a020c026804f0dda1b8c37a80d701ee2ff406a86a90882053428b85511421002e079800b09ae240428287068017002c079c2b7088d002e040800b0d0612ec26b8a170a0e0b1c026804f02c61a9435b81510a0103962548a17009a013c0b184bb13e21b7c0e786a502a21ada008c04d009e058c359876502a21b72005c0f3056e020426b800b009a005400880130a0a039437280f10d5503ce06786830476135c2bd8011029611b417f813301e603d450b8be1030e141c33585cb022a05640c5869100b21a120c5c18703161a1c02c86fb0bfe1b02343ca170db11a0e26b84ff09ae1414390463196d61bea2b8c23300a60134028804f00b228cc510837502661c3a280c6c704761b12220c053009a013c5078a4488770c0435342b789e6020426b850509f210ec283804d009e059c15b801101e61aac11d82b7009e053434482e318ee1a84341869d0d1612a411982010d09061e19f8776810302040c3844709ae13cc27f850509f2110434d82e309ad110634787230952132419f84410e2d111e26b85050dc910ee26b84ff0a01061e26b818709fe1a6c223875a830f02040c38571009a310c26b8507087515c626b804d09fe141c3788c430d71061e26b8081009e15c4154818f0da6135c04081870d0e1a4c31882e30d3118c62bd86130c620b8c34b869107c62d22343c6ef088e1a1a369c6d30e5a119c39546d388d611c43a8469385f60c04369457198ee1a22280c2e30d3510ee171868285531a4c36d82a881031bec5b5808100ee0674078850109ae13fc34d875b08761cea280c6fb0bfe135c28085050d7d140628384d681ef035c005804d002a004400980e581ea039407b44d789ae021400a835089fb1d043af84370e51135e27e8085010613cc38285010b1a07b426b421383da08b2103c2070426083c55945018ed213ec39444fd89fa1bec28084f3069608ec04280830aa114063b185010e51118e2b88c1e831f014c0278463010a0204247414f829e063a480c051009e2eaa307c33f0c1e2e8a47fc01908021e2e232878b08bd23ae3fa846f100d236e0cc80ed17810bde00e814105ed08ee0288053145102ae11d8c0904ce02ac03448b9895e072c5d148b1860a11cc30948af8a62313a145c3d30515228e278850c857b0af415f8c8b0b45113e11d8bc2820f041c2278a4a8c0f0c0c3fa45c78b8e181a04fc49f151d008e04f8022913b029c09648958a562cea448c199025922361bb812c85bb163416e4875976e2e0c60142998962148a144c29904d106be27881af059215e20d7c289035d21ae060801c90cf0fec209825588ca304422f420b85fa0952100c1cd099507ee2048c0e83ef07ec0fb89ea83f7082c10081fb1571082e55b820b159521961fd82ad02823192431c4f50a8216241f8427984f20792153c56f054d0b3e10c81a5059e0a240f8435587920d52412c1ed04551cde1998736904706ec0de88ec8bd717542f5479983662d7a3c5c18302851d9e00e833d03b11d7616783128b8300641a1428382de0a0a086c16f021a0a0e2e080fa835b13240eb4105835a0a0c0f840c5818a0412357c4a90d5d150e2ac8319047912162a184850b310aa63ae888881c30aa400e80e105891d762828872865b15cc2308465065a26c209bc53f026e300a3a2c54117aa28946274743895a03f230fc4b117022d2c27843b989f2187a052c3b902f60292388c1950e130c3418946e9900e1f7c21887f88d5f142c26545ff839e0b0a2e4cc3517062f522dec199062516ae2be8b3283a700dc17b80c5003904460e98b6d16bd042e5fb85ab021503e62558522801b1c7401b8035001a04a407c874d085e1a8a07cc037006a04a421684470d290036006811101ee03e401b80350e89044608885ff0b7a1c44374874d0e86033c01c8037006a0b8c37e869505a6113c076812b060e) (ReplayFast.packedGroup 6 0x1f407b858d015e011416782c90656049a04bc077055a063a012c219008601f407b8035008a01dc0d281f10696137c01280f5012e016e01a81a5043207c4021807d01ee163403b8c2b054a100c0228b7100f62cf402d857901960bd204bc0f902e5016e10c8043034a07c461582a501ea01f407b858d02222d741958b9e804b00d410c804300fa03dc0228077034a07c41a584d30166009402d807300e2042420f80ff0b8a16dc1a68bf5069e0d7c5808315098e03840eb405b804a00d410c804300fa03dc0228077034a07c41a5817900e21634269810901662d14138841f02b20d7c1ad8ae7098e03a2012c26b04e209ec01a8219008601f407b804500ee06940f8834b02f2092c03984df0b1a134c08480b3168a02bc1bb802514d229bc13282c9035e0d7c093866306560c54190809b072e0bc404b402584e209ec0388219008a042402180b3168a02bc1bb82cf023a28d45718aa114a21264012815300b509ae10c81a503e22d14057826b0eba29c2135c219034a07c41258073168a02bc137875d0432010c03e80f7006a011403b81a503e20d2c26f858d09a602cc04980af06ee2a3450f8a7506be0b240d781270cc60cac18a832115120e5c21c8b7914f905e610c804300fa03dc14c81738432010c03e80f709be06940f8858d09a6011408480b300fe01dc5a2803502e605e41c78a6704d629c21c7c219008601f407b84df034a07c42c68077006a09de166818f8af22cb407e4179968a09ec13b827114ca0b3c56b417380e601c420f80ff0b8a16dc1a7834d062a0c6c1af840908060e3c58c827715b9058e0b18aef04ee2b620b1c26b04e22b6a07dc163017605cc07d85bf15fe28ec2d6832882c72a5c549818f144505660b180fe82a305e4210815902a10cae02985790656198a2eac493000616ce57f839b1475124e555839b1459026e290809a85d72bf40178aeb14722c145568271077e05bc175441d883a124c46b89b305c220fa0c7c41f031d141e331812689d3052c602426594de126452f40a380a613a4070409b985a099204bc0970136028c509409788720fa430d861d0c1a1754019809714ee28645bc8a7e880715e4200c403080200720d6c1d7095206b2274c32b0cb10e5e1cb850714360e6c54344398b5e16cc306860300660fa424c8a6081f71b4407d4097954a2a4451b8499012d10a62148439107d0d2e2c681a5069613a40eb84b301c11b661db83bb076a2c1a0b1c3c302c51b4620f8162873b14cc199839c8d8f073435784ab18b11b1647482a3125d139617f82fb0f9d12e623884790dd107ce25c82390a45071659e81c505a90466110811909ca006c021807d03e5063e0c78b8b06511b060288c248d7f12dc25c81fa8d7310f421c887883e3010c03e81f08cc700d4435411585f61ec2045c08b00f60a7a082c2a516d615e4207866281d306940eb803900a204141528b6b022a03a4331442f8742257c21787848d6f0e843c78955088a26ca359cb7f07591aa611c84b90ea9141628284f08d4f0f1c2b98ba2819b0ac406646a58a7a1a3a0dbc239097206da350c51117211a7e2be88948d3b0f9446545eb87c615720c8c46d12ad02860e3801c8133028414885eb0321025604c8290803f025400f469b925e11cc3eb46998a82193a34bc53110691a4e456844311551a463e887c90fa20bfc45a41fb81c600720b6c10103f5025e0b6809689bb162426e415187820542001c0a300051a3e2c58c8689df0df447f420b8a5e082a21fc53110c50ef61de84ee831f0edc0c7417d84ba1d4a05ec11d017905760ae817c829305fc0a443a3856210fa05fc0bf07451a2e2958b5688d311a44a34689855e32fa343c31d064e105a2b7c94b0906255a0a7c57b0b022382054c0a9180d025e04b814e874b0c7c1d2834283cf15bc0f3436986d20d8c1af835b13f10da6343836906ca27ea343cafd06da27da223c56d0aea111a342c28d07ba1572341c8c911ce110c478466d8a821562327c5330d3d18c60f781b681b311b409980d88c470a5c52645ff8a6a23ea260c4c10e5e0a8a2d8c53f0a82277a26ec4a70a8e13722d5c4b1096a0922143c5270a420a1c2a945598c9e1562160c23f036d0a8e15182fb0581159e2498c408237046c18945558a72070431b85ed1986130228dc233171d145e18282ff10e1141e1cb8a788a0b04d41a845018a7e0d9a08fc11f05a505360a682d289f3066c5ba44d7817e05120bec0bf02fa051223bc0a900d1111e09a835287a7149c13383d317e1080e4ed82028883006c1208247050e302a21dc52b0b5510161fe877287eb269c24189c080af150402b41178ade15dc16b410f8072043a072c11701c90ea6182853b00b211e43f943758ace127419f8ba3082e06e464c435794920cec1a4c01d097208fc177c3810a4d0bb6475847708e6266216dc01d165a15a2163c8f7117a266215bc3a9075e02b45bf42a9874e1662107c5750ada0b52106c1cd0d5d081e05189088407306460b42018a9a154c1e98526821f069408a40078bb6068a002c4bb0a25000e1db816f021e0d7c20f8003000a001a001c10f06be05bc20f800283fb0edc1ac85b083ef12ac26740b7816e0fba0e7c2af195232fa001c0030691063e1ac866c831706cc12441638b8a16dc1a6415996a603fa0a8c4210699031e01c82cd0af2)))) (q (q (q (ReplayFast.packedGroup 6 0xc740c242d9867a0bda038c4f300e2134407382d8862f0ffc18b434988e219cc34743398466146c5f7851c865712a40f68bfb0ee21dca194c15308bd0c863b88317839200720f3c11d03cd0c5603e8068854b10a4152430d859a04a217bc4a905610bce11a845085b313cc256800b099215cc2b6813485070c3414142d7820203ea092c0df0249016e2ba856d05b20b5c02d8518818b031416942f1994a26fa175cc1307a20952172c8e305c2212216dc84105c2236209cc19302722f72167c04302450b264a9895c84ab0fec12a42c580f6265a159c3fb0af10ac606a8104854b20e4216883a850b0a142d5428382060b4a13dc0d50826104419d811884ef12d42b984b30232104a13ac371172509c6156830918a631da135c29d062509961588774848f06e40e8c0cf054506be0e881af0fb9086629f864e84230e1429042078ade1204243894c834b23cc47c4169834a01940b441fd8a92152c04841fb8a922fcc1e78b80833b06cc12340c1833a030445940a781da06640b58165014e052409141f1853a0a5404841d58c6a18fc1b341d188da11e449a41af88d61f620d6c1ad08f211cc49b41ad8fbe11c43ec4169975a104c1ff8037806e05a20d2c41308320ff41a1419d85f60c04436418f8d0a199a0bccca1172501e603c895a82e7256c216895082df15cc202416d8ae615dc282416386060c1442c400d801a10520acc00d0d81054e006840082a3003435f4135801a2dba050c00d0141046600681fa822300340b6410d801a0e4a085c00d05b5041600683f881ff003417b40fb801a2e5a07bc00d0ecd03d600682b281e3003432b40ef801a18a2074c00d05e50396006840881c300345e84091801a024200ec00d003903560068b2c818f23f446240c185fa0bec42c409785f631b2016cc03005a18f2043c33b010d02260068356809325240248964810f00341a18ba502820d2203cc643127500ee0068274807310bc35b40378cba05aa01ac33b0821003638e86f7018e003401a8037062204aa006cbf9007600e40068097058900ee01c803b001a03bc063403b807200ec006808700f200dc01a80f101de0674072868c8077110c38e40398e6600ec01a8727007202243658229045a130c1b440898e3a0354393808900f200e401b83ef07ca030418782d30e0503060608039006a2b2410289f281ab0b9439987190d2a00340778b6b0df9030601c803504220302065c50f01a9031e39386a308661d32060c1ff13dd02ee24f84f5097d02e62be8c46815f0fec06540a385fa0bfc3dd409b81de2d9404bc577082501ce10d88a280e30cfc585405d8a660e6202dc4af034a132a023c1e1176608f2017c7ff18c22772016c5e50415009601284ff10590096429882d0a0620c2001c1a50432010c0f8804500fa01fc07b8003023219842c68077006a06b4152813501c1000e01a81a5043207c40218077008a01f407b858d0006139c27180af004a06b401681d7005e0d84283402f8e861022016c2cd0806031a012c58d00ee00d4152818e8007069410c81f1008601f407b858d09a6011408480b3012601fc03d8077168a02bc1bb80350696137c0128071071e00b40178003008e016c2ab8a6a80b7016c2ab8a14808f287c02d8a7c80070edc1af8003083e05441a6860d0c3601741f48047092501762478a2b00b62aa2023c55707d22a8c1cd8a26805f134c084807f00f600bc5318aa706b605442478ab0805f0424049807f00f6011c247802f08360f044a6874706b62dec53d4047892a123c017ca8b164228f420f83c3008e2dea016c219008602cc03f807b015e00b4556802f092a123c584402f8432010c059802d161a02bc556803500fa03dc0228077034a07c41a5838f15020424049807f00f600bc1e283bf16122c14248845d050602ec54a402f806a0864021807d01ee011403b81a503e20d2c1c780b3005a2a040578aad02de0ddc51c8047005e00940498096805b08641bb8b4500e600d410c804300fa03dc0228077034a07c41a5838f168a163426f8071015e00b45308a8500ba12642ab810914da2b9408e839b0cd2294a02ec02d168a01740b8855714da0b3c570405d8432010c03e80f7006a011403b81a503e20d2c26f858d015e09dc530402d84322d14057802d155e155c552402d805e011c10c8377034a07c4022804300fa03dc2c6803500ee0d2c26f8071004a042404980af02de1264016809b0baa2bfc52a8027018204342e180bb0ba2173c54b85ad0b6a081c02e86d909d22c4204dc2190086024c012849902de00bc02383bb012f16d42e785c280e728ec2ab8a36805b05bc02380b9021600b41dd85b280e30694263810503ad016e0fe805b0c1612ec2d681d504960ca202dc39b004e0d6418b81fd0b8e0ce2012cb45004a058c10c804300fa03dc01a804500ee06940f8834b09be016c2c680b300fe01ec057837701fe01c40e88097185a026c07a818f08120e14248807304f609c45704073961a10745884071834a058c125807300e20d2c26f858d09a604240eb80e9054a2dc405184030af2032c2488111161a2bfc1b280fa822309c41758a9115d22b94576836508a615ba07fcb45004a058c10c804300fa03dc01a804500ee06940f8834b09be016c2c68377012e026c07a818f059a2a1413d8a7281eb069410c81f10086) (ReplayFast.packedGroup 6 0x90628581ed05ee0a220cec26700a212a4267858d067a06740728c2d05a908d62478389172507de38880ed0332099423f407f833a30b42c6807f046a0d44278419d846e0ac208ac35906960c0c08a416d8a162092083c2af0c61023e2c68b5d048a196c0ce808f02d903162c682ad06122f0c63b8b5d020e0b72058c269182a098c0628c2d01610316134830908ee0c4a05ac0c5016907ce3e082e106b500f6126803c83a70c242cf40c5855a0c245e18b5d018a073e08f8228816b0c242cd856d085102c611485110cf6092202dc05b099501e6114875d024500de4798b91047607dc25580fd067a03941d080370162073c03c86af0b1a0ac41a081f3016a04b203ccb91006e02c407e83a100f203b4448407991e603f40fb833d074200dc5c880b1039e0a34197809b0b2215ec0d78511052e09bc1e68078839f130c188876e806f23cc0fb80fd09560cf411d80e50742026c5c887110986074c357858d056204141408341002e073c0f981ef05820a9c29e826f006e0c1c0d783cd0af616145f141d391e612ac07e81f7067a08ec07283a10e22130c5c881d316ce03a4076851107fe07a416083b7006d074e47984ab01fa07dc19e83a10e22130c04d8b910d4210bc047807f040201a462d83cd03a60904114811f060e09bc0d782218b0a15ec1108be2835f08f40d74221869e0da45a0411f823e0c4a0e9c30918ee08fc0e9849b09ae088409444c387f603fc259c0f3084d0d3e2a0834e89370c2411f81d305a5124e5e18c7704fe314416940ff86122f0c11f80fe8327064c38443c3943a0f0c19e80e9046e098c18780f48787133c1e18788812f025c459443d82c610f4249449990421a4a1f0c3e10f1a231224ac5330a6a220a143c2870f91124e249830306021ed2249c85b060a1f0a20ecca311990f360b18443070f0a1c3db83010f910a1e1828286862b1a0c181831486db231c22188e4835f107421881ae862b1ee434142878606217a03cc6130c5e194430b855b0aba14f42a08b9f06e201e422183e1130509be299853506da21ca064c0c9084d06ce0d987990c920c4a11cc57f08861e0204cc26f013107ce11c81f3145215241c3407d87022794143807d079a1aca124c779062a0922248c34d087a22021b4c54106d10ede11c83b6879f14a41e74399810a01dc0218399072507560ea8c02890f14cc4c0447b87ca244223cc5330d2d10362bd865485030a04289435b86b61032236c4670f4911ae152844c884b10943fd44658a6a14cc44443ad901a11cc4ec41618a5222da0a9c7bb08e62282061c15306fa119422f80c302c20f2c1d6404986620122120c1e903d60902230c8a90d3e22921a2c3870a4d0bd6218821188861d22062c0c505e9005600a83450eed014e02980510076084400e44418abe0e120f0c3dd03c102ee5cd80ba86db110c4414363864a197c5c9407b8a6a14c4452402f805e131201bc97f006e01ac03d81b084672684119892a86bf12dc220844480fb01f403f8552866b0cd41af836d14010cd6503836316190cc62308331133900be5e9802e86630cc419a898888c30ccc19a8970883f2c9c20f4383877e00643c583831851117624f838488af275c24189ba88a711cc4bc43858afa31c200cc01907090aa612982a88103020427e4241848208021c2c3850f1511462c4866c888b0dfc2934427884e118221cc5350a6614c44424433874e2c92051c0a30a2e1f5a05bc0b7053f023c03f829e885f2ddc14344298a22132a20fc93f07c6257a041c07701060a7a04dc0fd013600e601c83a1083d0806100852285032d2c2708b9e816b02d414040538a461494029803a87271c9438a87070daa1aac2b8871a85230a5c523409d85fe0e4a000c09d04da0a442f485a70bb600021e4c3c9016d0b5618782d4840b081456a44218a7e156220fc41f088a10ac3c7441f8f2a10cc4d942338466223a20ec97308da1f9a1a7c34f12f6119c4c1423d88e211ac23c87fc83c318dc32381e1153208f220dc3fb07a60c7c232441588da11ac3f5440d906611e43d3404b88f6181402544098f4e11b44224405979e100e08681048803061c3078ba301c603ea0cbc4bf0aca1032030c19700c10fe606b86d287ef110c21889ae87eb0ddc058826887db061c45c80d5078d0fa629f805c87a70fec22b8c1287a31fe423689a2879f14c442843c5980213421ddc53f07750f0e07380fa856b199c07782b4831f063c5d8438f871e1fa21e0c3010aa90d2e17e834a817714c405d43bf87fa15a21ddc5310a850af62c082bc876f0f4c291408981ae0222079c6ad01e503fe24d80fe826f14c409b41d38936074a1aec5310e890aae155840a81eb126c07a42ab85561ae4221888a85d708a460a8c5a8513142c266406380c60a2212acb03161e0d74504408d84aa0e240468bb905d50e661f6803c868315e41b0840f06810d5e3f7835708f226121cbc3070ead04e603d813887270fdc24380d886b30d643d782fd0f790e3e23387ea85e3318c178417f82fe0584091436987ea120461e436586ca0d9e18183010f350d963ce8305101d0d6e23984710f410d6618282ff10ad0d5e3f7880480e30cfc038434f88d611c44e042758dce2e8423e8274869b0d34439852d10f90d36297853b1279058e0b187b306021efa1a5c30506021ef217bc4a917f6)) (q (ReplayFast.packedGroup 6 0x20c131811300e501860768060823b04741d0417b8cde07f430f411d81fa086410d81ed0b1a099414b87110e02018c38082970b22163c02d80350a5602840e7830702f5018e30f81fd00c60474050421b8976143210cc0fd00b2086c25d850d0b1a09944b682970e22050c2c6809b0b2208640d7832d011d06be02c81b9047206bc02d8b1b0d220c0c221842d0fb508662c68059038e0a5c388866f0c3e028406a81fd179e066c13582cb09f107e61798c4d075507ce0f680e5190507ae1fd84ef0805047608e833b06fe097c1d741e18c8219dc443413d827a037c4bf41b583b2069c3254195834e07620bfc5a3198a0e120bdc53f176e10840f0867682830a9417088688037006c0eb40f585f6184a056c0f501e102260998468810f0fec06b8b9d174a021c0a08b47015a02220afc1ff0b7503d611f80f4810f0fec0438b5881571024239846c812f30d41cb835c80eb12c40824059806e016403a81950586057c0bf809705c210b446c4097903a0c0c3d4407580b2057c0ca82c3012e01d405582e1194502ae40c83030f41025e0ca85910586057c05582e102f606d404b8bc3089e07aa04bc19502be02ac16182e102f606d42218096836b0b842c882c30d222f0c22782310d06140429f864703aa194410488ae82f70a1c216817a815706542c882c302be01640da836503e60c0c07482bb01560f8c09b87aa83e70b0c1b281b50f3a0bfc40b8bc3015607ae11886830a02315c10c41b590360c0c3d3415f832a0b0c0da82e1083a01640ca82c303e6057c0da859105c200dc2bd851307d60f845d78209158506d602c81b5085a110c41441b580b220fc218882a82bf06541618059006e057a03ac8cd05c220ca036c15f03e61644125807500da0b842bd8613034a0db2036c24b0b2215ec309844300d9069633b86510ace1232036c6770ca220bc35e86bb00d901d60f9857b034a042403a82e111ca16142a085a30353127c319863903f22ef203ac81b0f4e20cc03a884a834b15ec30986510cee06941708c3a834b206c17181a482bf057c1708478834b1a0433f806d0ed9065602c809b093105fe401830311c50516221894e80b300dc02c80b98172110c07dc42d129d02e64ac80a5886226b202cc591014a03ec2218059052e02e40d240fb81f6016414b80a502fe1ba4181857b0a6e12e433586130c32194405c81a500ba0e741f4853d06e22e0448d40b983da0baa052c059006e1434148406d8a82123461a8c41014a103202cc09b079a05fc01b80fd0172110c2168059087221cc0d6806d0382117449d4059817210b4221817f006e03f425c805900db10e42bd81a512da21dc2d18633038213641c2832f0aca2ed43ed894b040e03644924059874200dc21c857b0972168c31986130ca202e40bf8443006e10e4286814500da016434c887a80b3070402c8bbd0fc102e605c80fb92ea10c449b40b9806e10e42bd84b90b4618cc0ca40758af6184c328866b0b9619945978541091a02e407d8c35188210341cd807502b506560bf86e9006e10e407e819510f206762188892832b15ec0e084d907520cbc1998231176a06945e18957124e02744a6417f813608e20afc53102bd05ee42e83050f89032e06587ca80b3070402c8a3082bf14cc467414580820a74117401987f6006209fc23d071d041e25a81068273119c20a411d896e111201ac3fd0069040e297833880e701cc28940fb89ee0af206cc2ff01b103ce0af817e81d30c0c17d879e81970c0c17d87d2818b09fc06540b58a820172057c3fb027204fc213409981ae0fec5da808d8d120b62041c0ef065101d60bd809880b71f541644037806e23cc02d807501060a5c1e280fd07860cf40da804d04ba03a400b80fa810701d405780fc80eb016c01b88f301060a5c14d806901fa06740da80750a220c241224083874200dc05a809b079a07ac02d88f30b22020c14e829504820fac2a680c5011a12240d7824904420c1c08e80f301220a0c0818195043a04aa08ec4d1043e0a9c20840f3849a06a41ed408d90ce2eb45da831f011903162a683eb051a0c245e18c770462090c5ae801700360a0c1698353028a2eb408e80c506ae06b429f8334818b02d42bd86650c7e184c33b840d04ea1f544b34083806e02d404d83cd03d6016c14688f30b22022c11c808309521634062808f035e0b840798266810723cc01b81eb00b6022c04d8239053e020c05a83cd0b221444268833d01ca08d40d7822104de0c1c0ee82d30202314400e8c7704fa0dca0f5c09b087a00dc248805b051a16443f2839f01e714fc206405b91e603f402d80af07860e84058c71101da06640798164815f0e8403fc0ed0332227428f405b81fa00dc479805b04c609a405889f100a212a41068c01067a01fc034405b874203f401b88f301361c441e680af016a016c0b683eb0a9a0a0424481af044209241838313071a066c0e781eb01220f6c223824d099d0a061fd84b284df15ec30982e10c82099c26e882f0886212a133c9531099023e1fd80c90565016e479803701fa02bc38883c501e60cf420d805b0952023c08382b104930bd41c9405b878a144412684cb00b60e6416b40b5913e110c1a640af8e220ab463b80b5015e25f207dc0fb003a132c0838510836b0a5c1498267033a14440da42418b1a0902122c20f0995) (ReplayFast.packedGroup 6 0x12241d38a5b02362b140338a090446000c08f81b515ee2b4c145826d09aa0792033c54f003e2bdc0338a4081070fec5ce8381058a2d1c3594079877e16340f6896d09621dcc09a82830c3e028c2798cb7074e15240fe81f1033601041358079010603ba010c053027e0a5c1258005021207d417485fb0b5217e42f484bb07d6107c01082030a1a29641488af50a9e28140018c1515a228fc136809480430a5c388844f021207d417485fb0b5216340f684b1011e0e9c0bd848914ae024c0208021140504fe1f580050976107c5d68139040614341d38489163d04e608481f505d217d42ec84d303da25b41d38489159e09e430881e315f62b7c0cf8b5e826b16340f6896d09620a0c04741138a9a0fac101850d022504ae0718119014203943544129891210ca092c1c70d51044627981b91636029c341407f8676103c072811100fd042e5ce89e505de2e94162818302b102462be84bb196e01ec10180910cca06e4597810b1142225c52188a6823712ec10181b9057e042c430407d82a201f208bc4f30ee5016e34f84bb00b61182074c23d01d102462be862f0c762ef405388ee802f027c00b857d0c5e18ec04f8bbd01222224199887e81df06e402cc57d082e05bc279844100b1027e2be80ef013e229a048c1c1097a234439b88ca810715f4317863b060e0cbc25f855f170901861fd842680a7001425d80ed00da01840cc829711b6059438483eb0b7a0c2418586ad0122105c2e0864d06860604191868701060b441ec812300a6167c131848b000613b410181138b62107c591410b891212ec1d3850d158a070447488ef11960f9421f40ef8afa010c04f88ee80b315dc640845a802f25a4199898a802b107c5d74005802e001422440138d860b8437540058a6203bc00b8005013612ec00981d90dc2005402c40ef802e001404d804f18ee004402685910afa035c28f80ab0e921bac36b80ef021502ae216870d0ea20274358407f83da320a00bc0170741016e0218682802f026c02d81410a62001403f805b0b22005c055823905c2044c409842d1021044e17083670217070408740ad8382029a00bc07f000a12ec02d81db00b209ec00b8591176a006c11c832f02e60b8424f8bff0c6e07840d2883e815702ac17087c680b714c407e807f000a016c085830918ee314405682d303d2000c13d80588217001403f805b0afa0454089810b0471044e2b186e9113221bc04e8892821716440e0810b021f2d3c12880a6821703bc1e886e908620642077c47308ce10b43fb40e9827e04e4229405b8b2212ec5da832f018a25b45e18231032a0164043817300b6151c34540c5975a038c5da828110ce0a0c0f480ee815b3144095815d025101fe03f80970281029e2be817e801f066407681650a3e0efc1bb812302920c24056800e80ff03f4002806d81da01fc13d8bad002e01b2035c51f0332029c035830904d501b607683bf0332059408581e9050606c45e1849b001d010e29c825680370fec0f582ad0809001604d83a1003605a4002804300da12ec0a0800d8332287446d851f01da0184062825d020e035400682cf0b820d0c2028687059a118a062c0610e2216f40628262803705a425d806d023a006c4ff858d000a075c086838a81c3066428f80ed16d2098412f867d0e222f0c3568688808705a40a0806d000a010c02c80bb943a02ea062c58d06120c2c070828503f6062c6168434817700d405d404380da05a400284bb0036047402180bb8b1a04d2021c4bb02d2006c036858d000a1644021825b178602ec1fd868903ad02ee0d784b103f60d12021c4bb02d2047400d89ff00da163400285910086066c162831302f20c240d7827702260614001812c80871c440b480050976047400d89ff00da010c05d84bb023a06e406240bb8b1a02ec13b818502361064186810e818b16340028591060e0c2c0e781fb012102ee08b8761020901b60b4814102d201b404bc1990a3e03b4446406d80da0a342c2857d047205cc2a0835d093e22bc15c86510ad618dc1f980ba80db05a40368a1d0e22098c25d826906ee031413f823100b208e40b9827b055e06dc11b826701d20a042a380ab087501b60b48591097606e44ff801b034e0a4c10b825b04c20a0c5e1851f028601b41878311054e083c2138201024a09cc19784c50c6a2cbc04b8172834f12ec0b4801b0e22069c46d81990b7a2da418483430d5a1042059c377008602cc1d841a782d206e425d811d00da1c442c8823902e609ec170849f034e2f0c14081dd015614c41c2406d897601b411c817305c20c0c1dc87a283bb0b840744169852e00140b4821303da047c1838041104a06e42c687110b2205ec0e7c58f10ea016a0b4c00501fa05a4380829702eb05d413d4169852e12ec0e785bd01da0c240b441cf80b206e414b81730b7617240ee8307023e08b20b9c3f702e505d60f481c7045504d613b818503de09ea039c41103ce1062002c073000904961e782e102e9047600981d6822712c408c8135034e0a6429385490b3901ce1d0811d097601cc0328113052e16f40cc88db18b600541848bc102ce071c09281938302030e061801c8227089c1128bb080e7047425d8297032614342c681ed04ca03f4286858d0b7a0c24185819901da01845b48bdb03ee05ec3568ba906860434344818b063a))) (q (q (ReplayFast.packedGroup 6 0x140442a40238bd215f4335862d0b2e18042e6862f0c8a184c32881bf109e1b3436481c30496008c5d7855b0bd60f7c1f385450b72017c0c4813102ad008e0df8023089600b442a83bb0d3d00b614681b9049614540d082690bce015459f815a8047213c42385d31085001e0118007000a234a003c0230072001401680070602102a003c0050332000c12784bb00f604241558007058e03ac015828f0086156c32885e10782077c12c4043858e11d429e853f0086268423789d8808727941c085730ada06cc292402b909e11bc41e40078f0e052c2be80a70c5e0e145a7802b0bc6128c252849f008619442ee828f0bfe157412c862b0cea16bc003821480870ba436486cd107a17dc06985a0805b008c01c800500960bb4001810900862f0c118802c80973074660402d849e12ec03d802d0afa029c31785e30bfe1eb406e883c805b00b4053404385da093c25d807b0afa00a405380b5163618bc1c285e3093a00b42ff8043185e08ca021c2ed0c5e16942f185ff051e0242016c88f01ba1eea011c005000600b440f8861037a23a414784bb00f6076c01c810905ce17d42fd807f0bb216a401180ed0a3e066446e81650906144c1bb8ac5157203cc14f848e804721840de88e9051e15f464e87cf183a22c45a78baf1672177401181a3042900ee2898ab8805b0014001824f0976076c01c802d17860c24021803b0a3e05f42de404398fe1634287854d0b622b1a01dc3090076143c2498087083e0fac561403b855a163425882b304e100b60028003049e101c25d81db007200a401d802d029603b428f819902ca144c1bb8a9f024603cc0a4844b17520cbc1b583a500b62b0c5608b93092e0ed41ca804b091e0f5418d8abe805b00ec0028029000600e408480b500f2093c0168029097601ec0ed8513008500b634d83ad051e00b201dc0050006093c25d81db0072020c076851f033205942898377024602fc07981490d5a2ea41b5803b1586042c20f4083800a00a400184bb03b601e412784bb0a2612ec03d8083008702b402180cf065e2ea424483a71589020e65b80830fe101e612784bb00f615f40a980a7169e033c1978ba900f102d612784bb00f60ba436486cd109e20543d685f708e6010c05383850056034425184a50b41028e298857d070a2d4458d8565065e1a0c5da844f11c222ec050c48101b1027e34e8bae812b232c16f8784812723a416f8794812308c42c1855a811f14fc0ea407f8a62140c2c485410352194c2ad820902bd01f666087ce80f3226c3dd8871013a225a03ac8d5054624aa039c2af0249000e001803880df275c238898a80cf2ea407380c280c715044e14003800600143a7875f08561ca2029c57d169e168c15f86330c42065a023c60711a9010627288bb06061f5a018c92f086e24a2017c8d505f624aa014c02910c20bf445d402986020bec4384003800603f200fc54117cd00662a08348802f02d44ba40038006001408481f505d217d42ec80530976005c14b801900b20a5c38880e3019e026c2c681ed12da006c0318cb7003e02f401a81f2803f12ec0b081ed0136084c037822909e61f342728691037224a41f281368033006400f8112804308dc5e1401f852e1c4407181f509a616340f6896d021a023c1f5841f008d006614b87110256113c00c83a7091200041f5841f0406143458f4001849604240fa84d30b1a07b40bd83eb083e01045018acf00022bca00bc003000a04240fa82e90bea17642fb860900a6005c00f80210a9a16c41c880cf03ea12ec101850d0052112c1b18b13077a2c741be837b0232067c0f4828315aa07c4018826d15f10086071896d0036043465b80210616028c0f6858d097601ec0678067005e01cc037c1ed0136084c0888228805f32ec017406781360cbc19d811700b500be0fc84f116960f241d5402183da0a9c03f8410803f014c0018017000a12ec08980e30b1a07b44b6810d0506023c01040178006014c0028017097601ec067857d003e01f4014c3a7013602440b18c1d070e0f9421f880a803f038c4b6807f0036028c1af82b7196e0e9c33280e500ea0dc4597862708b60fcc22a830705f2271200bc053000601bc002810903ea0ba42fd85a900521fc425d807b0212026c0fa83eb083e080c2868a3f002e007c08a8a050612048405e814c805304d4010c3eb083e04e2001c003000a04240fa82e90bea17642fb85d700a612ec0108297005e00a402cc50d02e900a61df824b03ea134c2c681ed04ca006c050801d09120e9c0cf81e3149e00a455a402f8e2207d41f5841f0226134c2c681ed12da09940a1802f008f12241d38acf15e609b40f2402f87f60e0c1e94021800a12ec0018161021207d417485f70c12014c04d802107220efc01782030a1a15342d88353162604a42258ba9077a0cbc0238315075a027a017c4bb02c215f42c681ed12da0994051801b196e0e9c317863b00ce06e4017832f00b1019e2c681ed04ca0efc072801d038a041a010c003000a107c1f584bb02262eb409c40038a2a001408481f505d217dc3048053097600841c883bf00060a5c227871101ca049400e80d5019a01d40a382030a1a112c5ce83810796123c1d983d906f22c745788557162d000e00284bb00f600841df810903ea0ba42fd85a90bea1764029809b00f2080c28683530106) (ReplayFast.packedGroup 6 0x362c0887f12aa00ac29a830112d21dac00c846f127e00944a44009800e000c4b24007802e001c1708238800f005c2848003000e16542c980090126274c47488a103760a3c00282ed058e03ac0cc892f0086156c32885e10bda09640ef82a2800b0a3c0fa800d000a164c2ca841f0fe2157428f865100aa178412c400583ea1004002858d0045003665b800f198d002600385930b2a005c284800307ca11bc006800905da11d4163888f11aa03ac14781bb0aba19442f085ff046208cc25582ee8013005c28483e5000e11c400483fb0042000c0068593002a0a3c2ae86510bc217b400d83c711a1006e14785930b2a06ec2ff8259046201545e1851f0fe21a6c19f81d1082d00561e38888801b07d428981db114a208c1478ac3016e0032004c46703ea200466388e105be003c3c94007802e142400180070ac200244e988e9114206ec180828f0a6a2ce430982310ca22a6c29e853f01f22762004c017000e002429a82aa8013158428482ab08f60c0445f4007802e142400d81f50126000c4e988e90b022284147830100520fec29a8009002a2ebc344897d083e0b6403382ad000d00a64508535138a2ebc33283a713660f7420f862716b60dc45944015800a0052011c3fb0355006e00b802d00420fec001850907ca008c00d868905b2104200dc3e50a1207d4288800508ca0fac4f1801b00523074057807c8037142423d801b114d00160fa8511067e0014200402183ea000c01083fb176a0f1c04c804507d6144401e402d8006005c28483e5004607d401c8009074e1224016858d012e09c40a38029005e16040a789e1117604cc3e7402f8a1210ac44b853508f500b62888b1f07d60d5419f80b304a9008e01f88ed00f6245445240058ce22e34002402191da0b7c3cb40178042008c07e802f005a005c010803307f600e43c88037039200d4208813d01ed00d625c843112e900ce01780170072009403580e8805f00b4010802e806311f4081402d8042005c00189d3007203f4012806d0fe1005e01080170047213c218883e802f00840168239005e005c24a85350045005e0ce830101fa00ac2c8857b0c2619442188173004a005a017c003014900b601088e9114214d4180800313a603f42c0802d13660fec2c0802b13ae184c2d184fb003e0d1c32085ef083e0dd426d402d936600ac1d3858b00c6275a010c443004210ac42140278b1a142c1954023804a0aaa010c023004e110c015847108de119c2c983e504a600b401089cb00de1e444cf402d874e120c4bb87911325009e011802b004e00b429a844310c100b6221877d07ca23bc2a0858907e2120c46e402b8b1a142c25484eb03da13b41eb802b052a154417b8670805707b4254858d0a160e8c276832102d9006e1f2801a804f110c01c80270a6a10ac44b40278b020f9407e842b00da26ec025801a804b00d43538317078d008e001842b088626da010c5410c29006e27d801e8017160404e40078aee0322002c54d0b622b5410281ff14162d142a685b115f1000e04d80050006001c25d811d0df21b3c0df87290ebe002c04280770a260fbc1f28ac2801b009401d400981161c42003c007000612ec0124007800a002425d80030072001c40f807f11de006c46f80e10a26003200dc005001223a4001881f000e01fc477858d0072042417385f70c1214c400d8bc3089e09c446e82310d06112c2c58483094214fc1508beb06321a2a00dc00500123274001881f0a6215f4020801b11aa00841048c5516a1008664e809f11d1006e0028009193a1f3c47480410006207c00385310afa027c10480a28013001c004814b049600e40848003000a12ec0cc801b00420ab463b8bc30612113c075813b091208dc2de8161058e0e9c146825b04ba05ac06780f1004e06fc15d8023109d009e55d8ac5153a28bc2878171031a163401383611579008e2be8baf014e0f741f181bf056a20da010c5310072001c004801b0332000c002802108ea0b1c0158065178206fc067802d08de24bc36284c10be2128431d802313b100b64958075098217c4250863b1342008e262832f1491008601c80070012006c002803900420bec0178005006100860028003033200840df84bb169e029c0678bc1009100862be883d104e0bec07a859700a619442f9832f066e20dc0c782471781006e0cc8b6911b6008c06a80210035008e0768003000a12ec20b85130c9a107c1f5867d14b20afc561401b966a1ab2004c5310036001400380030012113c23581bf00460c0c0238425100d008e1768b1b16290026002801b0072002440384250fe9002600282ed0afa0104317863b0c2619dc08480030976008c01681bf187e05540538b4f177a12742af85650946129406e80db01a2266439e873f134200242d084850b6e16fc4c986770c4a120c3478b870a7a05dc4f28423066200ca016c00500061132011c57d0cd618b4317863b004606fc0aa80a70aca03744cc892b01422652011c84f107a211c0448826803700140038039000612ec2988023196e1fc4016805f0036219402d405f80be11cc03f880a80bf01fc4eb405b8a2607ac4ff80ba805b213c23987ac80470014011810f060601045e1844f0462023c40640238212000c002857d037e0aec15f82e90f5a18bc2fb85f90c8a177c30485ad0046209c5e1844f0462)) (q (ReplayFast.packedGroup 5 0x144874003800223d448e842b0005001600088f2800723e4000c09b007200040408001009e31dc0028003009a061c06b851f0e62001c2bd80ab0025001e38986f90e9e1ad40058758800b001c001c003004e0004001804f18ee020411d80510c462f84026818701ae147c1fc8393000a15ec0558210800b004437c800f0ebd000e00080030ec60004001875b085a1d2a000c09b01fa001400080970071001607e8039000a0024000800d002e005404680d5081e072c33d83f50259005e0048005001a00e41f6819b00d2005c00ac01501aa104200bc4a9067a041406a81cb18dd00360008005007200340044015895e072c267400d8a2219ec256811901aa104a004c001000f000c00382e5085a0b6a003c003136e000c4e9842b12c9000607e8039000a00040e68401001213cc14b8037083e0834003897711ba26cc4dd84710a66160400f845106060c1c2de87fa800f073420080070013188c14b81cd0cf62e4414881d30b79001e1068253039a100401b841f07d613cc004877b0a9a16c41f883a70906115c0038b6312bd002662181cd080201cc363833d01aa00740958101019a02a4093400181fa001401c8001052e16f418480b08003000c0008017136d000601c8005052e1c4400180090fda00fc006858d03da25b413280cb02860184244858b05e20054000861f0a7a270c2168486801b000c1018019003605e423e800c80370bc40064019939e10ac4b0400d8a82310433c85a5001a256402e8980801b193c2158938801300e4002800900ca0a5c0cc85bd18b62f040b38309038e037c0c9400981fa001401c803f001200342c681ed12da09940f58015800602e400a4017828a26b200ac9b7101224c40b0809d1391003614b8058801301cc13d40078cbe0c941a9832708bd00160038009000a031c0028007001210b441482e111810016003887f11960c040048831037616044aa800312ca257c1478535000a184c59c862f0cee08c42f18bc31252082c4b586a501f10016003887f001220c446581bb012a000c4b2895f08e611bc23887e3129224fc0388004801300540068009000e231417187830056256c43c8301002e03f4012806d0359005e2a0894d0b0e21e429a85910af6270c30980fd03c2081c5da806d094e031419e80ff12b90056006800700062562006c00d0012001c0158459002e00540608163060231dc184836f1182231c09780571185005e2378471085a25040128932802b15ec21689510a6a184c0d2400d8006001c07d8009800e257c00388cb0012001c006400f8dfe160433285fd0c5e191430986770b62094c34785990552225c4de80311259) (ReplayFast.packedGroup 0 0x10006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17043 : (runProg 6 (evenMask 217) (s17043,get4 s17043 0) p17043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h56 h63 h64 h66 h94 h96 h100 h107 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17043 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5034 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,Z6868,Z976,Z976⟩,(R u121 Z2126 121),Z3596⟩,⟨⟨(R u71 Z324 71),Z5258,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z7273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u63 Z2404 63),Z3979⟩,⟨⟨Z522,(R (R Z5466 u27 27) u112 112),Z522,Z522⟩,⟨(R u62 Z1518 62),Z7811,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u56 Z2678 56),(R (R Z4344 u27 27) u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z5732 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1905,(R u62 (R u57 Z2972 57) 62),(R (R Z4840 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5090 u27 27) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,Z6920,Z1006,Z1006⟩,Z2207,Z3710⟩,⟨⟨(R u7 Z342 7),(R (R Z5296 u112 112) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z7435,Z1235,Z1235⟩,(R u57 Z2512 57),Z4036⟩,⟨⟨Z583,(R (R Z5497 u27 27) u124 124),Z583,Z583⟩,⟨(R u65 Z1694 65),Z7847,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2766 u118 118) u125 125),(R Z4492 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5784 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1949,Z3319,Z4910⟩⟩,⟨⟨⟨Z184,(R Z5159 u107 107),Z184,Z184⟩,⟨Z1070,Z7034,Z1070,Z1070⟩,(R u44 Z2258 44),Z3786⟩,⟨⟨(R u65 Z421 65),(R (R Z5354 u100 100) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,Z7555,Z1313,Z1313⟩,Z2582,Z4148⟩,⟨⟨Z644,(R (R Z5663 u100 100) u107 107),Z644,Z644⟩,(R (R Z1760 u66 66) u100 100),(R u63 (R u56 Z2830 56) 63),(R Z4584 u124 124)⟩,⟨⟨Z882,(R Z5818 u112 112),Z882,Z882⟩,(R u7 Z1995 7),Z3425,Z4941⟩⟩,⟨⟨⟨Z287,(R Z5206 u124 124),Z287,Z287⟩,⟨Z1114,Z7195,Z1114,Z1114⟩,(R (R Z2344 u110 110) u125 125),Z3866⟩,⟨⟨Z469,(R Z5395 u124 124),Z469,Z469⟩,⟨(R u28 Z1409 28),Z7698,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2645,(R Z4256 u27 27)⟩,⟨⟨Z683,(R Z5693 u100 100),Z683,Z683⟩,(R u44 Z1826 44),(R u57 Z2940 57),Z4680⟩,⟨⟨Z940,Z6281,Z940,Z940⟩,(R u56 Z2042 56),Z3528,(R Z4997 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5045 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z981 28),Z6881,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u44 Z2147 44),Z3642⟩,⟨⟨(R u71 Z329 71),(R Z5266 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z7282,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z3992 u27 27)⟩,⟨⟨Z546,(R (R (R Z5474 u27 27) u107 107) u112 112),Z546,Z546⟩,⟨(R u96 Z1580 96),Z7824,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u56 Z2685 56),(R Z4386 u107 107)⟩,⟨⟨Z762,(R Z5741 u124 124),Z762,Z762⟩,Z1920,(R u63 (R u57 Z3029 57) 63),(R Z4861 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5129 u100 100) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1017 u92 92),Z6940,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u44 Z2245 44),Z3735⟩,⟨⟨(R u71 Z362 71),(R Z5308 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),Z7465,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2535 121),Z4060⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z5530 u100 100) u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u65 Z1701 65),(R u62 (R u56 Z2774 56) 62),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5792 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1971 u110 110) u118 118),Z3355,Z4915⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5172 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,Z7070,Z1075,Z1075⟩,(R u44 Z2262 44),Z3805⟩,⟨⟨(R u65 Z430 65),(R Z5359 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z7583,Z1378,Z1378⟩,(R (R Z2607 u118 118) u122 122),(R Z4181 u124 124)⟩,⟨⟨Z651,(R (R Z5670 u100 100) u124 124),Z651,Z651⟩,Z1787,Z2863,(R (R Z4596 u107 107) u112 112)⟩,⟨⟨Z894,(R Z5826 u124 124),Z894,Z894⟩,(R u71 Z2010 71),Z3452,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5218 u27 27),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7239,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u62 Z2354 62),Z3875⟩,⟨⟨Z476,(R (R Z5401 u112 112) u124 124),Z476,Z476⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),Z7712,(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,Z2660,(R Z4278 u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5700 u100 100) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u44 Z1833 44),(R u57 Z2947 57),(R Z4704 u124 124)⟩,⟨⟨Z945,Z6795,Z945,Z945⟩,Z2052,Z3547,Z5004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5064 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z987 28),Z6900,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3651⟩,⟨⟨(R u71 Z333 71),(R Z5277 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u32 32),Z7346,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2453 u107 107) u127 127),Z4008⟩,⟨⟨(R u28 Z554 28),(R (R Z5481 u27 27) u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7831,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z4414 u124 124)⟩,⟨⟨(R Z783 u32 32),(R Z5755 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,Z1924,(R u44 (R u28 Z3091 28) 44),Z4879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5136 u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z6957,Z1023,Z1023⟩,(R u44 Z2250 44),Z3759⟩,⟨⟨(R u71 Z366 71),(R (R Z5325 u27 27) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z7480,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2544 121),(R Z4096 u112 112)⟩,⟨⟨Z602,(R Z5575 u124 124),Z602,Z602⟩,Z1723,(R u62 (R u56 Z2783 56) 62),Z4540⟩,⟨⟨(R u65 Z853 65),(R (R Z5798 u107 107) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1976 u110 110) u118 118),Z3376,Z4923⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5179,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1081,Z7119,Z1081,Z1081⟩,Z2304,Z3827⟩,⟨⟨Z446,(R Z5371 u124 124),Z446,Z446⟩,⟨Z1386,Z7625,Z1386,Z1386⟩,(R (R Z2612 u118 118) u122 122),Z4192⟩,⟨⟨Z657,(R (R Z5675 u100 100) u107 107),Z657,Z657⟩,(R (R Z1813 u100 100) u107 107),(R (R Z2875 u120 120) u127 127),(R Z4624 u112 112)⟩,⟨⟨Z908,(R Z5839 u112 112),Z908,Z908⟩,(R u71 Z2018 71),Z3470,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5233 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z7247,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2362 62),Z3879⟩,⟨⟨Z485,(R Z5413 u124 124),Z485,Z485⟩,⟨Z1487,Z7721,Z1487,Z1487⟩,Z2665,Z4292⟩,⟨⟨(R u7 Z713 7),(R Z5715 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,(R u121 Z2957 121),(R Z4777 u112 112)⟩,⟨⟨Z964,Z6816,Z964,Z964⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3568,(R Z5010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5077,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z6910,Z999,Z999⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3677⟩,⟨⟨(R u7 Z337 7),(R Z5285 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1220,Z7387,Z1220,Z1220⟩,(R u44 Z2472 44),(R Z4024 u112 112)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R (R Z5488 u27 27) u112 112),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u1 Z1666 1),Z7836,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2740 u61 61),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u96 Z796 96),(R (R Z5772 u112 112) u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,Z1931,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4899 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5148 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,Z7017,Z1056,Z1056⟩,(R u44 Z2254 44),Z3778⟩,⟨⟨(R u1 Z389 1),Z5336,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1290 28),Z7520,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u121 Z2551 121),Z4128⟩,⟨⟨Z629,(R Z5657 u100 100),Z629,Z629⟩,Z1735,(R u62 Z2790 62),(R Z4564 u112 112)⟩,⟨⟨Z864,(R Z5807 u107 107),Z864,Z864⟩,(R u7 Z1986 7),Z3385,Z4933⟩⟩,⟨⟨⟨Z267,(R Z5196 u100 100),Z267,Z267⟩,⟨Z1102,Z7165,Z1102,Z1102⟩,(R Z2319 u61 61),Z3831⟩,⟨⟨Z456,(R Z5384 u107 107),Z456,Z456⟩,⟨(R Z1391 u92 92),Z7636,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2632,(R Z4228 u112 112)⟩,⟨⟨Z677,(R (R Z5687 u100 100) u112 112),Z677,Z677⟩,Z1819,(R (R u56 Z2899 56) u64 64),(R Z4644 u124 124)⟩,⟨⟨(R Z915 u66 66),(R (R Z5848 u112 112) u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,(R u71 Z2023 71),Z3498,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5251 u100 100) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z7266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2368 62),Z3884⟩,⟨⟨(R Z491 u66 66),(R (R (R Z5452 u27 27) u100 100) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7732,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u56 Z2671 56),(R Z4308 u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5725 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1895,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4806 u27 27) u112 112)⟩,⟨⟨(R u28 Z972 28),Z6858,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u57 Z2102 57),Z3583,(R (R Z5022 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5036 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,Z6875,Z977,Z977⟩,(R u121 Z2128 121),Z3613⟩,⟨⟨(R u71 Z325 71),(R Z5261 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z7275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u63 Z2407 63),Z3980⟩,⟨⟨Z525,(R Z5469 u27 27),Z525,Z525⟩,⟨(R u62 Z1519 62),Z7815,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u56 Z2679 56),(R (R Z4362 u27 27) u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5733 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1908,Z3018,(R (R Z4842 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5095 u27 27) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,Z6931,Z1008,Z1008⟩,Z2215,Z3713⟩,⟨⟨(R u7 Z343 7),Z5299,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z7436,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2515 57),(R Z4042 u124 124)⟩,⟨⟨(R Z593 u92 92),(R (R Z5504 u27 27) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1695 65),Z7848,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2767 u118 118) u125 125),(R Z4496 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5789 u107 107) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1950,Z3327,(R Z4912 u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z5163 u107 107) u124 124),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1072,Z7056,Z1072,Z1072⟩,(R u44 Z2259 44),Z3787⟩,⟨⟨(R u65 Z422 65),(R Z5355 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7559,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2585,(R Z4156 u107 107)⟩,⟨⟨Z646,(R Z5664 u100 100),Z646,Z646⟩,(R (R Z1761 u66 66) u100 100),(R u63 (R u56 Z2833 56) 63),(R Z4590 u107 107)⟩,⟨⟨Z884,(R Z5819 u112 112),Z884,Z884⟩,(R u7 Z1996 7),Z3427,Z4942⟩⟩,⟨⟨⟨Z289,(R Z5214 u27 27),Z289,Z289⟩,⟨(R (R Z1124 u94 94) u118 118),Z7197,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2345 u110 110) u125 125),Z3868⟩,⟨⟨Z470,(R Z5397 u112 112),Z470,Z470⟩,⟨(R u28 Z1410 28),Z7700,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2646,Z4260⟩,⟨⟨(R Z699 u94 94),(R Z5694 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u44 Z1827 44),(R u57 Z2941 57),(R Z4688 u124 124)⟩,⟨⟨(R Z941 u27 27),Z6681,(R Z941 u27 27),(R Z941 u27 27)⟩,(R u56 Z2044 56),Z3531,(R (R Z5000 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5049 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,Z6883,Z982,Z982⟩,(R u44 Z2149 44),Z3644⟩,⟨⟨(R u71 Z330 71),(R Z5270 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z7284,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3996⟩,⟨⟨Z547,(R (R Z5475 u27 27) u107 107),Z547,Z547⟩,⟨(R u96 Z1584 96),Z7825,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2696,Z4392⟩,⟨⟨Z771,(R Z5745 u124 124),Z771,Z771⟩,Z1921,(R u63 (R u57 Z3030 57) 63),(R Z4868 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5131 u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1018 u92 92),Z6943,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u44 Z2247 44),Z3738⟩,⟨⟨(R u71 Z363 71),(R (R Z5315 u27 27) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z7467,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2538 121),(R Z4076 u100 100)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5549 u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u65 Z1703 65),(R u62 Z2777 62),Z4524⟩,⟨⟨(R u65 Z847 65),(R (R Z5794 u107 107) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1973 u118 118),Z3372,Z4917⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5173 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z7076,Z1076,Z1076⟩,Z2295,Z3806⟩,⟨⟨(R u65 Z431 65),(R (R Z5361 u100 100) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z7586,Z1379,Z1379⟩,(R (R Z2608 u118 118) u122 122),(R Z4182 u124 124)⟩,⟨⟨Z652,(R (R Z5672 u100 100) u107 107),Z652,Z652⟩,Z1788,Z2864,(R Z4600 u107 107)⟩,⟨⟨Z897,(R Z5830 u124 124),Z897,Z897⟩,(R u71 Z2012 71),Z3456,Z4946⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z5220 u27 27) u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u7 Z1132 7),Z7240,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2356 62),Z3876⟩,⟨⟨Z478,Z5404,Z478,Z478⟩,⟨Z1461,Z7713,Z1461,Z1461⟩,Z2661,(R Z4280 u107 107)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5703 u100 100) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u44 Z1835 44),(R (R u57 Z2948 57) u61 61),(R Z4713 u124 124)⟩,⟨⟨Z948,Z6804,Z948,Z948⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3548,(R Z5005 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5066 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z6902,Z989,Z989⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3661⟩,⟨⟨Z334,(R (R Z5278 u107 107) u112 112),Z334,Z334⟩,⟨(R u96 Z1210 96),Z7376,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u44 Z2459 44),Z4012⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z5482 u27 27),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7832,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z4416 u124 124)⟩,⟨⟨(R u96 Z787 96),(R (R Z5759 u107 107) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1925,(R u62 Z3191 62),(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5141 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z6976,Z1032,Z1032⟩,(R u44 Z2251 44),Z3763⟩,⟨⟨(R u71 Z367 71),(R Z5328 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),Z7490,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2547 121),Z4104⟩,⟨⟨Z609,(R (R Z5654 u100 100) u107 107),Z609,Z609⟩,Z1724,(R u62 (R u56 Z2786 56) 62),(R Z4554 u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1977,Z3380,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5181 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1087,Z7121,Z1087,Z1087⟩,Z2310,Z3828⟩,⟨⟨Z450,(R Z5375 u112 112),Z450,Z450⟩,⟨(R Z1388 u92 92),Z7630,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2613,Z4200⟩,⟨⟨Z663,(R (R Z5676 u100 100) u107 107),Z663,Z663⟩,(R (R Z1815 u100 100) u107 107),(R (R Z2876 u120 120) u127 127),Z4630⟩,⟨⟨(R Z911 u66 66),(R (R Z5841 u112 112) u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u71 Z2019 71),Z3471,Z4973⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5247 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z7258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2364 62),Z3880⟩,⟨⟨(R Z487 u66 66),(R (R (R Z5445 u27 27) u100 100) u107 107),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7724,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2666,Z4296⟩,⟨⟨(R u7 Z716 7),(R Z5717 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1873,(R u121 Z2961 121),(R Z4790 u107 107)⟩,⟨⟨Z966,Z6834,Z966,Z966⟩,Z2083,Z3570,(R Z5014 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5081 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z6911,Z1000,Z1000⟩,(R u44 Z2194 44),Z3691⟩,⟨⟨(R u7 Z338 7),(R Z5290 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1222 96),Z7396,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2478 u64 64),Z4028⟩,⟨⟨Z573,(R (R Z5490 u27 27) u112 112),Z573,Z573⟩,⟨(R u1 Z1672 1),Z7841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2741 u61 61),(R Z4484 u100 100)⟩,⟨⟨(R u96 Z801 96),Z5775,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1937,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5150 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z7021,Z1058,Z1058⟩,(R u44 Z2255 44),Z3780⟩,⟨⟨(R u1 Z398 1),(R Z5338 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1299 28),Z7536,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2560,(R Z4141 u100 100)⟩,⟨⟨Z631,(R Z5658 u100 100),Z631,Z631⟩,Z1743,(R u62 Z2792 62),Z4568⟩,⟨⟨Z875,(R (R Z5809 u107 107) u124 124),Z875,Z875⟩,(R u7 Z1987 7),Z3386,(R Z4935 u124 124)⟩⟩,⟨⟨⟨Z268,Z5198,Z268,Z268⟩,⟨Z1103,Z7170,Z1103,Z1103⟩,(R Z2320 u61 61),Z3835⟩,⟨⟨Z457,(R Z5386 u107 107),Z457,Z457⟩,⟨(R Z1392 u92 92),Z7672,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2634,Z4232⟩,⟨⟨Z678,(R (R Z5688 u100 100) u112 112),Z678,Z678⟩,(R u44 Z1820 44),(R (R u56 Z2900 56) u64 64),(R Z4652 u112 112)⟩,⟨⟨(R Z916 u66 66),(R Z5855 u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,Z2024,Z3501,(R (R Z4993 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5253 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z7267,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2370,Z3885⟩,⟨⟨(R Z514 u27 27),(R (R Z5457 u27 27) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u62 Z1507 62),Z7788,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u56 Z2672 56),(R (R Z4324 u27 27) u100 100)⟩,⟨⟨(R u7 Z725 7),Z5727,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1899,(R u62 (R u57 Z2966 57) 62),(R Z4807 u27 27)⟩,⟨⟨Z973,Z6864,Z973,Z973⟩,(R u121 Z2115 121),Z3585,(R (R Z5027 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5038 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z978 28),Z6876,(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2131 u107 107),Z3620⟩,⟨⟨(R u71 Z326 71),Z5262,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z7277,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u63 Z2409 63),Z3984⟩,⟨⟨(R Z541 u107 107),(R (R Z5471 u27 27) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u62 Z1520 62),Z7818,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u56 Z2683 56),(R (R Z4364 u27 27) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5734 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1914,(R u63 (R u57 Z3019 57) 63),(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5098 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1012,Z6934,Z1012,Z1012⟩,(R u44 Z2243 44),Z3718⟩,⟨⟨(R u7 Z344 7),(R Z5301 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z7437,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2516 57),Z4052⟩,⟨⟨(R Z594 u108 108),(R (R Z5523 u100 100) u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1698 65),Z7852,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2769 u118 118) u125 125),(R Z4500 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5790 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1957,Z3335,Z4913⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z5165 u112 112),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1073,Z7062,Z1073,Z1073⟩,(R u44 Z2260 44),Z3801⟩,⟨⟨(R u65 Z424 65),(R (R Z5356 u100 100) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7564,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2586,Z4168⟩,⟨⟨Z647,(R (R Z5665 u100 100) u112 112),Z647,Z647⟩,(R (R Z1762 u66 66) u100 100),(R u63 (R u56 Z2834 56) 63),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z885,(R (R Z5821 u112 112) u124 124),Z885,Z885⟩,(R u7 Z1997 7),Z3430,(R Z4943 u107 107)⟩⟩,⟨⟨⟨Z293,(R (R Z5215 u27 27) u112 112),Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z7227,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2346 u110 110) u125 125),Z3873⟩,⟨⟨Z472,(R Z5398 u112 112),Z472,Z472⟩,⟨(R u28 Z1414 28),Z7705,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2649,(R Z4268 u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5696 u100 100) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u44 Z1829 44),(R u57 Z2945 57),Z4696⟩,⟨⟨(R Z942 u27 27),Z6749,(R Z942 u27 27),(R Z942 u27 27)⟩,(R u56 Z2047 56),Z3534,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5052 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z6889,Z983,Z983⟩,Z2161,Z3645⟩,⟨⟨(R u71 Z331 71),Z5273,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z7286,Z1182,Z1182⟩,(R (R Z2451 u112 112) u127 127),(R Z4002 u100 100)⟩,⟨⟨(R u28 Z552 28),(R (R Z5477 u27 27) u107 107),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1585 96),Z7826,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4396 u112 112)⟩,⟨⟨(R Z779 u32 32),(R Z5748 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1922,(R u121 Z3059 121),(R (R Z4869 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5132 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1021 u92 92),Z6945,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u44 Z2248 44),Z3739⟩,⟨⟨(R u71 Z364 71),(R (R Z5320 u27 27) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),Z7469,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2541 121),Z4084⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z5557 u107 107) u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u65 Z1704 65),(R u62 Z2780 62),(R Z4528 u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R Z5796 u107 107) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1974 u110 110) u118 118),Z3373,(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5174 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z7081,Z1077,Z1077⟩,Z2297,Z3823⟩,⟨⟨Z436,(R Z5366 u112 112),Z436,Z436⟩,⟨Z1381,Z7615,Z1381,Z1381⟩,(R Z2610 u122 122),(R Z4183 u124 124)⟩,⟨⟨Z653,(R (R (R Z5673 u100 100) u107 107) u112 112),Z653,Z653⟩,Z1790,(R (R Z2872 u120 120) u127 127),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z903,(R Z5833 u124 124),Z903,Z903⟩,(R u71 Z2013 71),Z3458,Z4948⟩⟩,⟨⟨⟨Z297,(R Z5223 u100 100),Z297,Z297⟩,⟨(R u7 Z1135 7),Z7241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2358 62),Z3877⟩,⟨⟨Z479,(R Z5406 u124 124),Z479,Z479⟩,⟨(R Z1469 u61 61),Z7715,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2663,Z4284⟩,⟨⟨(R u7 Z707 7),(R Z5710 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u44 Z1836 44),(R u121 Z2955 121),Z4763⟩,⟨⟨Z952,Z6807,Z952,Z952⟩,(R (R Z2079 u100 100) u120 120),Z3564,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5071 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z6906,Z993,Z993⟩,(R (R Z2186 u108 108) u122 122),Z3663⟩,⟨⟨(R u7 Z335 7),(R Z5281 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1213 96),Z7378,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u44 Z2461 44),(R Z4014 u107 107)⟩,⟨⟨(R u44 Z561 44),(R Z5484 u27 27),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1659,Z7834,Z1659,Z1659⟩,Z2719,(R Z4472 u100 100)⟩,⟨⟨(R u96 Z790 96),(R Z5766 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,Z1926,(R u62 Z3193 62),(R (R Z4887 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z6983,Z1046,Z1046⟩,(R u44 Z2252 44),Z3775⟩,⟨⟨(R u71 Z368 71),(R Z5333 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),Z7498,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2548 121),(R Z4116 u124 124)⟩,⟨⟨Z620,(R Z5655 u100 100),Z620,Z620⟩,Z1726,(R u62 (R u56 Z2787 56) 62),(R Z4556 u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5803 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1981 7),Z3382,Z4927⟩⟩,⟨⟨⟨Z247,(R Z5188 u124 124),Z247,Z247⟩,⟨Z1098,Z7157,Z1098,Z1098⟩,(R Z2316 u61 61),Z3829⟩,⟨⟨Z452,(R Z5380 u124 124),Z452,Z452⟩,⟨(R Z1389 u92 92),Z7632,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2620,(R Z4208 u100 100)⟩,⟨⟨Z675,(R (R (R Z5678 u100 100) u107 107) u124 124),Z675,Z675⟩,(R (R Z1816 u100 100) u107 107),(R u56 Z2885 56),Z4634⟩,⟨⟨(R Z913 u66 66),(R Z5843 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u71 Z2021 71),Z3472,Z4975⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5248 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z7264,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 Z2365 62),Z3881⟩,⟨⟨(R Z488 u66 66),(R (R (R Z5447 u27 27) u100 100) u112 112),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7725,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u56 Z2667 56),Z4300⟩,⟨⟨(R u7 Z719 7),(R (R Z5718 u107 107) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1879,(R u121 Z2962 121),(R Z4792 u112 112)⟩,⟨⟨Z970,Z6837,Z970,Z970⟩,(R u57 Z2089 57),Z3581,(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5082,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1002,Z6912,Z1002,Z1002⟩,(R u44 Z2196 44),Z3692⟩,⟨⟨(R u7 Z340 7),(R Z5293 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1225 96),Z7408,(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2507,Z4032⟩,⟨⟨Z574,(R (R (R Z5492 u27 27) u112 112) u124 124),Z574,Z574⟩,⟨(R u65 Z1689 65),Z7842,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2743 u61 61),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R Z806 u112 112),(R Z5777 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,Z1945,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4905⟩⟩,⟨⟨⟨Z162,(R Z5155 u124 124),Z162,Z162⟩,⟨Z1060,Z7028,Z1060,Z1060⟩,(R u44 Z2256 44),Z3783⟩,⟨⟨(R u65 Z415 65),(R Z5352 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1300 28),Z7543,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2570,(R Z4143 u100 100)⟩,⟨⟨Z632,(R Z5659 u100 100),Z632,Z632⟩,Z1746,Z2825,(R Z4581 u124 124)⟩,⟨⟨Z877,(R (R Z5812 u107 107) u124 124),Z877,Z877⟩,(R u7 Z1990 7),Z3422,Z4938⟩⟩,⟨⟨⟨Z269,(R Z5199 u107 107),Z269,Z269⟩,⟨Z1105,Z7171,Z1105,Z1105⟩,Z2336,Z3854⟩,⟨⟨Z459,(R (R Z5388 u107 107) u124 124),Z459,Z459⟩,⟨Z1393,Z7673,Z1393,Z1393⟩,Z2635,Z4236⟩,⟨⟨Z679,(R (R Z5689 u100 100) u112 112),Z679,Z679⟩,Z1822,(R (R u56 Z2904 56) u64 64),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z917,(R Z5858 u124 124),Z917,Z917⟩,Z2030,Z3509,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5254 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z7271,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z3976⟩,⟨⟨Z515,(R Z5460 u27 27),Z515,Z515⟩,⟨(R u62 Z1509 62),Z7798,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u56 Z2673 56),(R (R Z4334 u27 27) u107 107)⟩,⟨⟨(R u71 Z733 71),Z5728,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1902,(R u62 (R u57 Z2970 57) 62),(R Z4809 u27 27)⟩,⟨⟨Z974,Z6866,Z974,Z974⟩,(R u121 Z2117 121),Z3589,(R Z5029 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5040 u112 112) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,Z6877,Z980,Z980⟩,Z2136,Z3632⟩,⟨⟨(R u71 Z327 71),Z5264,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z7278,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 Z2413 63),Z3988⟩,⟨⟨(R Z545 u107 107),(R (R Z5473 u27 27) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,Z7822,Z1553,Z1553⟩,(R u56 Z2684 56),(R Z4376 u100 100)⟩,⟨⟨Z758,(R (R Z5736 u112 112) u124 124),Z758,Z758⟩,Z1919,(R u57 Z3020 57),(R Z4852 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5113 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1015,Z6935,Z1015,Z1015⟩,(R u44 Z2244 44),Z3733⟩,⟨⟨(R u71 Z361 71),(R Z5305 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),Z7463,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2518 57),Z4056⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5525 u100 100) u112 112),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u65 Z1700 65),(R (R Z2770 u118 118) u125 125),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5791 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1963,Z3353,(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5170 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z7067,Z1074,Z1074⟩,(R u44 Z2261 44),Z3803⟩,⟨⟨(R u65 Z428 65),(R Z5358 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7566,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2602,Z4176⟩,⟨⟨Z649,(R Z5668 u100 100),Z649,Z649⟩,Z1773,(R u63 Z2836 63),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨Z891,Z5824,Z891,Z891⟩,(R u71 Z2007 71),Z3443,Z4944⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z5216 u27 27),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7237,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u62 Z2351 62),Z3874⟩,⟨⟨Z473,(R Z5399 u112 112),Z473,Z473⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),Z7707,(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,Z2652,Z4276⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5698 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1831,(R u57 Z2946 57),(R Z4702 u124 124)⟩,⟨⟨(R Z943 u27 27),Z6793,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u56 Z2050 56),Z3545,(R Z5003 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5057,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z6895,Z986,Z986⟩,Z2171,Z3647⟩,⟨⟨(R u71 Z332 71),(R Z5275 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1195 56),Z7295,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z4004 u100 100)⟩,⟨⟨(R u44 Z553 44),(R (R (R Z5479 u27 27) u107 107) u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7830,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R (R Z2714 u120 120) u124 124),Z4408⟩,⟨⟨Z780,(R (R Z5754 u107 107) u112 112),Z780,Z780⟩,Z1923,(R u44 (R u28 Z3081 28) 44),(R (R Z4874 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5133 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1022 u92 92),Z6956,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u44 Z2249 44),Z3742⟩,⟨⟨(R u71 Z365 71),(R Z5321 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z7473,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2542 121),(R Z4086 u107 107)⟩,⟨⟨Z599,(R (R Z5570 u112 112) u124 124),Z599,Z599⟩,Z1712,(R u62 Z2781 62),Z4532⟩,⟨⟨(R u65 Z851 65),(R (R Z5797 u107 107) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1975 u110 110) u118 118),Z3375,Z4921⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5176 u112 112) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1078,Z7104,Z1078,Z1078⟩,Z2299,Z3826⟩,⟨⟨Z440,Z5367,Z440,Z440⟩,⟨Z1384,Z7624,Z1384,Z1384⟩,(R (R Z2611 u118 118) u122 122),(R Z4184 u124 124)⟩,⟨⟨Z654,(R (R Z5674 u100 100) u107 107),Z654,Z654⟩,Z1791,(R (R Z2873 u120 120) u127 127),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨Z905,(R Z5838 u112 112),Z905,Z905⟩,(R u71 Z2016 71),Z3469,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5228 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u7 Z1137 7),Z7243,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2360 62),Z3878⟩,⟨⟨Z482,(R Z5410 u124 124),Z482,Z482⟩,⟨(R Z1472 u61 61),Z7717,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2664,(R Z4288 u112 112)⟩,⟨⟨(R u7 Z710 7),Z5713,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u44 Z1838 44),(R u121 Z2956 121),(R Z4769 u27 27)⟩,⟨⟨Z958,Z6813,Z958,Z958⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3566,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5074,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z6909,Z997,Z997⟩,(R (R Z2187 u110 110) u122 122),Z3675⟩,⟨⟨(R u7 Z336 7),(R (R Z5283 u107 107) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1219 96),Z7382,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2469,Z4020⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R (R Z5486 u27 27) u124 124),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u1 Z1663 1),Z7835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,(R Z4476 u100 100)⟩,⟨⟨Z795,(R Z5770 u112 112),Z795,Z795⟩,Z1928,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4892 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5146 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z6985,Z1054,Z1054⟩,(R u44 Z2253 44),Z3776⟩,⟨⟨(R u71 Z370 71),Z5334,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,Z7499,Z1288,Z1288⟩,(R u121 Z2550 121),Z4124⟩,⟨⟨Z628,(R (R Z5656 u100 100) u112 112),Z628,Z628⟩,Z1729,(R u62 Z2789 62),(R Z4562 u112 112)⟩,⟨⟨Z859,(R (R Z5805 u107 107) u124 124),Z859,Z859⟩,(R u7 Z1984 7),Z3384,(R Z4930 u112 112)⟩⟩,⟨⟨⟨Z263,Z5194,Z263,Z263⟩,⟨Z1101,Z7164,Z1101,Z1101⟩,(R Z2318 u61 61),Z3830⟩,⟨⟨Z453,(R (R Z5383 u107 107) u112 112),Z453,Z453⟩,⟨(R Z1390 u92 92),Z7634,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2623,(R Z4220 u107 107)⟩,⟨⟨Z676,(R (R Z5680 u100 100) u112 112),Z676,Z676⟩,(R Z1817 u107 107),(R u56 Z2888 56),(R Z4642 u124 124)⟩,⟨⟨(R Z914 u66 66),(R (R Z5845 u112 112) u124 124),(R Z914 u66 66),(R Z914 u66 66)⟩,(R u71 Z2022 71),Z3489,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5249 u100 100) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z7265,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2367 62),Z3882⟩,⟨⟨(R Z490 u66 66),(R (R Z5450 u27 27) u100 100),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7730,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2668,(R Z4306 u124 124)⟩,⟨⟨(R u7 Z722 7),(R (R Z5723 u107 107) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1893,(R u121 Z2963 121),(R Z4803 u27 27)⟩,⟨⟨Z971,Z6856,Z971,Z971⟩,(R u57 Z2095 57),Z3582,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5086 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z6916,Z1003,Z1003⟩,(R u44 Z2198 44),Z3696⟩,⟨⟨(R u7 Z341 7),(R Z5294 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1231 u120 120),Z7409,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u57 Z2509 57),Z4033⟩,⟨⟨Z577,(R Z5495 u27 27),Z577,Z577⟩,⟨(R u65 Z1692 65),Z7846,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2744 u61 61),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨Z811,(R Z5781 u124 124),Z811,Z811⟩,Z1948,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4907⟩⟩,⟨⟨⟨Z163,(R (R Z5158 u107 107) u112 112),Z163,Z163⟩,⟨Z1067,Z7029,Z1067,Z1067⟩,(R u44 Z2257 44),Z3784⟩,⟨⟨(R u65 Z418 65),(R Z5353 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),Z7550,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2581,(R Z4144 u100 100)⟩,⟨⟨Z635,(R (R Z5661 u100 100) u124 124),Z635,Z635⟩,Z1755,(R u63 (R u56 Z2827 56) 63),(R Z4583 u124 124)⟩,⟨⟨Z879,(R Z5817 u112 112),Z879,Z879⟩,(R u7 Z1993 7),Z3424,(R Z4940 u100 100)⟩⟩,⟨⟨⟨Z270,(R Z5201 u112 112),Z270,Z270⟩,⟨Z1108,Z7191,Z1108,Z1108⟩,(R (R Z2342 u110 110) u125 125),Z3861⟩,⟨⟨Z467,(R Z5390 u112 112),Z467,Z467⟩,⟨(R u28 Z1408 28),Z7679,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2643,Z4240⟩,⟨⟨Z680,(R (R (R Z5691 u100 100) u112 112) u124 124),Z680,Z680⟩,(R u44 Z1823 44),(R u57 Z2939 57),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R Z938 u27 27),(R Z5864 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,(R u56 Z2038 56),Z3519,(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5256 u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z7272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2402,Z3977⟩,⟨⟨(R Z518 u27 27),(R (R Z5464 u27 27) u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u62 Z1510 62),Z7802,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u56 Z2677 56),(R (R Z4342 u27 27) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z5730 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1903,(R u62 (R u57 Z2971 57) 62),(R (R Z4811 u27 27) u124 124)⟩,⟨⟨(R u28 Z975 28),Z6867,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2119 121),Z3591,Z5032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17043 ok17043)
