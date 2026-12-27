import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892084880637959) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 15705145516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512067) (lf 7674755338759085572108) (lf 13490512067) (lf 13490512067)) (lf 130857655943338)) (node (node (lf 112711552868493) (lf 981884780365135883) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 8043735279319965663286) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 999900282413105174) (lf 7449862223) (lf 7449862223)) (lf 17181687998)) (node (node (lf 29139004465157) (lf 15033171979) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 126457259802696) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 882806693175001126) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 88521223397525) (lf 8265123215508996046876) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 134703463465030) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 909831584239665214) (lf 123710025212065) (lf 123710025212065)) (lf 3490133))) (node (node (node (lf 1204363) (lf 116553870016523) (lf 1204363) (lf 1204363)) (node (lf 29139809902627) (lf 981886979388424244) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333810761) (lf 693635712381304852) (lf 57730333810761) (lf 57730333810761)) (lf 7449944113)) (node (node (lf 647199) (lf 981886979388424203) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 7822284280641524072506) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 7453223280784909303834) (lf 114912858317001) (lf 114912858317001)) (lf 3449251)) (node (node (lf 1252030385236402182) (lf 900805692213231644) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 16711688377) (lf 8486484175180238897236) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 7453277332776530870314) (lf 120410684874907) (lf 120410684874907)) (lf 3424565)) (node (node (lf 8117414155484147122316) (lf 13690634280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 5682263784414951669772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772442787) (lf 999910174259609674) (lf 15772442787) (lf 15772442787)) (lf 3342687))) (node (node (node (lf 1351813) (lf 116559776407636) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 1671220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 7674638249566820237332) (lf 129207314784459) (lf 129207314784459)) (lf 1859795)) (node (node (lf 3288473613) (lf 1116998270033264704) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 1053965470590042170) (lf 4362477615) (lf 4362477615)) (node (lf 6107586627) (lf 7453223284083444187168) (lf 6107586627) (lf 6107586627)) (lf 3326223)) (node (node (lf 12416458901) (lf 1035913683047710748) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844155546) (lf 1053968771272458330) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8265136760400524181660) (lf 7453340386469849055280) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309887)) (node (node (lf 14966595743) (lf 1008916274136809512) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 5682272791614206427148) (lf 14161600707) (lf 14161600707)) (lf 128108608413863) (lf 3252619))) (node (node (node (lf 221195) (lf 13691346996) (lf 221195) (lf 221195)) (node (lf 32438747488291) (lf 8043618185729653817398) (lf 32438747488291) (lf 32438747488291)) (node (lf 121509793800333) (lf 936830092259754004) (lf 121509793800333) (lf 121509793800333)) (lf 140754200461496)) (node (node (lf 1543675923) (lf 1008922871206674439) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 9150566950839874437184) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 8781559994178788212768) (lf 121510330671253) (lf 121510330671253)) (lf 3293467)) (node (node (lf 120409073901723) (lf 9150422815860589019164) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 134700241453078) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070879) (lf 1044942878038360132) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 10805829789) (lf 15435874344) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342661) (lf 828753600296828940) (lf 112713432342661) (lf 112713432342661)) (lf 8121032777) (lf 94568470110236)))) (node (node (node (node (lf 286727) (lf 10469212171) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 15436447846) (lf 6644080675) (lf 6644080675)) (node (lf 15503843527) (lf 8781559983183671934988) (lf 15503843527) (lf 15503843527)) (lf 7449927759)) (node (node (lf 112711552966797) (lf 12214951990) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 9150539923744552026166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 7674755344256643710998) (lf 16040730831) (lf 16040730831)) (lf 2105569)) (node (node (lf 10182981046450943836164) (lf 15436177510) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091763) (lf 128657089200212) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 101166210547750) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 121506572230805) (lf 8486511165991677591580) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 134706147819630) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714698912) (lf 8560181070686570725444) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227993))) (node (node (node (lf 1597587) (lf 11543150603) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 900825483422728244) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012103) (lf 7453205263087864905748) (lf 15638012103) (lf 15638012103)) (lf 663601)) (node (node (lf 1302673) (lf 1035930178205564986) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 7453277323980437848090) (lf 114912724066449) (lf 114912724066449)) (lf 3383707)) (node (node (lf 12282224791) (lf 10469310492) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 9150593983432754987092) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 7453367404769078444074) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359031)) (node (node (lf 2214846487) (lf 426024) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 6272559594774731063308) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616103) (lf 1071971067906162768) (lf 61029942616103) (lf 61029942616103)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 123156846174304) (lf 13221601413) (lf 13221601413)) (node (lf 100067236438178) (lf 1035944469373550644) (lf 100067236438178) (lf 100067236438178)) (node (lf 8634004080183119200394) (lf 101165002588180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2040053)) (node (node (lf 5436219409) (lf 981894679258415176) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 7822320312737077985344) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 7453250305681208459296) (lf 14295916739) (lf 14295916739)) (lf 3277077)) (node (node (lf 1269787) (lf 918834390011133980) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 136354475212896) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393756454942) (lf 891809489148756016) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440961)) (node (node (lf 12819095703) (lf 1671208) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 6272586616372495335436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143297191) (lf 3449251))) (node (node (node (lf 1269899) (lf 425995) (lf 1269899) (lf 1269899)) (node (lf 10994520702000933650442) (lf 8265006136212335362102) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990904631520952460) (lf 8781695095570539806740) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105565)) (node (node (lf 10403094675) (lf 14227767307) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 126456722931776) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 828759099465662500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925)) (node (node (lf 8043618172539944263818) (lf 8486367050803601473564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 1103489671583268896) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 936859785516154954) (lf 1826975) (lf 1826975)) (lf 3342663)) (node (node (lf 15100813471) (lf 1409076) (lf 15100813471) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 828759097855049740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835915977) (lf 819740897712504843)))) (node (node (node (node (lf 286739) (lf 128653330571292) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 864791188308672564) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 7674521155976508391444) (lf 48933166964805) (lf 48933166964805)) (lf 131407411994831)) (node (node (lf 7527046286980976582794) (lf 1116992772475125814) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1053962171786674230) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 936831191771381782) (lf 14966972615) (lf 14966972615)) (lf 17248821441)) (node (node (lf 14295474325) (lf 16644137080) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 15034056800) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 7453340380972290916390) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260715)) (node (node (lf 103914654638221) (lf 136349911810076) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389089) (lf 134703462678598) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214430625952) (lf 1044942872669519940) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 102266124582923) (lf 1409392645) (lf 1409392645)) (node (lf 11544076420) (lf 12885426228) (lf 11544076420) (lf 11544076420)) (node (lf 1044949476249747652) (lf 7674584206371291693076) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 974899)) (node (node (lf 1433739) (lf 900825483422728199) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 8265096210403906191418) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 101165405241370) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260685)) (node (node (lf 12282224791) (lf 837755296490618908) (lf 12282224791) (lf 12282224791)) (node (lf 1414162721943142426) (lf 1117021364676395092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 8560199070791429079082) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 4228112411) (lf 12214255656) (lf 4228112411) (lf 4228112411)) (node (lf 6644342851) (lf 7231790286609372577804) (lf 6644342851) (lf 6644342851)) (lf 108203214782563847118798918) (lf 3539303))) (node (node (node (lf 188423) (lf 136350985551883) (lf 188423) (lf 188423)) (node (lf 1035927981531652258) (lf 1117012562409111604) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082885) (lf 855765298966937620) (lf 114912724082885) (lf 114912724082885)) (lf 7986798647)) (node (node (lf 14026940557) (lf 13422911560) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 1008918479602712640) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 909828290536620064) (lf 1728659) (lf 1728659)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 1053942378832248860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 1103472078054785036) (lf 12684992669) (lf 12684992669)) (node (lf 15101321435) (lf 8781560002974881234992) (lf 15101321435) (lf 15101321435)) (lf 3547567)) (node (node (lf 35736342749213) (lf 14227767336) (lf 35736342749213) (lf 35736342749213)) (node (lf 1459205866317692932) (lf 7453178237092054122508) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 9887580933094851559428) (lf 136348770959412) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129204227498147) (lf 8043681236124437119030) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 7453205264187376533526) (lf 5436465223) (lf 5436465223)) (lf 1810621)) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 981896882375311432) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966907031) (lf 101166076330020) (lf 14966907031) (lf 14966907031)) (lf 3211553)) (node (node (lf 18143888236565) (lf 109961632350236) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 134701180977188) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 1071967774337515594) (lf 53332689952801) (lf 53332689952801)) (lf 3342667)) (node (node (lf 15100813469) (lf 12483657786) (lf 15100813469) (lf 15100813469)) (node (lf 954875284611965060) (lf 909828289194442764) (lf 954875284611965060) (lf 954875284611965060)) (lf 136355080093896) (lf 864776894657298443)))) (node (node (node (node (lf 1138821) (lf 11543863336) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 864793387331960884) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 6493947549655459119124) (lf 57730333745223) (lf 57730333745223)) (lf 16040911055)) (node (node (lf 385041) (lf 112162668757003) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 9150593966940080570422) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 828750302701420570) (lf 5436465225) (lf 5436465225)) (lf 3227907)) (node (node (lf 1237015) (lf 94568469299228) (lf 1237015) (lf 1237015)) (node (lf 855785096552431766) (lf 1917132) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610379350171) (lf 909818390100131878) (lf 122610379350171) (lf 122610379350171)) (lf 3178801)) (node (node (lf 6936696433977169445004) (lf 1409064) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 134705744511064) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 936857580050448454) (lf 15772475619) (lf 15772475619)) (lf 3162463))) (node (node (node (lf 4630683653) (lf 109962706092043) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 1008916274136809524) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 7453250299084138692628) (lf 120410416455883) (lf 120410416455883)) (lf 1666396739890462770)) (node (node (lf 1695919) (lf 981890281211904064) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8265123232001670463546) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 855768597501820954) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211535)) (node (node (lf 1319063) (lf 954848888547082268) (lf 1319063) (lf 1319063)) (node (lf 105015911211163) (lf 9150593986731289870426) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 909828291610361904) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 6375858207) (lf 12482723880) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 666609716570521612) (lf 13624713411) (lf 13624713411)) (lf 128108608643271) (lf 3482023))) (node (node (node (lf 1646737) (lf 102258474123275) (lf 1646737) (lf 1646737)) (node (lf 57727649128485) (lf 1916980) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 7674755343157132083220) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161176)) (node (node (lf 11879587985) (lf 136353133035531) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7453376406470775062560) (lf 48933972254741) (lf 48933972254741)) (lf 3162395)) (node (node (lf 120407194837147) (lf 7822257242551085383708) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244511) (lf 134702523645972) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321423) (lf 909831590682116158) (lf 15101321423) (lf 15101321423)) (lf 3260741)) (node (node (lf 10625612834976808796176) (lf 14630469672) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112713432342723) (lf 7010483400919983849484) (lf 112713432342723) (lf 112713432342723)) (lf 7047274569) (lf 85771235328007))) (node (node (node (lf 1206980094170578948) (lf 112162400288779) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6862972516324592599178) (lf 9150485880549023481910) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 7453250300183650320406) (lf 6375989323) (lf 6375989323)) (lf 17248805055)) (node (node (lf 7748434236364146507923) (lf 1035947770391609434) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 8265096218100487585864) (lf 169328347742228) (lf 169328347742228)) (node (lf 14899789974) (lf 828759099599880230) (lf 14899789974) (lf 14899789974)) (lf 3178789)) (node (node (lf 1279039888305635348) (lf 8043735265026314502172) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325087) (lf 134702523875376) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457250336) (lf 1071984267011932264) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260753)) (node (node (lf 12953329809) (lf 13423181896) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 7453340366678639755276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411765419) (lf 954848888546885643))))) (node (node (node (node (node (lf 155653) (lf 1008892084880637963) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 14228488276) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 909804096448970764) (lf 13893181639) (lf 13893181639)) (lf 129207784521898)) (node (node (lf 95118293049477) (lf 981884783653765174) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8265096208204882935862) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1044936278686892054) (lf 14027448523) (lf 14027448523)) (lf 140753462083774)) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 15705112648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 891813892429758502) (lf 66526963769417) (lf 66526963769417)) (lf 3260711)) (node (node (lf 88521223397517) (lf 119857237147676) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 134704134553680) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 8781560010671462629438) (lf 141302345490641) (lf 141302345490641)) (lf 3539285))) (node (node (node (lf 1335435) (lf 327691) (lf 1335435) (lf 1335435)) (node (lf 29139809902597) (lf 1008908577555300404) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147973) (lf 6272613642368306118676) (lf 128106595147973) (lf 128106595147973)) (lf 7449747505)) (node (node (lf 647215) (lf 981886982677020730) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 8265006138411358617658) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 828753601236353050) (lf 123709085573325) (lf 123709085573325)) (lf 3482023)) (node (node (lf 10256632915856606773254) (lf 954848888546983964) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 9150566961834990714964) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 909828291207708714) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473717)) (node (node (lf 8117414157133615890572) (lf 116553870114856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 5903624713299868942348) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1053968771877191842) (lf 1044946171204403274) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3408225))) (node (node (node (lf 1613957) (lf 119858310889483) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 981901273039798324) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314800843) (lf 8560081965106489327636) (lf 129207314800843) (lf 129207314800843)) (lf 1859763)) (node (node (lf 5435957261) (lf 112163608395783) (lf 5435957261) (lf 5435957261)) (node (lf 35737416572945) (lf 9150593969139103825978) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107586579) (lf 828753601639006240) (lf 6107586579) (lf 6107586579)) (lf 3178773)) (node (node (lf 1515669) (lf 6863008536317934354460) (lf 1515669) (lf 1515669)) (node (lf 846779546229620890) (lf 9150621008329054142554) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 7453367408067613327408) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 10671579287) (lf 13422362664) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 5903633720499123699724) (lf 15235342531) (lf 15235342531)) (lf 131407143526599) (lf 3375481))) (node (node (node (lf 352267) (lf 116553870114827) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 102266795671606) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 8191291198819703324692) (lf 990906280989769924) (lf 990906280989769924)) (lf 136905574121656)) (node (node (lf 1812111379) (lf 1008922871206674443) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 123158187999296) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269653364932) (lf 828753601907441700) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326235)) (node (node (lf 120409073868947) (lf 7822284264148849655836) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 1103509462121775126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070927) (lf 909835988728627270) (lf 14967070927) (lf 14967070927)) (lf 3227975)) (node (node (lf 106113677910173) (lf 1916968) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853765) (lf 7453232280287582666764) (lf 117111478853765) (lf 117111478853765)) (lf 8121032745) (lf 85765396856839)))) (node (node (node (node (lf 155659) (lf 10470121500) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1917100) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278210) (lf 5682272796012252938260) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7449927727)) (node (node (lf 6346382602072256233604) (lf 128655074705415) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580123788) (lf 8265123229802647207990) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 8191264178321450680342) (lf 13893198023) (lf 13893198023)) (lf 2105537)) (node (node (lf 10537312403) (lf 1916939) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 14631403610) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 999900283486847014) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 103914386186381) (lf 9150593952646429409308) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 134702925807678) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564941984) (lf 8560199085085080240196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277145))) (node (node (node (lf 1597603) (lf 11543863348) (lf 1597603) (lf 1597603)) (node (lf 11544076450) (lf 112163071459380) (lf 11544076450) (lf 11544076450)) (node (lf 14027399365) (lf 7674566191972782178324) (lf 14027399365) (lf 14027399365)) (lf 7047094321)) (node (node (lf 1433745) (lf 128655343173643) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 13691732026) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 792718202718519322) (lf 123709085556881) (lf 123709085556881)) (lf 3178765)) (node (node (lf 1302679) (lf 1116978477548240924) (lf 1302679) (lf 1302679)) (node (lf 1414164371814629418) (lf 126458065109076) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999919527894007962) (lf 7674755355251759988778) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408183)) (node (node (lf 4228128799) (lf 136347495333928) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 6493920523659648335884) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1071984262045827160) (lf 57731273252903) (lf 57731273252903)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 1409031) (lf 11074183301) (lf 11074183301)) (node (lf 126455515504802) (lf 1117009263874179124) (lf 126455515504802) (lf 126455515504802)) (node (lf 8634058124478226456714) (lf 1044936278552674324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2007253)) (node (node (lf 1187981) (lf 1008916274136809479) (lf 1187981) (lf 1187981)) (node (lf 106114751766673) (lf 8265042170506912530496) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 7453277327278972731424) (lf 14295916691) (lf 14295916691)) (lf 3326229)) (node (node (lf 50029725442067) (lf 8043600157037493141532) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107357) (lf 136354877866086) (lf 12685107357) (lf 12685107357)) (node (lf 12913153249393756454942) (lf 7674755358550294872112) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473729)) (node (node (lf 14966579351) (lf 136353133035560) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 6493947545257412608012) (lf 1613893) (lf 1613893)) (lf 1071984270166999238) (lf 3473785))) (node (node (node (lf 1400971) (lf 1138740) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 105565330604086) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989720716) (lf 5903651740395191353366) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105533)) (node (node (lf 12013707411) (lf 128657088217099) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 15705047104) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653250196) (lf 792723700276658212) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 9150449837458353291292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 134700912541728) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 111063023157322) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 123708011454623) (lf 112162401255478) (lf 123708011454623) (lf 123708011454623)) (node (lf 918844288368394372) (lf 7453277316283856453644) (lf 918844288368394372) (lf 918844288368394372)) (lf 136355080093896) (lf 819740903416971292)))) (node (node (node (node (lf 548883) (lf 1116978477548142603) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 954863182198259764) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 6051225691885624573972) (lf 57729259987013) (lf 57729259987013)) (lf 131407411994799)) (node (node (lf 139275) (lf 864793387331960843) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 9150566945342316298294) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1044917583902081046) (lf 16040714439) (lf 16040714439)) (lf 3162371)) (node (node (lf 14295408773) (lf 1117019160754192486) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 128657894506592) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 7453367402570055188518) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309867)) (node (node (lf 121506840682637) (lf 109962706092072) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691323553) (lf 134704133767248) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 909835982286176326) (lf 1859683) (lf 1859683)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 102266125246522) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1116998268757737524) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 828753600833699860) (lf 1663051) (lf 1663051)) (lf 811091)) (node (node (lf 1695883) (lf 112163072073792) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 999900282681540634) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293453)) (node (node (lf 10805764245) (lf 864776894657495068) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853149) (lf 8781559999676346351658) (lf 14832853149) (lf 14832853149)) (lf 3391803)) (node (node (lf 6375596059) (lf 954865381221548072) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 7305577262904345001996) (lf 5033746499) (lf 5033746499)) (lf 108203214782563847118798886) (lf 3285391))) (node (node (node (lf 319495) (lf 136350985707640) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 15033172020) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301387) (lf 7674728321559367811092) (lf 121510062301387) (lf 121510062301387)) (lf 2039929)) (node (node (lf 1319057) (lf 119860458373131) (lf 1319057) (lf 1319057)) (node (lf 864788446912544912) (lf 13691781184) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 1044936279357980704) (lf 14698569923) (lf 14698569923)) (lf 3277079)) (node (node (lf 85232590957988797898440714) (lf 7084387479601361141788) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 1103509461450686476) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 936845485422542896) (lf 15101321435) (lf 15101321435)) (lf 3178821)) (node (node (lf 53330676293663) (lf 1035944469373550632) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953868501719538221060) (lf 693631314334793740) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 9887580933094851559428) (lf 837769590141796363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 8265042165009354391606) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 7453223278585886048278) (lf 6376005711) (lf 6376005711)) (lf 140753864720572)) (node (node (lf 14161207443) (lf 1008926172627337306) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 13691846728) (lf 169328347856932) (lf 169328347856932)) (node (lf 14899888326) (lf 1044936279626416164) (lf 14899888326) (lf 14899888326)) (lf 3244321)) (node (node (lf 18143888236557) (lf 9150485866255372320796) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 134702523793446) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 1044949475108126800) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 106113677893777) (lf 12886310976) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 936849886958714892) (lf 1630279) (lf 1630279)) (lf 16644907208) (lf 864776899690758172)))) (node (node (node (node (lf 1204357) (lf 100059182333963) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 900822184887795764) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 828747003763834900) (lf 48933703852101) (lf 48933703852101)) (lf 16040911023)) (node (node (lf 647185) (lf 112162669420602) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 7010483408616565243930) (lf 6510223439) (lf 6510223439)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 85765396955164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855784546461073558) (lf 16644669560) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066955) (lf 8191264187117543702566) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 8117288054694580748428) (lf 126455380754472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115288670369) (lf 134706147213400) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 8560226107782356140102) (lf 15504007363) (lf 15504007363)) (lf 3211615))) (node (node (node (lf 4630814725) (lf 13691617291) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 13422362676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 7674611227969055965204) (lf 129206509478091) (lf 129206509478091)) (lf 2007267)) (node (node (lf 927837191354318986) (lf 1008911878976176192) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 7453376403172240179226) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 12416458903) (lf 981870486713958428) (lf 12416458903) (lf 12416458903)) (node (lf 102816351084699) (lf 126458467762266) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 936849889374634032) (lf 14832804045) (lf 14832804045)) (lf 3211583)) (node (node (lf 10805829787) (lf 1008911876090232872) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8191020978444014092300) (lf 14161584323) (lf 14161584323)) (lf 128108608643239) (lf 3359091))) (node (node (node (lf 13422952580) (lf 102263909990452) (lf 13422952580) (lf 13422952580)) (node (lf 10920940892388331929636) (lf 16643981364) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121509793849485) (lf 8191264177221939052564) (lf 121509793849485) (lf 121509793849485)) (lf 206716307046488)) (node (node (lf 14027071633) (lf 136353133191288) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 9150539929242110165056) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 7674755349754201849888) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195163)) (node (node (lf 102814874558611) (lf 8043618171436002656284) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211759) (lf 134700107235348) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 104465953390654) (lf 15101321375) (lf 15101321375)) (lf 3293509)) (node (node (lf 10625756950164884652048) (lf 1117012562409111592) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853827) (lf 7453205258689818394636) (lf 117111478853827) (lf 117111478853827)) (lf 7047274537) (lf 85764591550475))) (node (node (node (lf 95117487743109) (lf 112162400985142) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 13691699254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 7453277321781414592534) (lf 7449731147) (lf 7449731147)) (lf 16040845503)) (node (node (lf 1220629) (lf 128657491320922) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 122059885166742) (lf 7453277330577507614758) (lf 122059885166742) (lf 122059885166742)) (lf 3195173)) (node (node (lf 1279039888305635340) (lf 8265096193911231774748) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292335) (lf 134701986283568) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738332016672) (lf 7453367415764194721854) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342673)) (node (node (lf 15100813457) (lf 116561924161620) (lf 15100813457) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 855760900920426508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 129207851638955) (lf 954848892238331932))))) (node (node (node (node (node (lf 548869) (lf 1008892087766876188) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 14631141466) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 8191264172823892541452) (lf 15503794375) (lf 15503794375)) (lf 1071985919098699946)) (node (node (lf 112710479093893) (lf 1008906381418037302) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511117) (lf 116560447045686) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 7453340372176197894166) (lf 14027448519) (lf 14027448519)) (lf 15973728446)) (node (node (lf 46732801122309) (lf 1117015862219309152) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 136352864600136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346960968) (lf 909828290939273254) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3309863)) (node (node (lf 86322065875085) (lf 8486484144393913319452) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 16443179096) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 7674737355146901635140) (lf 123710025113761) (lf 123710025113761)) (lf 3178841))) (node (node (node (lf 1597579) (lf 1138728) (lf 1597579) (lf 1597579)) (node (lf 10773132748219717271556) (lf 12482723892) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 828750302298767380) (lf 13490512069) (lf 13490512069)) (lf 860241)) (node (node (lf 81605370723245044590002182) (lf 1008908580441292858) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 7453232287984164061210) (lf 123709085573321) (lf 123709085573321)) (lf 3514795)) (node (node (lf 12282159251) (lf 981870486713860124) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 101166478983210) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506485)) (node (node (lf 1302559) (lf 119852807651368) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 6051198665889813790732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 1071967769371279434) (lf 1892455) (lf 1892455)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 119858311290970) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1008922871206674484) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 855785094202769428) (lf 129207314768067) (lf 129207314768067)) (lf 1728691)) (node (node (lf 3288604689) (lf 954873077803057159) (lf 3288604689) (lf 3288604689)) (node (lf 4362477609) (lf 15704997946) (lf 4362477609) (lf 4362477609)) (node (lf 1745107) (lf 7453232291282698944544) (lf 1745107) (lf 1745107)) (lf 3195157)) (node (node (lf 1515681) (lf 7084369465202851627036) (lf 1515681) (lf 1515681)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034767) (lf 882802289893998640) (lf 53332690034767) (lf 53332690034767)) (lf 3375425)) (node (node (lf 12819095707) (lf 1035937872303685672) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 7453160222693544607756) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 3408249))) (node (node (node (lf 614411) (lf 119852807651339) (lf 614411) (lf 614411)) (node (lf 1342097980609806346) (lf 1053944579600367670) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 936861435992506508) (lf 8560226080294565445652) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153058410180968632)) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8486511185782886891584) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 7453232293481722200100) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3375389)) (node (node (lf 6862900449933387776138) (lf 8265006121918684200988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 1103472079396962336) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070879) (lf 1044943977549987910) (lf 14967070879) (lf 14967070879)) (lf 3260743)) (node (node (lf 123705863954589) (lf 16643981352) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 7453250294686092181516) (lf 117111747289221) (lf 117111747289221)) (lf 7047028777) (lf 85765396856843)))) (node (node (node (node (lf 286731) (lf 1035913685531148316) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 16644407416) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 5903633724897170210836) (lf 1646665) (lf 1646665)) (lf 1648378493358686254)) (node (node (lf 7526974222789667537028) (lf 128655074705419) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846771849111306380) (lf 119858981978166) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 8560199059796312801302) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 14295408787) (lf 1917067) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1035947774753685594) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 1044936279760633894) (lf 50033349713947) (lf 50033349713947)) (lf 3195179)) (node (node (lf 121506572230797) (lf 126454307012636) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421857) (lf 134703328460868) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 936856480538820676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342681))) (node (node (node (lf 873787397950750852) (lf 100067101294603) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11074289796) (lf 954868679756480564) (lf 11074289796) (lf 11074289796)) (node (lf 15638012101) (lf 720657310145576980) (lf 15638012101) (lf 15638012101)) (lf 1657385142991847472)) (node (node (lf 1695889) (lf 1116994970222805003) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 128656552181818) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 855785094605422618) (lf 123709085524113) (lf 123709085524113)) (lf 3195149)) (node (node (lf 1499287) (lf 11544002588) (lf 1499287) (lf 1499287)) (node (lf 1414164371814629402) (lf 15705210964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 909820589123387434) (lf 15101305051) (lf 15101305051)) (lf 3424567)) (node (node (lf 6375612447) (lf 954863182198259752) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 828743704692031500) (lf 4765294659) (lf 4765294659)) (lf 65428391780423) (lf 3424615))) (node (node (node (lf 13221666949) (lf 1409035) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375714) (lf 1008926169741606964) (lf 126456052375714) (lf 126456052375714)) (node (lf 8634058123378647646346) (lf 7453340371076686266388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147495)) (node (node (lf 10805715085) (lf 13422362631) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 109964048269376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 792721501253402656) (lf 1794259) (lf 1794259)) (lf 3162391)) (node (node (lf 50031738724379) (lf 8264961085922410414108) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 16644915320) (lf 12953559213) (lf 12953559213)) (node (lf 1576312652513787934) (lf 909823887658270768) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3506497)) (node (node (lf 14966841503) (lf 981901273039798312) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 828747003226963980) (lf 46734143692867) (lf 46734143692867)) (lf 1071984270166999206) (lf 3506553))) (node (node (node (lf 1663115) (lf 15704612916) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 1053947878135300150) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 828747003898052630) (lf 1695823) (lf 1695823)) (lf 2007261)) (node (node (lf 14161191059) (lf 1117009263874179079) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 136352327729216) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 8560081973902582349860) (lf 14967005383) (lf 14967005383)) (lf 3522845)) (node (node (lf 8043618172539877081226) (lf 7822320292945868685340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575607) (lf 1103509462792863776) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 999910180299456586) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)) (node (node (lf 10805813393) (lf 12215222326) (lf 10805813393) (lf 10805813393)) (node (lf 954873085387358340) (lf 8560081960708442816524) (lf 954873085387358340) (lf 954873085387358340)) (lf 16644907238) (lf 837755296490422283)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1008906378532012084) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 6125012668180596998164) (lf 48933703852103) (lf 48933703852103)) (lf 16040943823)) (node (node (lf 139271) (lf 864793392365174842) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 6125039693076896153626) (lf 16040845519) (lf 16040845519)) (lf 3187075)) (node (node (lf 117108525670533) (lf 136355146301451) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552530070) (lf 1117015866581385312) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1558295504352788506) (lf 7453376409769309945894) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326251)) (node (node (lf 103914386137229) (lf 119858310889512) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744801) (lf 1103509466014089296) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 8560199086184591867974) (lf 6913024067) (lf 6913024067)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 105564659515403) (lf 4630618117) (lf 4630618117)) (node (lf 25841275035683) (lf 954873077803057204) (lf 25841275035683) (lf 25841275035683)) (node (lf 1486230763019452426) (lf 7453232284685629177876) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 811059)) (node (node (lf 1433759) (lf 954868679756480523) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 8486457139288823463994) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1044936278955327514) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326221)) (node (node (lf 1237141) (lf 900805692213329948) (lf 1237141) (lf 1237141)) (node (lf 105015911276715) (lf 8486511200076538052698) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 882806693846089776) (lf 15101305045) (lf 15101305045)) (lf 3440955)) (node (node (lf 4228112407) (lf 981886979388424232) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 7453151215494289850380) (lf 5570617411) (lf 5570617411)) (lf 108203214782563847118569510) (lf 3309935))) (node (node (node (lf 581639) (lf 100059182432267) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 1117015860944044084) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 7453376399873705295892) (lf 114912724082829) (lf 114912724082829)) (lf 1693419988264484952)) (node (node (lf 1450129) (lf 1671307) (lf 1450129) (lf 1450129)) (node (lf 105564995960976) (lf 128656552230976) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 7453340377673756033056) (lf 14698569875) (lf 14698569875)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 7379535384781250838556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 1103472078591655956) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 1044931877553242160) (lf 1843423) (lf 1843423)) (lf 3195205)) (node (node (lf 53330676293661) (lf 1117009263874179112) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459212463387459588) (lf 6272613637970259607564) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1908841) (lf 3416479))) (node (node (node (lf 1206973497100812292) (lf 837769595577647158) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129205167055019) (lf 109963377180726) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 828753600967917590) (lf 7449747535) (lf 7449747535)) (lf 17248936159)) (node (node (lf 12013756563) (lf 14630469643) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1117004871196672072) (lf 169328347856916) (lf 169328347856916)) (node (lf 14899888278) (lf 828755801064947750) (lf 14899888278) (lf 14899888278)) (lf 3277089)) (node (node (lf 15944730714125) (lf 13691486236) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 134701315194918) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315920) (lf 127555697705048) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211601)) (node (node (lf 123705863938193) (lf 1116998272247857216) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630151028807) (lf 101164465717260) (lf 56630151028807) (lf 56630151028807)) (lf 131407411962059) (lf 900805696709787676)))) (node (node (node (node (lf 1335429) (lf 102258474024971) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 112162668757044) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 7010456383720266088468) (lf 57729796874309) (lf 57729796874309)) (lf 1076488969238724782)) (node (node (lf 385035) (lf 954865381221548043) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 15704965174) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 7453205266386399789082) (lf 6510223433) (lf 6510223433)) (lf 3260675)) (node (node (lf 1252017190627065862) (lf 819740897712603164) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526455) (lf 8265123246295321624660) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 8781559997477323096102) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 8117414157133615939732) (lf 100059182432296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197695665) (lf 1103512766159634536) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 1044943972181147718) (lf 15504007331) (lf 15504007331)) (lf 3277151))) (node (node (node (lf 1155205) (lf 13691617419) (lf 1155205) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 1117002666804314164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 765693306419363860) (lf 120410282221763) (lf 120410282221763)) (lf 2007251)) (node (node (lf 1187857) (lf 12885426187) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 9150566947541339553850) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7674755346455666966554) (lf 6107603027) (lf 6107603027)) (lf 3260687)) (node (node (lf 1515671) (lf 1008892084880834588) (lf 1515671) (lf 1515671)) (node (lf 855787295844221098) (lf 15705260122) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832803997) (lf 101166881636400) (lf 14832803997) (lf 14832803997)) (lf 3244351)) (node (node (lf 10805829783) (lf 12885426216) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 8559955859918876213260) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3391859))) (node (node (node (lf 1138699) (lf 105557411659787) (lf 1138699) (lf 1138699)) (node (lf 1333122667527872550) (lf 7084387493895012302902) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 114912724033677) (lf 8560199058696801173524) (lf 114912724033677) (lf 114912724033677)) (lf 141303956185273)) (node (node (lf 14027202705) (lf 981901273039798283) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 8265123235300205346880) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 8191264183819008819232) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244315)) (node (node (lf 120407060603027) (lf 102265050841116) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1103509461987557396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 1044939579503476798) (lf 14967070927) (lf 14967070927)) (lf 3342661)) (node (node (lf 10625756967207516225564) (lf 15033172008) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 117111747289283) (lf 720652912099065868) (lf 117111747289283) (lf 117111747289283)) (lf 66527500755017) (lf 85771235426332))) (node (node (node (lf 95118293082253) (lf 954863182198259719) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 128656552149046) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 8560081966206000955414) (lf 6375989319) (lf 6375989319)) (lf 17181819102)) (node (node (lf 29139004465171) (lf 1117012562409111563) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 119860189937736) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 792724799788285990) (lf 53332287332425) (lf 53332287332425)) (lf 3227941)) (node (node (lf 1279038238836817932) (lf 116558702215196) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 134702926594110) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401054597152) (lf 7453376422963449479230) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391829)) (node (node (lf 15101075617) (lf 123158993928288) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106405347334) (lf 7453367388276404027404) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 130857656139978) (lf 981870486713761803))))) (node (node (node (node (node (lf 155655) (lf 10469212167) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 15033794656) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 8560199054298754662412) (lf 15503777987) (lf 15503777987)) (lf 1957999)) (node (node (lf 112711552835717) (lf 12214255627) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580123812) (lf 1053958873251741750) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 891795195497594902) (lf 14966989007) (lf 14966989007)) (lf 2105593)) (node (node (lf 10182836931262867980292) (lf 15435874315) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512780695877238806) (lf 14228750420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248956297288) (lf 936849888703545382) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3326247)) (node (node (lf 103914386186389) (lf 123155772080156) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 134705745166440) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 891820484265033796) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211609))) (node (node (node (lf 1335443) (lf 136348770959400) (lf 1335443) (lf 1335443)) (node (lf 1315073083908046852) (lf 1116994970222805044) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14027399367) (lf 7010483405318030360596) (lf 14027399367) (lf 14027399367)) (lf 860209)) (node (node (lf 1187979) (lf 12482723851) (lf 1187979) (lf 1187979)) (node (lf 91277957943850287122169894) (lf 9150449853951027707962) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556937) (lf 7453250302382673575962) (lf 123709085556937) (lf 123709085556937)) (lf 3547567)) (node (node (lf 1237139) (lf 1008892084880736284) (lf 1237139) (lf 1237139)) (node (lf 34638576050203) (lf 8486511196778003169364) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 7453340383171314171946) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522869)) (node (node (lf 2214846491) (lf 123151745187880) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 6124985642184786214924) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616135) (lf 1044949469739286608) (lf 61029942616135) (lf 61029942616135)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 123156845821963) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 14227767348) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 909828289731313684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 134155586912434)) (node (node (lf 5436088337) (lf 954873077803057163) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 136351925076026) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698586323) (lf 747685504979615776) (lf 14698586323) (lf 14698586323)) (lf 3227925)) (node (node (lf 101165808402580) (lf 7379517370382741323804) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953559227) (lf 15705309280) (lf 12953559227) (lf 12953559227)) (node (lf 1576312652513886286) (lf 7453376415266868084784) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3408193)) (node (node (lf 14966579355) (lf 1117002666804314152) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 6125012663782550487052) (lf 15235375299) (lf 15235375299)) (lf 127008828350631) (lf 3424633))) (node (node (node (lf 1155211) (lf 123154631229492) (lf 1155211) (lf 1155211)) (node (lf 1342104577880973322) (lf 9150422830154240180278) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 990906280989769868) (lf 8781587009179482718228) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105589)) (node (node (lf 10134659219) (lf 14227767303) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9150593972437638709312) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 7453250307880231714852) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391773)) (node (node (lf 8043492070650799079562) (lf 105563585773596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 134702523744288) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827023) (lf 1071965575314260038) (lf 1827023) (lf 1827023)) (lf 3293511)) (node (node (lf 12953329823) (lf 13691617332) (lf 12953329823) (lf 12953329823)) (node (lf 954875284611965122) (lf 765688908372852748) (lf 954875284611965122) (lf 954875284611965122)) (lf 66527500509225) (lf 85771235524636)))) (node (node (node (node (lf 548875) (lf 128653329661963) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 837769590141796404) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 7453160227091591118868) (lf 44535120453701) (lf 44535120453701)) (lf 16040943847)) (node (node (lf 7527046280383705464964) (lf 128655075401782) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 8486484158687564480566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 8781559988681230073878) (lf 16040714443) (lf 16040714443)) (lf 17249018049)) (node (node (lf 10537312389) (lf 16643981323) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091735) (lf 128657491853402) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 1071957877524906022) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331)) (node (node (lf 88521223348365) (lf 15704752156) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 1103509465208782916) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564843680) (lf 8560226106682844512324) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359067))) (node (node (node (lf 1089541) (lf 100067101990966) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 981890277923356724) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638077641) (lf 7453223277486374420500) (lf 15638077641) (lf 15638077641)) (lf 974931)) (node (node (lf 1302667) (lf 1116994971498381370) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 8043735281518988918842) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 909828290133966874) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244301)) (node (node (lf 12282159251) (lf 819740897712701468) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814563866) (lf 136353669906516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 8191264189316566958122) (lf 14832853205) (lf 14832853205)) (lf 3522871)) (node (node (lf 2080595991) (lf 981884780365135912) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 7010429357724455305228) (lf 5033730115) (lf 5033730115)) (lf 61029808136231) (lf 3457383))) (node (node (node (lf 13221798021) (lf 15704883339) (lf 13221798021) (lf 13221798021)) (node (lf 126456052433063) (lf 14630469684) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634058124478159274122) (lf 7674701299961603538964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147447)) (node (node (lf 11879456909) (lf 13422362635) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 9150485886046581620800) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 855785095008075808) (lf 1728707) (lf 1728707)) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 1103463281961631756) (lf 12953559197) (lf 12953559197)) (node (lf 1576312102422429726) (lf 8191264192615101841456) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3522881)) (node (node (lf 1318945) (lf 1008922871206674472) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 7010456379322219577356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1044962122311188646) (lf 3539321))) (node (node (node (lf 1155085) (lf 136347495333899) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 7822320307239519846454) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 7453178242589612261398) (lf 5436465227) (lf 5436465227)) (lf 2007229)) (node (node (lf 10403111059) (lf 1117009263874179083) (lf 10403111059) (lf 10403111059)) (node (lf 837769598262853778) (lf 1117021363334217792) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967005335) (lf 909828290805055524) (lf 14967005335) (lf 14967005335)) (lf 3178785)) (node (node (lf 1286173) (lf 8265042150715703230492) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 134702523777060) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 1044946176573243466) (lf 53332690018337) (lf 53332690018337)) (lf 3244363)) (node (node (lf 12953329821) (lf 128655075672118) (lf 12953329821) (lf 12953329821)) (node (lf 954875284410613892) (lf 855785093665898508) (lf 954875284410613892) (lf 954875284410613892)) (lf 15638249672) (lf 837755301926486044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543052299) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 12214255668) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 6272586620770541846548) (lf 57729796874311) (lf 57729796874311)) (lf 16040943791)) (node (node (lf 253969) (lf 900822189384204346) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 1053965470321606710) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 6272613645666841002010) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 954848892909928580) (lf 136355146457208) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 828762948696850582) (lf 15436709990) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350219) (lf 7674755353052736733222) (lf 122610379350219) (lf 122610379350219)) (lf 3522863)) (node (node (lf 121506572181645) (lf 123156845821992) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 134705073340504) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 8781560015069509140550) (lf 6913024035) (lf 6913024035)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 105564660129856) (lf 2483200005) (lf 2483200005)) (node (lf 56627600613411) (lf 981894675969933364) (lf 56627600613411) (lf 56627600613411)) (node (lf 12175256455500754599946) (lf 7674593213570546450452) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 679987)) (node (node (lf 1695903) (lf 954868683447631936) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 9150539925943575281722) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 7453340374375221149722) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162383)) (node (node (lf 12416376981) (lf 112160655441948) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276699) (lf 1053965472737525850) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 891813893100847152) (lf 15101305037) (lf 15101305037)) (lf 3506491)) (node (node (lf 6375596055) (lf 1008908577555300392) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 7674512144379207122956) (lf 13356277955) (lf 13356277955)) (lf 131407277777123) (lf 3457393))) (node (node (node (lf 1187973) (lf 100064886702132) (lf 1187973) (lf 1187973)) (node (lf 57727649128487) (lf 15435874356) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849541) (lf 7674737328758622568468) (lf 121509793849541) (lf 121509793849541)) (lf 206716307161192)) (node (node (lf 1712273) (lf 15705145355) (lf 1712273) (lf 1712273)) (node (lf 105564995944592) (lf 8265096213702441074752) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 7453367399271520305184) (lf 1744981) (lf 1744981)) (lf 3326231)) (node (node (lf 102815008792731) (lf 918836589034422300) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 1103478675661520916) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321375) (lf 1071953475720118320) (lf 15101321375) (lf 15101321375)) (lf 3227973)) (node (node (lf 53330676293649) (lf 1008926169741606952) (lf 53330676293649) (lf 53330676293649)) (node (lf 1459212463588810756) (lf 828750301761896460) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 8121032807) (lf 3383707))) (node (node (node (lf 1206980094371930122) (lf 864791193341919286) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 129205167022243) (lf 1053952276181876790) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 7453232285785140805654) (lf 5302214727) (lf 5302214727)) (lf 17248936127)) (node (node (lf 14161240211) (lf 14630871130) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 8043735289215570313288) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14094483606) (lf 7453250308979743342630) (lf 14094483606) (lf 14094483606)) (lf 3326241)) (node (node (lf 18143888187405) (lf 128656551936028) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 1103509463195516966) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457315872) (lf 1044957171689521246) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244369)) (node (node (lf 123708011454621) (lf 112163609215048) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027628456416746422278) (lf 1044936278015803404) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407411962027) (lf 112160655245323)))) (node (node (node (node (lf 1597573) (lf 102263909990440) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 954865381221548084) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 7453178241490100633620) (lf 57730333745221) (lf 57730333745221)) (lf 7449944145)) (node (node (lf 385055) (lf 954865384912748602) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 720660608680460314) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3318163)) (node (node (lf 1252030384766599174) (lf 864776894657396764) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 16711622839) (lf 119860995244116) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 936839987864404006) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 8117414157133615939724) (lf 102258474123304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7121298999747529801888) (lf 5534689831825006821388) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442819) (lf 8191291228506517274698) (lf 15772442819) (lf 15772442819)) (lf 3318163))) (node (node (node (lf 1220741) (lf 116559775957003) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 119860458373172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 7453277320681902964756) (lf 129206375243971) (lf 129206375243971)) (lf 2007219)) (node (node (lf 2214731789) (lf 1116998268757737483) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933443) (lf 8560199061995336056858) (lf 5704933443) (lf 5704933443)) (lf 3293455)) (node (node (lf 1319061) (lf 10469408796) (lf 1319061) (lf 1319061)) (node (lf 855787295844221082) (lf 136354072559706) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832738461) (lf 1044936280431722544) (lf 14832738461) (lf 14832738461)) (lf 3277119)) (node (node (lf 12819112095) (lf 1116998268757737512) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8781316788803793485836) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3424627))) (node (node (node (lf 106507) (lf 13690634251) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 7822257256844736544822) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 8781559987581718446100) (lf 121510062301325) (lf 121510062301325)) (lf 140754200461544)) (node (node (lf 1204243) (lf 981901276328181844) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 119859653066816) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 8560199065293870940192) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277083)) (node (node (lf 120409073885339) (lf 8486340029205837201436) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893935505438) (lf 1103472078725873686) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1827035) (lf 909834889216999492) (lf 1827035) (lf 1827035)) (lf 3162439)) (node (node (lf 10625756967207516225552) (lf 1035951066443415592) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747322053) (lf 7453223273088327909388) (lf 117111747322053) (lf 117111747322053)) (lf 66527500754985) (lf 94568469200907))) (node (node (node (lf 112710479126669) (lf 954863185889493046) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 1117004869988712502) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 909828289865531414) (lf 7449731143) (lf 7449731143)) (lf 17181819070)) (node (node (lf 46732801122323) (lf 1117012563684425818) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 123158724870216) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 855785095410728998) (lf 66526963769429) (lf 66526963769429)) (lf 3211559)) (node (node (lf 1279039888305586188) (lf 9150539909450900865052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7084410014100092207262) (lf 134703329247300) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 7674755366246876266558) (lf 123710025212113) (lf 123710025212113)) (lf 3424597)) (node (node (lf 123708011454609) (lf 1671340) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 7453376395475658784780) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130857656139946) (lf 981870490002604060))))))
set_option maxRecDepth 524288 in
private def p28466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c3688ef70e77050c60f4701828a32ba161c20b00c6014c14b81b1064e09a4387870d0f821f4c36887010de21cec78380c51e120bfc71d82c31d753c2663f814518e13c1e0d88ea918fe0514638838303b205c40a18c0e9d5306c402982ff1d513c167828ca49c8301447204f0598ee039402881b119ee0c9c14b8e411e07018c13346df8dbe1ecc38882669e03038c6074eff8e1e099277ec0e5024709a4091870e9df73a8c13443618fa61cec1b04ef986920d02751cea30dbd1d063cf87408e7b19a433883a0874f0a840d883271c760d8c38087c10e790e7e1d3866b073d39de68282ff18fd1dc63a187708db31f4436c46b78f821bf41134695818a019473b85730d2a1ada77bc0e102353bd614680cf05a93bce18e82d49de303a40164eef85560b42776c13509ed049609280f89dd7101427b4e7b9cf609a2774c04100b53b9e35e80a49cef11bc73b4eb780a63ada772c42900b53b8e06e848501753b8606e8edf890e02ea733ce6700e93b7615782d48d931ecc3644edb8706076276cc0630d353b5e3a8874f07113b5636d87609da73a940ef4ed1876610da767c29b1c753b3606e8ec89d971d843b6c7d30ed93b2603582a90175112e036844a889f01b42274ec7855602ea762c1b100c20394761c2ff0d353b062b5854c9d7f02b416a46c18d82029275ec6b7014908c6118823c8f7b1f543de86389d770c9c1ae473f8f661cfa71cc0a51c72077a75cc0a9016a0b5275bc0e5035e018c19382ff029e3aa472c86dc9c930eb42388697802e029472486969d6b1e7c3894e4b80d6392a759c0b9096d1d5e3e087569d63083c14547698e861da2757c38f05a9399e73380a48d731ae40524dd7814a127c6eb86b69d5b3a4c1c44eab871e0c6a754c0e50235098e19382629d4f018c13147338faa1cca752ce590de53a8e3d987109d43036416a4e9f8ef61d0c35a4e9d8e261e7c3594e9b817a0b5274cc0cf05060b3274bc2ab05a939be03380cf050639ba74ac1fd0b213a4e3e387489d230a0c1684e8f85560922391c7230e131ee438446a58d4a1e0271bc2ab1c6d3a3625c85769d170994720ce410e1d1e463ea87909d13193c32b830304ae0e12710c2c507091cc671087308f8f1f243e346bf8d7e02923bec7d50ef93a1e16e82f49d0b0e14354c6a90e613a0e16e82f29d030b7419687310fae1f0c32b4e7f891202ea732c0cb1cc939d616e8e749cfb099473dc0a51c921c32385c7d10e1539e63e08700823b014408e469b80a21a6a73bc0c9014939d61798e17065939ce3eb87309ce3388c32b46ad8fa61ab2737c0470115398e03180530416398c13286ff1cdb1f4c3864e6b80a6398a734c1a702e602940398e678d6e1f443554e6580ce00f404546bb8d7602923b1c7c10ec51c16382879f0ecd398e105823c9cc30ecc1ff4e5f8082379a72ec06d1cb7120c05d4e579cae029272cc7c10da1395e36887c10d751a6e05286bb02471a6c36881229cab1f443664223844627a2722c0511c89394e15b830d049139463d986de9c9f04f427b4e4d835e046a36dc7d30db5392e107827c8ebf1f443af4e498fa61ae234ac6951c8f1bbc0ed4e399c721bba0b4c06902d139160728e43814a1aec720c69b0da2047271fc6d30f661c0a71ec6f10d8b1f4c3624ded80da37b234fc69f0e0908c638280a50d3e1afa115c22b003a08c20b6c06902d938ee105823a82db03bc0b64e398fa21ada71bc20d049138d615b87b7841a092a351c6a30f6d37460218dd09c6701a40b64e31863a04b417383149bf7140c24e85e11bf51cbe32583df0a76138a353c6a70e5d385e70b87308cc3192c3304e2f842e08643234e03869e14fc7014e2d8c9217a432f4e2b89ba1e0432c86a58d4a1f32714c07f08d5389e0a681789c4b150c24e85749c1b38343984e238f8a1c7e3ea871e8d431f1c350874907091d16108802c8d531aa43a24e218d521d141c34e1f870e0c1470ec7450e531f5c3944e1b83aa0e1a70cc64b098a14f408884e48e431c841c386a10e91385e3eb871c9c2b0b6c11c83028f7f1efc31c477f8f921dfa3c7c78f0fae1b92709c0f50c8d38463eb878e9c1f1e3c706c7d70f85382e350872d060938263748e078f921c82702c0270052168a701c1f300fe067a6e0c63b1b81380615982789bff0ac413d44c3897a130c1e780170ea61f443494dfd8a6211042314dfb8caa15d425cc7c70f921e92257c4af015a12e26eac3bf1ba937e6036848b077e113a6fbcb1b0bae2c5a332c68d0cc937d61a483429be71a2c1a6867280030014001800108e210541fb811d1be31d946f7c7b30da516e620585b90c8d084610882130c8d37b6246844e9bd7125405d4de98c8213d2553c68f0cc91e663e8879893eb27d41a48aa69bcf10bc02d4de58c9219826f1c5851bc3121c25b4ddf816a08026eec0d500b5376e216805a9bb3127c3af8dd78fa21dca6eac06d0916111a2c1c5830afe19ca6e6c06d077237326e9c3b70815372e2428dca9ba3035c215805a9b9f1214213840a9b9b114424184469b97109c25b4dc98c7a371e29f8dc586a219ca6e1c63d1b830d3c6dfc53f0ce536f610a82789b7718f46dcc5370ce5129625284ad017536de07b81669b6b179c281865a9b67193c32c4db18992132c0164daf85be0d541954dad8472096a58ac49d1629) (q (ReplayFast.packedGroup 6 0x336c66b8cd901c606bc7914f25828a033412b82530416014c149806319de35bc01e813f0272016c72f8efd188e31fc2148d691abe038c0d78d631e47032401c8e489e430c941bf4f1f8eaa1532751c14f1d463a9a6e9c4931ba53c6e0838f1b02113c7638582649e373a0c25f86390e393c661bf82bb0cf93c266d185ab1b2533861d683f899bb337404b80091e12082c14982650e1e334472c8143027a30a46708c709e1304fc004820b052609943878e59012e04e40a28c4718fe3386071811c99bb0024105829319ba3c241328eb50d663384786cbdb1b723c346144f17835e3c56072811c9e1304fc7844f0d806201ca66eccdd027e33860a18cd099bb00240388f0d0416032c614806705261bf46608ce10fae3372670c20b00a60a4c03187a904ca338475a8f1499bb014c03181a5039a1ae466e847308fa336c66c84271dd13c5635f81af18e204f46684ce188da182405d82bb19c13a2e74582648dfb082c14986fd04c93c4e1db842307d93c463b9849e9e1737bc08e46fd84161c3c37e8f0a9e1f0aec05d4f0d80123c26105829304ca1c3c72c8145188e038c09c8f0918fd3c2e01b822698ab317431585ab18b2109c62a4f09835e0472004c0711cce0024662419b81da191a004cd050336050c0044f0781ca069c35786ab0d62396436c86f50236053c0ec82fb064a048e1c0837e80130a4c0628be302e63bdc0d38063186a048c071803100e61abc35586b10d8e1b6438586f50212041c0a8826503b612f474180090e3a1dac70885450a1d066e03380cb03353c16068845d011d3bfe1db83ec9def00cc1038e9d80e63a74132419b818a069c1498063027a31dc02880e51dee3394774819b1c853bde14982070d7b3904132419b8336073468d84730d790ef60ba80730d5e396408e43bb877a0eec3234ed183661daa767c6871bc93b1634485550cf93af672a811c9d030c0c734c7290e39399e0a28d048fab05d43ea4e63827a31e2730c6ad00e51f5e73682648fab038c36947d39d9e1f463818def1c991f2638283f88f8306cc72247bf80be399a118c05304611eee3278e808f7302fc73444c38982130a369c29d0da50e9e02983a684c7018c13147b580ca3b423d9c2a11d891ebe23c8e608f5b06a477b47a98536398a0a7c061029d08ee029823a80eb017c03a407980be01e2132c06304c90546030815082ab01840aa43fb80aa0fea1fcc05507f110d6032843487ef01541fb43ff80aa0ffa1fec05507f909060298240847b014c11e423f80a608fa08fc051023d048602881208237014408d407380be01ca03bc05f00ed10de032843682a701840a947a78f921efa3d0c7c90f591cb63e4872c8dcf1f5437346998f821a623c4c7c10f111bf63e086fc8d8f1f04363476b8fa23af2349c7d10d251d463e8876a854f1d44153474f8ea21d3a39cc7510e711c9e3a887268ddb1d44376479f8f521e9a3cac7a90f291e063d487808dd71ea4375479d8f721eba31cc7d70c711d0e3a187a08f1b1d0c3c6477b8e861dea3aec7430eb91e2e3cf87b48eab1ecc3ce47178f661e2a37ac7b30de91bee3e987548d3b1f4c37d46398f7618e2153c717054d005e34e80168d331a6400b46938d26005a1aec32703620a741ae4ecf80a63b3a726c0e500a23932386c1a70e1937fe0358dfe9c0301ac70046658c921992553c649154d3bf60278dda9b97035c6e54de381b6378a223c06d088d023e033808e889301b4224444d80da113213ec06b04f909e6035827884f701ac13d4dbd80d636f232fc6490cbd139632584e4811b019c046408b80ce022a048c067012113ae32584ea89cf192c27344e38c96138a274c64b09d1198e32486629b6f01a46db416780d2059a0b2c06902c905ae034816a9bbb01046ee4e5f81ae397a161c6890ce5066e23680bb0576347423a847f058501c6038819b1df704f46ac412380c62f8c61a80e302ea048a386c06101c605c40a746cd8b3e00b20cdc071033604f469c419b80e21b343868efa8333066c33881989df704f46914e8b8d6e1c3a386c1390e1936e66dc817302e22ed26dccbdb02ea30a2163c297058d1c363868d41827a32ba386c20b052e1c3436980e318f704f409a8c468e2715146b6470d827a04d436fccd102e2311a163c0c507060b1a369c06303620c9c77d814e8d9b04f468243618d220d346dc41238dbe053a038c0711a2235046938123190909a6626826782863562091ccb701ca06bc030820b052a014c74540a5828a3562038c071195233ec6908c7b00c206c419380e500a60a8410582ff024501c6052826700e2329c63c8be5018238ec664838302e606c47548ea503b101c614b806304160d846378bc503620c9c06082690e261e7c35986e118fe0514638817300e2000c0a743618416018c14b81b505fe1b4c3668c9d070609941b0870c8e331c3c368c7c10da23aa2369c7010d9b0bfc0da820b00c6014c14b83271df9099e14b8cf7194a31dc5f1806303620c9c07282670e261e7c370814f02e605d4662813f18691af623e82c39a2e109c68a40a59e0a0b0c6538c7903620184029803d01960a5c75486cd0da61f443d986ef0e321af471d8cc9018a0e0c05281df058e095c24d805b1a6210bc6954e3b828a348a161c2c318de0bfc0da820b052e3aec3e08e3b195d3aee0318efe9c77) (ReplayFast.packedGroup 6 0x34145f180d519ee300c6888283871e0a0a601cc03028630d2601c17501c60a7419381b1029e1b8475a8f0285070ab416a40098002329467b8e67198a341400482831a2129963008a6486d30da405d4bfd8c06084c1164beb855a07347704bdf855a03547484919839a1aca3e9c2071d151cbe2cc860283b31314397412383b2048c72647a98ae6127a39dc3ad07ed0a0e1c780d5055a0184033803d1d32050c09e805b19ca30d463b8207006e038c02882830132031c1328d170e1e109c21586991a2a0eb4689428398ee014461a817101c6346415681a701aa01846948d1b039a3b843598d1d053e316a004c327053a069c01e8143186a038c0b88ea30406081c67282830451000600080091a711c4e0ed80730d5a1bc2004c0010012348a359c2bb1bd501c636386ae80130004657800904160a5403882651d6a1acc0608cc102e601da038c001195e00045f8873b00e2000c660800900021ea40d38c8c80e300f4065800900021c4c03882570072016c6b7842d1abd1cee00087d30f52002439d8cc08fa700f40658cc1034e0314004820b00c60a5402980010e2601c4129825701c6016c6778d6f085e3bf42148d691abe39246b147a9826a31fa39dc1a7191d01c6623800180e231740008d21028a050c5f58cfb053632a46658173017e3bdc61f803119f60a6c0d3820b01c63a8c19483531e3a362a000cc5d00e200247288001052a329c5e8820b0e7603140bb8cd685fb0b7419540018002398c0008be505fa00c40a18c3885fb03940008be502e6069c062805306a60bf4129825719ce34c472f8d2b028630e4696857303b61bcc37886c71cb21b6c08387ad029e0b6c7418e1706550bf6072800117ca05cc0d380c5039e0a5402981431872066469687dd1a5234bc0e682fd19ce0c0477480ab1e0e01ca180c0e5034e018402c8c731a5615cc6d08da485fb087c14489188003082c062829500020c0417e81730dfb099475a86b300ed1af606b8de686030a54105825304ae0c0400181a70d79126629d84e4860303141808c0717be0bf472f8c01034e073c0728c030ae633740a18db903b5000610580c5039e0a5402980010dfa12640a187d300620bf237ec00104160a5418082fd827a2f12000c0c5039e0bf400084998286035c0178de7052a36e437e849900621ea462a8ee9185d12665da80391ba22ff2000c1430416069c03080c5039e0a540298db903321f4c018803918022ff460185730002076c5ff86ef084a1dac24c89208fa7073c6dc81a700c2031462c82650e2239b437a8cdf0d711bf677b803717690bf6072820b00c2073c14a80530602050c6dc82fd176a035c37e8bdf1dd237442138bfd18062ffc26c8cd8860303140b98e9c85fb1f4c18082fd01ca082c0d38061018a073c14a80531b723a8c74e8c01176a1bf460185731915394672881451939394666081451991390672a8f16801332940048cf69b4700ac1164d959d7a362e36186ef020e0764179871f0e8e0e126a8c57303b5353607286bc9a9708441164d47823a38fc1204d439bde005a0cbc0d1032e117c0464cbb800a0fda62ec0cb007a32ec62e8cfb19523484029820b00c205146658143187e35340b880e31ba2016c6a184270072136466c8d4698bb32ec01e80cb18ba329c0a28cc9034e050c09e8c391a5a31e40b880e318e6016a694c56f03b63376752811c98e710ac6398d2898bf1c1c3b483fa98bb0a4c6a5820b18ba051464e8143027a307c63780e104ca06a47204c5d9a96082c0298063197600f40658cc118be095c6e8805b028610bc2138c5d1b46362c6ca817119b9353e26c803919b1352e0048ca49977032c0338071197633ec6548d211a96014c14d80611a9e05140a18ccb187e35340d380c71ca1353e2398d51039a353a6a8c46d08ea02ec15d8d509977032c0338071197633dc6538d2b00a60a5403080c91b4205140a18cc9187234b40d38e5182e215cc6d2c76b1c8d36862398da1039a34ba6d0c46d08ea02ec15d8d32997700f40658da1194a32f4029820b00b6051409e8c9d18de06a4064829300c60994736862b0d7232fc23884291975368614980630196019c03880091982014c10580c5028604f462dc265034e1c3c3888e6d1cb2394437a8c5b0d711c4e66080090e2601c26b8c4d902111c4e06281a70416014c14980630f5209943888e6d1ca21bd435c8c470c1205c40718d7103b6054433d871299bf126c0ed4c5f80e20024660814318bd323e0728c8d84160a4c35e4c5f8196317a645c1db0de61b1c73c86991cd6165478d4c5f80ce082c149813d18be0992639c03909b2042475e86c298bf03140d380530526018c38787111cda396473c8e510dea1ae4735846d18b6317c0b880e303b605442a286fd18e6073408e8c8a98e702ec15d811d18e6323c72f85a91919317e78a8c0e98b7069c62d817101c6076c0a8854518be07346cf85731b41317e23680bb0576317c23a85731b49317e08e8c8898b711b462c847308ea316c62f81cd1e1d048e17d812299bb00e426c80e319b30eb408486c9002d3306004820b052633746608cd917b6334406082651d6a1acc0a18f0c99b3082c09f8293028a2fc462380c102ea335e0188e9c9983095c129820b00a60a4c0318f251982334466f80cb007a016c0a1813d1cbe3bf42148c2918e2))) (q (q (ReplayFast.packedGroup 6 0x316e3ca851298ab09cc19e4c4d85ba0cc2623c06100be30e60ea817a986b12f428a4c2980a61d9c3b1869f0d76003411e4c1f8a7e380c1a780bb00ce067a607c5310a513026024808c980b012c1164bff8d5a1d825fcc0510f5e37c408d4bf18062014405f8bf10f5a39543554bf182ee01ca5efc5990bf92b0606080350f7d1c6629c81a28e2330242d78bfe8e0300f4046455d8aba1bf626685228dbf070c07781648b1f14746db45898b1e19a42c44665954e199410046d381aa1b460218dda8d9b133429685510a45168e061803500e90f0e0b2816901ee148a1afc5a10d990ca62d18646850b14f433942698d1a19ca0eec5550b0d02961e183c10c8d000600080a5012e02f40ee8cc9017e031c5f28d2b04d2050c69142699992329c61c80e302e2348c01e813d00b631e46398d2c83bb000471d4099855a0e3c6004009890a102a000c0a5017a002400081dd04d232dc04c8bd1017e1bf204cc32904d232dc5ef8ca1007a02f43808c9d018e32f404c82551bce32fa04cc269196e2f7c6508c1f006e2f7c65080990fa507760528009000207741424267898a138a0eec1dd026a026404b8143158107760ee86d104ce2fc405f8cd084cf1b4409c8bf106be099c63f41dd80ce0ab4105809b012e026405e803d186a1b44668805b081a051c0e486d317d63b8c2178d6d188e0b540b8826507021c3c38887630dea07742b78d931e120ff2369ccd1018e35a2368c38f055a3a6a142c009014a0a140a18099026a1b42142c0090416029404c86df0e321b4c60282848da7303c07186d317f202fc66a4c0f985202fc5da4c058416024c05e8053027a00f402d8c05189a33546c080e3018e35fc6e884271af6353c6be4c0584163adc78086d28e33002405280990dbe051414246df84161c6460283271d4e1c3c72c8ea9181e04f436f46d1841609943878d590da231fa607cc7102e2303a602cc4d02e23352408c4bd0a1d0ef63588072860315ac25b40a5814a329c0048001180a348c09e8143060231e461c8be5035e039401883bc8603050c61c80d5102233240b8813d18f203940d7805300ce00f402d8d2d060234a41518d2f123234ca602c001014a00246938d23194e050c6028c3917ca00c40ba8e610d9e3aa47314c05828630e407181b101aa00f409e814500b631e46648ea91a5a05c472a8c730dde35446954c0181ba0b525edc4730ed529960e480ba85071a242aa8680824738741c240a58012000405281230505204606a8c3485070354156828305a91f5630188108dfb30d464e4283871e32ba091c0d5055a0a0c0378c350246072409e86fd026a06643ea81a719a11f5614d8ef70416018c0298cef00822ff413288111cda02ec23686b88dfb04f43ea4123986a0a6c1058a650dfa1f5409181cd18fe03946688d6b1a5235b23e0c47d0f812f1672a8e46824730d4105829b14ca1bf43ea8c7f055a0a6c10580e51d460c9466882650e1e1c4472c86f502451f560b98cd08dfb01bc0a18db90df90d7e0ba813f188d0a0e14d820b0faa0a0c1af8bdb034e04d46dc8bb501c63a8c1928bf1061f0724156838f061e0dfa1afc1c9055a0a6c1058053027a33440d3835e85070a0c532829b1583082c132870f1cb23c5463f4a65834e06bc63847d582721f52133c1bf07260ab414d820b035e0394751832506fe0bec1338e4c8fab06fc156814518fe0a6c1058053035e2fc41afc06300ce02ec2368e7c814b000406a8009014a32dc134c269193a0a6c10582650e1e39641af8d4118dd0d7e02982ff0f5a307c194c143195d09a6134813918dd09a617f81b504d204fc60f42698536082c070811b04cf1f5c36740a58012000413480a514ca0af41af8efb05363bdc602820b190a0394751832904ce32140728cd5180a31340188d9486bf082c3ea8eb706bd2996037829b041605cc6dc8cd5064e3a9c3878e591d5204d463840a59582029410587d51d6e2992560c175014a0a6c10583271d4e1c3c72c8ea914cb04e409f8c0e84d309a4532800915823bec5608c850536082c6028d4c9583082c3698eb701c60d7e63d8c0f028631fa142cd5904161b4c0718c4684d30004004828514ca0b54105829b04ca1c4439f8c0507020d7c66a817104d10d7e14d832706bd2996004829b0e33082c132870f1cb204e40a28d591d5231fa142c16f00120004532829b0416014c56082850e322fe2142cc05055e05bc0318e6518ee0a146e582650682180473686b9158a0c9c6c1847f1af92b06157829b0416014c5608c5b18012b0660282af02de0a6c105806300a639941428265068218043878e6d1cb21ae45e28c55158130160d881a719a92b0623a8d83064e126c5604bc59afe336c7548171191204d462c47199b720c9c09a8ea70e322f12532c0010536082c0298c5d14ca000415780b50402161409c8c7717f230246028bc509021eca63bc03d00b6129c0464a65816a080400082af14ca316c62ac56b055e00f402d808d04ca103429b871508c61dec212849f08ea11c46cb4a65800235fc6008c55064e04e40a28285063239dc1a08a6498bb0b241cd8e6517e1316e0318bf918120c9c0d884751cf531567328c00987f1a2c33f4c35855a0e4c16a4c2f839a0dfa603c53b0ce5300e193829d0db21c2c0a780111d4d053e19381b1029d002665280010012) (ReplayFast.packedGroup 6 0xcb4286884490db22543ea889b05be19c408c80b1014e01b4033801900d60b44146821f17fa1fec395871f05e621b244dc67100da019c00c806b105e0a345fe888e90ef21dc3388669026e04cc1d1487790fe04ec42bc06700d22fba3fdc64f06091fce3ea88950fe621dc338806700d620bc145828d057a087c1c287470e3e3a0c42b47f38faa19c443088950232019c03582df0c9e1fec3f983050e5a1d241c282bd05161f823fdc0af01620dfc4308895014e01b4033889b0ff61b34100887f026e333c0348cac90ff019c034887f18411fee46d87fa9137193c16f88858232365a433c0690fd621dc442814d03aa326a3ffc3530d011f5645b8861112a046409a8caf0faa220c3ff82df0ff6219c1a98d7f11be193c6ed4867916e32bc433828311be226c033806b064e2f9c0ba8c3c90cf019c433887f03fa237c628817517f521fe6c18c2702ea2f62433c06700d232e460e8bcf11be05dc0fe8c9a8ff7225443087ff1106193c16f8119016202bc033837f11720d5445183051b060cb4399872a8fab02bc09a8caf10c22254058886706fe1f5414180af014e080443f47d597ea1f541418c488fab04643ea814d00ce01a460e8bcf02ee228c6ca47d58c9e0b7c036806b0ff61fcc25e8355060a1cac3de85930fa92fd632782df02322fd43f983551bb52fd60a6889b913604ec5fa486790ce35fe34881fd1a4930866c58c9a90cf04e409a8caf10c22254433887f8fd621fc0a6889a90cf32bc08c813d10cd226e03380691afe3082433cda106a6219c44d814d00ce01a464c8bcd02ee306a433c069100a2394433814d0206306a6d0c64f05be36846cb88049b430b7c6d0864f0ff613fc6edc3050cb236e635387ce9b43193c16f8d97829a0cb470587349aff327c0bb8bd29ab7008400c81169a4b15542c54c45896e119a46dc133026e218444188db0ffd2df601080190c96045a46dcd7f117122de0368069099a14a244dc7fb09fe3112430c8950232019c03488db1136218445b86690cd62df2430c89b015e225408c80b30162019c034835306fe07bc60f819901f621ec43088f38c9e0b7c17a8e690609237e46f84ff11e522de45b834f03de0e8a5bec19f0266068245bce1900ce01ac6228d2506a20a2c1468d5b057a087c62488b716fa19cc1c2853f0e8e1c7c741886090ff21fc27f8884916f22dc27f88ba9ab7019c034853903e2067a692cc451c3234946ad8d95916e13fc14188ba9ab7193c16f806700d20d544518305039e1cac0cc871f01f60bd44154d259c3221fc27f82831109312662484ff116e0d5443f4c4991760d544424c4580d601a46588d25064e356a451c64f05be0d5470f489b91b6226c33583511145236e0338069027604dc0cc48a39bca214a44dc06700d2228c099813b11360682451c06700d206640cf8137113719a429f8de511b522560338069112a1fbc44d81370266228c4578de50cd219ac0cf48a3912a1fbc44d813301f6386444f887500ce01a43278c45033e14cc29c88a3114a12f427f8e2a8d4b1a9426e4c45912a1fbc057889b10b621d416d80fb1c32227c058834f05ea0dfc39387cf1b6613fc624489b912a1fbc44d83511065226e0338069034214fc44d4895827a22543458875027a22546c988af0c9e04646228353103e178c32b87c30e520c1416d885a97eb019c0348bf4988b04f444a8d93115e019c0348d9503fa04cc4528c4517e936561d1834d1065364e3478de49b1730740bb8bce9b0705c40b98bae97bb05d45ee4c458a0613fc44b889f197a0f7c44d4895912a21d405780b106fe31146bf4d81899a157c2954c4582de02bc058837f014e0a0c1004bef995a2fbc0ba8c449aff019c6bf8ccf06aa3602667cbef02e6333a6c0cd7f00ce0a0c45281d517ae05d409a8c249aff01a464c8cad03aa0d54624c28311492fd66248cb102ea2fd26bec2b1042a092a6bdc2ab0f6d0876024808e8437086c10e86469ae311dc1d983ff1d9610da166c0d907360b326b6c47b076616bc1ff4d6b8892113c2988c849ad315b42a64d63838a0ce40b24d5f81b235660df80ba9a9f03646a6c1c10175350610782789a7312f42884d339a5602ec03483429a63124c33e4d2f855a0dfa696c0391ae134ae03582b3017534a61058264832306443394d2781ea0cdc2af8e329a4703840728ba09a43155427a45818b02064c1004d1d81ea38ca68dc747070d34660288e429a2f013c0164d158d1219f2689c59b0c8d3446165834d01020a2a67dc293040e099267bc47f0b4e0fe2677c0b9015a092c00e805a87e3122c1f84ce78352395c0904ce5838a0ce4159837e85af0ce470042cf85ae02ac1674cdf9c0e1d2266dc53f0112068a66cca5b19af178c4d44cd58a6a138a668c4c709c5332e3478cc9864237921f8c3bf08150f9e1f3801f07e13316024845907720fa2660c52f098e139265fc4c709d132f626284e6996f1a442c34caf898a1392654c7351c0e3a1a653c12d062932961398df4994314c42208522991f1e8c2ba4c8d825a13d23d2c7a30f4a1df43e384dd0c5e1962645c4ff09ba136c07d83cb034611ac0e784970af932260af8c85899a149263fc3490ce507d6749838683cb07d40f280ba98f704442724c798576187263bc10302f931ce15d868098e312242c34c6f86a60e1a62ec2730bfd)) (q (ReplayFast.packedGroup 6 0x304e32084f68f7301843dc4c0d8e3e0be2605c53b195d01c60bb807097ff11042fe4bfd85fe0a846734bfb811211aa5fac1af1c892fbe3e2871f05e52f9e166865a80e301cc038810897b32ffc0394bd5863e3b3a5e7c71f0e8e2f1e162838897871bec1e74bc186a2336a5bec71f05e92a9e343865e922f0dac1a383a4922714cc339490990ae3a1a39ec66f0e79237e14a823091b738741c3427b84fa09ec17288c186920cfa45cc3ad08220fda45bc20511530a8c11e48a58ede1d5c1e8489f8a7a138a44bc493081518162cc8604912b1164448c3b9088d2226071817502a1221634c8eba8a3b1474719487f869636fa43ac50b02a921c626783c7878e191a436c51f1ba9218614d824090a706d408d48498196016a422c1f50cb516360ff84ab0b1921060748e32903f123c2fa83c70891143634488b31a4a04cc28641e583ca207a41ec51110671e3c0bd482f868e19ca415c4c50c8d2096317863110c1207e29c858c90330db441b4815837e34aa3f5c35101120a2a397c06d00d61cba114c2291b2617b441289090fd602c401182490452222411c8d0c8fd7226c11485d5154e24420fbc83303ee1fac429480d90e2040c40a47eb8d1e08a46f247e180da01a429985268b27008c124450d898a34821cec4a70b210b4e0368067004a006440f425b8a7e119a0fbc229105e096c42081f70fc20b7c32780670042006403482d3109220ac08b810303fa0e6e6128c1b02e62eb21ccc52d11210b4e036806b09fe19643e2883d05a61ef42c98603109d0b4e0368069097612f4607884483ef193c1a781f710920b4c25e88750a662112169c4ff00ce01a432c87c50efa137407d81a10a7e20f212dc2290162019c0118069101a211412488190736096c41782df0c9e0004034814d18da328c17f8894859b1f1438f8e8684b71f841a7889e8453000419087eb04b61f7441780b100460924166839d0fc208a4286838b0732050c169450d85be1434424869110d921d60368069097612f4294884490db01b40338025003219cc41e864b103f11a423384a707d9143632780b3014e01b4033856b107a11a4233850d108213fc40f450d87be12da114c2df0c9e08a41cd884084531f8440c8019004601a426b8d5b103e13fc42481fd0a1a08a4415814d020621b460c82531825207e415810305ea1c9c3e78658873b20bc327834f03ee22a4424884109fe19643e2877d03de019c034819f033214cc07d887b10890b36058802304921f7441780b3015e01a41ce838f072e0b3440f87e1183e20f240fc16f05a62df46ad8673073714ec41e42d3910a21fc19382d285ef019c035828a84b720cc44b800106421fac43a82f70fde0d3432780b100ce01ac01180690492207c2f188830f961c24452821f05160af41c7839b04b621fc16982ff10ce05c40ba8bc2914b0d34187489780020c843f5887510660bdc1a68b7d1ab6225c45286910a6a19ca44bc81f01f6225c3e2871f10b61fce16d82f485ef07dc3f988a5043e22dc07d885b05b60bdc39387cf112e207a45bc34d00ce01ac034819907360a2a454c06700d214f444fc111034107de1a7806700d207da44bc64f1b6636d432b84ff112e177c44f88a9098a3baa459c535195d226e2f1882485a7019c03482d310fd225619687350f8e220a448c06d00d2154c293488580d6226c442817302ea308a442c89b00ce01ac5d4817117a9220e2f1865683ef14e40fb819e90f712f426e480d80da01a4297880c90cf302c5cf81731819218626e82f510af1c9c3c1480d898e14a23f9c34f061d1fae00c802310a60d34277c22d061f019c035828c85a721b417f8c0b18d605dc5e0400180ce01ac44a886100020b4c27787eb0fe62034187832110e2205447f814d1cea087c1448852901b13bc44a886100020b4c34587f31b26205444888ff05be053419687370f2a203431786510a22244c2a1867d0c1e245a406c89505a6218400084ef1b26205444882df0fe6221447f47eb8fd6364c4068814906f1a2c340480d80ce01a442b8cad0266333a3f5c321106e2052277c2d30002218444a8021015e046405880a700ce01ac011837f0fd60b7c4338837102a0bbc3f384ef060a1cac38f82f3043e1f842dbc2d5051113be3248651101a1a1c33f86810cbe13bc2db864690cf3b3c40a80690fe623fc0a68cac8fd702bc05387eb112220dc6f286690d1a22dc1008867110520de09d813710fd0b4e000889505a620dc343813d1bc921b60338069192a30540bb8bc6906f22441aa88c085a71a2c16947dd869a1f56033801900d6008c39ec22d05190b4e66489110003218444a87d500021f7443682d3029a1fcc42242d3815e0d4c05880a700d20a0c39e82d3040221ec29d8c491956327c1c188368e7b0d4c05880a705a219c4334873d02760e9244dc06700d601a45e48c9702ee305a43dc8b306aa21ea43bc28b0162029c16a486d8faa01ac0338671051a1fee00c802304591f76338806700d61fac32787e1051a087c3ee85e30cae1f1438f8e830fcd00064308895023200043f5864f05be1f742f183051b72195a3f9c06d00d23602286c06d108a1b3442440018faa1fcc44a8877113619c408c806d00ce01ac034886d0516213c30186010c82164c33d852b0162008c124806d00d201ac000864f05be1fec39587330f7a) (ReplayFast.packedGroup 6 0xa0a80dc1f11a4940661b58282a02f1a34716501586960de40ab833e9f870ddc7e1833ca02712ac25180baa023191c724c59b1c91403e31b8510945328ac0ec8a28a01b133c689500b9d3e127a804c6430b95401e7088d38a00b159c33e4fe59fca1c72801cfbb017540060428e009fff05240ce4ffd863e37927fdc10f010a06827fcc6871e0e3fde24a86808953159c20184f8894312842544ff598de1a027f9c5d5154d3fc630385431f693fbe15a8c3e9fdb133c20083c8991f323c2874feb891a112a7f4c4cf0c8d3f9e36287609fcb38442884fe3899a191a7f0c48d08913f7e349875307a13f7620285ca9fb70d4c7ecc5111faf150c3404fd58ade0e227e9c12d063532262af8c889e472a6427e8a7894970b6c3278302947b3f4c56b4a39967212f45944a35946a28f452a84fd149528d651c8f230a0628d251cca390a0229127e9c50315913116541850114e502ce033806d014e02cc6224fd19f920cf2714c0db1c513f3e246848f1f693f3619f834100d63f227e5c06900d60d027e4c2eb05da00b27e3c06900ce06827e2c36b07453dee7bd84689f870ad433f4fc1821238f40ed4fbf8bc2196a7dec1d9096d3c9679285109f7707cc1d24f59829214521e3c48f0cce3d641e34fb985ca0dd419f4fb785ca0dd419e4cd18a5e33427dac6870cf93ece022808a981b303432d4fb183aa15da7d7c0fb195d3eb607d8cc09f5716743234fa98c8209142e94e9383aa3a4a6c2c421083e10646c24fa78c860cf2746ce8d0cb13e961728f0e9f4701341f54fa181f61fca263c52f098e013c02584e89f3f0b941a24f91857a3e427cec3c509e538a629f8e289f3706341464f99809e0fb27cbc4ff15293e5631d85ca9d1f00747474f9385ca0c5a5f7cbef1b653e460e783889f1f0b6c1794f8d8c7a19ca7c5c4ff02063d6a7c4c04701193e1e15e82869f0b13fc7adc8251eb53e0e7118654983719342ef8c1a9f030dd43404f7f877e122c2244bef85b62fba7bcc0a91ef13d8605580ad1ec13df674382f505b6298a2eec5e70bba27827bdc44f090611aa25cc4b90ca9383e7078514878f123c1e3844e9de301b427184e507723bc27bcc167015a00a42274f7783aa3dd624e857c9ee71a1c3404f71855209f27b7c1ef1781323e3c88c8e9edb05246264f6b89fe322c32d44a9895202ea134c64904d13ab675686589ed3078405d4f6786ea1a12645c53f0f8a1f343be879f19153d96345867c9ec7123c15a8f60996305346584f6184fa00ac2274f5f825a13e27aec1c301de059a7adc65909bb1f1438f877d09b93d66267844e9eaf2fbc32d483786d620da7aac7c70cb53d4e0f383210745303660687c49e97040c7a54f51805a0bb47a7c4d10c8d3d3626880f89e9707547a4c7f319bf337c1c44e9387123a4c32b4f47803e08b27a2c2cb051d3d0e2be84b90cb53d066268e171d05129e25385869e7f013c2354f3d87c211aa79dc1f51b653ce60dd80ba9e6f381c3f94f35809e0a3a673c05119cd25ce27e84ff12e53cce27e84ff16093cc615a8e4b051d3cbe0ea81789e5b0854158827c9e5702ac054827d004e0592794c0e9022d3c9e0dd820089bb1374792c63705e93c8e27e84ff14793c6e05f87129ad7123c6b54cb9817e32e26b4c4731ad12fe60db8bf88d67019c3594cd581c6335278ac03300e921d60d988749e1f192c4154f0d818601ca2c0c1c10b01357e1568d5e9a4b1a246924263853a098a3dac4770f691ebe02a87ae9e0314cc7804e4788de391a784c1c71bcd356e0188d5a97f714fc5fd42d38a6e0b4a777c0d51ddd32262998c888f5b01443d64ee581aa3b9275dc68b1d7514760e3851c909300f4424458f838e163a0cbc045032d3c1e343867e9b7b0ac46de4f0182be149a77dc06100c6313277bc49101753af624a82b501753aee1b6867e9d6f0aac1274ea5804e006c1164ea3841a09321fdc3ad07f5024606880909d3b123c15a85f90c39218610588609d3713342af84f29d33157c6424e918d121a025eec04b022d2f4e5e98bdd193d3a2e29a84e49cfb037406c85888bb317642f08b4a9cf7035416a4e7794762bec08189709cd7179458285e3138517962f285e113c939a658285d71601147607b851c8d67032c3594e679c7e0482731c03d085e2122730c205054208ea380c0cb0e01395e26385249ca3191c1dd8e498b3a00b2723c3af086d225e2de88969ad717e46b54dff842a37fa722c0f70a4238ca721c03b083a0f4271dc59f087e17f2715c273050d387e0f7834f0d160e8a705c2ab049522a62d788a89c0314fc0d14deb8a7613a226dc4bd09b532e60188cb891bf081446f46a18d42196a6f3c51f02cd376e6f883fe9b7f017c0328be297a705dc0b88bd29b431a242c841dd8d1207726cbc3890afa36563cf874c9b2706a46c5c0e10239360e0db811c87d333041f44d81896222cc1f44d7f8a62119a6adc177017e01ca66dc53d195d335601881750211333e0848cc98d8e1b7265cc1770e2532b601880bf00e132ae29d84ea993715243a186d6992f3c7c3b24c6b8696059a628c11d0dae1d0c2a64c498c8a13ea61ec6571c460bd2613c20b0461309614d8e6a98470e5c60048df84a6237a610c4c519a930760d481de983739c43f94c1982be0b9419f4c178a76099a60ac7650ec637bc35d800b0239)))) (q (q (ReplayFast.packedGroup 6 0x25be57c810312dd44863af8752a23b11746044bd981862f64850511b836a362a06cc0d9051d07a60f48fc78aae162a77fc63f0cde02c4825837e83eb193c0fa4cd9965e3ccc5a449ab8a0226aa4e3caff1e662bea4d5c503164924ae0218efe91e3192c77f48278c7a07040de84f4901b175c59545e581f619b433786490c963f1c40688f08b27446c88e85e50a02164c88d86491252040c66c4593938603ec336866f1f8e175432485930bb5179688e86490bb6192488d89ab020624ac41385d50b2617944e3459381f619b431d866f0c7a101427b84f30b96173c0958592a23f19b43378f690176033c0d1511d8c92179488d85d501f619b431d866f0c9218f42f18a5b160a24440818991223e13dc27981cb223a172c2e78593892a0ae42c980cb1ed2068a88fc405223b19242ed4593825a164a88dc6490c96446c2f18b2ea237192c4e850998072426288cc5990bfd35766868c8305fe357288bc5990c1e17fa7c3c3551b5e0e1412f8f86850b192c1a88284a22b430c2e95113833600b2888c26f1be9443e30785caa21b181c316404d809a32ba885c60f1d75416682c802ca0bf125482f51098c1e3ed2780c4411e01441e2b48680a08b071c82251058c1e1732881c4cd0789420611c90809c4b38943405101898a43fe09684f6a1fb192c29786729f8303840d48fc0a1f719c414548a5875e229421a5047807a411a87cc137195d43de2628c8c809b013427150f18c9e220a64cc27306820cf432180f51e12180a5ebd0f119322f5a87ac6ff0d5a3c52879c0e901da1492878c17717ad43be150823ea1db06ac06386c09fef3fdc30e50eb856a09f2874c651047241f2742cdaf06aa3a12873c68b20ba1a02872c58701b6162a634c5ab0b5e31a2871c01f00b5437e23f90dea1c32ec45d38bb308fe081486fc3ad08221f225ebcbd702e22f3264cc1751931176e4f085db13c927862f185d713c1176e2ed8b4a8b27164c05d50dd869e067a1e1c1c506720f0a86dc48d1121436610a85bf0495435e2a480df0a12059a86ac6530be5434e17f8120a1a302a405b84b2a19f14d42c850c980364322866c2df0659432e03180611791432601483eaa06700ac01490329da706a4769811aa18f1d7435a50c5808208b2818c351206135460638d50a187085415882489d2f035474b50c1968a2cac27f8b4a8463003c00a8230a177131427a47a9882a1ea27f0c3b91fc1350e18390bb00a2350a607c441181d42fe15c824ea17b14bc74c50bb86060c1c0da811ca173123422350b78c8a13d285ac54902a21b6c3cd50b3888a148a858c4d109ed42be346865ea15b09d41358a0a9cb706ec03480db1cb506460c98190a15706140b350a9836e362a853c47d1171429623888b89dbf035c0e68edea14701ac15880baa14311dc1d983f6a13f038c0d38150a13b03bc784409189061154048808d003e011c7158448a13706dc08d5099875a104483a509781a2120c22a808d003e111a844d0890e8d395e2978e569faf3f5c2bb509586a63f5a849c59918b942461aa90848af71f3c3a787cd0f3e075c2bd908f81920e22846c47f040a1f22845c5f9089142263999084a10f040c3f9508585ba0cb2841ce0d0659420616f83029d1b13fc746507f85ba18e2352c6a50ca941f616f8355060531561a48c54a0f731741398fa6a0f30ad410d827a9ea71724791468f8d1e3d4a253c537094d3f163458fc4a05f0224817501f8a66407a63dc53d18f53d8e2fc8f628d6707343594e2b869238aa78ac0c11e291606066858098e71a1c63950298a6640a283bc68d1ff92ff60298bfc982b014460a4071806201c283ac4d907a51f262d787c9115141ce0308bf4a0e301043a24cdf99be3a1a837c2cb059202ea286c5350a1941b62aa8588a0d70d4c7104c7398e619f2447ca7d0a6e223c69250698c3619fa830c21f04be0a22638c1031d0d223e2aa8e91037e1a2433e82bb20c2223c0fd8c710175419e3138388a0cb389c704ce091d0d418e33f82b51f860d0407a816683eb07d432b44398872148a830c53714f9417e1578d4ea0bb0dc41b780ba9f8b0d1c7e2505b84fe0d027a2c07d1e89416681b8f4ea0af04b464690558c8a0c52826cfc9005a042c0ad84d12099411e065808e83db02a40f690468abb14cc81685290aba2a260e380ba94df29bc5445053837638ca828c2e91c65413e016815b1f99413609380f8a09701a40358342a09319ac0d150479c66067a820c06d208141160e6833e9fc740dc7f1502982ba40a2786c0351e19410e0e28e32a0830ee4016503f823a002c3b54c45856609f21e2c3c5088d29be622850314dd1c8639082f2a07b12442054a79887a118a539c1590a4929be5378a7309fe29e281dd0370c8d40e60d48d18a06f0b9c81b4f0580923c1281bc2e9005940d624384b09e470ae412541e182b207840ce4acf834606840f08e32959704b464684f9099e102a12dc08904b50c66096831895133c8c5444a3d947a2b3c56d84fd15cd28f651e850109fe2b2a819c2ef077540c629c8268833703ac0cd4f6983da3da2817c53f08d140b629985228793133c1e4502b8ac21492078c64701e213da814c4d50a49409e09884fa8e471c8c6d650258e161bba811c5570b110da61b38368a0430d4403e82cb0515406e29c901aa03f057c294501d86ea) (q (ReplayFast.packedGroup 6 0x16946be427f84fe0b428d1c2fb0491467e8cf90c2a34345fc0a38ef381aa0aac779519f81aa0aac7798baca33b11bc8cdc3af0869466623887770ec622e26edc2b701ae45fc5d181a91ba2016c5d8801d075a092c2d28ddb0241465e21390e31b9d465630f8bb6a32718845d551678e0e1da41fd4f618c562eda6a3c0a50815009615d88970926009405d400d836a014417f800d0d761a6c73c801104810036005800d1a8d1f4614882ab055a2e9c5d7820b05fe1f441204f0b835206ac5cf8313175d384e2df8d81977a22de05680a90156029c06b918d23022eda3e4cb4f01ea191c01382b70b8a45e412845fb839a124469585fb01aa2eaa34ec5c70c8d17ee19c851d092207346958b4f0d3a2ed428f8f611c6617ec709469d8d3a0ce428e8491039a34ac5a78bb9017a014423780651dce1bd419c806b0ae61a540ef816f0702358c7958ce5003600a42cc903a8d3b01441f8903d176a00a45dc8d6302de1a52112c2a301ae1f246c08bb3090a089445b85a50b52373c8b38bbc844b1bfc3818e6d0d3a37bc090811d05fe000c0728d23175e3ba40e28d2b174a08945d448b7916e3ba45d24d818f92035c15185af08fe3c2c6b6916307fe2ed45d883ab090611440218d809e171d943b38def0d3e0474008823c8f931034213842b17662ec41d6847f22c61f243b280111e15434e5cf81a9231e37445d88099085e109c5de8bb309f2095c8b18bab0eca2fac86940999ba22ec406b805b1dd240fc5d28bb304a6458c5d68bab0eca0264869cdef21a62eba81fc041174a094c5d59165173e2eb40a28ba3035209545de820500a6010c5d8801f112e2efc151903f176e02640048baf0b4a0bfc7338240a07f2e7c0d48bb9018e106c2b98475093e1ddc3b98e59207d464621485c119de102a8c7c01900da029c44d8bb5177a016c2178bb7085244c45d9518d81aa02ea8c5c1ab052e1daa8c4c063053a1aea766c29505362eac7668ba89a2f0eec68b51878c562ef2898d17d018e11bc5dc87a922621dda86cc29105260a5414c8ba9174e43645df51858c462eaa811c215041a408c1a6828ca04708541068e970511265e011820d174a265c10a801d00b610a45de842522b63b1c5d8803b084e2ea410182270df21c2c81181bf03762ebc1318ba0a0472edc5dc8ba30ae6408c4ee515b974a2eac144915a932f085410f80ad01a6035c06a8bab0512265c2148bbd22b709644cc499797722edc5d1857300562d3c205915b0b8216245de8259132d3b7e23e8edf1775460e3118bb6a30318ac5d5517f828a2eb28bec41517710c461888baca2f711fc1fe4e8f9d1e016a8bcc30d175945de1d983af17662ec48bac42521b5309e0318c26a2e7397c8b8c621177945be12b8253177a2e943118e5f176d3b7e23b8471176a2edc0368edea2db147c6fc516b835213c45cf5169869638028b3c01f0d79459609e8bac9dc7226c30f8621176e2eac1568ee2a2c716bc1d6847f07fd089610382251d4e45866549084a2bf108c44b515d86a201f40d14bd795c613fc56c439b97ae0e6a8adc4ed1c5d44f61a4913ca2b32b6c4b58103146529ce2998a7288c714fc2315157875a33da8aac135228b45145c25153803e102a8a8c0e10d35453e0d48120a29b013c1f7514b808a045a8a4c775228f1db421a51458b262d628a1c64906462e1a8a0cd19182a44fe00983f6a27b37d40e2833ca2770f1422391290c8d40d60e3851902d1117e068845f206944e607a8164a26f035486dc04300b5366620e8d9888af115c28b90daa26b0074899c02b07d93b560ea8e269137226c76a4e0d9b6638346d7472f8e5e2432302c06d00d61812898c76321413e7e035806906ea3e7a897c17303b544b63b183f8a25701ac0348ff29df301ac0348ef89fe70d1c1a04ed59fe624423d7c7af1daa21d2887c599221d44a6015802905dd449e1468ec9051d400e1a890029f9b0d247e6826f1fa13f3601681631f99412e13983491c563c4e1468e71819e02325c7c55f0cf92da621d85fc92e718fc337806b00ce412c14581f68e7b18fc337802300d60064033904b0e7a07da2c9c5930c7a2da45c78973170e368e21484f692e705144b94b8f92e6164c0a28b6e823f038408f4b6f8c9217cc5c34b69827225ca5a9c64f1ce23e3a5a8c4591811262e0278da307d91ec635387b092e7164c33686670c7a2d4426c8b5313162e1c5c7813d1ba22d8c2c88b951b2606a472c86f31aa205bc4b9842509ed262e5a884d90c7a2dbc214842d1c9e2dfa4b9c6490c9628d40818973131614044b74b538c9618f45b38b6d16d204f40218f1309ed2d462c986490c7a2d445b38b6d027a13dc21485f296a32d4489385930ae62d4c09e8b87170610bc5b74b53a24e15cc2c9863d09ee44a44248b6f16a62d8c038c0bf01c201c2894c429084e2e525b7c6490be52d96020822d041e08ac33788491bba0a2a5afc75f0f092d462c9866d0cce15ac2c8912916a22db472f8b6496a3035c8958ee91092016c5b78b51005e04f405f81771f822d7a894c66d0cce16442b585930c9200dc894912b109217cc5c38b53027a02fc0bb8fc116c544ae2c9840d085e14145c38785027a39546c98b62a25319245b6842f0be5449e3258b24a00741bc80141318c7a158409884f4a24b0a5411e51238d5a356a57cc1ad1971) (ReplayFast.packedGroup 6 0xabc5d38c690ba206f44e2435d81ae121c0908bb322fe2e8c04e8e5f174a0d745d586d3231e2ec405d8ec717d60eb420882af174e2ebc5df81ab211a02668b28099173d0d766e88e5f01ae121c0908bb3013a2ec41d6841106ba2ed403680bb175a43648bf8ba3018a0af45d2813d173e06a42fd847f177e0ae415a8ba70512094c4c945fb982a0fda1aec12117662ec420890d922fe2e8c062806508ee2eb409e8b9f03524502090c121003e0d745de86bd0be3007c7728bab21b245fc5d180c5077e2ed403283b717622edc232846f177215cc20d849f11861dcc8b5876a86bb04841df8bb5076e2ec41d5835d176e11bc5db841d078245fc5d18bb90ae6127c3bb87571c862e946ee918086bb048406b90e28243124481e8121174e17242e08bbf177a187c1ae8bb68a57027414882990be10d765de889b013a035c77490a31d8e456a090c49109e22e7c276903d0b4a02745a78121176e0d741e0852b177a16f42dc8bbf054641cc0068ba11a4e2eba295c35d02422edc248917f1746027444d81bd0a560a4414a85f1a31a2eaa295d03d0b4a13c45cf81a9044a2ebc1e08c2720e62ea42fd8ba086bb04845db917f174613c45cf81a9207a169423a8bbf112e2ef40de82250cf62eba112c2ff1cce43ba0dec25504ae2e946ee8baa824345fc5d1849109e22e7c0d4903d0b4a027406b80a5177e225c33d8bbd175e226c17f80bb02420ad436a8ba902531a7c43040a5a2fe2e8c5cf81a921a6089204ec09d081a0d745db80a91772436c20d8bb0813b2ee40528ba706ba2edc04e8473177607345d781cb173e0bfc0e08ba3038e348c1e085730be23b4a04ec35d176e069404e8baf039207140e68b9f1a462eec5dc811d0dae1d0c6b4409d86ba2edc1e08129013a06f45d180a5174e014c0d282a11dce1bd42958b9f03962eec2b881df0be302a405a838107060b545d5452b814a2e9c1ae8bb707820fee150800c813b0d745db83c1014a2e9c030809d1742070c0e28b9f001a2eba0dec35d176e0f040528ba7034a06f40dd81bf173e2e846918baf00c20a8476143c1818e09ea094c5a502522ecc1ae8bb7014a2e9c8bf8ba3078210a42128bbd17622ee42d48573177e0fec1ae8bb7014a2e9c02981a50a56375c0948bb3077e02945d382a105362ebc5d481c5039a35aa295c35d176e2ed41d79149093d0f068bf8ba302522ecc1ae80a5174e02dc20583f1076e0f045da846500ca04ac5cf8bfd175e07140e68ba10a562eec2858af087f7018c0328ba91d3a2ed2094c0a5174e04a45cf81c9175e0a840d281c3174201841ae8bb7037a2e8c06381cb1776014c2388ee70eaa0e5e2b8854c86c3103c39d4129977209ec1ae8bb7082a11c4063857302521b5c3bd849e86bb02945d380a922fe2e8c1b08bbd06ba09545d68ba51dd204f41fd8b9f0eca37bc094435da2fe2e8c1cb86d722ca2e7c094c0a5174e453c094835c872f1da41cb83fb86c22ef40528ba7081a109c2158bb3176216ac1fd439786c22ef46e88bb11386107c5dc4361a2fe2e8c0528ba7169e0d845d58295018a0e5a1b0c42f016e02a405a82d1180212dc1b090d0872f10bc0528ba70d1e2eec1cb899700c2002c5d081c3038a2e7c5d7874105fe17c2347c68f03962e7a347c1c7174207345d780a5174e0bfc75485f19c7e17c21cbc47d072e2eca2f8cbaf014a2e9c72f8ba5040a10bc05a8e610482094c2d28bad1756308c600868f0be1265e0528ba700a606947738def22ca2e7c8bf8ba3014a2e9c3a08d23038a2ff45d74741834a04721cbc48108f22efc5da83bf112d0d7617f8bae8623031413dd17f174504a60d281c9038a04a45cf40a5814a0c44779414fa2f22eba094cd2302390296779917f072e02dc5a781470616053c4cb80a5025246445df8bbd2342464a0a7d17f028e2e7c77982fb1746453c36786d50db61d0427c8bb31de60c2c18682fb22fe2e8c1cb80b5038e348c0a782151afa09ec09485a50b322efc6ed85ca829f071c5d08baf17520d14193835d029e07542ab89b69de7069405a82492186080c5d4812b173e3bcc0e681c7175e2e84691811d0d9e39b41314ef3872e02d412480b7132e04ac27c4397872e3bbe8b28b9e872f3bcc05a82490056007412780a900b60e5c8c885c9084e2ef48ca8bbe872f02d4124801d0152016c206917f1746430c5d48063041a2e9412785a5034a2ecc8d385bf177a09645d68bab072e2edc063847107fa45043b2829d1bde2ebc08e81c51a450e5e05a8249218608346008eef072e0a328d3cbb3016a092400e80a900b6430c5d480630432093c0d28bbf08fe0a7c2e5840d22fe2e8c2178bb7018e4502779cef30b4a46b42df85c1177e2ecc6edc47f01521b445d882fb22fe2e8c05a91af176e10bc6ed8baf234e03145d68bab063a30028d7c47f075a031c20791a707f22ebc3b281c5039a37bc691909b177546b61228119177a46845d58259218a2e92779c0a9016a1edc125824f174a007401582fb00b646b45de8259175a3bcc5d551ada2fe2e8c3689191085e2ee45d88bb3176e453c6f890a4a3570b445d54129816a092c2df8bbd1ea62ecc12482fb0b4a06945dc841902522e7c09086d70ed20fec1fe8bb108e237445db51a98dae1da41fe4c97992e429a8d3c1a5054a11fc8d2cc1519ce018c0078ba907fe))) (q (q (ReplayFast.packedGroup 6 0x1afe0798ba118022eec28f8bb50a1216ec5d38773176616bc6b8460d817230045dd8127173e037c04b83c106222edc5d58bfd02361b3c3b6860c8b7716ec1588ba900c6027c1558bab0622049c5cf82b7175e06d406f8d188c1b03cc5d087731766142428f87b5176916ee6008bbb01e62e8407b80f5024e2e7c04f80df004e2d3c1c885bb177e17140a7825105f61a6c0da87c9175d16ee2dd8127004e09248d091848b7730045dd8021013a2edc243854f81ae02ea1c8c021013a02f41e080bb090e2eda1c5cf6519c9098e0068baf175a0e3c750414f81e62e84014802700c601945d4814f176908c62fc90ea829f123c2fc827d02c6113a07ccc2904620ffa079c0f30b762efc0938b9f00c21dcc5d9809f00420274157814f01f202ec06e8bb708e22fd207cc5bb177e049c5cf81af00c21dcc5d98051013e11b424784890d822ed45db876901f103ce2dd8bbf024e2e7c0d780610ee62ecc028809f17560c4430686c10ed203cc2478489176a2edc07cc3b322fa0fda079cbab0622049c5cf81af013e0184028860d0d821d0c35c8e6d01f22e9c0798bad05fe2ebc17d82630b762efc33d8bbb0d7e2ea407c8ba70416049c5cf85bb177e06bc04f8029013a2d3c33b854f0a9a14242858bb5088e3a9c192837f07220e2c5d186730ae2114c5db46bf824e2e7c2dd8bbf175603cc07c8ba705fe2ebc33d8bbb062206bc04f806100a2183436087430052153c284850b176a17e4227460d824e2e7c07c8ba701e60bfc5d785bb177e1dcc5d9847d0cf62eea079cbab04c61dcc5d980f3175e3b7c5d58311136d03ce131831101f22e9c0938b9f0f661dcc5d98021013a03ca131c3110b762efc07c8ba7024e2e7c0d787731766037c01480b905760ad45d78ba905fe0c9c13189b702aa11dc2848bb50c2e113a2ddc0f9174e049c5cf81af00c21dcc5d9847f0b7621d45d545bb8b761dcc5d980f9174e16bc0938b9f05521f445d445bb8ee62ecc07c8ba70b5e049c5cf80df0042027436d860d017a0f0418885bb01762edc5d582ff090e120c5d78bad17762ed41c78f210f5d18360938b9f01f22e9c3b98bb308fe06bc04f806100a21afc3c585af0c191b6e3b98bb308fe03e45d385af024e2e7c0d78061013e037c17d869b0b771dcc5d98127173e037c010809d017a0f0405d8bb7090e120c5dd8bf9176903e601380f90b760c447058baa8b77052407c85bb004e237c4db45bb8ee62ecc093802708fe2efc15c86e104a103e601380f9056e45e412440f981f22ef42dd83c106222edc04c8baa8b7716945d780f9177a16ec2df86db0ee62ecc5df847f136f049c5cf8061035e037c04f869a8db71dcc5d98bbf08fe049c5cf81af00c2014404f80df0052009c17d8af117560c4412490c30d721b0405c8ba90db61da419381550a1217fc2278bb507660ffa07cc1490ee62ecc0938021013a175407c82b9136e03ce236847101e602ea4dbc1270ee605242ea80f90572053c5cf81af00c2014404f8ee71bde26dc72640f9a012172c32080f88ee71dcc20281270242134427a4bfd824e2e7c010809d18451dce0148bfd08161dcc2138bb698472fac06e8baf1d8e0bfc5d3477380522ff42058429177a187c5df86950ee62eaa600c4d1024e150c27a4bfd824e2e7c04f80df08da1244245848517762ed45db81b700ca0f0468c4af1855626de01391a291bf0bec12646e185d23d32131c6e11d6a098a43ac3110b5e237c5d2862322e62eda131c20b04c51b8e2fa8646829f008404e80bd078202ec2448bb681e7035c5db409f813e1b8c0a782e901e62d3c152829d177e2ea42fb8f4e8dc7027c1488027049103ce04f8291004e092404f80f3177e0a940a740f3813e0a4406f80270dc612242498495091e2edc5d98bbb176a21d412882fb22fa03cc5cf909b1be24282079c027013e0a4443a8251169e03bc0798313175e41e44db48758c321b8e04f82910042009c04e80bb1c26092a2e2c5c50c8d028e4608dff0689027e1488021013a2e9c14a8bab231a2e9c1518bbf091e2ed424a8bbb15e22edc14d8ba905422ebc051809f0522037c013861504fa0c9419c8ba10a1621d437187430a9615c413d4af185462efc04e84891d9927162fb864693870abc05d82d5092a20624dbc29d1751265e23a82a50d75264e2b881ad176611c464b8bb891872ec45d983ad08e20154036840d0782027424688c3177e45fc5d180d5231a3b1c76482ad174e2ea45d785af035644b48c448c3891a0274454c2af23191dce21491868e8311bc24f469589260274157918d0032226c7728bbc804b019423983c1092645fc5d1809d17fa2ebc15d8695175603548c6802511362ef234ac05300ca06b423985730782027414a86950d822fd468c816f0e86435c5d0468f81aa3aba04cd17f174610bc06e8301177606b404e918f0e0a2efc240805b0da62ec472f8ba50b4a1d045d38205054602645d98dcb207e15ac11e8f1f0e0502668bf8ba306022eec0d680990d1e22a23a0c0dd085e3a5c747831d17591c161578e7e8d1f1c148b1435d853e0992180cbb901ae121c0908bb322fe2e8c04e835d177a226c20c80bb0d1e2eac06287410cf60ae415a8baf174e2ea40d58383037a16ac61287030dea0c040ef474197562ef43108bbe8d1f121c06b809d177a226c05d8bb31d8e) (ReplayFast.packedGroup 6 0x16ee1f28dea8b5f19a4235439187222cca2cdc4c5195e44042718113021a101c81b8e508a57097c195439187223b121ffc35103390e9e267840709ed07a6335867103d10e461c883a707fe2cda25cc289051e19c41a48f6308cd07ee0fd858887ff0ffc29b8b0e87ff1a2430c861b0c9e23ec548855505060df487280ba878331ac19e43a7872219345a043918c9a193c30786170c2a23e45478b350aaa1a24141837d01760e4458685370b0d0e4632684ab16190d8e64785750c5e12e21aec48308aa112a188c06d091a3532180c1c71c6509fe172905084f7167c7f4425587be32aa124c2730c0509062208602847f0aec6ac423d81d242aa11dc34f0749083633490488417031c5ed41bd88ca37e4298846a813b197c1914011813a0044429414f8156092204ec2ff0475026628c8166804b430c71b828c801b06f42d2814f001a082c5d5400d829e06f42d28099176600345df8025177a226c04e820d176e12246e880bb17620ae415a8413075a2e9c5d4825718be3092106c025230d06f60128bbd116e02645d98025177a06f45d385ab001a2efc44d809d04162eac3158257176e12246e880bb17620ad42098ba922ce3092105c099176600345df8025177a226c8bf8ba3013a025c1578391176e02ec5da83c108e2105c24a83b317760fe42b88dd8837b00345df8025177a226c04e82b91e46053c05d8489176e408c31591aa829f00946c04099804a2ef40068bbf0d2a2eac04c80d71ec102660068bbf0d2a2eac2498025177a226c8bf8ba3013a02ec14882b9056a0aec5d38ba9175e095c10580990b4a08f473c871b058d02660068bbf0d2a2eac0128bbd01323d82006c025177a00342d285a7176602648ca40a580b633bc8a9409981ae465a006c025177a02640528bb71ba22ee40068ba7029e2e9412a90e0829f02945db8099176611fc0128bbd1ba22ec420983ad07f21d9c34f800d174e0a8c0a79173175645945d68b9f05fe2ebc156868e829f035c0128bbd047e218412b825517522eac5d282a904fd0036006890701322ecc23f8025177a02945db8dd11762104c1d683f90ed201548bf8ba31afa2ea414f81bd1e161b041888bab1af6053a0decd7d004a2ef475b8ea317560a245d282591335003604c8025177a181c44d800d0ba206f4020820d005a166c2e541bd8c0e009404c85d1177a053c8cf9192829f00945de80a5176e37445d28099176611fc5d88413075a0fe43b08e6d1752081c1ae4099813212145db80a5804a053a04cc025177a02640528bab04ae09645d38ba50243083486240a5813200945de889b0a5645fc5d1809d01aa3b248c68ec717520ab45d38063041645945d78053037a2e7c0d5842705fe2edc12083c11cf2265a04cc025177a226c04e8099174e02945d580d51d8d02960129170813300945de919301322eec8bf8ba3035a12040128bbd113614ac04e80d51d922ea46128c270e060f043aa8bb7084e3b0425b4099804a2ef48bf8ba3013a02640d58ee3175d02660128bbd232600945de889b0a56027406a8ec9231a2ea41568baf01320bfc7774099984a1c0c39f86ff0eda0354006809d074e0d8c5d083251c66142428f8bb508f645dc21b402581322edc8b28b9f02422efc0528bb3085216f444b83f1005617c45da8f5317762e9c0128bb8814b02945d590d901322edc1e0917f174645945cf8bb901f311c40d4841501f2003c8a04121814a2eac04c918281f3105413d40a5a2fe2e8c8c780f9014a2efa07cc099176e45fc5d1809d0d2a0e445d99131176902963698bb101aa45fc5d1918f01322edc07c805b003e2ee42b9841b014a2ecc09091910b1216ba052c099176e2ee420d8475078245fc5d19165173e06a41f99131075a17ec05284f881f31b4c5d88099176e45fc5d184291766264c8988bbb11862ed2052cbb5091a14aa04cd165085e0c040528bab013213e2052c3ff0baa03e45df9165085e035c02d801f232202921ffd0d90622175407c8bbf085e45945cf917f17460c045dd848103522ecc35e801d008630545d89163075a2e9c1ff85a511be469204cc485085e02648a98ee48b5f270481f8ba68723123c454427b835217ea131c471081e33820a7c61f177902960528ba6825311fc20883ad0bf5046e2de85ea81f32ef45d686bd085e007c09e8897060213e2079c3b722bd037e2598537096d027e1c181de812f0374382400d969e00a43b98bb301e62e8407a80f7001a11b423f847d08ee2efc5dd8bb50a3e1b8c227400d84f6003404b8bbf029e30045dd8391024e2e7c04f80df2071025e6008bbb001a0e440938b9f013e037c010809d012e2eac07c8ba3035246342468bb500ca346207cc00d18022eec04b8bab024e2e7c2dd8ba70722027c3b98bb30b5e098a04bc773176616ec5d385af18022eec0068391024e2e7c04f916f01f206a413d400d8b762e9c3b98bb3024e2e7c04f860d012e1afc5df85af001a2ebc15682b317562ea48b78623184a2edc38387691ada458c5da8dcd1761025e05c85bb174e30045dd87731766049c5cf80df012e0f041888bb717562ff415782a902362efc5d486d50b5e04a235fc5bb174e049c5cf809f01be0aec15a8baf175206d417f8ed88c1b16ec5d38c01177603cc5d08127173e027c06f851f176a019430686bf177e0aec5d781b51d85)) (q (ReplayFast.packedGroup 6 0x3544e144c18bea00241a88b1d11c2238c4bd814d0cd61a042a1883d05ba05ec037888507121d1c38f87330f221302442c66b0d02150c1a8800912f617d458e814d135a313439a87370f8e1e5444249ad857a097c144821f1d061c743938e110f9e2216288862f135920f616e86e90dca381c7088e7309833a0c28883310982081c44247d38ce203ec65785f506a22a8416e866b09fe140c4b68af7118a04040ea814d1a620d4c1ab83590d02150c67783890f4630e441e86e90dca18bc70387c71ce6195c741833104b21f4a3d1c2bd0a860d444b685f515ee053416e806f0c5215e43d1871f0e663a0c830833099df07543a3874d0dce1e443cf8c390a2615e40618cee9a6342241c34d298bc225c2692c6290af92ac63388cae954303ec3388caf154125662f08f428537256414d84d715430d244d7c3510012194c5fc49598ce20d241a8829b01f626bc6578958935f19c41a6834906a20a6c451864f05f603ec32980090cd632bc55881d51542195c4d7812b17ea1a3c88349af85f60d241a6866b135e19c41a6834906a20a6c45186250af21eac3a7906695430a6c00483490cd60d341a8867111462ac40ea82fb0f9a1f3c3cf874f1c360e241a991070d82292e2a186290af126be2a186c0914703ec4a98a19020632bc550429b869a0a6c45189af020628c24d7c351069a259a451c34d053603ec33886a7995e2b6214dc35505be193c1a68a4b0e6636bc86686a7070e228c3a48f170e5a1b3c1818e6d053634a2353c2df0c9e0d543298d25060a1a9c39687cf0e9226ba692c1cf05f603ec08c8bf58646051a525c3550c9e1d1c3e289af870a26b6313865691e7193c1aa82df11e60bd461e871d0e4e1c7c3948e730f9e1d1c5258e890bae2fd24b0ca271a622582004c00906920d34338866b0aaa1a0469281bf0d8124764d689af19322472653c2c5135d265e0a68b2302062942004c555001107a612f8ca6801317d40f4812d0cd619c42c390e50b1613e46f4848500121a04762837b132e34ac00c86030c3a101402d4d7b9e1e35ac81b4d71872230f26b6d03d182535ae1db9100993305340818c989ad305347f28e869a47348c3794a5d94ba421c50c4d599baa0f1427b473f8e7e28cc5709159121134c60818ab69a4f283c4a1810314bd129e2aa8f18801319ac72e83bf1baa37e4253826d0bfe184c0044d239cb23c5a677c46f0f7d05e60bc86e90dca381c7088f2481b71a040ee80db1a492426484887a99c338bc7e94ca7857a0a22642c0bf00e931ae1aa90cc844b06d411245f586a20d242fa8c6a984b294c49f81d514611b7e337869d063517d626686710cde19ac2af8b8f1d321a04612837b0a46123c36f85f5190a13ea635c349069a19c4335855f18d63a6264dc4cd1e4e40ac1004c999c1223e264bcf370dd1309e266855f184d323e559908712b932162e1861c98d71a040e286c098d3198487c84f6853b0a8414e8cf498bf2d3c6574c29899a309e64286df09e93096266855f1d321a0432381c52271308e4b3810315b130064b88a3b160a3e2c57f4bfd931e29645a38b4d1f162cb25fcca2515662afc4ae8f8b158d2fd6866832b1e2e38fc61246e38ace34c2294c6e30a512f6e07a816a969f0434089802c9337069c5a740db81b6266a07cc0c701f12efe1a48c98977b0d3c7dd409181a202425ddc34f1e892ee606e88de83f712b40fd436188e20d825dbc0d51d1d117e2bf845e815f02bc77f4bb58b3244125d9c171213d163629b858c8e0b1a2438245f1830217c25d8c05f219505b60e1816c975f034488e4bad86ee418a5d5c34b209d2ea61df8f9c974f0dbc7f74a798a6229e21cec5370739078629981e0974b14fc7fd4ba385ce3eaa2c6c6910b192e8664d8d8a973f08ac116820f21f52d7e0668c08911322246648cd48e8b012c3a24b4f817e44ba008ce591cf2004204cc1c701d2062404c4b418a3e37b22a5c54b0f321bba15bc41322ad093e15b824e966f07546cb4b0f8a7631fa586c5311d312bc62cb8fde87431a2c1d04adb841e43aa548c11307c6139a547c58f09ed0b0e29b82c2938312f443d8511136f03ec7ff499b891208fa4cbc283047e3b124c9c37b0cfd23ee87284b30b0d23e6081817891bf122425b455d8ac618547b244438aba110c05d85618ac229ca45bc60f17bd16762cc859d04f922a629d84e290c30dac3e4c60f1e0d0c9e67a832719fd1e2e1628ed687430e8434047738ee61f244308a03133222a43c58ecf0cba0c7c50489e913da194411c82db1e9624b445b83851187387418148b793da19241aa89f110fe27fa454c5e913f10d961b282e5194d21d61a990cc90c32834429c4ff14051f2650187c909fe28323e8c55f106d14ae1a9852a8f931e2c3d9c2c513311ebe2af84cd19411e2e66589f28ee713f45014767806a0f3c86380728e7f3ff456d47078352076a382c5590e07186433e43a18d160e8c1d0905f0cfd1bfe3998791201e0cb2371c16502d6071c29146e188f6466a227c46b0a62113c23246db8a0a1e143c4875f0de60fdc050809b03b51b5623e856f07ee2d7c28246c19e321a0235fc4790ade152234fcd511c7a34b234ac19f008a0672347c1bf040202ac1bf460d81d2059a2f8c0e90376059a2f5c04501191766301828d091e22522e8c5d91cd1172e13983490519) (ReplayFast.packedGroup 6 0x3ab43a3863116f90a6e31381d50cb61f343cf8d2484c30d242818aa903b22aaa0f4c17f00de074e08683490cde40cc3a28b4f04360a220b5c0fd001217d41a4834d0ce219bc335816b03d2288c50c8a2103a6287c2628caf09c609842818a1b03b22872130c1d505360e1c79d874d141e1e7c13090f68537216c1a982bf141e36cc3e686810f3e09862a18fb083a7075427f81d30f4a3ec43c185430e9e3fd20f4c00914a600242fa8351069a0a6c0f482a7146e140c13042a783b228fa0f4c16b0bea0d3414d8a2f03aa002407e8a430dbe1e942be862503d10a6e335834d01fa05ac14d81d5054d0afe08984c5220235ec1db864319c22d3a153c34d14610a6e0a68e270dd21b9437686eb0efe39cc3d5874d03a60a6c51682a70a8643dc50888750d010a9e2bb850314510a6e1c38389046b0d4c525868083a713fc43d416b80120d4449e816b0a0613fc49a893903b224da0b5c16b0f8a335c32d416b8cde19c41a6835101fa0d2449885f5127605ac3f3877d10f624e42628caf2202043408984e3076e130452c416b9266246c329892f0646193c1aa8db30f8a1f0c3e7877d0e521d3c43d907d070a24e412984c5195e33c4083c1131a9503f61a483510bea0a6c319816b0012194c29580fd146a0d3455086710cd604b415381cf04c221245e989330fca24e449a893d0fc6246c2f38db503a6075c3e287cf0efa0cbc26d80e3079600e41e68107126e1b0c234846b0d2610cc24b823506c50a9e14d834906a217d40b580090ca614ac07e8a35069a2a841538261057e32c20b5c16b01ee00a42bd42bf829a051464f42a781fa0024329852b146a0d441a68933126a24f42f081e884c328bc526893b146e26940ea85e703d108d62a185450d0219f43b583530c0e0afc1308235054d18ce14d852b001217d41a880fd069a2a84335868f0dbe294c09684ff145a24e44d186f906a619fc34086070f1612ec319862f0f4613dc77587cb07e629243ce85df0b611e2e2a181d5029a14443c587968f4712ec3178eeb0cae177c52446f983aa05341c387470e921ccc3e3832d0c62220a36fca4d09fe290a347c52b001203f42fa83510dbe291449e868f14991b7e295835101fa0d343d186df145a1be449c47a38bea0d4407e834d145e24ec37cc1d519ae07a236fc29b025a03f4550866b0d1e1b7c32d832f0f8a038c3be84db0072041c361875f1caa3c5c649842f085232441b08c868dbf03f466b468f853604b407e8aa10cd6053466b832f897a196c3e287330f22144461a854308661a046f48353065e097c3018a58853703f414d8351125e14ac509834d0012284450a81d509fe07a42f1899c8af72f6c0b48f5d016e071c81381c50dbe102a260d037005a168478740fd81fa0d441a684c109ae308a260c4c10a5703ec55844c1869a2b6407ec0fd01f619c4657810313a217d400480fb154219c465780fd02062c940808b1f03aa19ac0a68d3106a60d5c1ac88e70d02150c113ccef178d082632685df0cad04ae0ea8bc681fb0d4433880fb195e25f40048351130e03f41a8892881fb03f4095810501fe2a842f184bd0cd60d4c340854306b20d5c27f82dd0cb63d5c0f487c50f961f342bd822107061ccc3be87910e121e7c77d84db0a1e15d41d7846f04ba014c34b40fd86a224a407e812b8bea0d444c140fd89fe2a8416e80fd0bc63d5a07ec10501fa103409585e3097a13fc32d87c50f9a1df43c8879f09b6143c2ba846f114904ae07d865300120d441a4834d0cd6150c340820906461b04347812b028d082607d83510cd6150c34084ff025a32347af84cf080a082432d81e90f9e073c2b8874f028e0e141868dcf04a6347a104c5df131903f61a880fd020617d44c180fd0206041407f87d30982002433880fb195e2a8416e8653097a1e8c32d8f570f8a1ccc3be8efb09b620f41e68209118a0d445fe866b0c1e19fc29591188413196c3e7874f0f9a1e7c3e283510cd619343de8209100e1a4c37c8e2520d6089a462c351131920f61a88e768f4717841a885e3124103f633880fb195e0d4407e896d0bc21f4c260865b0f9e1d3c3e6879f0f8a1ccc55082dd1eae00dc1a8867101f632bc07e896d0f460d4c842832b070a038c103829302123c7436147a38cd638920f4c65b0f9a1e7c3358845212a15da07ec7d3098217d433880fb195e19ac0ea80fd15ee178432d88450f9a0d4c3cf8fd681fb130455087d303aa03f4080867101f632bc335814d1a620d4c1ab835903d2178446388c50d02150c677883d07121e8c61c41e983aa0b7432d8f570f8a1f3c10f86e70e661d3c61c8331071201bc0f447d38ce203ec6578aa1001217d41a887d311c22c740a6897a91c300241a88103130d22162f389268fa7002433880fb195e0d4426085f5154219ac3e98353110a040c4c084bd0d02150c28887930f8e34a432d4885801219c407d8caf16491f4e73a90851a621cd439b87330f8e1bac3ca87470cb619641c282590c5e0e4406285110a2a06b423c854d0f361d0c35686f71ab6076c63b89ce898319c407d8caf154200242fa83510fa625bc2808b1d12f6053426090850e661d1c1c282c5139d13063e9867101f632bc1a8800912de14044bd80fd02022a842fa8b1d029a239414d865314de0d24335835306ae441c33f8169098205dc1c188491796))))) (q (q (q (ReplayFast.packedGroup 6 0x5344b545e78cd60d341a885f502d6074c33883490bce03f41dd814d12cd179e7fe86328777135c338866b07761cac2f38ffd0e7e27d22f3c4bd0c660b744848103020a03fc2f38969128a1fc469c86510f26247c3d382390b2e1a3e2ca8d428c67254c4518a5d0c63215c43d45e78a862424081868112d225141a986512102247a1ddc4bd0e661df43c8887b0a22228c2a187ff2109074e1a68a31069205ac0e980090bea179c1dd426184c2197a2f3c66b0bce3ff44ce89a7134a267c0ea814d065d179e3358ffd0c6109867fe84c504ce31a413090330bcd18c61628a250c621d1c1c4838503aa0d5450a46318e6618c45268a15029a31aa318c2c503aa0e243a4872d0c6118b63168ff10af118c650b90e914ad179e211903c87770d241a8893102d625040e9866b12360b147fe892f02470d5409190e885370d5446d90e884c313142f341d381fa296a0b5c66b03a605ac2a1829b0cf905ae07e82610692074c513816b0bea29440a6834d1466002452a81d507761bfc68d452b838e05a21ddc66b06a619fc14dc60f14b108d639a87370efe1bac3ca887b11f215bc69c41d3869a03f413081d313ea05ac2fa8ae1029a19ac11a8353210a1cdc577860f0cfa2f7c2a1843318b508d633f860f15dd074e00480fd04c205ac1a48671077614ac2628235158622bc0ea829b14ce1fcc7a48725057a1bac0bf8caf00de074c271429b84c203f41a482350a5622bc14d42358a560eec00480fd0bea09840b58235120a2ce40a6862705362a62313c7f31c2e31aa295c3bb001203f42fa826102d60d24563866b1d0e1c743928e111ce61bac1e6814d167208d60ea8e870e3e1d1c392879f0cd6337c11a8386879b42147978353167228e47ec43bb801203f41a885f504c205ac1a486710cd603ec08182cd03aa14ac4b089971a620d4c33f860f16610b366578b2884c305ac004834d0ce219ac16683bb04c20f34318862701f6040c6578b250ce20d34004816b059a0eec130866b079a18c431380fb195e040c0a681d51a620d4c3e48b2c8c4f05343134631829a18cc743871d0e4a384473986eb210a389c1a98ae30cbe15bc69c851109762b641338c6901e63c1a1e6c261077605ac1668009069a19c433583cd0c6218ce07d81030d4d18c6571814d1c5a2424743871d0e4a39cc3cf908506a618c47128ac88c6337940a18cae879b0b340b58261029a0eec00483cd0c4f189c7048f2e8c4f05343358ffd1d0e1c747398c6b15290f360b583bb001219c407d8103195e2c9433880fb195e0eec0b58103059a09840a6866b03aa3ff41978a8484c305ac0048349069a19ac1e68aa5157e38b40ea8aa904c226e22f3c66121f213d21e6c349069a2a940048349157e19ac6f2816b1c5a0d2433881d513722f1c3a6879f15522b1427e849d0b322acc2bc8f0f21f2150c85b43bb869228941a68a31069a0d44004816b0cd60b340a68c25065e3ff450b432f86aa1cc463542cd8bea0d3456f80090cd619c41a485f502d6293c7fe8b3303aa2aec4ec8a8d058a3d2c66f8faf163d0afe1aa8ca682d70d4407e89910cd63ff40b5429b8ce219bc2cd4261858a12746cb416b86a200244c3835101fa2644335834d06a2259c716865f0baa24a41a8834912ba253c1aa835112e20b1424e8e85070a097c3a5898f22321a8c88640fd80120d441a680fd02d6098414d832f057e2594166891e857f0a6c0b5826101fa0afc1dd42a7898a0a9a166c2cd1b690eee197829b04c205ac07e80090bea0d3456e814d0776179c4dd43bb91762b7420682dd0ca619c4337866b07760f3451e859b14d215ee3278c3c879b0b743358e870af61c743178e111ce60f321ddcae50c9a194c1dd857b9f063a1a1ddc40d147a131465784e31dda0edc1c8c6e308150a9e2719101054e43da197c29b02d6098416e80fd0bea19ac743871d1c2239cc19782bf077630f43178391029a0f367ed832c8777178414d42bf9d0e1c9c3e782be865f05ac07e82611d0e1c9c3e7829b00120d4419783bb1b6a3e1449143bb910a25ec280865a865f05ac07e8261053623cc16e800906a219c4337832f100a22144a68c3d0c9a166c4c4432f82d603f41308e870e4e1f3c14d82bf8a063efa14dc16b04c203f42fa83510ce219bc19783bb11e60f3415f829b04ce32bc0ec8949101615de0ec83db07c604342608b18853713143fa829b128d0afe2628e870e3e1d1c39286eb0ce219bc70d8ed506a615dc4648a71195e0afc271457783b22c2a1e6c16b01fa09841dd8e870e4a1bac19785f506a215dc76a83cc8aef03f40b5832f06a23e144be43cd8cd63e14743871f0e8e1c943cf897903aa386c11a8cde87770cbc0b580fd069a3e145668ad903b20d34569429ba20243dc14d84e3076e2e8c81e4363897a3f62197c16b04c20b7407e80090bea0d44335898715fe2ccc0a68e870e3a3844739832d06a61a042a18511097a2c940ec8b1084c30d240048261157d0b661628e9284c30d2413089ae854f0edc81e426186920d341308aa4853713146579101169e0edc271426186920d440b580fd0ce219bc130829b0a0625540ec895685371fbc2628caf021a044c271829b0f8a1c7c17a82d905b640444a190f722020eec81e84c103b22c6214dc7ef0cb236cc32689430b36257a130c16b01fa0754130829b0712) (q (ReplayFast.packedGroup 6 0x17c07081b70d350ac610a82450262171c052830b05620cfe3318e6b170d0c2e10a8219062604c40a340c181822fcc0648be8818303040618d3a843308642e38131042a091409683150c7e0ac40a342bf97ee05dc66942b1807e0afc053805a84330854123813101a6016c00c84091a9a415a10acbb70b92048442490c305120862098c5c9042a0074729813109da1a12098c215003600740528131067e0ac4861830b0d390cfe33586710cbe1a7418582ef105e0c8a158c84902420a3436f42198b8e1202098c215003a394c02b801b003221240a281430b8e172409082190cde19b40d1813105620a342ff8f7b13fd0ac6424866f028a050c33681a30c7e085400e8e53003604f42e490c3063a0ac46de8dff067e2f7c78484f4856319bc0908e97051d04c6336863f0cde1cb415890c3026214a429190451ded04c6245813121451cb62e385c9067a17fc2948f7f185215446f0846a842b172402d80a7042a009c268814f1ca640dc34e86670cfd085602d80d5014e2124090802d042a0a2436fc5c70b9212062ff8a0a84a311d4240847b1b3d0866212804311e20edc36f872d081602e41288217043220ac899472d884a1b7c5db804302420edc1f685c911e21314396810d1c5e00b403580670c0a0a24427472d87da302c1f5471b9eca0dfa36fc043084a016c1db8425008623c405380ad206e102c12285c70dbd104e2098d988bf736446ce840f1b4d098e1d6826322420f42007d141001e17ea28dc05f00ca2f421e2c51b091a0f121e0c3c11c651c3e8d4811c8dff0d2419e46f98a6a13aa36fcfe920b11a9e03087c08d270eb4347cbc30ec118ce5a784e687a7136401c83d28beb1a2483444d389aa134c01645e7828635ca06dc68901b511862308c088b8309242478c5c858f011c116401185fe0b1c14b80110e3516ce2d082710bfd15de1a4827305150f061e083448a9b123c84540a5885246442e0802b014a02ac12545119bd2173226fc06b1d790f360308ed08777071419b913886c702a405b84b686b3167c2d08b4e866b356485c812d0b3e21c42ff833522750bd63258c06859b35b46f4414f829e016a15fc03f22250a6e02183ee84c3133427a42279b5218846a941e98cfe417c34041d38332068c299904283a30f6453c41799be23c5a06ec0dd096d05ae3da8ecb2141052e345836b0475049624788908203052469840fd85d20492004c10106a203f44c8800901fa17d408083bb03a605ac1a4814b158619c40bc8b2903a203ec16641d196720534482862703a22a620bccb39029a19ac26b810318e21c743928e111ce61bac1e6414b81fa17d408083bb03a60d240ea814b03d205e45e789da83d30d240f4814d0202052c26b800906a22fe20f4c1d302960eec0ea80fd0bea04041a4866b11f21ba437286eb1c0e38443a6838706a60d8c0bccc711579052e0a581790692040407e88af098a074c0b58671195e138c0f482db14ce15dc15341e98ce232bc07d84c509c60d2408080fd115e0eec0ea81d302d6074417a8a670e4a3d2437582bd03d105e6338816b02020eec0ea80fd0bea074c16e8179168623fc4ed81d11526194411c83550bcd074626282a7195e15dc271417983a60eec0a681d50ce219ac69883530d02150c7d7817882970eec0ea80fd0bea04040e983490cd62c8c4768ab713aa0534698835306b20d5c11341018776074c0b585f506a20d24338866f0cd609840e8829b057e075426f8de50cbe17542888ab5136622747fe8a5f05b6194411c85e706a619fc2a6860702962f1c11c865105b61d1c3a4871f0e5a1e843f98f8f0b660404110868e8bcf230c1c3454d86a6441c33f8169217e051464a45118cd60d241a885f502d6074c1dd866f0ce209840e8829b057e137c7fe81d5029a34c41ab835906a60cbc48e887d044f1a042a181790202089a26fc103097a075428887250e3e1bac3c0874702fe23e426f838900de03040a480351bca01d43578e591e2e05140a1813d10cd14460818ffd1ef90afe1dd83510cd60d240b58ffd129e24a44c682bf12b90a6e1dd85f506a219ac1a4816b0536256c4c289251ffa252c15fc35521d21cb43a48e2085370744335866f0ce20d240b58261077617d415f8aaf164227340ea866b1ffa0a6c54042bf83a20eec0ea85f50cd60d240e981031ffa144466f8c710e3e1d1c15f83868a2329844da82c51e9507462fa800906a219ac3378671069205ac13083bb03a6074459a8ab913ae260458e8c710e3a1ca48748ffd15150746335866f0ce2098455f866b03a225ec4c484bd0a223ff44a68e87124e1c7439490e88a23200c40082dd020a03fc7fe894d0ca20d5449390e90e561cb438f87330f7a1d247c78daf0b2e165434c870f19f60e120e8c66b029a07445938ffd1506424439a89cf0e5a43a20e8c14d097a040c64c8c7103a21c743928e110dd61e0461a851118ee137c23c8035190a15343cc86aa8777074c0b580fd001217d41a88349069a19c4337866b07762a8c56e896515ce05341308ad718e2040c25e871d0e4a38443758781186a31dc26f843300de0f2c2348ad0877717d41a68adf069a03f457683bb0cd619bc338834902d609841a68ad887770d341a881d306920eec5528967029a3264638856f200e1c721ddc1d302d603f42fa835106920d341dd85e713ea) (ReplayFast.packedGroup 6 0x234610f8b5285d70d24175826f068644f430648cf86a202247b548cd91663e8452c48c9851a3dc4147425b97f6410412d47a38ad21e8a1b9c0c71f81028e1b980a28433193410c439788e60e5a3d4c0c70f511a760e2869c8f070d243c1437d8d120df228dc0610a3517662ec85fe816b02d45d648c7836642d2221c4cd08851afe0d686be918b03148c5420b835a082a1cbc1ad072d1ea623887a891873be47e648bb9f963f42457c37906ee34ca451c379208a1a02448cc3f0ace4172113c36b01b5079e0f38226848f0f2c123488585ea2c621cec6911d2907f634881fd07391c6e24384890e3521f61418c791d8921d67c5894e90cf072434048618c9e193454d485b9d063e3c5314857817629942b484f4909f012c016483d81a23e2213fc27f0635033e06785ea9067185422342ab9afa0aaa417c08108cd20ae83781ff069a0e92023c0470096068a37ec55f0df920162f185d7100a277a155c24b05560a1a405c0ab017212d2100c0ad016e08021bec37d0ab61a02402c4ff13a5200e6be87b7050d113e1f0844e86f70dec05d44c980120a32026c04d1de10f7629d84c909ca138c1ee8b4e899314ec2648db1169e0f9427542c7850e0b1c1454731863a1cc22e3c3750b8d200624a90028fff186c30c80ba8fdf1f8c32987ef1cd51fd620291008fdf17544f087e7880a443a3f1c5e313c51f4e1a4907a8f93133c80845918a6e1642222c4450bf9184e1a8819f811214fc0cf42478a7e091a308c6110c2602ea3cec28b04220b1a051c2e50396071c051831a8b373d7418d432f9066145206dcff70cfd02be06d80af0c962bcc4fc853b1be5036e566832f015e1a1c3e980da865f2c1419780db015e2c0c4fc87d304e60d243c586891f6e17445808aff0f92193410f8e93057a38aa197c79d12e1036e566879d01b602bc554897115fe07542cd8a75065e05240a690bd15f9166e46880af0b3614ec579459b8c960a9e2cd82a68fa7192c5798b0f13f11f265828a3b16a629d23e0c0ab1bbd1ef630786848f57055c83747a38ace02ea265c53d198213942658ace8e07159c381479d9c3202ba3adc21f06550c865f7864f043e0c8475646a59f1e1fcc335c21f0c6b03ec1954627a0660faa2fac37b0be9165e22088b686572f047c8848086430af424042e386a20b8a11acef5050d02be11a80af06420cac4308b0286571cb4190cafb06560c841958235015e2bcc31385971609189e345887f0b6317cc7358b988b2f2bfc51d8e771f090cae11a9019015f2bec56685970b6202bc343823515fe25c451d8e7703aa0cac37488f902fe27e40a4806f06922c0c2bb8fb9057a3d2c53a432b9c0e1fcc19546098a6e1e9a2d8c0af0d0e192411a89f918fe14dc5794597815e192411a868710fe2bca057c0af1802036e57985551d8a14dc06d40af815e14fc57940af815e08d45798c8906962c141908aff15fa12f42cb41e586be3172057c23505060de41bb86890aaa3e0476281dd10fe02bc80981e5091e185412d8a0a83bb3b142aa868903ba122447d40db91a2036a2cbc9f901122c0c64582731b663edc53a4385870a097c15e87ea865b157c40c423595e608d43d78b0283db14fc03f81ec86433ccc57f42e184fa43ac159867e848f0d44044902f034210cc7ac423595f627e42cb82e10d0e1924579834d1b8e0b0c5548afd11a228ec73b897115fe0b740a68235065a0c84123459785c22bcc55489f915fa19243438dc70d0e2b3473b8a3b12e20534313832b9ffa29d2170ce6b05c22bcc55488d1160a27e41a68a3b05ba0cac53a83a186da0c741d0432b9476193c61e80fb1ede39da170cafb05c22c0a171c08905190b865798afd15522c1456682e11602183c3d589f91cd622dc21984bd05c6150c2878f550f250b8e307868506a628ec16e832b0cb50b8657e8aa9160a12f446788cd0bae193417187ab0d4a195407d87c513f21df43c882e109b6182401c88a50a1e14542a18149029a19f44b886690cd602240d042e3960a19345548afd119e233430389f90f820b8479987a285c3193425e86a50caa1f143e587330efa1e7426d803905c218d42cb859507a22bc43ad80e31d6a0cb4198835704c90b863de85b105c60b841d68fde8f832aa457e835314760b7432b832b8f8a1f3c399874f065a0cac1c2814d04be0af43f589708f573ccc7628afe8f4f15543d2c0db1d891e8e1418afe85a30d24168478384e63e9c12443c387860ce460743c3888219ec300424199423c043208531088209041e1852689a7134c859802c873314b41cc455386be191a1ccc5530732036c3c147a18abe09823c5c60f21251e0e2a98d148eff0ddc30b867e8e7f183c33e47358abe3dca26ac531088232842938dc309aa0592398c36d1c3d1cb62f78aa68dbf0c34861469d867205a234dc52f197d171e1a58c188af711c41fb452985b615ea240c35101120a3a189c6890cfd0c2e2cc860f0ba50b461398ca5068218fc32186730cee3172158d05d0741091e1a983a084330d548408db90411085601f805a83cf187c3158d56826301a479c40c1842a091c06080d51d2e0b4402d8019007e04c4204906f025a079c0a340c1842a091c17d884902621724052821906260ac4069813f037e016c33180191cd602ec2368485092235e469f8bf71896320c0608d770532))) (q (q (ReplayFast.packedGroup 6 0x43c085827684f3057c49041f78a6640a41e141e3887e0f642cf8fec833b07dc0f181f3069e1a2c6e088af0561042e0ad810b033907de7e281f704f110e62b18438874714fc1a78e0121ba042c82142798a7e0d3c3458fc50ce60e8c1d48dc11b860ab41b8895b12ae009c08582790876447a4adc68b1b82380c4578c1e92ab14fc3ee834f0d1637cc31f88011b8237240448bc121ba03a44ab89550749255e8218bff0cf63282400c68b069e0dac80a8fc3106e200433f488f92ae223c6364957835e06cc64049558d0219fc0e382af1dc238cc28f84668e8b25043a247ab8f5615da13bce3b0bfe09dc016410f821e4002220c441203d24d62ff85fd215a24d24a0c02b1e8d24162d9844491e33a1c4db9084898313045d548ed84560da2457c93116d11b8e88b90c3176918061a482730b96021c040850100ce3f2445d88ed115e24c421d8600898309dc45d437b8c1e23c219ac5990c1e445c202911484831d4478841f5888209243c18641048103f658c8a4103ea25d41bd8b1106d22b4c7c58b0712822c2c262864b148225d40ea88d513fe23e4555906501f632f465790ff21ee19a481a83b70dc60cd407e840b07c613020fac36903ea17540bf86531bee17842cc860f1fba02ba0fac36915a625d41bd8b1114f605fc7c58b0703aa07d41aa8aab11f227fa1bdca4112aa2c643f7868912ea23541bd850d160e137448280ae92ab29041b4897502fe29ec32989550b8237dc294495581f6040c4598b0692a7178c4ec49518472295a2acc1d5178e2742022c04511910dee1be89310cfa19fc2ac837a920b15540fd482b8f1624123e4c54306a61ef219ac60f0e7e2f7c19a867e8a03167c3e44335891a0cd2269c0a710550f0e46084d284830f0c12043698fde140439887ef0a0227fc1b4895312ae0b2c4aa861912a125564ff836906d6255c4a982cb06e208a44aa49578fde14041a789ff05ee0da44a98371177625564988b1892a71fbc28089ff06d22eec4a6895186e20d3c82e8067224d25362b38f6492931a2c46d47bb834603a48214369963227fc3f785010d1625141658369187e183c11491071261140628089ff069a23541d04501939227fc4a68b19069a1a2c5208501129243f455588d512ea29ec58590f1029a1f143dd873306a6313488388db04be41bc1434933a0de24ca280c68b06d624f458c44dd8a0213724a6cec513fe40641418b1906e20d3430786150452417483780cb051d24f65df8680926707e41d245c18c1e3b12189c60f06250da671585cb1776019c04187ab06d21704321835f02b6329247cc273209624f447c801b003e1a6c4a58643126632924a5c2490b82111a4a4cb1112ea3e2c58347ab84e61e0c7f987d3091e1eaa4a3c5e3133125160f7823a92870aec1d248c180d201b429342ab86963eda121c2430555011602288c0928314bc479855f0dfa3e9440f8f66925f13143194245848a0c6a13fc16d04fd0c661b68ebb063a04b4718831920aa3d4c27b41158a7a006c08a8ace86cb0c741b248258e0624ba26ec103104a137432a44d18ab602ea078c4d101e124f682580490b9524ee4fd850113ed090e6be82430469230647385eb015609f22cdc59b118124e60db8ba08bb309c42ec4853941a214c50345b780d6019c05380b10b6d24de6db8f5d09e91a0e24484870d0524d621d80ba926744f40b3432984220ca21c5d1170f7a183c1c549318c2e185405d492f8f46439a493c21b05c12496345836f20d1247627f864d123924862208531181e149c320867517fd247e5a4899103aa2bb248ec2c51d592416344860f22321cfc189826d12090b4e29b82d30f4d246e639861c9213180c2fe86171a8120ce4198602920b156c1bf42b3856623fe2ff86010b3e111a47dc6150bf923e682580450b9522962aa8aca888b222c035835f088a00b2433c49d11491e862af8c270f4219a443386c091e714bc6134343868623b430648f18b3217fc6de85cc91db0cf40e2834288d719c4235846906c6035c72e45fb938e26ac66c4413882636144768d8f082a3622209c5fb0826363420b8d8691db106c2088d9a91cf3c4c14342798c0609e42fe48e3962a2bd246dc6152009223e0db8cb28f9310fc30145a98b323d3c3e4802c841b00a41f641d3841a074c1d245a78b4e16a42d58d668b4f340c2d38d0e84f30ad413c488b8bfe1804036835e90f702fc71c41e783ce36ac6aa86231b4d2116157861c8eb7344c724903a82ff21ec44788db10f62a5c3ad895114da29647c58a870a7605fc28181d914ed05fe7c58a8703aa222c44687e30cb621143e687cf0f3e1d3c2be8fb1071211cc06481b9052e1ae43568faf02fd236e43d8a7c8eb71d6c43d888e8eb721ec4f7887b14fa2a5c70c8a8709fe29b43f18a590cb6233c7ad87cf0c6e03ec3a7875b1ead05fe32d87c50dce303478a817e919b3e5c542487b90f6282a43bc06b00ce21da43dca5905b621ec466864f0fc630f446d898f02062cb246dc64f0fc6296416d8c3d01f6302a466c87b119a193c3f186570f8a1c7c46d8a58919b238c32787e30cae1f1438f88cc91cb212414748e390f600244bb8b130c9e2b543f18a5916a6087c43d8e93057a2386380828e91b725dc8438b0890f7193c3f18aeb0cae1f143e7871f0e9e2c643528a58848f21ec26d80fb048d) (ReplayFast.packedGroup 6 0x65c120c13518e9065e6838d090ae6031c10a840d052e065c65180e9038e3c241208166832f341c10a8d090ae610340cb8f1702f21b5c681878d0852101428388051a190a5e0d48d071a1205bc6a886f10d5a3c345f081851a46328a0bcc17906c1065e0cb821580ee08520cbc4c518f6065c14b84291a0607642068d0709ae01dc2f58be1053210b4680429986c200d434942978cc6131468681351dd6176a0cbc297095e0a641dd8d05081a34041d784d704ce065c5f08035079e1d4c3af90a1084e340a1ddc297073f01dc24184b4853310ac257829780ee0a5c68184851f790a5e60b813508a2341423b845d1b7e2f841ef813f00aa342405784191a1a330c63a81a9017e01dc08681111dfa1b4c6718cf900663c5435786ab0f7e396446282931e2e33fc4dd8cf484633c5c65141b9827e330a066c7fb0e89027e14c875280ef27d414b8d0b01a6330c06b8d070ae211cc21080bd093e1dd43568077019a30cc0698cc3013e02a40b781730f69033606b8d07052e342c0698cc30ae211cc21080bd006205dc8058072813f14241cf809f194603345f0817313bd033614b82310a12027c72b8ca3073e05bc0668cc302e230cc075914a813f1a74118839f02de0eec67f82971a1606e406b8d07017a034c66185710a92027a1cfc9df01ae341c14b8d0b08e602f41cf4549852e342c0d680d71a0e15c4239854a89db0154681439f8ae206b42a487430dee076a14bc2971a02108406b8d07017a032c069839f17c2330c68184f11a1231d42b981a913a630cc01f84ed0d5e1ac472c87890dea3c5c28287071946135c0b78f2889db035c2d18d06873f0a5c68080cb17c200d406b8d0706c21d843b686ad0b850a5e06b8d07052e11d42388d0f1a0603cc68680d713aa341a14bc29701ae341c06a84ed19f10a5e4ef8cff039e03541cf8d0901aa33e41c182970356032c5f0842101ae341c2b9805f10f6016445844ed8c4619ec68742319a1208c421080d71a0e02f405480cb01a62f84661857309da3404427816f02ee05cc6198ca3136e1834120cd050a1211bc1208e46909f032c5f080d71a0e13b46808d0901a6330c2b98421017a3c3435886b50dea1dec24f80a11aa115362788c7489db213c68180d519f208c406b8d07015a2dcc1db842509da1532427c0d71a0e11c40698cc31a1208c421087a90eee1dd43b1876d0d5a32ec2e1c0cb17c2034c6618d5b186602f405480730b8605bc0b985090f6b183465145c3817a02a46ad80730f6a275a14cc75f06c108c606b8d071a160a64118454d8c56343214cc56d1a1108c668582991a06032c5f089df00be015406b8d0708e6108405e823104163c42118c54d01ae341c239842101aa33e414b829319fe33d44f787770eea1d8c356823121423412118c0bd1e2a338c1078231067227dc03b454d9a1e273c34e429993ea342c06b8d0708e60a6435a877b13dd0a6668588cb0b8634141df80a701aa034c67c8cc305320a4c6878cf50a9a17e46fc8f151ab614c46718c3321e6083c42749f782e6328a2e1c0d71a0e11cc4f787750eda1ab42e1869d81aa33e22e1c0d71a0e2dcc14b8299052633fc6878cf501962f8478a8ce3041e1a74680804f01a6170c4da8cc28d3b391c78685090a1605bc34e8ca28b8702b405383b7084a00b420585c30335232e46589f581962f824f7c42101ae341c05e849e9197232c4efc0d31985232e68581ad00be035c6838473084202f46eb81cf0842035c02c85891195108606b8d071a12106c20a84211a02340c68680d501e6276e67c86231a1d275e61989b71a09275606a862b19f1274e0bb8bc51b25273e06b89c78c46341a4e1c62319f126ee6b18ca2936f05bc0b98ca301d2379a4dacd5b186526ce3438fb5185e19fa4d7cb5d0ce526b6324868710fd12060d0825f1ed90e1616e865b17ce3d5c1c287ce833f3a1c38e8e7305ba0d44171848104be0af41988cdf0292073c0cf49a786aa0402478c351051e0a1c04188f0934b120456d87ea93470dc488346358a66057c1684385843e1d3c31a40d98cd20d4403e80d922b9040608080fb1d0e1c7438f8e730e8e0e1417e41018a7e02241a88bc10342073c08042b18d1624f212dc4a10562096a09dc68d0b122a9c4d18ecf027613e24d1c8971bca133c09d84f48e2f104485387650e2e141a4cfc51f2171252e0b98bf68f6725044a546458f6627ca122c645048917d6382837d0bea02ea4cec0d30da119c610290f504a64492154c671051a0a3c1548e7a932f24b450381d513e526260278049119113b627685b88f571a2c1b587ab1279261665286430491260605580a906fd25e670c8c0b18110cde19b8d1c88fb39543af847d227e360a229c4530ce525de136828c92e302e475f4289a1863adc144420d803608324b7c871088d139e6d884e692db0ab4783496b849e42fc783491b8912246a4b4c4891f692596681847d1a15246e48d8fb492c3084410d495f8c921a1c6e347b79c6a1edc15c8f0692b70d247dc43eb89320fac273410f869e07bc08749578b3e0b3210dc21b11cd2486172837518a924162b180ba8c2318442ff48f184e207da457c63f1b8d05760ae890482170d2c29f810a8883010c1f6443b8e3e1ccc47843c38a7e021479f42b18a7e021479e4279887e00b213bc53f069609e47c684408217)) (q (ReplayFast.packedGroup 6 0x373472e8d0109b203940388c7481cb147c84e818f02da0d2c38c880a818700c466182311a1601d46198177001e04cc0e580730d8e03aa039c6f302f100c66848075186601dc5b98031077e065c68084d90186109c6e78073027231d40728ca3022e3352072cdf90b3201b40dd8e5b01ca184413a9052818700c40cb848b00de01d461980771a0e003c0b78175194604e40988c750186342c436916d0a3e16bc3bf852a8187030c239819481db0394784826102cd03961f8806d004e006c07b80f509ea16a48b6403180ea00c468080e501d900c66818d09006204e463a8075186606dc076823f9bc6342a018cd0900ea103407680e51a0200c4050c13918e900c668183ad00ea30cc01888b90142362c36786fb07a500c626c80310d1d06de8548df1214d03b66818d0900ea30cc683800f02de05d4651813918ea2a3c685856d08e206dc076423180ea30cc0188d09017e06b40bb856f0e2501ce03a8c331a1201dc03984511a02136424582311a16098425b856b02722be466142318a1201d461984f10a3e31d465181af111101ce24584b280271e643af84730ada3414245848f1a06343c30f917b0b5a15ec283860b0cae151c1da83cd1c1d003e68380c300ea30cc01880730d5e1d8c11f8d0d0462010c00780e3194601a40708c75002601dc02d8139081a10946618d091a0615cc78d847107f206ac0d685a719fe2464685423f846201dc368400f846201dc8ba800e847b0ee41f48dd4801f341c68184710462342411e81b9018601d4619803100ee01cc35786b50ec61b1c3bd8109093e1ea426b856d1986342c1fe8311001e10b4686862b0b4e0abc67c423d846201dc11e840d21b508f61188075186600c46838d0500ee2f648ba8d028463341c680823108363422118cd071a0201d46198d09042b3c3435786c70186136469680130ecd06d627881468093116403b8c0900ea336c22c83b900920fba007ccc517c2030c10a83b91a0611c403a8c331a12003c09c8cc31ab63a7c3d4400f9a0601b403a807718ea13e46098147091a0c44148800f20e606d46518cff1682205411f85fe842b340c20a8d088373103403b90da832b017c03a8c3300ee03840db8d191b160a4436781310d5a356c661418f9eba45a40b6418598ea01d46198d9322461b3a075c075186605c40718d091a5a03aa0bcc0771cba120c03a8c330dba1c340bc8cf91d920ab4193417980ea30cc07181a70dba054428480771cba05cc68780c503b634246e68d0100ea30cc07181331a5a15bc3618d0b0ebe13c423f8d0282e70abc15d8cf901f233fa099c1cf00ea051a092cd2d022f390436140f9818a3b6a076c0e118a103ae68080e5877237342288cc10535026e8538fe71a5901d604d8075027e41b204dc09b01ca03e46818427015d039607680eb005203e468180e51a0234245b9840d0836107c0c2409b81ca026c03a803f1842045a07cc07501f2039461040f9813603e45f08125096a31d2092c11900ee026c07c8be11f660fcc0728d0100ea2dcc27c85510aae002411e8583194605e468340f987e6026c03a856b01f2341c09a8c7509f215442ab85850c1a330c6518d23133503e668480e51a02104403a856b08e2030c8cc849e81cb026c03a807701f2118429b852d17c20e5c681818f02e634146e68457024a341c685858912ca343c06185f10266328c4478c750d4e0394305870e831f0e5c6818d09082a063a0b9c09b00ee03e42308be100ea14b42b58477076604d463a813f19860fdc0d480bf042a1d9460a81731bde1bd4651914f183a18341ad81c519fd03e607c818f9ba2341a07cc3971a06342420a8471092e01d42b58135027e31d41ce8cc301f206a4063829105321bbc60e82c106c106166838d0d090a16e204dc07501362f840c2818f0a7236820c2c09b17c20614651819502de01d403b81b9090a109c09a8c75096603942b58b7308aa34142c18d0b0a1611e446341b981362f840ca807516e6160c09a84f8832f01dc8ba418188b20a5a04dc1b9032e341c03a809b1a02060403b8d0902de15ac8ba8d03082a11c4120821583521c1c14c86ee832f026c0c3cd0100ee10ac86d4181817e07c4661409b813602fc0dc409b8136090208ecdd509e5026e01a816f077a05bc03a856b1bde1bd478b870719460604661407596e6085420681970776340408e807502de0e7c22a8be1006a10bc21381351a1a340c63a83ad013601cc35786ab0ec6396423e8cf71e2e342c6878ca3030e19d4229409b842a065c03a839f023a11545f083bb1a02109c6818d09026a31d404d80bf1172330c3b281811bde08c21cfc197073e047203ac11d032e01dc03a84550bd501d60cb83bb1a0208542068be1084e340c09f8cc3017e0eb45f0803507a21d5c357807488ff11fc45c44b581ce452a08ec1350239108614880ba823b31d46828215081a065c2138d0321421d946f7813f198606a408e8003042a103485087610df60eec68083af07a10eee0cb842b0429065e6848d07032e15cc0dc4397884a08520cbc13f032e34046848d07042a103466180c7084a10b409a8d031a1a31d423880f903520a4414c86ef183a18ac1c083619cf633e214cc75f1caa0fdc009811c852f1d0468241979a12341c10a840d032e342c09f8cc308e615b41cb80c70eaa1de424f41978372) (ReplayFast.packedGroup 6 0x5bc0b88f5d1945004e0058d0500ca003c67f81ab054a01d4619801300e22f8405f8073a2461ae2038c40d1091004e684800f19fe01d461984d90796342c00980c7017e341c5f08e631a1a01bc3a9875f056e340c213845f09d62bea037c00b1a0a0ebc03a83d31865004e0058d0500ca06ac15283af00ea30cc26c80390d761d5c1e7400f80ea30cc68480131a0213646858077001e343c359891917c201a465680e31945003e03a8c330026340401c8d0b039a01dc00784871a5633d40e7829f00de2fac0348067194606641cd8be10fb21ee2037c00b1a0a33d46808cf900de397c6718cfb0e2a1dc4370406f99f2188468640139ba2003e0078be11a12341c6858075186601bc68180711a02004c84c40719a0e01dc685800f17c2019c48c8d0f0c3e34342168031801e00c2037c07700ce246468781cd092202ec15689c28093342403a8415036a340a018c84917c1003e03a8c3302ee003a00ac40f08e2360c36b87690e75002e03a803117c200f4024800b1a021164212823c801701bc0b78049077e122c0058ca3002a342c0d980751866038c0188be11a1234b43618e550db242a40a88c750a12111c22a8d070d3e01ca037c03117c200f400a8d0b0016328c6848075186601dc046845508b2341c680841b0ada136428280751866038c3c387850d8a395469690a902e2022a024c03117c200f46848075186601dc6818049011a115422c8d0700e23402024c0151a16342468180751866002c65180e300622f840b7809b0092340200ac06f00622f8422c8d0108aa341c6848075186600540388d02811731d4039c13919850056037803117c2022c043808900ea30cc68484591a02136401c84551a0e106c00a800b1946038c1df80731a0e01d461981711986070404784291dca225c4ed408f80ea30cc0b88cc31a12340426c8cab00ee34343328b2f15661f8c0a68dfd163d022e03a8c331a1200c45f0806f08b2340426c803908aa341c20d800b1946038c03b803d011605bc039cd2d0d961d741eb406f80622f84823803117c200f40378d01091a01d4619800b1946038c0188be11a1201dc046816f1a5a1b0c36c80731986064c047844b0a1205440d780a080e701d46198d090016328c0718d2d0d8e069c34f8d0700e6072c099408f86a205bc651807500ee2dcc1ff8673062209b467a8c030cf233fa037c03100922f8200ac00b00622f846848075186601dc00a8517012201bc26c808e8123005428b800b00622f8403a8c3300ee00e4047cd0108b208741688fe080df0c9403a8c330016328c071803117c201dc0378cc3011e1b743638091021234040b78b50812301dc188801500ea30cc0058ca301c600c45f08d091a5a05bc036803d1cca1c04135843d1f9237d2047c07706220054284832500ea30cc0058ca301c600c45f0806d02aa054c0d8816f19fe24641568d0f19f202444e34015864a12340058ca300622f846848075186601dc44a8d01007213640378cc3062200546fc835d1a06341c038c09f213101be0718171199e1c3200ac075186634240188be1091a225468084d900720c940058ca301c60a4413a8cf5002a0424361870b1e0500560188be100ee05bc00a808d003e42e200ac00b00622f84036843f002a00f47e4401584ea0d1465282ad06ce191467c400b80622f8403680770016342c246851f038e02ec00a816f1e1205a4013801b005203d40458b4118aa09ac1a482ad058d00560378d071a1200c45f0800b1a16123428f88951a02106c03a8c3309b200e40e3807700da02ec0388c7501c234b436186cb0e161d7c3ae90a51a0645b41e78015011e14ac0c18cc30ae60dca047c291064a09d47538cf480e300c45f0800b1a1642740c18cc30316147c0b680ef091a225468081c700ee01b405d806f1a0e342401e8071168209d42608919111501c620d80751866136401c83ab077e0f3c68180138eae1ddc3d4400b80de341c0188be11a1210cc03a8c330ada01c40498183198606b404780c703b61bcc3778e590f1242a463a81c301de002c68084590372025424584ed002502560368077018602ea005c0c70ada06b40ed86f30f121b1c377806d086601d46198077083634b4003800b00261084105409380e200c45f0806f1a0e00f4684856d0a8601d4619870108b2116c6808cab09b225ec2c48cb70b0e1a3409c896312fe248c63a82c50bc606dc67c8d0d1dca340a038c03117c201bc6838d090ada11cc03a8c3302de1c0422c8d010072136420d8071093e1ddc3ab83d680e301bc6838d0900622f840b784330e021164680841b00ea30cc01c8e650ada11cc0a480950126031c0648cc319f204e41408e6f18ea33d467182071272130c197406f80622f8422a806f02de1c02037c0710a4201dc0188be100de11540728a730e01039603b803117c2115472e870100e201dc0188be100de342c22a84831a1201b40c19029198606b404780c388920a4401e9047005a09b410185b319ea09948128172811f15bc03a8c3307560ee41df8d011a06136420886da80e301dc0188be100de342c22a84831a1201d46199097112a375422381831a02340c1d58cc309b2104436a406f88aa01b428f81c7133e0d74014801f0b3e38cc047893118b900c66848075186601dc0378031198605dc118800f1a16030c651851f038e)))) (q (q (q (ReplayFast.packedGroup 6 0xb94072801f003200244c4892e81cb04bc17382e902260394036802d077e4402072c12f0c860b9c17480e502260024262864b0bfa180c035802d01d613841db86730cea13ca075c12f05d20394262864b019a04bc321860300d6044c17382e9005a3fb432580eb1ffa039470c83c9080e30842fe811501fa12bc08d85d111c6179a08ac1150c0601ac1ee411580da09e2089c11301cb3304880812f05ca06cc08a8643098a16ec6ea85fd197a013c07980fd01ca2c6a0dac8330bfd045600c8009050a020c08a84c701b225dc22141b3825e0ba4173800903660c3c0168d6b025e0b9c00481b3061e139a0d9c12f05ce08b2097c1b31e1e168400484c50c9604b465e8133025e0f8c116830f0aa506ce787810d0b3e168400484c50c9603341878b4e836324c43424021805200840138b4f041a04be09781af884a42c20d3c94921ce002c30b87a2834b2d64339419781563aca04cc137013213d20cac027003638147a840e781ce0b340cd4193851e01045cf417382e643220c8cd5f03d1063e48c83a483173a1c55f4187901a2cba0c2c2c512cd060e157896c83033c1c15989b282f33a0c55f417786a23e6a0b9c02700420f74106417182b6140443f835f117619dc2ff416985b63a043f941558fde195a0a9ccaf0cd219820a8c6310fe500ee1a8803a82773a8c14441338b32255a07cc0b701f103d634880f4826314c421c411f86a20c3a08ec1c5066d045e1a781d28213143416940f981721c6a07ac0a909a503be08184bd029a35a484a916081d719a415340e5995e19a432f4039801200e2064c4dd1649030e3be879100e1026e30791170f16026a058c34f0d162ef41d281c10ffd0286894827a813f1a1c489409b84da26ca04bc93103c90256345891681273ed448d813a812332d44a58cd2811f0b942cd408d8ce618fc19e408b83fe07ac4928705017501de0eb908f0af901d6004864b1e1e066c1d082ef06d60ac2039c239000d01c625e824680df1ebc52740498a7e0d44044848105c500f6881811c8077020c14540398a6e09a200bc0170be610342f685a50c8a08ac167842d085e10a401c8ce91a6a34ec69b803b04c500e60a180170bda012401e4017807a191401c8a0d059e34fc4f98323002e050c024c9ff141617046058852802f005c1c487490f8e195c3268a08802f0bec4cc8a091a7e050c621813d18fa1eb46f780e100a208ac67680370c9a08243e587c30e12097411b89e9109a2fc4178801717da165442490470c72095425f8a02807b191401c82cf007a17b46aa403d8c8a0b3c69e8645141a00e401e89f3059e0c8c02485f31aa9012632d86a106a61f143be872f13fe266450582230b3227a41108049140609541ee83df115204dc122404996f63d6c07f804909b6351450283e107b23f8a024c84d109610347ef83ad080a352201ec64504560b3c6754039928e2832018c8451289003e058868b1d76089c114400b91223d92003c00f032e34240038d070016341403a8c331a0200e41d7841b09b20f3c3a987512339001e6e88007198602846848d01001e109c0058d05075e01d461984d900720f5403a8c33000e330c3a98e55215208fa007c007198604e40058d051a060ecc23b800f228e1b3a009c3391889003e0058d051a0631d400790a1081a0ecc23b80751866038402a80071986019403b8b731b16047c6c18f172236069417d8d0b194633fc7748ce3006e10d43b786990406081c67a8ce5102a0ce416b8393071a0e542b1816903220a3a007c00b1a0a0ecc23b91470ec1001e003800f0061001e003800f1a0e15c4063800b1a0a11e403a8c33081a004c6808039075e127c3bb875720ea3422009c013084a340a009c40d001634141d98007001e341c2b880c708f2127c3bb87630af5003e6e88d011a1200f405784111a06372c6848dd11a02002c68280751866001c0078ca3007a04cc00985091eba05b4057841f1a1a0d2c0e78e630e3100f60058d051ba234040038075186613641d7840d084e1b5468140139a12002c68280071ba2340423c83af0d7e1e6c3b68436801f038c0b8850b1a5a33245d940079a16002c682800708ee340c2788132800f342c0e78007001e0124683400f830e34240038d0b0822340c0388be109e20612003c0071a1e003c67f8d0b039e01d403b806f00e6004c14e803d09bd01ce68580551a0601442a6406f9a16073c03a80c7017e03146838be119f2019c04b803d8396051a009cd0b000e343c24a800f19fe06ac684800b1a0a019403a8c3300ee1aec35c876b0eae1ab4377801317c2019c01e806f02e2328c0e380bb055e33e41c181df0ad615cc02d8d071b9610ac68190991a0101be0d5800b1a0a01943b586ef0d761d5c6d280f91aa215ac67c8d07177210ac0378d00802701d44da4007800e2f8403a8c33017e003c67f82a50356342c0e7800b1a0a01940a384f11a0601540394007800e340468581cf00ee2dcc009840d0092341c2438f05175e11740454013800e34040078cff054a342468581cf00ea01dc5b981b51a0601540098d07090e3c145d7845d0856022e1a885830961004e0d5800b1a0a019403b80c70ae643b46d2877b02de060460440079a1201d461984d9002601440038c75195a2f84038800b1a0a0ebc03a8c3300720f3c3a987590ea21b2421b81090a12) (ReplayFast.packedGroup 6 0x4641f985bd120e194411c83050f6216d204fc0270026033c19286870f423ff4013c851122a009c04f86e51ce603ac45681f511b1027e01380cf117e004c4098c470732240a013c0131026033c45f806100be23f40138c47120605f407d809f116623ba04fc0131026018402f80f1004f018403286e51c2230d40138850805314d486786f91d162ebc6e6858b0b1e146a013c00111dd004e48780cf109a1924032805f00c6043404f8013014200a45f2851b1ee63ed46399043023a009c07b89c504f900a67e780a10026027c08680b702260d445d8813302361fac75c80288237046c5d840299c6600a40748ea11782111a099c2af0515044e0508fb4816f0284009809f1ec63ed2050c09f021a028405b81c70382072c28d86131ab1028604f8013021a1924030805f00c6257c0898feb217200a443880a106022f245e68f6306123c1a089c64900ca017c0318be50a3638cc68e851d004e191c089868705c217dc7fe81808227017c032806317ca02e424a84910b3a04cc4834013935a043402f80650226018c5f2826f04e6146c009833b02ae09ac02e86490d0e3fe406d80bb201a015c8264113813e05b4139811282db027c0868bb102e605b4089cfeb022505ce08e8fcf0c9225ba0b6c5cb0fa6207c3d941338e22092c5f1409f86a2192404f410d86a219243438913021a1a1c0308065114e23d44348efb0e6e0a143ca8c3511d10436086807d010602241a8805d11ae04be652827305da0d041bc8096824f224c77d885c821b1a1c086411b82da37543248c4909f625bc05b8e4482272ea4226410d831a0d443248672820f30d43c78c7681e331dc43740eb9df621ba073cca91df5033e665890e816723c4136807d0aca241204cc3510a6623c402381f680f7194c00b404d8a6237ca022c18b14a5000670c864b098a00240228001009a026447980eb00f60084050800f0166039c06740eb842216842ec40cf81420bbc09381330c8d02ce03d864b0042011402680a1001e13141f54099800201ec3258021008a0134050800f0c1e18145ef85990b6600b40cd83dd047a03c2000c021009a011432580a10002183c30285b3125d0006010800f008a013432580a100023c3c03d8009098a305c65e896101ce0bba000c5990b4224bc00082cc80f7007400c83dd00ea13140208043007e1c0415484e880eb0114004868b05ea43f401587d5034e0b2c03a807b013101d63258021008a0134050804500121f5434582f521fa00ac007807500590136022850d001e1314325804d0a76180410880b307b9013670c864b098a011447c8211019e14bc85e804d0df9033e0228273001e002426280cd0cd2139427183431f46190c1dc8248819b09cc46d893d11fe0de433d8937007a261204ec0450042332c04d800f0e590116022868700122212022c021169a05fc04e8095008902760108b4d02fe14f408d40998012007c79a892e812b0024345883706d6157c2b485671f9602d483787a303f2025203ac02902e624ba022c00f00420024262864b0d160bd449380450992041c3258cbd009e189a022c0090d160bd402282cb019e25e465e404580121314325879d050d0096758828e801f076400484c50c96386404e8cbd19a2043403a800f05ee009449782eb019a0112012c00912822382007c0eb080a100c03a802505962114007800a804b131454881d91c3239c404e82670042002401280eb080a100465e8075021a19a4325817f02263794066809910ee0394022411386462d2c4e5807314fd03ae262809d1dda32f203ac09d19a2076403a802b8056044a03ac09d197a00242628a9101d606541ac8e1900e903ae0048877013a33440ec84c501d6044c31940eb813a32f426284011dd902762628a911c320764010800907b603ac09781af0cd214d429784e10226049c77590bb0a8606cc04e81cf16be08043e08d4f09ee15dc1478423154e087c58d88611622290442d87250e4e1e7c3e785790c4a195a04ec147085a02720d9c12f001221da093c1271eba00b482089850001044e2d08112835f32bc086864b001203ac339812f07b613145488e1903b200840d7835918be09c42d981b50cee230c3d041af804201a4035806d130a222c0008675217504be08d80eb07b613145488e1903b20024297812f032b008c277412f801204544738271005a049c0d7411b8c9637ca08ac22d0426044e13881b481d738640ec80eb01fa044c6658b4c822738640ec811301d6131454880090c96086a089c0eb07b6044c2db8c5e822703ac1ed84c5152238640ec80090c96138418788e7022a049c7758195119209f4055846081d71314548864b1a9503960168fc92221008601080eb01ca044c8808407098a192c10887fb1d4a345c4974113a1ee4404248864b1a8d0396880812d004203ac07284c50c963bac2008328804303940898e19004203f45a64021825a13140ec8c1709320f940104115801232f41f1830f00590086004830f01d6131427b84f5076e40f4262864b00421d6a022c1150089044e00481130c961a1c3394115803a086a089c6691ff903ae08984c501d6227a089c0eb05d20b9c17280e5001213143258c17197a033402240eb85d20b9c075811300ce35ac016411381d60b9c1748113005a0394172800912822322089c2e701d6002427740eb85ce)) (q (ReplayFast.packedGroup 6 0x1aa41954007949e001c057801b13b21a1c7168ecf063e19241628b1f16762a3411c81230ca22cf45028abb003a21fc585401d927a260c1a9810302d1006e6658ade800f000450240058c6e3daa001c849000e02a405e80d701aa034c6b98d3f0036007409a801319a6320c0d480511aea15cc5fb8b87000605bc048860d01da14246b7846f000a1bc435c82c1183900163b686ad086e0014642400383523c6c383800319b90076003801b01a6334c06b884917ee312c15f8d5b0d5e396400e8d93190500765fb8c4b1ab61ac437a8d731aea35440d684f11aed006e6b2800701ae35cc6ba8415015d001e02d90db007e3584625801d1aee001c6b28d75075a136420881b70daa320c09c8cd2800f00746bb805b007e006c86d8849005e05bc003402f9ac2312c6ba84d917ee2e1c0178139190642a4367876d0d8a335465a81bb02ce03b42848d6f075e11e421b402f989635d45fb8cd3035a15bc65c4007803a016c774802f003e0064424805d081603046ba8cf317ee169400386711a7e35dc0308cd3035a15bc78d40619ed204e41578510803b016c01f90db003e006c00c801d1092018c03080791aca13c4331892f028e35d40f885fa80f3436c6b08d7500cb10440574063989635845fb816f057e05d40e08cb51aea05940b38f090a121a6c28c8d6f00c63594208816a80c707043328139092240f405d86cd193603047c983671aba29ba030c05b007e312c86d8d61003e006400e892f1aea13644be405d80b600fc62590db1ac221240b7805d196a066407181391aea0494641405d82de02e402d90db1ac200bc00c884917ee01846b280631ae601746bb80650d5e01e2032c763214e35d2031d0db1ac2016c01f8c4b10922fdc20782151ae901862368d6117ee122c2428d6f1ae60ebc78686ab0ea210d202fc2730c0205dc2a0405d890e2a22014c36b069e1a2c3d582730d021f4c03e8341038e24c2013c0fb0091004e00980290f8a009c0aa864d120e1fbc32d890b00ba170442384ff0a0620fc3fa883880bb004c01487c5004e05543268907121600842e0801300521f143f7805d0cb5009e009805f00521f1432786570bae241c013890b0f16213202fc81b002600a43e28209120e009c485878b21e220b2013c0290f8a004c01388730c9e220c40e402780521f14395890b0026009c443864f20fa195c11985d5176a175c48340298052009c009838100f500a600088e900c61e440308065186a017c47a890b03ea1ccc014405f80ca01843c88c350e661b9c485805f11a6217c77d8c77113218d43fb4063907e20ec414806500c21e4461a88430e661b9c485805f1df631dc41882770fbd017648084ff11d1009e009802700c6004c45e864f0c9a241c02e88552216296202ec0130c9a241c32788bd00ba024c439836b187e183c446409380ba22f41b288bd1156004c326910b120d017602e83191179017677d87370f2a004c327862f00ba018403285151101017645e801300ba024c327864d120e157c345873f1119024e009802700c7220c411405d865a22f2014c8691df6229a013c7c50e6622f4426868b069a017448588691df6229c1b587ab04e624f47f9818d0119004e00980cf005220d2009c029105200a440b80130052009c0508846804f009c009802920ee0e64049850d107d004e01480130fbd00a6013809d0052027c00980cf00c2019402f806310ca21743f28a5310c612f40ea832e80c7009c3438ffd00c600a404f80cf016e024e030805f18ee024c37488811c0e421a05bcb25116a2084050cc4703aa1bac3a68bc681270184032805f020d018e01480270d0e027c324801300c201943fe87f9186a1e4c3cb8e070e723bec3f68c7f0a822f543f48f8f043e18044074029804e1a1c04f864900260174030806500be018c29a8c7f0f4a150c04987970a261ff443288a11df6039c39b80fb0dd605ec0e780288127018c01386870c9214d463f809f0026033c03086ed0e72049c0498efb18d641dc42a409380c2017c3f6817b02fa073c0504063804e1a1c04f801300ba018403280630dd21b947038e111ce6024c61a88631df6227430480cd11d5024e04f80130ffa219446e8efb020622843f9901d1101018e04f801300c2017c04980630ffa219463b88dc8127004c067806100be1fc442e8c771169018e0098809004e2a9c83b8687013e004c067805d00c2019402f817b039e018c28985150a8612ec7da8c731ee616242c5848910ae14dc2798d21007a260425685bd1eba26140494063804e41dc47487970e72009c324806100be018c63b88551b5e21641a482c310bd028607d8028813f027c0138013019e0e643f2885d14a6311c0ea86eb0e9a31bc39a409f813e009c067806100be028405b868701d6224c1a490fd116a31dc0818c9681d7028407580270d0e02dc04f8649019e01840328c4703aa1ba43758e070e9a1fcc7c7908707120e1c07d821f057a0d4c7b98cc1113a0d2463f828f0a32145c2c08c9c81d70e6405b80a100c2017c07587250dd631dc5928fad02f903ae1cc87f3210e3eb459240b7804e1a1c04f80b71ffa21ca05bc0270d0e19241a48c7f0a6202dc43c40a1813e009c32480130fda1a1c1a480a10fd231fc05bcfb90a323e02050c2db004e1a1c00987350abe2e3c32f835304c2181c74d85d50fb6) (ReplayFast.packedGroup 6 0x282c00580b500060d3c04c868b005614fc3398dc31b821cf40ce81a7015607cc701807f021e3804074813703da0dac41b808d0216052c04984f70bf2183c77081e31ba6118a015c8ed0017012402b836b06de002c05a8003069e026407c80a9005603040f7906f01760da40678c0500fa045a054c95503e602a2024c003001601241b580b906d202dc05a80d080931a2c0f78683009208ea068c36f01f2392c810905c8173000c04c868b115e1f7440081ef0c2621045e0400b800607bc00580030d1602dc11d809fa0de1a0424a867e80af000c3458057016e08ec83786150cfd002e005805783de000a005c36b06a602d4001834f0d1602dc02b809f0112002c05c87e30e06218432b87c514b210ec55540b9815a3714498863b0cfa123447d400b800614f405b8057015a027c044865306d225048a6800b015a1ffc24985ed0862039a04fc00306d602d404c80b90a7e03440cc83691282087c02581150fc6027a068c00301320dac05c853f2086033e752836881730d3c3dd90dc816f0d3c3ea4057800641bc82e807d00060d3c34583a906d602641d1814300ae0da45cf81a2816b1cc4001c3190005029e07e821f0e3e022e52080759d062aaa001c08b00ea000c19a822900b2069a04fca4116a629ea045c3190116000c34580a701b60dc41a988610fc6195c52c8a9d121a1f0c16d8729060a0464254809e814f02e41b78c3f108a2e9c3f18a0b069a296454e88d1050d022e045837100061a2c38189250e5e027e02c80ba81171a2c883868b0cfe282c1a687d50ffe1a2c33f86190d02249405380d280eb0dac89583470132000c3458837016a00be02c87a280070264345808b019e0d34001836b127a1a2c05a82268007033c001802f00ea194c06e402f819e000c75d90d501a200bc3ee8f650ad2253483781e6805f00bc00180cf013e253405b409f8d16128c25587dd013d037676285fa805f033c3ee800303f2002a001c02f0116194c2e890d5028a000a017c08b019e0d3486a868b01c60374017861d015a124c073c0af21b6104a017c0e7019e185401780fd01d61fec83740eb81ba033c1a680af0d160e941b6867b01a2140c2c48b10805f185406780e701ba1a2c1a680e301320bd43ee906f01760e94688808106da17e401784651f322d9481940e78d16268a06ec68b019e0d34071848901ba02dc2ad83710d01038e157894281bb1224067808b016e039c114854e81a303f410f80a0816f033c04586530ba20d3405780990d16037425b84af05ee0e9406882f507420d4c147821f10c217ec05b86571c4602c2067c0e32032022c32985d1019e218432b87c50e3e038c4f6892d13d23df484380fb1166280a071c9e90116033c05785dd13da281c5a9821f01fa14a407d892d1f16302c501408b81c6183c0458a0a81c73b14071408b81c6022c76240e7869a0db41be80f50faa02ea060c01909dd022e071808b0e0a24941b58837225603d4268408b8e5e183c1a680e30e0a2494345808b01820e9433d905d0b1a03f472580e30e0a022c1a6868b01820e9482e858d01ce03f2060d06f05960302073c28b107a41b2071c92521aa033c071835306d60dc4073834d0dc603ac30c872f163202ec8378d1101023cc2075c68b0cfa0d3449286530e5e2c6454e8a59110a193c16d85fb0cb21f0c3948303046617342ce8d110f45039e071836b21aa0dec50540e38d1619fc3078a0b0d021254492872f01a70d34345910712661e8a067d0d50fde0c7400140c18ab6439a05bca17149e24fc5298a250a060b7c0a690830ca902c67418bef14c50126024906e81531a2c3ee8931013f417433f40998abe1f44345809f016202dc05484d5013e02c42ae80b711da07cc05487e1069e41bc03e8025013102de2ae87e121cd02c6345809f0fa21a041b884d513fe1a2c3e8809f0d020dc426a80fd043e0e6440c873f0ca60d3487e8a411622028427f88cd030e2d4a050ca4117de29ea04fc7d114162c6434585311be6230431e81310a4a1a047b2905d059634444d28f2a812b05e452940938696130203cc60f0d0a0c4c2a18dfb164900fe18c803f004201ea01fc12d00f21fbc32d803f012610142548f5f0ad2027c27f8095168d027e3f7865b01262cb404ac30b222e016485140938ca617ea01fc0790122002418c85550d123d7c64684051b76077443b85f51cfa00fa03cc0791d8a1554141839906fa04b40848f5f191a37a424984cf10fa22940da81fb1a5501e60aa864d0fde01e432d4091863201ea03cc6532181004e009915080c7004c34b40618026339a02ec0130d7501463158b8280931fec08f403f9092064a018cb1f13063e2c0818d70805340740bf4007940a001c01488f70c122c2a014c029149e2b7c58580311666000458f8f8509fe3e2c07d89831782073c1908a8d12422cf2018c00115762ccc58f84ff1f16260c58587ef070900a65278029006202bc55d834d11ee0e84599834d0d16014401f821f151a193c294865701f61f14399834d06d20bd40248b1f1f16260a028c5d50fc6175c3f38b3a807f2d4c47b83a1151900c605781fd161500a60148094805f12e407e402986d63be41a6868b106e19fc4008495115e00a449280b12006071c82d8368805320dc1b5868b0cfe125477c8031003b0dac01482b0800f001c59f401b8092))) (q (q (ReplayFast.packedGroup 6 0xae0018023005e194c002802900560c8c01b894f131a259c494821900e62574496824f049a085c62a40379f16040c54a89dd18362d12015c02f000a008c01b802b157e3e2c4ae402b807e1f3c3a787cd0f3e1f143c8877d0e3e1f0c0018023005e00140148e831d0e31c410f810501fe26344c38967100e24a407e864d09fe088403b8e21178e1ebc0d58357130612f426d802b20fe15141d88062806f000c3298036805f008c5298003000a00a44d48a47184a28c448e8a56805b0d047ae90b68053001401480af005a01243f1803f0f9a1e7c52c898f0006008c4d580c91f163ddc56c402d805a00fc3e6879f004600a405789ab000a000c01e802f14a630947ba403d8006008c4d58005164a2b647bb897c805f008c016803f0f8a1e44399871f0fde00143078599005202bc4d58f5b020624b449085ff116e257412f843305ba3a0c17e821f06a603f43de85970a862044018402d800a008c017802d150a21d454a402d805e00b40018005004600a405789ab0c9e19643e2871f008a265c01e404595b2421c4b3403d800a008c0178029015e26ac32786590f9e1d3c3e2871f005a0e1c1a98079210e24b2017c003000a008c01480af1356294c6128a17148e28c43278f3b0f923a32016c003000a008c3078599005202bc4d5878b0bfe22dc12f843300fe178432d87c50e3e1ccc3c8885b1efa087c17880fd0b2e00c401682fd06620d4c0a687bd0a8620444be402d991e349a014c02d066a001401480fd045600fc3e28005005200b449080a6805b2c64014c02914161cbc014803d009200bc096840500123bac85883a71826174c7d4802d1e5a021c020828c805f00a4024861b121a10140178f5e807b00140148049007e1f143c8837505ca3e7c4ad86ff04d609bc022803d000a00a4024803f0f8a1e44022837505ca1bfc1358f9f1ece19fc05186690942119c04087a2808b0dd417286ff04de09ac4ad81491f3e103421980451ece150c28f8513000d01161a4848f008a12843ff80811ef207440b1844f005901164518161078d00f601e8f810cd201140b081c3011e3d4c27c4045894220bc3ff403d86ea0b9437f826b12b63e7c051858f09421ffc04084671afe19b42e2808e80530cd42068597000e183c5ef8433007e1f143c88405025a3d7c77585430976143a013c0850a7e055c0ad815f00d20d2c02783c3008e11a47148e5b126242b41bb89350c860f02002c005004e00a41a580490006194c31a82730f1600ec14685ed13c2450c43b89411d4a010408a817101c900ee1a5806700fa020c097815b02ae025a013c02906a2001401e853300de0114013803a808b0124430838b1d3100ee0028049007a01bc29988c1008a000c32c87c50e3e015c03a803b0c2e028410f828d00fa110a01dd0290d0a17fc4458641007615846974075a05214cc2fc826d04e21a14222837f038a06fc34a4057809214cc46080030a4e40b40ac86410d8217f4301893104be01fc05880571ef901be2af803c80af087c07d80d8808b001401e87af009100f63f78029000a009c001865b0f8a1f3c3a7803d00ae011454680c314f5015e56f80c315a50116399871f06a2011435280c3149d0116050821f1f0e2aaa01ec71f15b22a1452386a5160d009e01180050006194c02488cd0bf62f5c3278335100a195c3e287cf0e3e1d3c01e84ff1566009c583403d94a61a945884005807a000c3298005006f248400b4005806e000c01f87cf0e9e1f140028ad914062acc013c71f148e3a0c3358e86800b00dc00289e90046294c27f803d007e1f14061806e800b00dc01f87c50e661c7c0118005043e015c5038abf004e011202bc003004600f401b8005043e00fc3e7874f0f8a13fc7c280fb00520d4404480c317820cac02b830f12ee3da456f84bb0261015e3f788ce800b00fc3e2871f012a00fc3e2871f1d061fbc4f882f306a202240024037807e1f1438f8037043e022a01bcb07004600f4555803f0f9a1e7c3e287910efa1ccc38f89ff1622290446a835109fe3e1474180fb006e01d4143805704be09b458582fd189a136c1a981490056150c34086850cd218547b483fe805715d4015881080eb000c569803f0f9e1d3c3e287910efa1fbc15e86a107120d4c0e7807516163ae41a8807b0cd219fc3078931048601f413f819880f70d444e0915d0a8606c203ac3510a6607848ae81a307fe24c4041815c80af0d4414380b3051d00f658c80030046282c01e8f9f055642b4172901506a23ee40ad826f04b6171c01f87c50ca617ec59680c3167900f63f78b1914b22d1c5628b2d15d613fc1c24023a036008a014c00300f5008e16980230052279a011c03d203a00a407e80570046006411740578052012402b8689007a1dfc2aa88db05060de405d81fb1275015e07e821f00ad00f634480291402236c2aa828301fa000c1cc8091094e072401e8de9121100a6169828306a60234014892101fa000c01f87cf0e9e1f1438f8075134238845154075843e01d2014c08d007e1f1438f802905a603f410f8a591d062ab2014c003005102360018653009220ac04685db01260424520409396a6087c08480fc811b0e643448049142e2a14546894f01de298c08480cc80ff28c450b8e0d1449015e5f789ea8093000c0bf402b8936219a005c5bf1d75000e34589a30016) (ReplayFast.packedGroup 6 0x148c003400196362444304800b000214c40288c2680170054005803d1699002e005802d16990056003800b14b62b1c00a8991123e009464c80fb18162cba00acac7000e002c5a48a5b15da244429f8b4d141a002400a89a70202022410f8a9f06a63a0c38e87251c221e0400e8b2f008a01c40a485fb0c262e940d0812d03c640dc0a08314803b022400481110995002e506800b122200745a6400b805e002c58d402f94b62b1c1a6868b000e00bc4c88b1b05ea03bc597402f8d16013a000c02f0a663a640008b4c805f2834299802e80a328345a681f51635013e01c8b1a809b2c34003403d941a24443c5803b12421eac5a5813b153e0c8c03989e4804f00ec2e54001805a0524576803d14b6244458d8a0d0f5e00240008007165e01140138ac6808b022400a821f1d063d0438e87250e3e097c70887810e8e0a2c69c8071057a3f52013c60104e6009c022402d807a15ac506804d005a1ebc58d402d9322296c0008b2f02060024003802504e62efc0168c54809b264452d8aed007a28340008b2f020615ac48f8353070e2c6c3a387af0e3e001c3f9802506ea2a7a01ecb49141a002401e8b1a804300840114049801200aa023c5bd0bdd00667678145154e41b421786bd01ae00643d3857f12d2037a005c00b009901160058170807f002c229403d80160b0a01cc00b1b8d00de00590708063002c43f402f801637ca015c00b0ce500964c8891f14b64194563401b8a62001a009c013000a00044f640138006004c70c8004800f006c0038a0512be2c2a00dc0250036005a012c02b167d006e0018b3e802b006c0cf4007940a001c00a8b3e800f001c01c8b0a802b00140128653002e008400a4007804a2b7c599898303aa001c24e802f167e00c459b82c513b100c624e84fd154e175401881d502560b143a5874d0d461e7c3164031939a02744ca402f893a140c4ac40258006332c59f4015951a254c52782db00622d4c294821f01f6302c07e40138026175417d817f0dc62782009c01316a6087c07e852901f6302c0024013800a00044f4400b809e011431e8da30016050c00980450c7619240128fdd0bb5002e02280130c92002c21784271f2a0052005c01300162e245bc862317050096012866d0cde199c02440258c9216c40098b9b00162dec012842f0c462e4a012c0131736002c5bd8621173100562ed8b86802700bc31e813d09ea00bc33780130456010411681430016009409e80cb0ff6051409080450c7e246418d803c802701442c9803f006e01442f280fb008a00bc005866f0c922e642178429085a2e4c5c88b8d141a0a3c14380cb028a04f415a8b6b16c206a40708015172e246400985bf100500fe01b802f001619bc32485d500ae017c5bd8b71008e0964506828721861b7c0a2831d007e26fa02fc59300a1015e0288045084e164c0058b7b0c562e4a023cb75173218ec3248b910b9e011a028c045005e18f402884291c9d014601b802f001619b433786670c92050c5aa8b57135e09644f24045801619bc5b288e5008900fe0058b8b16f60e0c5b5403d80b200bc09e800b0cde199c3248bf512e6063a017c02f007a00fc5c3864900ae176a01fc42d16fe2e14214842f170619b433786670c9618f401f8b670ae62c9426c8eed034900f6017803d170e01445c180611702017c5c24061970602bc030840f16fd0186336864b00860f9c1f683b91092119a028c0d711bd00f6057803d170210645c2403d815e00f45bf841f170900f6325892a805f192c0178b83007a02bc028841d082e2dfc4958b8080a32dbc01ec03d170e10a431e915509ed00f60058b7900a200be31d864900c210bc2138b87005e01842178b8711360ae401e84a480c319242f9833e80bf03cc2148b7f083602ba024c593135d011e2d58b4a80272d845b58b9316ea2e2c5c88b5b05fe031c1508471002500fe09f9144805f173c2ed400b809204b40058049008e18fc755831680170124023802f00160124023831d005e0124324863d170e00fc73540578c7a3bac027c13d22a90126023873d005e011416482cb0cce2092023c047008a25c433788771d720ab48c64047808a25c433788771d7200bc333906923190116324864b000a283201fc40521fd00be32485ed005d00f63368667104e3f1a017c6490bb600f45c3838f0cce441c01e8037007e2e1c1c7802f0cce027a01fc649141900f601786670c92176c4b88eb922862e1c0968b6303222db401e82af1cf500f617d8667173a19fc33e8993061a3b843d18b77172a02f4151847500c100de3258004805f18ec035806d0c06243200dc0fb003500ae00080048047280c0118005165e00ac83b8a848057008c4e88005165e291c0158ad9058a00bc0579017165600a40918b2d06a62acc8188bbf1d2100be0118005165e0bec01590af081a17bc4158b2c805700146658b2e8047001459786870c92291c6658ad9004602bc6f28e2d063e27445958a85058a048c5968a0315660d241398c7f00520d4c7b98783127a0d0428b887f00be25044cf40298ca2388470e8e14804700145978ccb0d0e103432f8de5063e17bc596809b140500160148005131e00a452c802b004600a47c58b468057000c0148049007e1f3c3a78023164a156456c402980520014011800300562c9456c89d112fa2cac2ef864d05b1)) (q (ReplayFast.packedGroup 6 0x3d2c4c68b1700d22822000c0030002282c0348b188003006401e800900a6004c00280010c1e0184503805b0a8600541a9800b1b2a3882001c00f004600440068975020600642578003003a2c42008c053002224b40048001131d0046007800500a6008c0068011002a002400c8013152a421c38f87471c420d4c02d860f168d004600780050046014c00980710e5e00440ea800d002e00c402b810302a2006c02440178012006454a401180ae003c002800d0046040c1628bc7185a33347a48747004a1c7c0048f7d153a00ac3004005808e003c00c8041000e00d400b8033003a014400a8009005a0034008804302060014001401180ae00e4010400780ae009c00880070072011a003c00f00ae00a400982390ca2003416d802700a200440218103210e05a438e83530e520c1c08c8055127a007c07780068053009c004802c804f015c0048037001a004c0088027129e00bc014812306a6263c49e895c804f00240068013002201a453d8069163201a400b85d5004e0b140918aaa804f009c01d821f0aee3e3c15e8722806f0024007805702de008c00681030026004400c80370ca208e484381690e3e0d4c1aa8747008a24f40958abe808b04ac5a34037801e008c0818a95058a07540958cdf0e8e298c38f82f9153a087c0224011801e0044011800d00da24b4010800913da3d2c018c019140d004600489ed002616940338025002e0084007805704720064162812319fa1dcc4fe8031157d0036009800d002200fc52b4011803200446e88497109201bc01b82c500e2013452984af032e2cdc025893e802300dc162804d009e294c00e80111aa5013e0388017009e1644520400d801a006452940538bde005a006c017009e00242d2800d006e0b14435856b009a019c67e806b004a06446638a4100d20192026c00f006e015c00c8009002e294c2ea82c5009a295c3b98a17024629645128045043e36b4384874b148201a40328bc6809b003c02f8015148d00fe0198016802726a4007803f043e005c02789991392278c0118069008a24a400989b8800b05441b18004807f014c00c89dd135226644e4803f002e0b6c7c787250f3e013402c81d500d224a202cc04f0e4242542bc404d801e01a401186291e9624a201fc0091361002e00e8574800b002402b80050036013402e806300160ccc01f404f80b2013a038c145009d012e2358e0080570d2402589411d4a2f7407281890055000e001806f8286013a017c02f03090006000802f013501b6017864480d700bc4b8406992be0002033c96b000101960178c2480c700bc3604061a212000202fce2d000101767b9800080b73c1c00040598cba000202bc687000101560178aea80a700bc4de4051805e2b62023c02f15a5010e0178966808300bc5714037805e28c201ac02f15d100ce2f48000805b00bc5354025805e0b3a010c02f13e5007e0178aa4801b254450b400997aa0002003c005000e13d2001c0010022000c00f800d002e013c630865d0ff625047528429085a00dc62b8c5300421d848538c630012009462c4009878a0124004845b032500860008003001a005c2f48021186e0104116820f1876080c0088c41052a1f5a012c001002231040278003001a005c2f48021186e051461580c50852315c2168c53075a0a5423b813d182206a460a802c80431edc0004011800200bc0084003800600bc0008c410023060c73d4003800200bc010800d002e007c2db8c310bd2013c6308429085a315c6298025186e081486f8c67027a051402c8c111856004462789190006318a012c001063e25aa010c0011862003400b85e9009e31841298c37085210b46be8c5718a630ec1498145027a30ac18f8c11018a42fc0d4812918cd007e01782cf0c8a310200bcaa7000100360078001009e005c632802118ae007c09e8c11133a30ac0d486d1017a2124006831f0da6310402a8035186e0a544c58c310066094c1028671004a1adc02e4035808644d40a74021803e0edc0078440803f013c00b8c6518c2314c0328c57014a30dc0108c41052a21240068053003e051409e8c2b182206a401a83bf18b201440238c6680a311ec56040358002013c00b8c6518c2314c02d80ad00ca315c0528c3700423104424800d0cba102c2d28671186208ac5cf8048803f00040108c41009e005c6328c6118a62124006806518ae029461b865d003e010461886710b4a0e42010c02f18a6013c00b8c6518c22124006803500ca315c0528c3700a603546ee81451dca04f476e8c2b003e304463381a9017e0a8c01082cf05aa0ab462785a5081200244bb81bd08920fec23d8c58804300341f8903d04a21efa00bc0570042005c89b8c408043315c0108c60802f014400b8c530baa374c2d285c9186e095c000804f027a197c6088677044a313a02bcc53002f005c63040518c42319a027cecf00010116000802f06921a1c139877f0469006600c8000807b003c011401381de004a017cccb0001000e2b78002801f00040178c0b001e00bc0a984c51c9e00bc65e84c5076e010c1f5402f82863b3a007c00f13fd002e003800a805b10341fb402587ea02ba010c419015d007624e80ae802f107c057401589fa02ba003c4cd000d004e3d78006800b157c003400380061c5a000c0010007194c001800509ae004c01080168017) (ReplayFast.packedGroup 0 0x401f8007007a00140048a9b00322d140068013058a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28466 : (runProg 6 (evenMask 217) (s28466,get4 s28466 0) p28466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h90 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R (R (R Z5264 u22 22) u38 38) u53 53),Z808,Z808⟩,⟨(R u107 Z1793 107),Z7022,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z289,Z4339,Z289,Z289⟩,⟨Z1105,Z5465,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z7254 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z457,(R (R Z4651 u50 50) u114 114),Z457,Z457⟩,⟨Z1361,(R (R Z5693 u50 50) u114 114),Z1361,Z1361⟩,⟨Z2256,(R Z7589 u28 28),Z2256,Z2256⟩,Z3501⟩,⟨⟨Z679,Z5029,Z679,Z679⟩,⟨Z1606,(R Z6542 u28 28),Z1606,Z1606⟩,⟨Z2484,(R Z7783 u108 108),Z2484,Z2484⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4151 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z866,(R Z5332 u90 90),Z866,Z866⟩,⟨Z1835,(R Z7064 u108 108),Z1835,Z1835⟩,(R u56 Z2885 56)⟩,⟨⟨(R u7 Z315 7),Z4391,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5511,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,Z7314,Z2057,Z2057⟩,Z3333⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4909 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u76 Z1439 76),Z5763,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2339,Z7637,Z2339,Z2339⟩,Z3566⟩,⟨⟨Z703,(R (R (R Z5077 u38 38) u84 84) u90 90),Z703,Z703⟩,⟨Z1654,Z6885,Z1654,Z1654⟩,⟨(R u121 Z2551 121),(R Z7837 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4216 u22 22),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z943,(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114),Z943,Z943⟩,⟨Z1905,Z7123,Z1905,Z1905⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),Z4464,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),(R Z5568 u53 53),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2100 57),Z7405,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390⟩,⟨⟨(R u76 Z584 76),(R Z4947 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1497 u125 125),(R Z5828 u53 53),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2396,Z7699,Z2396,Z2396⟩,Z3611⟩,⟨⟨(R u71 Z740 71),(R Z5131 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z6901,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2649,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4272 u38 38) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1034,Z5423,Z1034,Z1034⟩,⟨Z1968,(R Z7163 u108 108),Z1968,Z1968⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u1 Z389 1),Z4561,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z5630,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,Z7478,Z2180,Z2180⟩,Z3447⟩,⟨⟨Z641,Z4977,Z641,Z641⟩,⟨(R Z1578 u63 63),(R Z6218 u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2440 107),(R Z7746 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3644⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5178 u50 50) u84 84) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1751,(R Z6961 u28 28),Z1751,Z1751⟩,(R u56 Z2683 56),(R Z4056 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4099 u50 50) u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z821 1),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u107 Z1808 107),Z7026,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u56 Z2831 56)⟩,⟨⟨Z293,(R (R Z4348 u50 50) u114 114),Z293,Z293⟩,⟨(R Z1125 u118 118),Z5471,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),Z7278,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z462 u12 12),(R (R Z4676 u50 50) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1368,(R (R Z5713 u38 38) u53 53),Z1368,Z1368⟩,⟨Z2295,(R (R Z7593 u28 28) u108 108),Z2295,Z2295⟩,Z3512⟩,⟨⟨Z685,Z5037,Z685,Z685⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6566 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),Z7801,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4191 u22 22) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5340 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1854 68),Z7076,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u71 Z320 71),Z4404,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5526 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z7347,Z2069,Z2069⟩,Z3341⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1464,Z5772,Z1464,Z1464⟩,⟨(R Z2346 u125 125),Z7661,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3572⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,Z6889,Z1658,Z1658⟩,⟨Z2620,(R Z7845 u108 108),Z2620,Z2620⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4228 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5377 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1920,(R (R Z7133 u28 28) u108 108),Z1920,Z1920⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z344 7),Z4484,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5588,Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z7428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3417⟩,⟨⟨Z599,(R Z4955 u38 38),Z599,Z599⟩,⟨(R u126 Z1535 126),(R (R Z5841 u50 50) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2423 u43 43),(R Z7714 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3616⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5142 u38 38) u50 50) u84 84) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6920,Z1706,Z1706⟩,Z2658,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),Z5436,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1975 u118 118),Z7172,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4567 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5638 u50 50) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z7512 u28 28),Z2187,Z2187⟩,Z3454⟩,⟨⟨Z649,Z4986,Z649,Z649⟩,⟨Z1582,Z6318,Z1582,Z1582⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7754 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3651⟩,⟨⟨(R u76 Z791 76),(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1760,(R Z6982 u28 28),Z1760,Z1760⟩,Z2700,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5314 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z7048,Z1820,Z1820⟩,Z2863⟩,⟨⟨Z297,Z4364,Z297,Z297⟩,⟨Z1129,(R Z5484 u53 53),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z7283 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z479 76),(R (R Z4688 u50 50) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1375,(R (R (R Z5732 u38 38) u50 50) u114 114),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z7599,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3522⟩,⟨⟨Z692,(R (R Z5045 u50 50) u114 114),Z692,Z692⟩,⟨Z1638,(R Z6638 u108 108),Z1638,Z1638⟩,⟨(R Z2506 u108 108),(R Z7813 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4199 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5346 u50 50) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1865 u108 108),Z7090,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z325 71),Z4421,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5544,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,(R (R Z7358 u28 28) u108 108),Z2078,Z2078⟩,Z3376⟩,⟨⟨(R u107 Z538 107),(R Z4938 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5784 u53 53),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z7676,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5096 u50 50) u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1669 1),Z6893,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2634,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4247 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u67 67),(R Z5395 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1951,(R Z7141 u108 108),Z1951,Z1951⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4492 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5601 u38 38),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7447 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3425⟩,⟨⟨Z621,(R Z4962 u53 53),Z621,Z621⟩,⟨(R u126 Z1546 126),Z6046,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2428 107),Z7722,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3620⟩,⟨⟨Z761,(R (R (R Z5151 u50 50) u84 84) u114 114),Z761,Z761⟩,⟨(R (R Z1735 u38 38) u50 50),Z6926,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R Z2664 u123 123),Z3866⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4308 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1056,Z5446,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z7196,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z427 65),Z4584,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R Z5655 u38 38),Z1296,Z1296⟩,⟨(R u107 Z2233 107),(R (R Z7527 u28 28) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3470⟩,⟨⟨Z653,(R (R Z4996 u50 50) u114 114),Z653,Z653⟩,⟨(R u127 Z1589 127),(R Z6386 u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2463,(R Z7758 u28 28),Z2463,Z2463⟩,Z3670⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1764 u114 114),(R Z6995 u28 28),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R (R Z2717 u84 84) u120 120),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4124 u22 22) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5327 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z7057,Z1826,Z1826⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z305 7),(R Z4379 u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5492,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),(R Z7297 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3321⟩,⟨⟨Z493,(R (R Z4904 u22 22) u84 84),Z493,Z493⟩,⟨(R Z1392 u123 123),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2325,(R Z7619 u108 108),Z2325,Z2325⟩,Z3545⟩,⟨⟨Z699,(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114),Z699,Z699⟩,⟨Z1644,(R Z6694 u108 108),Z1644,Z1644⟩,⟨(R u121 Z2544 121),(R Z7823 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4207 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R Z5356 u90 90),Z926,Z926⟩,⟨Z1899,Z7112,Z1899,Z1899⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z332 71),Z4440,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5559,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),(R Z7366 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3384⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4942 u90 90),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1487,Z5821,Z1487,Z1487⟩,⟨(R u126 Z2390 126),(R Z7691 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3596⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5109 u50 50) u84 84) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z6897 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2642,Z3830⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R Z4259 u90 90),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z983,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114),Z983,Z983⟩,⟨Z1957,Z7158,Z1957,Z1957⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4547 u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5611 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2151,Z7468,Z2151,Z2151⟩,Z3441⟩,⟨⟨Z629,Z4969,Z629,Z629⟩,⟨Z1556,(R Z6130 u28 28),Z1556,Z1556⟩,⟨(R u127 Z2435 127),(R Z7735 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3637⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5166 u50 50) u84 84) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1739,Z6937,Z1739,Z1739⟩,(R u56 Z2672 56),Z3898⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z4327 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1070,Z5452,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z7232,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3247 127)⟩,⟨⟨Z436,Z4632,Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5665,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7578 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3488⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5013,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R Z6494 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7768 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3692⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,Z7003,Z1788,Z1788⟩,Z2761,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4095,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z5271 u22 22) u50 50) u114 114),Z811,Z811⟩,⟨(R u107 Z1796 107),(R Z7023 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z290,Z4340,Z290,Z290⟩,⟨Z1114,Z5466,Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z7255 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨(R Z1363 u28 28),(R (R (R Z5694 u50 50) u53 53) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z7590 u28 28),Z2259,Z2259⟩,Z3503⟩,⟨⟨Z680,(R (R Z5030 u50 50) u114 114),Z680,Z680⟩,⟨Z1614,(R Z6550 u28 28),Z1614,Z1614⟩,⟨Z2488,Z7786,Z2488,Z2488⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z878,(R Z5333 u90 90),Z878,Z878⟩,⟨Z1847,Z7070,Z1847,Z1847⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z316 7),Z4392,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5514,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R Z7322 u28 28),Z2058,Z2058⟩,Z3335⟩,⟨⟨(R Z519 u43 43),(R Z4911 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5766,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R Z7646 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3568⟩,⟨⟨Z704,(R (R Z5078 u84 84) u90 90),Z704,Z704⟩,⟨Z1655,Z6886,Z1655,Z1655⟩,⟨(R Z2556 u114 114),(R Z7838 u108 108),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4223 u22 22),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z954,(R Z5374 u90 90),Z954,Z954⟩,⟨Z1911,Z7126,Z1911,Z1911⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z338 7),(R Z4469 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1199,Z5570,Z1199,Z1199⟩,⟨(R u57 Z2102 57),(R Z7413 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3412⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4952,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1498 u125 125),Z5830,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,Z7706,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6902,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u22 22),(R (R Z5425 u50 50) u114 114),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1971 u118 118),Z7164,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u1 Z392 1),Z4563,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R (R Z5632 u50 50) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u108 108),(R Z7491 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3449⟩,⟨⟨Z644,Z4981,Z644,Z644⟩,⟨(R Z1579 u63 63),Z6226,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2441 127),(R Z7748 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3645⟩,⟨⟨Z787,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u114 114),Z787,Z787⟩,⟨Z1753,Z6965,Z1753,Z1753⟩,(R u56 Z2684 56),(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4100 u50 50) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u67 67),Z7037,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u56 Z2832 56)⟩,⟨⟨Z294,(R Z4353 u53 53),Z294,Z294⟩,⟨(R Z1126 u118 118),Z5481,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),Z7280,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4679 u50 50) u53 53) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1369,(R (R (R Z5726 u38 38) u50 50) u114 114),Z1369,Z1369⟩,⟨Z2310,(R Z7594 u28 28),Z2310,Z2310⟩,Z3517⟩,⟨⟨Z686,Z5040,Z686,Z686⟩,⟨Z1633,(R Z6586 u108 108),Z1633,Z1633⟩,⟨(R Z2503 u108 108),Z7806,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4192 u22 22) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5341 u38 38) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u68 Z1857 68),Z7077,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u71 Z321 71),(R Z4407 u53 53),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z7349 u108 108),Z2071,Z2071⟩,Z3372⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4919 u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5774 u50 50) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z7673,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3574⟩,⟨⟨(R u7 Z713 7),(R (R Z5086 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6890,Z1659,Z1659⟩,⟨Z2623,(R Z7851 u108 108),Z2623,Z2623⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4229 u22 22) u50 50) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5380 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1921,(R Z7135 u28 28),Z1921,Z1921⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4485,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1222,Z5591,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z7438,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3420⟩,⟨⟨Z606,Z4958,Z606,Z606⟩,⟨(R u126 Z1536 126),(R (R Z5855 u50 50) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2425 u63 63),Z7718,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3617⟩,⟨⟨(R u71 Z749 71),(R (R Z5146 u38 38) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6921,Z1712,Z1712⟩,(R Z2660 u123 123),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R (R Z5437 u50 50) u114 114),Z1051,Z1051⟩,⟨(R Z1976 u118 118),Z7173,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z421 65),(R Z4575 u53 53),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u108 108),(R Z7518 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3456⟩,⟨⟨Z650,Z4989,Z650,Z650⟩,⟨(R u127 Z1583 127),(R Z6334 u108 108),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2454,(R (R Z7755 u28 28) u108 108),Z2454,Z2454⟩,Z3661⟩,⟨⟨Z794,(R (R Z5211 u22 22) u38 38),Z794,Z794⟩,⟨(R Z1761 u114 114),Z6986,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R Z2713 u114 114) u120 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4115,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5317 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z7054,Z1821,Z1821⟩,Z2864⟩,⟨⟨(R u7 Z302 7),Z4371,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z5486,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z7288 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317⟩,⟨⟨(R u76 Z481 76),Z4704,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,(R (R Z5734 u38 38) u53 53),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z7606,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z693,(R (R Z5061 u22 22) u84 84),Z693,Z693⟩,⟨Z1640,(R Z6674 u108 108),Z1640,Z1640⟩,⟨Z2507,(R Z7819 u108 108),Z2507,Z2507⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4200 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5350 u90 90),Z917,Z917⟩,⟨Z1871,(R Z7097 u28 28),Z1871,Z1871⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z326 71),(R Z4428 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z5545 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),(R Z7359 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3378⟩,⟨⟨(R u76 Z573 76),(R Z4939 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1476,(R (R Z5817 u50 50) u114 114),Z1476,Z1476⟩,⟨(R u126 Z2384 126),Z7677,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5105 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6894,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2635,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4248 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R (R (R Z5397 u50 50) u90 90) u114 114),Z971,Z971⟩,⟨Z1952,Z7147,Z1952,Z1952⟩,Z3071⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4523 u38 38),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5602 u38 38) u50 50) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),(R Z7451 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427⟩,⟨⟨Z624,Z4966,Z624,Z624⟩,⟨Z1553,Z6094,Z1553,Z1553⟩,⟨(R u127 Z2430 127),(R Z7723 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3632⟩,⟨⟨Z768,(R Z5152 u84 84),Z768,Z768⟩,⟨(R Z1736 u50 50),(R Z6928 u108 108),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2665 u123 123),Z3868⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4315,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1058,Z5447,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z7209,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u65 Z428 65),Z4624,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5657 u38 38) u50 50) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7529 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3471⟩,⟨⟨Z654,Z5000,Z654,Z654⟩,⟨Z1591,(R Z6410 u28 28),Z1591,Z1591⟩,⟨Z2472,(R Z7761 u28 28),Z2472,Z2472⟩,Z3689⟩,⟨⟨Z798,(R (R (R Z5241 u22 22) u50 50) u114 114),Z798,Z798⟩,⟨Z1765,(R Z6996 u28 28),Z1765,Z1765⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5328 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R Z7058 u28 28),Z1829,Z1829⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z306 7),(R Z4380 u38 38),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5494 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2038 56),Z7298,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3322⟩,⟨⟨(R Z514 u12 12),(R (R Z4905 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1393 u123 123),(R (R (R Z5741 u38 38) u50 50) u114 114),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2332,Z7620,Z2332,Z2332⟩,Z3547⟩,⟨⟨Z700,(R (R Z5068 u22 22) u84 84),Z700,Z700⟩,⟨Z1649,(R Z6698 u108 108),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z7825,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4211 u22 22) u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R (R (R Z5357 u50 50) u90 90) u114 114),Z938,Z938⟩,⟨Z1900,Z7113,Z1900,Z1900⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4444,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5560 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z7377,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u76 Z578 76),(R Z4944 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1490,(R (R Z5823 u50 50) u114 114),Z1490,Z1490⟩,⟨(R u126 Z2391 126),(R Z7692 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3608⟩,⟨⟨(R u71 Z733 71),(R Z5120 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z6898,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2643,Z3833⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4260 u90 90),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z992 u28 28),(R (R (R Z5406 u50 50) u90 90) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1959,Z7160,Z1959,Z1959⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4548 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z5615,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7474,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3443⟩,⟨⟨Z631,Z4971,Z631,Z631⟩,⟨Z1558,(R Z6154 u108 108),Z1558,Z1558⟩,⟨(R u127 Z2437 127),(R (R Z7737 u28 28) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3639⟩,⟨⟨(R Z780 u12 12),(R Z5170 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1740,Z6940,Z1740,Z1740⟩,(R u56 Z2673 56),(R Z4051 u84 84)⟩⟩,⟨⟨⟨Z285,(R Z4328 u38 38),Z285,Z285⟩,⟨Z1072,(R (R (R Z5458 u38 38) u50 50) u114 114),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z7242,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3257 127)⟩,⟨⟨Z440,(R Z4636 u53 53),Z440,Z440⟩,⟨Z1341,(R (R Z5666 u50 50) u114 114),Z1341,Z1341⟩,⟨(R (R u107 Z2241 107) u123 123),Z7582,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3489⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5014,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),(R Z6518 u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2479 u64 64),Z7770,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3696⟩,⟨⟨(R u76 Z802 76),(R (R Z5258 u22 22) u38 38),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1789 u43 43),(R Z7005 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2764,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4096,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),Z7024,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2771 u125 125)⟩,⟨⟨Z291,Z4344,Z291,Z291⟩,⟨Z1116,(R (R Z5467 u50 50) u114 114),Z1116,Z1116⟩,⟨(R u71 Z2010 71),Z7259,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z460,Z4668,Z460,Z460⟩,⟨(R Z1364 u28 28),(R (R Z5696 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7591 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3505⟩,⟨⟨Z683,Z5031,Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6554 u28 28) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z7798,Z2489,Z2489⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u22 22),(R (R (R Z5334 u50 50) u90 90) u114 114),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1848 68),(R Z7072 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u7 Z317 7),Z4396,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5515 u50 50) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z7326,Z2061,Z2061⟩,Z3337⟩,⟨⟨(R u76 Z522 76),(R Z4913 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1447,(R (R Z5768 u50 50) u114 114),Z1447,Z1447⟩,⟨(R Z2344 u125 125),(R (R Z7648 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3569⟩,⟨⟨Z705,(R (R Z5080 u84 84) u90 90),Z705,Z705⟩,⟨Z1656,Z6887,Z1656,Z1656⟩,⟨Z2613,(R Z7839 u108 108),Z2613,Z2613⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4224 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R Z5375 u90 90),Z958,Z958⟩,⟨Z1914,(R Z7128 u28 28),Z1914,Z1914⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),Z4473,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1200 56),(R (R (R Z5573 u50 50) u53 53) u114 114),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7417,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3413⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4953,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R Z1499 u125 125),(R (R Z5838 u50 50) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2403,(R Z7708 u108 108),Z2403,Z2403⟩,Z3614⟩,⟨⟨(R u71 Z745 71),(R Z5133 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z6911,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5427 u53 53),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1973 u118 118),Z7165,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u1 Z398 1),Z4564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5633,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u108 108),Z7495,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3451⟩,⟨⟨Z646,Z4984,Z646,Z646⟩,⟨Z1580,Z6294,Z1580,Z1580⟩,⟨(R u127 Z2443 127),(R Z7752 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3647⟩,⟨⟨Z788,(R (R (R Z5181 u50 50) u84 84) u114 114),Z788,Z788⟩,⟨Z1756,Z6976,Z1756,Z1756⟩,(R u56 Z2685 56),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4104,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z7038,Z1818,Z1818⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨Z295,(R Z4355 u53 53),Z295,Z295⟩,⟨(R Z1127 u118 118),(R (R Z5482 u50 50) u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),Z7281,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4680 u50 50) u53 53) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1372,(R Z5727 u38 38),Z1372,Z1372⟩,⟨Z2313,(R Z7595 u28 28),Z2313,Z2313⟩,Z3519⟩,⟨⟨Z687,(R (R Z5042 u50 50) u114 114),Z687,Z687⟩,⟨Z1635,(R Z6614 u108 108),Z1635,Z1635⟩,⟨Z2504,(R Z7808 u108 108),Z2504,Z2504⟩,Z3732⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4195 u22 22),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5342 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u68 Z1860 68),(R Z7078 u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4415,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5538 u38 38) u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R Z7353 u28 28),Z2074,Z2074⟩,Z3373⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z4931 u22 22) u50 50) u114 114),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5775 u50 50) u53 53) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z7674 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R Z5092 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z6891 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2630,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4231 u22 22) u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5390 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1922,Z7139,Z1922,Z1922⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4489 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R (R Z5592 u50 50) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7440 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3422⟩,⟨⟨Z609,Z4959,Z609,Z609⟩,⟨(R u126 Z1541 126),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7719 u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3618⟩,⟨⟨(R u71 Z751 71),(R Z5149 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,(R Z6922 u28 28),Z1714,Z1714⟩,(R Z2661 u123 123),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4300 u53 53) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R Z5439 u53 53),Z1053,Z1053⟩,⟨Z1977,(R Z7178 u28 28),Z1977,Z1977⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z422 65),Z4581,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5641 u50 50) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),Z7520,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3458⟩,⟨⟨Z651,Z4992,Z651,Z651⟩,⟨(R u127 Z1586 127),Z6342,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2459,(R Z7756 u28 28),Z2459,Z2459⟩,Z3663⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1762 u114 114),Z6990,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5320 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z7055,Z1823,Z1823⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z303 7),Z4372,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),(R (R Z5488 u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z7294,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318⟩,⟨⟨Z484,(R Z4715 u53 53),Z484,Z484⟩,⟨(R Z1390 u123 123),(R Z5736 u38 38),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7612,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3525⟩,⟨⟨Z695,(R (R Z5065 u22 22) u84 84),Z695,Z695⟩,⟨Z1642,Z6682,Z1642,Z1642⟩,⟨(R u57 Z2521 57),Z7821,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4203 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z918,(R Z5353 u90 90),Z918,Z918⟩,⟨(R (R Z1894 u38 38) u53 53),Z7101,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z330 71),Z4431,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5546,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),(R Z7360 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3380⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4940 u90 90),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1484,Z5818,Z1484,Z1484⟩,⟨(R u126 Z2386 126),(R Z7689 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R Z5107 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z6895,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2638,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R Z5401 u90 90),Z974,Z974⟩,⟨Z1954,Z7152,Z1954,Z1954⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4532 u38 38) u50 50) u114 114),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5604 u38 38) u53 53),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z7455,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428⟩,⟨⟨Z625,Z4967,Z625,Z625⟩,⟨Z1554,Z6114,Z1554,Z1554⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7728 u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3633⟩,⟨⟨Z774,(R Z5155 u84 84),Z774,Z774⟩,⟨(R (R Z1737 u38 38) u50 50),Z6934,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,Z2666,Z3875⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4316,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1064,(R (R Z5448 u50 50) u114 114),Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R Z7217 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z4627 u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5661 u38 38),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7568 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3472⟩,⟨⟨Z657,(R (R (R Z5006 u38 38) u50 50) u114 114),Z657,Z657⟩,⟨(R u127 Z1592 127),(R Z6434 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7764 u28 28) u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3690⟩,⟨⟨Z799,(R Z5245 u22 22),Z799,Z799⟩,⟨Z1771,(R (R Z6997 u28 28) u108 108),Z1771,Z1771⟩,Z2757,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4135 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5329 u38 38) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z7059,Z1830,Z1830⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z309 7),Z4383,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5495 u50 50) u53 53) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),Z7301,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3323⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4906 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u76 Z1426 76),Z5761,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2334,Z7622,Z2334,Z2334⟩,Z3563⟩,⟨⟨Z701,(R (R Z5073 u84 84) u90 90),Z701,Z701⟩,⟨Z1650,Z6710,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z7828 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4212 u22 22) u38 38),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,(R Z5361 u90 90),Z940,Z940⟩,⟨Z1902,(R Z7114 u108 108),Z1902,Z1902⟩,(R u121 Z2952 121)⟩,⟨⟨Z334,(R (R Z4447 u50 50) u114 114),Z334,Z334⟩,⟨Z1182,Z5564,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z7383,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4945 u90 90),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1495 u125 125),(R (R (R Z5824 u50 50) u53 53) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2393 126),(R (R Z7693 u28 28) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3609⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5121 u50 50) u84 84) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z6899,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3835⟩⟩,⟨⟨⟨Z194,(R Z4263 u90 90),Z194,Z194⟩,⟨(R (R Z995 u4 4) u28 28),Z5418,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1963,Z7161,Z1963,Z1963⟩,Z3115⟩,⟨⟨(R u71 Z370 71),Z4559,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),Z5625,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7476,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3445⟩,⟨⟨Z632,(R (R Z4973 u50 50) u114 114),Z632,Z632⟩,⟨Z1574,Z6162,Z1574,Z1574⟩,⟨(R u107 Z2438 107),(R Z7739 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3641⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5172 u50 50) u84 84) u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1743,(R Z6942 u108 108),Z1743,Z1743⟩,Z2674,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z287,Z4329,Z287,Z287⟩,⟨Z1075,(R (R Z5460 u38 38) u53 53),Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z7246,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z446,Z4643,Z446,Z446⟩,⟨Z1355,(R (R Z5681 u50 50) u114 114),Z1355,Z1355⟩,⟨Z2253,(R Z7584 u108 108),Z2253,Z2253⟩,Z3491⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5015 u50 50) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1598 127),(R Z6534 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7776,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R u76 Z803 76),(R (R Z5261 u22 22) u38 38),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1790 u43 43),Z7010,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2766 u118 118) u125 125),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4097 u50 50) u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),Z7025,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2825⟩,⟨⟨Z292,(R (R Z4347 u50 50) u114 114),Z292,Z292⟩,⟨(R Z1124 u118 118),(R Z5469 u53 53),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),(R Z7274 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z461 u12 12),(R (R Z4675 u50 50) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1365 u28 28),(R (R (R Z5711 u38 38) u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7592 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3506⟩,⟨⟨Z684,(R (R Z5036 u50 50) u114 114),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6562 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R Z7799 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5338 u90 90),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u68 Z1851 68),Z7073,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u71 Z318 71),(R (R Z4399 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1151,Z5519,Z1151,Z1151⟩,⟨Z2067,Z7337,Z2067,Z2067⟩,Z3339⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4914 u84 84),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1461,Z5769,Z1461,Z1461⟩,⟨(R Z2345 u125 125),Z7654,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3570⟩,⟨⟨(R u7 Z707 7),(R (R Z5081 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,Z6888,Z1657,Z1657⟩,⟨Z2619,(R Z7844 u108 108),Z2619,Z2619⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4227 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R (R (R Z5376 u50 50) u90 90) u114 114),Z961,Z961⟩,⟨Z1919,(R Z7131 u28 28),Z1919,Z1919⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4475,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u22 22),(R (R Z5575 u50 50) u114 114),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 Z2115 121),(R Z7419 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4954,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u126 Z1530 126),(R (R (R Z5839 u50 50) u53 53) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2422 u43 43) u63 63),Z7712,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3615⟩,⟨⟨(R u71 Z746 71),(R Z5136 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6919,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2655,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5429,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1974 u118 118),Z7166,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4565 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5636,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),Z7506,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3452⟩,⟨⟨Z647,(R (R Z4985 u50 50) u114 114),Z647,Z647⟩,⟨Z1581,(R Z6310 u28 28),Z1581,Z1581⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7753 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3649⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5197 u22 22) u38 38) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1759 u114 114),(R Z6978 u108 108),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2686,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u53 53),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5313 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z7047,Z1819,Z1819⟩,(R u127 Z2862 127)⟩,⟨⟨Z296,(R Z4356 u53 53),Z296,Z296⟩,⟨(R Z1128 u118 118),Z5483,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),Z7282,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z477 76),(R (R Z4687 u50 50) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1373,(R (R Z5728 u38 38) u53 53),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7596 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩,⟨⟨Z689,(R (R (R Z5043 u50 50) u53 53) u114 114),Z689,Z689⟩,⟨Z1637,Z6622,Z1637,Z1637⟩,⟨(R Z2505 u108 108),Z7810,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3733⟩⟩,⟨⟨⟨Z35,(R Z4196 u22 22),Z35,Z35⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5344 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1863 68),Z7089,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z324 71),Z4416,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5543,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),(R Z7356 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3375⟩,⟨⟨(R u107 Z535 107),(R Z4937 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5777 u50 50) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z7675,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R Z5094 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6892,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2632,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4240 u22 22) u53 53),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5391 u50 50) u90 90) u114 114),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1923,Z7140,Z1923,Z1923⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4491 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5596,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7444 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3424⟩,⟨⟨Z620,(R (R Z4960 u50 50) u114 114),Z620,Z620⟩,⟨(R u126 Z1542 126),Z6030,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7720,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3619⟩,⟨⟨Z758,(R Z5150 u84 84),Z758,Z758⟩,⟨(R Z1734 u38 38),Z6923,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2663 u123 123),Z3864⟩⟩,⟨⟨⟨Z247,(R Z4307 u90 90),Z247,Z247⟩,⟨Z1054,Z5444,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z7182,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z424 65),Z4583,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),(R Z5648 u53 53),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2228 107),(R Z7525 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3469⟩,⟨⟨Z652,Z4995,Z652,Z652⟩,⟨(R u127 Z1588 127),(R Z6362 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2461,(R Z7757 u28 28),Z2461,Z2461⟩,Z3665⟩,⟨⟨(R u76 Z796 76),(R (R Z5218 u22 22) u53 53),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1763 u114 114),(R Z6992 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4123 u22 22) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5321 u50 50) u90 90) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z7056,Z1824,Z1824⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z304 7),Z4376,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5490 u53 53),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z7295,Z2030,Z2030⟩,Z3319⟩,⟨⟨(R Z491 u90 90),(R Z4716 u53 53),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1391 u123 123),(R (R (R Z5738 u38 38) u50 50) u114 114),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2323,Z7618,Z2323,Z2323⟩,Z3543⟩,⟨⟨Z696,(R (R Z5066 u22 22) u84 84),Z696,Z696⟩,⟨Z1643,(R Z6690 u108 108),Z1643,Z1643⟩,⟨(R u57 Z2522 57),Z7822,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4204 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,(R Z5355 u90 90),Z921,Z921⟩,⟨(R Z1897 u53 53),Z7102,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),Z4432,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5549,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),Z7364,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3382⟩,⟨⟨(R u76 Z575 76),(R (R Z4941 u38 38) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1485,(R Z5819 u53 53),Z1485,Z1485⟩,⟨(R u126 Z2388 126),(R Z7690 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3595⟩,⟨⟨(R u7 Z723 7),(R Z5108 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6896,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2640,Z3829⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z4256 u90 90),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z977,(R (R (R Z5403 u50 50) u90 90) u114 114),Z977,Z977⟩,⟨Z1955,Z7153,Z1955,Z1955⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4539 u38 38) u53 53),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5610,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2136,Z7462,Z2136,Z2136⟩,Z3430⟩,⟨⟨Z628,(R Z4968 u38 38),Z628,Z628⟩,⟨Z1555,Z6126,Z1555,Z1555⟩,⟨(R u107 Z2434 107),(R Z7729 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3635⟩,⟨⟨Z778,(R Z5165 u84 84),Z778,Z778⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z6936 u28 28),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u56 Z2671 56),Z3881⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4320,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1067,(R Z5450 u53 53),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z7221,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z431 65),(R (R Z4628 u50 50) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5664,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7572,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3475⟩,⟨⟨Z663,(R (R Z5008 u38 38) u53 53),Z663,Z663⟩,⟨(R u127 Z1594 127),Z6442,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7766 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3691⟩,⟨⟨Z800,(R (R Z5247 u22 22) u38 38),Z800,Z800⟩,⟨(R Z1787 u43 43),(R Z6999 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2758,(R Z4079 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4136 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5330 u90 90),Z864,Z864⟩,⟨Z1832,Z7062,Z1832,Z1832⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z314 7),Z4384,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5497 u50 50) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u38 38),(R Z7303 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3326⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4908 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u76 Z1430 76),(R (R Z5762 u50 50) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,(R Z7623 u108 108),Z2336,Z2336⟩,Z3564⟩,⟨⟨Z702,(R (R Z5074 u84 84) u90 90),Z702,Z702⟩,⟨Z1653,Z6884,Z1653,Z1653⟩,⟨(R u121 Z2550 121),Z7834,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4215 u22 22),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,(R (R Z5365 u38 38) u90 90),Z942,Z942⟩,⟨Z1903,Z7122,Z1903,Z1903⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z336 7),Z4463,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,(R (R Z5566 u50 50) u114 114),Z1187,Z1187⟩,⟨(R u57 Z2091 57),Z7386,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3388⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1496 u125 125),(R (R Z5826 u50 50) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2394 126),(R Z7695 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3610⟩,⟨⟨(R u71 Z739 71),(R Z5125 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6900,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4271 u38 38) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5421,Z1023,Z1023⟩,⟨Z1965,Z7162,Z1965,Z1965⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨Z387,Z4560,Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5626 u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7477,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3446⟩,⟨⟨Z635,Z4974,Z635,Z635⟩,⟨(R Z1577 u63 63),Z6178,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7742 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3642⟩,⟨⟨(R Z783 u12 12),(R Z5173 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1749,Z6953,Z1749,Z1749⟩,Z2675,(R Z4055 u22 22)⟩⟩,⟨⟨⟨Z288,Z4332,Z288,Z288⟩,⟨Z1103,(R Z5462 u38 38),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z7251 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z450,Z4644,Z450,Z450⟩,⟨Z1358,(R (R Z5687 u50 50) u114 114),Z1358,Z1358⟩,⟨Z2254,(R Z7588 u28 28),Z2254,Z2254⟩,Z3500⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5019,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1600,(R Z6538 u28 28),Z1600,Z1600⟩,⟨Z2482,Z7782,Z2482,Z2482⟩,Z3710⟩,⟨⟨Z804,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),Z804,Z804⟩,⟨(R Z1791 u43 43),Z7016,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2767 u118 118) u125 125),Z4092⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28466 ok28466)
