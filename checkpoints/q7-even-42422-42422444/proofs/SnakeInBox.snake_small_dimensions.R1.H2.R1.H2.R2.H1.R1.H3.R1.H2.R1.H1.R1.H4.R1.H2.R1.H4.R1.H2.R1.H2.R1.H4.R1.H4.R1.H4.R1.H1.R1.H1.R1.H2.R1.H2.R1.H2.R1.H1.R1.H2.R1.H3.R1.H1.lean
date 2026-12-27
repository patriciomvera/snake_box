import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33523 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105557411430407) (lf 8781559988681230073878) (lf 155653)) (node (lf 90068884532267570048622602) (lf 1008900880973791256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301325) (lf 8855256905078282829868) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194343) (lf 9150620998433449492552) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 128652189450280) (lf 7453367404769078444074) (lf 9887652990688889487364)) (node (lf 1080969475564880044) (lf 1080992560946429976) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794259) (lf 9150666019036560490540) (lf 1794259) (lf 1794259)) (node (lf 1933532) (lf 8855464099248444571744) (lf 1933532) (lf 1933532))) (node (node (lf 954848892909928580) (lf 1116994971229945914) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211743) (lf 954873082634993736) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 7379562422871689527354) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 8191075019440519381000) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 1008926172627337306) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 864793387331960872) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603345245797105732) (lf 1035940077366984768) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424613) (lf 82473304375316) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 131950455947288) (lf 7674755346455666966554) (lf 1597579)) (node (lf 33538124898317) (lf 1026922976333217816) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 8043645201829859950636) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107217) (lf 1117012568046501978) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1433739) (lf 981879286095626284) (lf 8191264192615101841456) (lf 1433739)) (node (lf 1515699) (lf 136349911810088) (lf 1515699) (lf 1515699)) (node (lf 1827027) (lf 8412580088802280210486) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 9127813128) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 112163608911944) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 981901277469032532) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 9150485882748046737466) (lf 15101321423) (lf 15101321423)) (node (lf 3473723) (lf 909828288926007304) (lf 3473723) (lf 3473723))) (node (node (lf 123156108132508) (lf 1035953267949748324) (lf 123156108132508) (lf 123156108132508)) (node (lf 56630151028807) (lf 1035933474257109032) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857387704486) (lf 9150566950839874437184) (lf 130857387704486) (lf 130857387704486)) (node (lf 3285391) (lf 7453340371076686266388) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155205) (lf 116558702665812) (lf 7305793446681575456800) (lf 1155205)) (node (lf 4228259887) (lf 1053952271081603096) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 954875282731991084) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 8265123246295321624660) (lf 1007667) (lf 1007667))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 13960151120) (lf 3288604689)) (node (lf 828762948696850582) (lf 900819991501799478) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101239497) (lf 1026932877441138742) (lf 15101239497) (lf 15101239497)) (node (lf 3260687) (lf 909831586588475454) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 1080973871060746312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272032) (lf 1080987066341130336) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321437) (lf 8412697184591615311930) (lf 15101321437) (lf 15101321437)) (node (lf 3293509) (lf 8781559980984648679432) (lf 3293509) (lf 3293509))) (node (node (lf 1417379) (lf 1117024658312331376) (lf 1417379) (lf 1417379)) (node (lf 13490512069) (lf 131955086458920) (lf 13490512069) (lf 13490512069)) (node (lf 1071986469458690250) (lf 954875284611039304) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3424633) (lf 6125039690877872898070) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926082057) (lf 94567328481320) (lf 7453340380972290916390) (lf 40134926082057)) (node (lf 62125695688745) (lf 1080980466318344216) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556937) (lf 8412697176895033917484) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161204) (lf 8855491114249139077204) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 8191264204709729747014) (lf 14161240211)) (node (lf 105015911276699) (lf 1026922980091658298) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 8855419040162426601526) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178785) (lf 6493929528659879837704) (lf 3178785) (lf 3178785))) (node (node (lf 990878240020267148) (lf 128656551796842) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 954857684640038952) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 8855491099955487916090) (lf 7181459523) (lf 7181459523)) (node (lf 3359067) (lf 96766418878476) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 102258474024984) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 1080989262411497512) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177957) (lf 8412697192288196706376) (lf 16175177957) (lf 16175177957)) (node (lf 10470088715) (lf 882806692101259286) (lf 10470088715) (lf 10470088715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223064088) (lf 8191075029336124031002) (lf 77978150488493595035746308)) (node (lf 129204227498147) (lf 1116987273641295896) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132676) (lf 918836590108164140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943823) (lf 981901280690258004) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206988890263601156) (lf 819749699509993516) (lf 7674755355251759988778) (lf 1206988890263601156)) (node (lf 3959873587) (lf 100066027552808) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 7822257256844736544822) (lf 14698569875) (lf 14698569875)) (node (lf 1818814) (lf 8855491120846208843872) (lf 1818814) (lf 1818814))) (node (node (lf 10256632915856606773254) (lf 954868683179196480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893667069982) (lf 1035937875927810120) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 8265006138411358617658) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 7453232278088559411208) (lf 3440941) (lf 3440941))) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 1008908577555300392) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 8043735284817523802176) (lf 15906676933) (lf 15906676933)) (node (lf 3359079) (lf 828750302298767380) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 10470121512) (lf 7453232291282698944544) (lf 7158066364012550996100)) (node (lf 11068532865974057410572) (lf 112163071459352) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449862223) (lf 8633941012189639344172) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990160) (lf 1080987069562355808) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1695879) (lf 1035922479140667403) (lf 909831590682116158) (lf 1695879)) (node (lf 12349489300) (lf 900814493943660588) (lf 12349489300) (lf 12349489300)) (node (lf 1826967) (lf 9150449851752004452406) (lf 1826967) (lf 1826967)) (node (lf 3211529) (lf 101165405528090) (lf 3211529) (lf 3211529))) (node (node (lf 10404368998033136959498) (lf 981894678989979720) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 1053958871507091540) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 1026932877709574202) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 7453340364479616499720) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 1080989264223535204) (lf 1335331) (lf 1335331)) (node (lf 13490512067) (lf 112163608395816) (lf 13490512067) (lf 13490512067)) (node (lf 1925227) (lf 8855446067257749012544) (lf 1925227) (lf 1925227)) (node (lf 3441009) (lf 8191246162823429537812) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1613957) (lf 123155772432480) (lf 7674755349754201849888) (lf 1613957)) (node (lf 7449468967) (lf 119860458373144) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 1035940076024807468) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 8855419056655101018196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 954863185889493046) (lf 7453376422963449479230) (lf 1543675923)) (node (lf 16711622839) (lf 1008906382558887990) (lf 16711622839) (lf 16711622839)) (node (lf 136354475966664) (lf 1117004869988712502) (lf 136354475966664) (lf 136354475966664)) (node (lf 3227925) (lf 7305541231908302716936) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 116561923891284) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1080989265364385892) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 9150566947541339553850) (lf 15101304993) (lf 15101304993)) (node (lf 3457353) (lf 130851011411976) (lf 3457353) (lf 3457353))) (node (node (lf 1876141) (lf 102265050841112) (lf 1876141) (lf 1876141)) (node (lf 114912455598217) (lf 1026937269984591912) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071985919098699946) (lf 1035940077903855688) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539321) (lf 7305631311597431685142) (lf 3539321) (lf 3539321)))) (node (node (node (lf 109960357789828) (lf 105562444922920) (lf 108862791794726) (lf 109960357789828)) (node (lf 35737416572945) (lf 1053962166686400536) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322191048) (lf 8412724198492798189612) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039992) (lf 8634085152666482901082) (lf 2039992) (lf 2039992))) (node (node (lf 46730922074117) (lf 112162669387834) (lf 122059347443786) (lf 46730922074117)) (node (lf 104466155454618) (lf 1116994972639232058) (lf 104466155454618) (lf 104466155454618)) (node (lf 999919527894007962) (lf 8634085132875273601078) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162407) (lf 7453160220494521352200) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 136353133158520) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 1035922479140667432) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 7822320312737077985344) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 7305793435686459179020) (lf 3490139) (lf 3490139))) (node (node (lf 1035927981531652230) (lf 123151745089560) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478226456714) (lf 1080992560946429992) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906676909) (lf 9150566955237920948296) (lf 15906676909) (lf 15906676909)) (node (lf 123154362793995) (lf 7453340372176197894166) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1335429) (lf 116557292929048) (lf 828755800259641370) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1008906378532012056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 8412553061706957799468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855513644349823500462) (lf 1053958874728317012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095354028164) (lf 864785695783780396) (lf 855785096081817648) (lf 918820095354028164)) (node (lf 1532083) (lf 13691486248) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879316) (lf 8633913996089433210934) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3195139) (lf 8855491123045232099428) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 1026926277485690944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575611) (lf 116561924030548) (lf 12953575611) (lf 12953575611)) (node (lf 1576312652513787934) (lf 9150449853951027707962) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211569) (lf 7231916385199915925512) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293657) (lf 1035951068658057312) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167502018) (lf 1080966172666970152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219142) (lf 8634031095177303195712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539303) (lf 7453232284685629177876) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1409392645) (lf 102265051471930) (lf 7453277327278972731424) (lf 1409392645)) (node (lf 15906218155) (lf 1053947873035026456) (lf 15906218155) (lf 15906218155)) (node (lf 16040730831) (lf 7822320301741961707564) (lf 16040730831) (lf 16040730831)) (node (lf 132506990543024) (lf 1080989268585611364) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 927837191354269830) (lf 1053936880133685292) (lf 13154844740) (lf 927837191354269830)) (node (lf 11437512784544503578646) (lf 1008900885000749100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 8265042165009354391606) (lf 14966907031) (lf 14966907031)) (node (lf 3195149) (lf 11141079078) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 1026930675263766600) (lf 102815008792731) (lf 102815008792731)) (node (lf 11806208975238779502624) (lf 1026940572277702746) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1843297) (lf 1117004870257147962) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 107761266884616) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 1080990363466727526) (lf 1400995) (lf 1400995)) (node (lf 15503777987) (lf 1053952271081603112) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261609034) (lf 8855464081656258527296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359091) (lf 111060607123476) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 126454307012619) (lf 122056528871456) (lf 319495)) (node (lf 16040468655) (lf 128656551526424) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540187664) (lf 8043735273822407524396) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15168323762) (lf 8634085149367948017748) (lf 15168323762) (lf 15168323762))) (node (node (lf 10134659219) (lf 1008906381418037302) (lf 111063425695806) (lf 10134659219)) (node (lf 1531963) (lf 1080963976596946998) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 8486457137089800208438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 828743704423596040) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230805) (lf 125358016593927) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570617411) (lf 1080992563899269226) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 8855446063959214129210) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 7453160222693544607756) (lf 3178833) (lf 3178833))) (node (node (lf 30239321546787) (lf 123155772080152) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 1008926169741606952) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 8043735289215570313288) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 828753600967917590) (lf 3391869) (lf 3391869)))) (node (node (node (lf 221195) (lf 116557292929064) (lf 114360350015526) (lf 221195)) (node (lf 91882494582086001678942224) (lf 1053965465221333016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653896) (lf 8634103141776224976940) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1007725) (lf 8634103167064992415834) (lf 1007725) (lf 1007725))) (node (node (lf 1243039678052057092) (lf 981886982677020730) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4094124077) (lf 981890282352754752) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 8634103147273783115830) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 7305604282303086018568) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 4228112411) (lf 4228112411)) (node (lf 11953940559313576148996) (lf 864791188308672552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007331) (lf 8486403099391829803072) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 8191264172823892541452) (lf 3375457) (lf 3375457))) (node (node (lf 162730472685576) (lf 131948911853592) (lf 162730472685576) (lf 162730472685576)) (node (lf 130306155323595) (lf 7084369473998944649260) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929895) (lf 8855446071655795523656) (lf 62129856929895) (lf 62129856929895)) (node (lf 2684551175) (lf 8191237156723686408214) (lf 2684551175) (lf 2684551175))))) (node (node (node (node (lf 1335431) (lf 125353386082328) (lf 7453340374375221149722) (lf 1335431)) (node (lf 1417261) (lf 1080963973643681816) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9150422824656682041388) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792662171728) (lf 1026940575498928218) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 385041) (lf 112161729118219) (lf 7305793455477668479024) (lf 385041)) (node (lf 12282388643) (lf 125354795368488) (lf 12282388643) (lf 12282388643)) (node (lf 14832804037) (lf 918839889314185270) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 9150639029324633423974) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 1080969472745799744) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575583) (lf 126457528680550) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 8265042167208377647162) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522871) (lf 96766150443016) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954589) (lf 1080987064931844192) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 954868679756480552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 8412697187890150195264) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457387) (lf 96766955749396) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 109961632866376) (lf 891813892027105312) (lf 10000343173)) (node (lf 15906218125) (lf 954873077803057176) (lf 15906218125) (lf 15906218125)) (node (lf 14966972615) (lf 8486403088396713525292) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 1117019165116268646) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 13289062470) (lf 5435957261)) (node (lf 105015642841255) (lf 1080958479038808108) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040021) (lf 9150485880549023481910) (lf 2040021) (lf 2040021)) (node (lf 3326221) (lf 11812118576) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 1053952273028038728) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389089) (lf 1117012564825276506) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348640) (lf 8634031091878768312378) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522881) (lf 108860778528776) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 1080992562489983082) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 123158993305640) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407546245291) (lf 9150620994035402981440) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539315) (lf 7010456384819777716246) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 131951865421936) (lf 7453277330577507614758) (lf 1368199)) (node (lf 12819226791) (lf 1008922871206674456) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 8634031084182186917932) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147495) (lf 8634103163766457532500) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1053942377423388726) (lf 114362363281476) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 112162669559866) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 8265123229802647207990) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 8191020976244990836744) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 126457528508518) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 837764092583575592) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 9150611983537613340730) (lf 6778806307) (lf 6778806307)) (node (lf 3424597) (lf 7453232280287582666764) (lf 3424597) (lf 3424597))) (node (node (lf 88858040197222780681601030) (lf 131951865233432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 1026943867054456872) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177963) (lf 8634031099575349706824) (lf 16175177963) (lf 16175177963)) (node (lf 3506557) (lf 828759098526138390) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1269899) (lf 123154631229480) (lf 909828291207708714) (lf 1269899)) (node (lf 132504104607919) (lf 1053967664244621336) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 8855473077860397006892) (lf 1745107) (lf 1745107)) (node (lf 892989) (lf 8855491117547673960538) (lf 892989) (lf 892989))) (node (node (lf 10537312389) (lf 1035930175722176523) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 1053947876390813760) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 8855473083357955145782) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 6493974564656153624584) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 1080980468130512980) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1035927976698888232) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 954875284074168384) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795))) (node (node (lf 32438613270563) (lf 864785690750451736) (lf 32438613270563) (lf 32438613270563)) (node (lf 121509793849485) (lf 8043600165833586163756) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143666798638) (lf 8855464086054305038408) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 100059182202887) (lf 108861718052886) (lf 100059182202887) (lf 100059182202887)))))) (node (node (node (node (node (lf 286725) (lf 105562176487448) (lf 114359276273686) (lf 286725)) (node (lf 90068884532267569981440010) (lf 1026915279751708696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 9150404810258172526636) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194319) (lf 8855491107652069310536) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 131950724382760) (lf 107763548586026) (lf 1206973497100812292)) (node (lf 131954281685166) (lf 1117021358502264856) (lf 131954281685166) (lf 131954281685166)) (node (lf 1728707) (lf 7084387493895012302902) (lf 1728707) (lf 1728707)) (node (lf 16040845503) (lf 9150612004428334268512) (lf 16040845503) (lf 16040845503))) (node (node (lf 1237015) (lf 1116994971498381370) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 981894680399265864) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 918839889582620730) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 87970057289736) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 1080983766396960858) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 112162668757032) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603345246266892356) (lf 1053954475876499520) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3457381) (lf 7453178241490100633620) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 136348502523928) (lf 8191264180520473935898) (lf 1335443)) (node (lf 11068532865974057410602) (lf 1053944574500093976) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449731147) (lf 8265006130714777223212) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107185) (lf 1026943874033811552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 111062486171696) (lf 1695883)) (node (lf 12416606357) (lf 819749700650844204) (lf 12416606357) (lf 12416606357)) (node (lf 1728711) (lf 8486367065097252634678) (lf 1728711) (lf 1728711)) (node (lf 3547567) (lf 909804098395127820) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 112163608944712) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 1008922875233304660) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 954875283671515194) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 936849886690279432) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453079196) (lf 1053967666190827620) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027628456416746422278) (lf 1053947873035026472) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008761233574) (lf 8412724209487914467392) (lf 127008761233574) (lf 127008761233574)) (node (lf 3342703) (lf 7453367392674450538516) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 119857237516378) (lf 107762877497376) (lf 13221601413)) (node (lf 3154468903) (lf 1080973869248479256) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 981896880496263212) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 8412697198885266473044) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 112162400952374) (lf 15973417070) (lf 5436088337)) (node (lf 855785096552431766) (lf 112162401124406) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711950549) (lf 1035940076695896118) (lf 16711950549) (lf 16711950549)) (node (lf 3293455) (lf 13556949066) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 1117002667811340360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115624206496) (lf 1117015863360159840) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321425) (lf 8486484160886587736122) (lf 15101321425) (lf 15101321425)) (node (lf 3211591) (lf 8191291192222633558024) (lf 3211591) (lf 3211591))) (node (node (lf 15369347235) (lf 10469310488) (lf 15369347235) (lf 15369347235)) (node (lf 110514274869385) (lf 136353133035560) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458690218) (lf 981896882375311432) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3449251) (lf 6493974572352735019030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266664) (lf 7305793449980110340134) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 1117009263874179096) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579145) (lf 8634058105779951190060) (lf 132505178579145) (lf 132505178579145)) (node (lf 206716307161204) (lf 9150639019429028773972) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 1116992772475125814) (lf 114362497499206) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1035930179346415674) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 9150566945342316298294) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211553) (lf 828744803935240200) (lf 3211553) (lf 3211553))) (node (node (lf 990879889489035404) (lf 131955086647408) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 981879282806915112) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 9150639005135377612858) (lf 7181459491) (lf 7181459491)) (node (lf 3391835) (lf 909828289194442764) (lf 3391835) (lf 3391835))) (node (node (lf 819750800901554310) (lf 105557411561496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 1117018059967332392) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177933) (lf 8486484168583169130568) (lf 16175177933) (lf 16175177933)) (node (lf 9060024331) (lf 891813891356016662) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1106053) (lf 109960491499544) (lf 87971265249306) (lf 1106053)) (node (lf 129205167038635) (lf 864791188308672536) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 7822257251347178405932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 1008922878454530132) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 837764098019508268) (lf 8191264189316566958122) (lf 112710479093893)) (node (lf 3959840803) (lf 102265050841128) (lf 3959840803) (lf 3959840803)) (node (lf 1744981) (lf 8043618185729653817398) (lf 1744981) (lf 1744981)) (node (lf 15973728446) (lf 9150639026026098540640) (lf 15973728446) (lf 15973728446))) (node (node (lf 100615985488019) (lf 981890280943468608) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732412989545260630046) (lf 1053952274437324872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034767) (lf 8412580091001303466042) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 91268592222216) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 1026943867054456839) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 1026922976333217832) (lf 117111747289221) (lf 117111747289221)) (node (lf 129757741859012) (lf 8265096213702441074752) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408231) (lf 7453205263087864905748) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 94568470110252) (lf 91270202834976) (lf 1089541)) (node (lf 11879686315) (lf 954868679756480536) (lf 11879686315) (lf 11879686315)) (node (lf 14027448523) (lf 8855301941074556616748) (lf 14027448523) (lf 14027448523)) (node (lf 132507124990128) (lf 1117015866581385312) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433759) (lf 1053936877918584839) (lf 12752191550) (lf 1433759)) (node (lf 1499191) (lf 112161730035756) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 918844287360761910) (lf 1630359) (lf 1630359)) (node (lf 3227913) (lf 792721503199559712) (lf 3227913) (lf 3227913))) (node (node (lf 10404369013426501148682) (lf 981894679258415176) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35738221944865) (lf 1080980469271363668) (lf 35738221944865) (lf 35738221944865)) (node (lf 14967070927) (lf 1035940076964331578) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 104462731952136) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 954873077803057192) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930564976683) (lf 9150593972437638709312) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457393) (lf 108861583835156) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 125354795368459) (lf 8191264183819008819232) (lf 1105927)) (node (lf 11879702699) (lf 123158993305624) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1053954474534322220) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 9150566961834990714964) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 981884783385329718) (lf 108864402407486) (lf 1812111379)) (node (lf 136902151184567) (lf 1026920781068402742) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 8043735279319965663286) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7453115184498247565320) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 119860458741850) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1117018062383415396) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 8412724206189379584058) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 7453151215494289850380) (lf 3195211) (lf 3195211))) (node (node (lf 1876101) (lf 105563585773592) (lf 1876101) (lf 1876101)) (node (lf 13490495625) (lf 1053958868151468072) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1053954476413370440) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 7453205264187376533526) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109960357789828) (lf 109960223064104) (lf 7674755353052736733222) (lf 109960357789828)) (node (lf 62126769446953) (lf 1080983764853276696) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080978823360118984) (lf 8634085127377715462188) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1007723) (lf 8855446081551400173658) (lf 1007723) (lf 1007723))) (node (node (lf 1243006692703223812) (lf 112162669420602) (lf 122059750096976) (lf 1243006692703223812)) (node (lf 104466155389082) (lf 900825489059938368) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810525) (lf 8855446061760190873654) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 8191029983444245594120) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 136353133191288) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 1053936877918584872) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 8043681241621995257920) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 7453376395475658784780) (lf 3277151) (lf 3277151))) (node (node (lf 8486322024707295297670) (lf 125351036780568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 1117021358502264872) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906480301) (lf 8412724213885960978504) (lf 15906480301) (lf 15906480301)) (node (lf 136348502523915) (lf 8191210135125922136086) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 1597573) (lf 119855827861528) (lf 7453250302382673575962) (lf 1597573)) (node (lf 8633913991695816810634) (lf 1026920777309929496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898083468) (lf 8486340038001930223660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 1080980472492589140) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 900814492534374444) (lf 909828291610361904) (lf 918828891447050372)) (node (lf 1466531) (lf 116558702215208) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509764628) (lf 8855274924974350483510) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3227907) (lf 9150639028225121796196) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 1035933476472012864) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372703) (lf 119860458913882) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 918844287629197370) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 7305703361494888349704) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808763408) (lf 1053965465221332999) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7822338331541218279556) (lf 1116994970222805032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219110) (lf 8855392024062220468288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 91269397528596) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 102265051504698) (lf 96767761055776) (lf 4630618117)) (node (lf 11879686285) (lf 1080969471201902616) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 8043681230626878980140) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 1117018065604640868) (lf 974965) (lf 974965))) (node (node (lf 1140957193) (lf 1080958477629521964) (lf 909835988728627270) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1026915283510263852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122059885166742) (lf 8412616117599299239990) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244301) (lf 101166479269930) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 1026930672914726923) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047604256) (lf 1035947771532460122) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 8043735281518988918842) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 7453376393276635529224) (lf 3440961) (lf 3440961))) (node (node (lf 1466531) (lf 1080990361923141643) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 1080973869248479272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 9150611986836148224064) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391859) (lf 8781559987581718446100) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 126454307315814) (lf 828755801064947750) (lf 581639)) (node (lf 11745452199) (lf 131955086458904) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 8265096202707324796972) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 991349) (lf 8855446078252865290324) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1026920779659116598) (lf 8781560010671462629438) (lf 10403094675)) (node (lf 34638710399003) (lf 1116992773615976502) (lf 34638710399003) (lf 34638710399003)) (node (lf 50033349713947) (lf 8634031089679745056822) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 7305577260705321746440) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 125358016880740) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1117021360918298730) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 9150593969139103825978) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 82472767504396) (lf 3244369) (lf 3244369))) (node (node (lf 30239724216359) (lf 125354795368472) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1026940568519524392) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 8265096218100487585864) (lf 7584194661) (lf 7584194661)) (node (lf 3416479) (lf 7453232285785140805654) (lf 3416479) (lf 3416479)))) (node (node (node (lf 352267) (lf 116557561364520) (lf 828759099868315690) (lf 352267)) (node (lf 91882494649641645491159056) (lf 1080987063388209176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728595) (lf 8855464070661142249516) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 8855464095949909688410) (lf 1007709) (lf 1007709))) (node (node (lf 10537312403) (lf 1008908580172857402) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 1008911880117026880) (lf 4362575917) (lf 4362575917)) (node (lf 15101305051) (lf 8855464076158700388406) (lf 15101305051) (lf 15101305051)) (node (lf 3408169) (lf 7453178234893030866952) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 1008922874092453972) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 112162400288808) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442819) (lf 8633977051981774651456) (lf 15772442819) (lf 15772442819)) (node (lf 3408225) (lf 111060070252556) (lf 3408225) (lf 3408225))) (node (node (lf 162730942472200) (lf 136347495235608) (lf 162730942472200) (lf 162730942472200)) (node (lf 114912724082829) (lf 7379517379178834346028) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929871) (lf 9150593976835685220424) (lf 62129856929871) (lf 62129856929871)) (node (lf 9060024344) (lf 107762206408726) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 1597575) (lf 126452897726488) (lf 8191210137324945391642) (lf 1597575)) (node (lf 33538393350187) (lf 1116992771199516696) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 7379562415175108132908) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662171696) (lf 1035947774753685594) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 647185) (lf 112161729896492) (lf 107763951239216) (lf 647185)) (node (lf 12282388627) (lf 126454307012648) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 7822284278442500816950) (lf 14832803989) (lf 14832803989)) (node (lf 3326211) (lf 9150666050922397696102) (lf 3326211) (lf 3326211))) (node (node (lf 1261025489527685140) (lf 1080969473014235200) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819325111) (lf 128656551936106) (lf 12819325111) (lf 12819325111)) (node (lf 15101321423) (lf 8412616119798322495546) (lf 15101321423) (lf 15101321423)) (node (lf 3359035) (lf 855785093397463048) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454623) (lf 1117015861950873696) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 981890277923356712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 8486484164185122619456) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539307) (lf 891813891221798932) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122437) (lf 109961632899144) (lf 909828290536620064) (lf 1122437)) (node (lf 1062946280693907596) (lf 1008916274136809496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 8633977040986658373676) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 1080992567120494698) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 837769595577647158) (lf 936859785516154954) (lf 2214731785)) (node (lf 105015642841239) (lf 1116987276057837612) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843401) (lf 954875283403079734) (lf 1843401) (lf 1843401)) (node (lf 3162383) (lf 11812167728) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 1080973869248479239) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 1026943870812586080) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600452128) (lf 8855392020763685584954) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 7674755336560062316552) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 1080992562758418538) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 125358016593960) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 8855491103254022799424) (lf 131407411962059) (lf 131407411962059)) (node (lf 3252619) (lf 7453178242589612261398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 131951865454704) (lf 96768163708966) (lf 1630343)) (node (lf 16040452263) (lf 1026937269984591896) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 8855392013067104190508) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 8855464092651374805076) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1053942377691824182) (lf 122058944790596) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 954865386053599290) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 8412697182392592056374) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 81372987424776) (lf 3244315) (lf 3244315))) (node (node (lf 720662262378037388) (lf 126457528238091) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 864785690750451752) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 8634112156672061128762) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 91268860657676) (lf 3473749) (lf 3473749))) (node (node (lf 88859811084653856798556166) (lf 136349911810072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 1053965465221333032) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726117) (lf 8855392028460266979400) (lf 15906726117) (lf 15906726117)) (node (lf 3539325) (lf 7453277321781414592534) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1400971) (lf 125353654517800) (lf 936849888971980842) (lf 1400971)) (node (lf 132504104607917) (lf 1080989262411497496) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 9150620983040286703660) (lf 14698586323) (lf 14698586323)) (node (lf 761917) (lf 9150639022727563657306) (lf 761917) (lf 761917))) (node (node (lf 117108525670533) (lf 1053944576715079738) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 1080969474155085888) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 8855491097756464660534) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 828750301493461000) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 1117009264881107028) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 1053942375476805672) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162520133) (lf 981896881838440512) (lf 59930162520133) (lf 59930162520133)) (node (lf 3539297) (lf 7453160227091591118868) (lf 3539297) (lf 3539297))) (node (node (lf 58827831877675) (lf 900814488306286616) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 8264961094718503436332) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503516619794991923246) (lf 9150611991234194735176) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 100064618266648) (lf 7674755344256643710998) (lf 100064618266648) (lf 100064618266648)))))) (node (node (node (node (node (lf 548869) (lf 105557411430411) (lf 122055857782806) (lf 548869)) (node (lf 102816082665643) (lf 1053936877918584856) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 7084387488397454164012) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 9150639012831959007304) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652990688889487364) (lf 136348502523944) (lf 7453376411968333201450) (lf 9887652990688889487364)) (node (lf 131954281685164) (lf 1117024657037197336) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728659) (lf 7379535399074901999670) (lf 1728659) (lf 1728659)) (node (lf 1949918) (lf 8855473106447699329120) (lf 1949918) (lf 1949918))) (node (node (lf 84022336846697872777953286) (lf 900825487650652224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 1008916278163537992) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 7822284280641524072506) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 828753600028393480) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 1080983766665396314) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 954865381221548072) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676963) (lf 1080976073640771648) (lf 15906676963) (lf 15906676963)) (node (lf 3506533) (lf 6125039689778361270292) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 136348770959384) (lf 111061009776666) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1116994970222805016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989319) (lf 8412580083304722071596) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 1035951073288568928) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302663) (lf 1008900883859898412) (lf 114361021104176) (lf 1302663)) (node (lf 1466517) (lf 837764099160358956) (lf 1466517) (lf 1466517)) (node (lf 1728663) (lf 8633941017687197483062) (lf 1728663) (lf 1728663)) (node (lf 3383707) (lf 909804098797781004) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 954873081225707592) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084410014100092207262) (lf 1026937273742819412) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070927) (lf 981896881435787322) (lf 14967070927) (lf 14967070927)) (node (lf 3326269) (lf 12349145096) (lf 3326269) (lf 3326269))) (node (node (lf 123158188531870) (lf 1053967666459263076) (lf 123158188531870) (lf 123158188531870)) (node (lf 12027736542807803314182) (lf 1080969471201902632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857387475110) (lf 8486511185782886891584) (lf 130857387475110) (lf 130857387475110)) (node (lf 3375473) (lf 107762072190996) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1220741) (lf 119857237549146) (lf 7453376406470775062560) (lf 1220741)) (node (lf 4228243499) (lf 1117002666804314136) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 1008918478260535340) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 8486484175180238897236) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 112162400985142) (lf 7305793463174249873470) (lf 5436219409)) (node (lf 855784546461073558) (lf 954863187030343734) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711852233) (lf 1053954475205410870) (lf 16711852233) (lf 16711852233)) (node (lf 3326223) (lf 13556998218) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 1117002668079775816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115221553312) (lf 1035953269090599012) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321377) (lf 8634058113476532584506) (lf 15101321377) (lf 15101321377)) (node (lf 3342663) (lf 114358336749576) (lf 3342663) (lf 3342663))) (node (node (lf 1876131) (lf 94568469331992) (lf 1876131) (lf 1876131)) (node (lf 13490512009) (lf 981901273039798312) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458493610) (lf 1008918480139583560) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3473785) (lf 828750302432985110) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 102263909990440) (lf 107763280150566) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 1008926169741606936) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 8855419034664868462636) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307161204) (lf 9150666041026793046100) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 900822189115768890) (lf 122059079008326) (lf 1220629)) (node (lf 102816351084699) (lf 1053944577855930426) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 8412724203990356328502) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 7010438362724686807048) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 131955086458891) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1008900880973791272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 9150666026733141884986) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 12349177868) (lf 3440987) (lf 3440987))) (node (node (lf 1035923583015338118) (lf 13690535960) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 1053968763756265512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 8634058121173113978952) (lf 16175177901) (lf 16175177901)) (node (lf 100064618266635) (lf 909828289865531414) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1138821) (lf 13691314200) (lf 7453232287984164061210) (lf 1138821)) (node (lf 129205167022243) (lf 900819985864507416) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707800064226900869260) (lf 8043618180232095678508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1026937276964044884) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552966797) (lf 864785690750451719) (lf 111062083518506) (lf 112711552966797)) (node (lf 3959840787) (lf 105563585773608) (lf 3959840787) (lf 3959840787)) (node (lf 51132995625029) (lf 8264979114614571089974) (lf 51132995625029) (lf 51132995625029)) (node (lf 15973728446) (lf 9150666047623862812768) (lf 15973728446) (lf 15973728446))) (node (node (lf 12282159251) (lf 1008911878707740736) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405487) (lf 1080973872201597000) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034719) (lf 8486367067296275890234) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522861) (lf 7453250292487068925960) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 1026943869403299936) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 1035930175722176552) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 8412670166292385923136) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 8191075026037589147668) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 100066028216374) (lf 7453250305681208459296) (lf 872488965)) (node (lf 130304007577771) (lf 1008911876090232856) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 9150449846254446313516) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919390896) (lf 1035953272311824484) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695903) (lf 1053936879865249836) (lf 891820490707484740) (lf 1695903)) (node (lf 34638307581975) (lf 954857689472204844) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 7822320307239519846454) (lf 14967005383) (lf 14967005383)) (node (lf 3293449) (lf 792721503602212896) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1008916276754251848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047702576) (lf 1117009266290393172) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827023) (lf 1053954475473846330) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 1053968763756265483) (lf 6644097059) (lf 6644097059)) (node (lf 15503794375) (lf 981894675969933352) (lf 15503794375) (lf 15503794375)) (node (lf 61030076801099) (lf 8486529200181396406336) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 7674755343157132083220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 125354795688036) (lf 111061412429856) (lf 73735)) (node (lf 11879702695) (lf 125358016593944) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192721) (lf 1080976072298594348) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 8412724220483030745172) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 7674755366246876266558) (lf 1812127763)) (node (lf 16711688377) (lf 1035927980323160118) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278219) (lf 8265096208204882935862) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211543) (lf 76974940848136) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682651) (lf 123158993625184) (lf 121506840682651) (lf 121506840682651)) (node (lf 6644342851) (lf 1080990364876013670) (lf 6644342851) (lf 6644342851)) (node (lf 15101206689) (lf 8486511182484352008250) (lf 15101206689) (lf 15101206689)) (node (lf 3244363) (lf 81373255860236) (lf 3244363) (lf 3244363))) (node (node (lf 125355869618308) (lf 109961632350232) (lf 125355869618308) (lf 125355869618308)) (node (lf 14027399305) (lf 1080980466318344232) (lf 14027399305) (lf 14027399305)) (node (lf 7584194667) (lf 1080976074177642568) (lf 7584194667) (lf 7584194667)) (node (lf 3219847) (lf 8191075027137100775446) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109960357789828) (lf 13691314216) (lf 8191264187117543702566) (lf 109960357789828)) (node (lf 62125695639569) (lf 1026943867054456856) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898670284) (lf 8855446056262632734764) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007707) (lf 9150593986731289870426) (lf 1007707) (lf 1007707))) (node (node (lf 10182981044251920580612) (lf 954865384644313146) (lf 130856782774366) (lf 10182981044251920580612)) (node (lf 102816283967642) (lf 112163072213056) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321755) (lf 9150593966940080570422) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 82472499068936) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 981901276059746388) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 1080958476085461032) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 8265042170506912530496) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 108861046964236) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 126450682626072) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 1117024657037197352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855504637150434525356) (lf 8486511190180933402696) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 10470088728) (lf 7305793441184017317910) (lf 10470088728) (lf 10470088728))))) (node (node (node (node (lf 1138823) (lf 123154362794008) (lf 7453277323980437848090) (lf 1138823)) (node (lf 8633913990596238000266) (lf 1035927976698888216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 8633913990591875072044) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 1117009269511618644) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980775231620) (lf 112161729118215) (lf 12349472816) (lf 7527046286980775231620)) (node (lf 1466515) (lf 119857237147688) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 9150422830154240180278) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 9150666049822886068324) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 1035933474257109003) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575607) (lf 123158993797216) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195727) (lf 7822320309438543102010) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 7453277314084833198088) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884619280) (lf 1053965467167572064) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 900825483422728232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400238163494748198) (lf 9150539929242110165056) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391851) (lf 7453250299084138692628) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 105563586355264) (lf 855785095008075808) (lf 4630683653)) (node (lf 15906250925) (lf 1116998268757737496) (lf 15906250925) (lf 15906250925)) (node (lf 14966972619) (lf 8265042159511796252716) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 1053968770332967014) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 1080958477897957420) (lf 936857586492899398) (lf 2214731789)) (node (lf 105015777091751) (lf 1035922482765021228) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843413) (lf 8633977046484216512566) (lf 1843413) (lf 1843413)) (node (lf 3260685) (lf 101166881873968) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 1026930675532202056) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187618913386528) (lf 1053962170041974874) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332555735073) (lf 8265096210403906191418) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473729) (lf 7674737322161552801800) (lf 3473729) (lf 3473729))) (node (node (lf 1859747) (lf 1080990363735162982) (lf 1859747) (lf 1859747)) (node (lf 1646665) (lf 116561923440680) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 8634112159970596012096) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424627) (lf 114359142055956) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 128653330538602) (lf 7453250308979743342630) (lf 1122439)) (node (lf 12819226795) (lf 136353133035544) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 8412670155297269645356) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 9150593983432754987092) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 1026920779927552054) (lf 108864805060676) (lf 12013707411)) (node (lf 34638576050203) (lf 864793393506025530) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 8855392018564662329398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 7453151213295266594824) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 125358016593931) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624713411) (lf 1117024659453182064) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 8634103149472806371386) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 7453178237092054122508) (lf 3375445) (lf 3375445))) (node (node (lf 56628003282983) (lf 126454307012632) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979607107) (lf 1053962166686400552) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194605) (lf 8412670170690432434248) (lf 7584194605) (lf 7584194605)) (node (lf 3441021) (lf 91269531746326) (lf 3441021) (lf 3441021)))) (node (node (node (lf 614411) (lf 119855827861544) (lf 7453277332776530870314) (lf 614411)) (node (lf 106114751783085) (lf 1117015860944044056) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 9150611975841031946284) (lf 6107603027) (lf 6107603027)) (node (lf 1007677) (lf 9150612001129799385178) (lf 1007677) (lf 1007677))) (node (node (lf 117108525670547) (lf 1008908580441292858) (lf 117108525670547) (lf 117108525670547)) (node (lf 1423172670715281452) (lf 1026926278626541632) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14832853205) (lf 9150611981338590085174) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 84671522357256) (lf 3424553) (lf 3424553))) (node (node (lf 4228112407) (lf 1026937272333533268) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 1008906378532012072) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442787) (lf 8855337980866691924032) (lf 15772442787) (lf 15772442787)) (node (lf 3440993) (lf 6124994653782087483412) (lf 3440993) (lf 3440993))) (node (node (lf 1400875) (lf 819749693805658136) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 918834391084875820) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929839) (lf 8486529204579442917448) (lf 62129856929839) (lf 62129856929839)) (node (lf 2684551179) (lf 7674737329858134196246) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 1204363) (lf 128651921014808) (lf 7305793443383040573466) (lf 1204363)) (node (lf 26941055131661) (lf 900822184887795736) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 918839888643096620) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510795824) (lf 1053962173263200346) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370723245044590002182) (lf 954857688062918700) (lf 7453376415266868084784) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 128653330300968) (lf 12550824099) (lf 12550824099)) (node (lf 14295802005) (lf 8043645207327418089526) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 9150666053121420951658) (lf 3449251) (lf 3449251))) (node (node (lf 1261025489527685128) (lf 1116998269764829248) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819325103) (lf 131955086819440) (lf 12819325103) (lf 12819325103)) (node (lf 1843423) (lf 8633977048683239768122) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 882806691161735176) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454621) (lf 1117015862219309152) (lf 123708011454621) (lf 123708011454621)) (node (lf 43435608825923) (lf 1008911876090232872) (lf 43435608825923) (lf 43435608825923)) (node (lf 127008828350631) (lf 8634058116775067467840) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162479) (lf 909828289731313684) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 13691486347) (lf 12349341728) (lf 13221568645)) (node (lf 3288719403) (lf 1026930672914726936) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 8855337969871575646252) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 1117021364139524202) (lf 1007715) (lf 1007715))) (node (node (lf 3288473609) (lf 864791193073483830) (lf 999910180299456586) (lf 3288473609)) (node (lf 855785096552530086) (lf 837769596718497846) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 2040033) (lf 981896881167351862) (lf 2040033) (lf 2040033)) (node (lf 3211535) (lf 1507445) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 1080973870792310856) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 1035951070067343456) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 9150539925943575281722) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 8191264170624869285896) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 1117021359777448042) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 126457528238120) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 9150639008433912496192) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375481) (lf 8191048005539336503318) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666230281) (lf 136349911933048) (lf 909828290939273254) (lf 22541666230281)) (node (lf 16040583343) (lf 1035944469373550616) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 9150539918246993887276) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986798647) (lf 9150611997831264501844) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 130855037943876) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 981886983817871418) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 8486484158687564480566) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 5903633718300100444168) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084564) (lf 128656551764074) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 900814488306286632) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 8855473085556978401338) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 7453250294686092181516) (lf 3490133) (lf 3490133))) (node (node (lf 88859811120685952419553286) (lf 94560953106456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 1080987063388209192) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 9150539933640156676168) (lf 15906726093) (lf 15906726093)) (node (lf 3383707) (lf 96767089967126) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1663115) (lf 126452897726504) (lf 12349423658) (lf 1663115)) (node (lf 105564995961004) (lf 1117018059967332376) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 8855491092258906521644) (lf 14295916739) (lf 14295916739)) (node (lf 14020074998952721350716) (lf 9150666044325327929434) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14295474325) (lf 1080966174210916410) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244511) (lf 1116998271174115392) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 9150639002936354357302) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 7305631303900850290696) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 1080963973643681832) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382426180) (lf 1008918479602712640) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375461) (lf 7674521155976508391444) (lf 3375461) (lf 3375461))) (node (node (lf 58827831861283) (lf 112161729118232) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323589) (lf 8412535047308448284716) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090855) (lf 8634112164368642523208) (lf 132507192090855) (lf 132507192090855)) (node (lf 100059182202891) (lf 8191264178321450680342) (lf 100059182202891) (lf 100059182202891)))))) (node (node (node (node (node (lf 286739) (lf 105562444922904) (lf 7453205266386399789082) (lf 286739)) (node (lf 102815948431523) (lf 1080958476085461016) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 7379535393577343860780) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943847) (lf 9150666034429723279432) (lf 16040943847) (lf 16040943847))) (node (node (lf 1206988890464952330) (lf 136348770959400) (lf 108863060230186) (lf 1206988890464952330)) (node (lf 1466419) (lf 94568469332008) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 918836590779252790) (lf 14698569923) (lf 14698569923)) (node (lf 1949886) (lf 9150621011627589025888) (lf 1949886) (lf 1949886))) (node (node (lf 10256524826167014998022) (lf 112163072041024) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732417495893935505438) (lf 1026930676673052744) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8265136760400524181660) (lf 8043645209526441345082) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391789) (lf 7305658325498614562824) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 1117012563415990362) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 981886979388424232) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789637) (lf 1117004870659801152) (lf 15369789637) (lf 15369789637)) (node (lf 3539301) (lf 6493974571253223391252) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 10470088744) (lf 828753601639006240) (lf 1597603)) (node (lf 11068532865973856059404) (lf 900825483422728216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449731143) (lf 8486367059599694495788) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 1053965471798083680) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 130853695766576) (lf 1433735)) (node (lf 1515669) (lf 864785696924631084) (lf 1515669) (lf 1515669)) (node (lf 1827015) (lf 8855301946572114755638) (lf 1827015) (lf 1827015)) (node (lf 3178761) (lf 101165137092630) (lf 3178761) (lf 3178761))) (node (node (lf 10404224882845061103626) (lf 954873081494143048) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581121) (lf 1035944472997576788) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 1008918479200059450) (lf 1827035) (lf 1827035)) (node (lf 3211583) (lf 7305766411889671651336) (lf 3211583) (lf 3211583))) (node (node (lf 123158188531868) (lf 1080989263955099748) (lf 123158188531868) (lf 123158188531868)) (node (lf 12027736546106338197510) (lf 1116998268757737512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 8634085138372831739968) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408241) (lf 7453376399873705295892) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 123155772399712) (lf 108862389141536) (lf 13221666949)) (node (lf 4228243495) (lf 116561923440664) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 1026932876770050092) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 8634058127770183745620) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 954863185621057590) (lf 7453367415764194721854) (lf 1204243)) (node (lf 12953526455) (lf 981884784794615862) (lf 12953526455) (lf 12953526455)) (node (lf 16711950537) (lf 1080976072969682998) (lf 16711950537) (lf 16711950537)) (node (lf 3195157) (lf 828739306377019400) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 116561923858516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 1053967667600113764) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 8855419042361449857082) (lf 15101305041) (lf 15101305041)) (node (lf 3408201) (lf 122054918258696) (lf 3408201) (lf 3408201))) (node (node (lf 1417349) (lf 100066027552792) (lf 1417349) (lf 1417349)) (node (lf 14027399365) (lf 1008922871206674472) (lf 14027399365) (lf 14027399365)) (node (lf 1062978719843958954) (lf 1026932878649098312) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3506553) (lf 7231844335302459260950) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9195012228) (lf 105562176487464) (lf 7453376409769309945894) (lf 9195012228)) (node (lf 62126769446957) (lf 1026940568519524376) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 9150566939844758159404) (lf 132506252353737) (lf 132506252353737)) (node (lf 25233924212) (lf 8412724223781565628506) (lf 25233924212) (lf 25233924212))) (node (node (lf 46730922074131) (lf 900822189384204346) (lf 8191291228506517274698) (lf 46730922074131)) (node (lf 104466155454634) (lf 1080966175620202554) (lf 104466155454634) (lf 104466155454634)) (node (lf 990912328639266970) (lf 8486511180285328752694) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 7305586267904576503816) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 131955086680176) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1026915279751708712) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 918844288031850560) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 7453340366678639755276) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981061849222) (lf 119852807553048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 1117019159478976552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 8855419050058031251528) (lf 15906676941) (lf 15906676941)) (node (lf 116557292929035) (lf 12349259798) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 1204357) (lf 13691346968) (lf 91269800181786) (lf 1204357)) (node (lf 6862972516324592599178) (lf 112162400288792) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 8264979109117012951084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 1035944476218802260) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 864785690750451723) (lf 122057199960106) (lf 774704907278172292)) (node (lf 1499315) (lf 109961632350248) (lf 1499315) (lf 1499315)) (node (lf 12544308438262509879364) (lf 8412553067204515938358) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3162371) (lf 9150621013826612281444) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 1026926277217255488) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405471) (lf 1117002669220626504) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 8855301948771138011194) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 93467615510536) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1053944574500093992) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 8486457142587358347328) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 87970862596116) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 100066028249142) (lf 828759099197227040) (lf 1409359877)) (node (lf 11611234445) (lf 1026926274868150296) (lf 11611234445) (lf 11611234445)) (node (lf 14966989007) (lf 918844286689673260) (lf 14966989007) (lf 14966989007)) (node (lf 132507124760752) (lf 1053967670821339236) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 1053936877918584843) (lf 936856486981271620) (lf 1695919)) (node (lf 11437512784544503578662) (lf 981879287236476972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005335) (lf 8043681236124437119030) (lf 14967005335) (lf 14967005335)) (node (lf 3178765) (lf 792724801734443046) (lf 3178765) (lf 3178765))) (node (node (lf 87421711769747) (lf 1026930672914726919) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047702560) (lf 1008926173768187994) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826975) (lf 1080976073238118458) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 8191237149027105013768) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 1053968765970890854) (lf 1368227) (lf 1368227)) (node (lf 13893165251) (lf 1008916274136809512) (lf 13893165251) (lf 13893165251)) (node (lf 61030076604459) (lf 8634103152771341254720) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506545) (lf 8191264177221939052564) (lf 3506545) (lf 3506545)))) (node (node (node (lf 188423) (lf 126454307283046) (lf 114359947362336) (lf 188423)) (node (lf 12819243183) (lf 126457528238104) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502259728) (lf 1117004869317623852) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 8486511196778003169364) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1008906381149601846) (lf 8191264200311683235902) (lf 5570224147)) (node (lf 136352328261814) (lf 1053942378832674870) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398212635) (lf 8412670160794827784246) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 6493920521460625080328) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 123158993657952) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1117019161895043174) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714698912) (lf 8634085135074296856634) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 7231799293808627335180) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 116558702215192) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 1117009263874179112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742821) (lf 1117004871196672072) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 87970996813846) (lf 3375485) (lf 3375485)))) (node (node (node (lf 106507) (lf 13691346984) (lf 111061815083046) (lf 106507)) (node (lf 91880723694654925561987088) (lf 1035951066443415576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898670280) (lf 9150593961442522431532) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1007675) (lf 8486529214475047567450) (lf 1007675) (lf 1007675))) (node (node (lf 10182981044251920580612) (lf 954865384912748602) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362575931) (lf 954868684588482624) (lf 4362575931) (lf 4362575931)) (node (lf 6241869909) (lf 8486529194683838267446) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 8781325793804024987656) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 981901276328181844) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 1116987273641295912) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 8412616123096857378880) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 7674755338759085572108) (lf 3342687) (lf 3342687))) (node (node (lf 162730942472230) (lf 128649974317080) (lf 162730942472230) (lf 162730942472230)) (node (lf 121510062301387) (lf 6863008545114027376684) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 8634085142770878251080) (lf 1957999) (lf 1957999)) (node (lf 10470121496) (lf 7453367393773962166294) (lf 10470121496) (lf 10470121496))))) (node (node (node (node (lf 1204359) (lf 123154631229464) (lf 909828290133966874) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1053942375476805656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 8855274919476792344620) (lf 5436465227) (lf 5436465227)) (node (lf 62129722499121) (lf 1008926176989413466) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 253969) (lf 112161729863724) (lf 7453340386469849055280) (lf 253969)) (node (lf 12550856883) (lf 123155772080168) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 7379562420672666271798) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293443) (lf 8855491124144743727206) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 1053947874981527616) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575599) (lf 125358017052772) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 8043681238323460374586) (lf 15101321435) (lf 15101321435)) (node (lf 3424567) (lf 7674638242969750470664) (lf 3424567) (lf 3424567))) (node (node (lf 106113677910173) (lf 1053965465221333003) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 112163071459368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012120989734) (lf 8265123235300205346880) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3441003) (lf 7453277320681902964756) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 105563586388032) (lf 882806692772347936) (lf 9463472261)) (node (lf 130304007577741) (lf 112163608395800) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 8412616112101741101100) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 1080990368097239142) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 999907981276201030) (lf 3288473613)) (node (lf 105015777091735) (lf 1053936881274535980) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745097) (lf 8855337975369133785142) (lf 1745097) (lf 1745097)) (node (lf 3293453) (lf 101166881923120) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 1035937874518523976) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 1080983767806247002) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348688) (lf 8412670162993851039802) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 8191246156226359771144) (lf 3506497) (lf 3506497))) (node (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 119860458373160) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245323) (lf 8855473088855513284672) (lf 131407546245323) (lf 131407546245323)) (node (lf 3473779) (lf 122055723565076) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1237127) (lf 128653330571370) (lf 828759099599880230) (lf 1237127)) (node (lf 16040452267) (lf 981901273039798296) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 8486457131592242069548) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 8486529211176512684116) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 1035927979182309430) (lf 111063828348996) (lf 14161191059)) (node (lf 32439015923739) (lf 900822190525055034) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 9150539923744552026166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 7674512142180183867400) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682637) (lf 125358016913508) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 819749693805658152) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 8855464078357723643962) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 7453205258689818394636) (lf 3391829) (lf 3391829))) (node (node (lf 56628540153895) (lf 128653330300952) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 1080983764853276712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315693613) (lf 8486457146985404858440) (lf 7315693613) (lf 7315693613)) (node (lf 3473789) (lf 7453250300183650320406) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1155211) (lf 123154362794024) (lf 96768432144426) (lf 1155211)) (node (lf 132503030849709) (lf 1035953265466703896) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586627) (lf 8634112148975479734316) (lf 6107586627) (lf 6107586627)) (node (lf 893021) (lf 8855473103149164445786) (lf 893021) (lf 893021))) (node (node (lf 14295408787) (lf 1026922978950807610) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 1035933477881299008) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8634112154473037873206) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 6125039683181291503624) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 1080980467862077524) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1026920777309929512) (lf 125907571876035) (lf 125907571876035)) (node (lf 8634112179769926238370) (lf 9150485886046581620800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490145) (lf 6493929535256949604372) (lf 3490145) (lf 3490145))) (node (node (lf 32438747504683) (lf 837764092583575576) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871749) (lf 7822239236948668891180) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897103) (lf 8634103157169387765832) (lf 62129856897103) (lf 62129856897103)) (node (lf 9328459800) (lf 8191246163922941165590) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 1335435) (lf 128652189450264) (lf 7453376403172240179226) (lf 1335435)) (node (lf 59926672416811) (lf 1008908577555300376) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 7822284272944942678060) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792527724592) (lf 1080983771027472474) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1302667) (lf 954857688331354156) (lf 108863462883376) (lf 1302667)) (node (lf 12550824083) (lf 131951865233448) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 8265006136212335362102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3482023) (lf 936823497136144392) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527668744) (lf 1116998270033264704) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819325087) (lf 136353133330552) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 8855337977568157040698) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 891813890416492552) (lf 3440955) (lf 3440955))) (node (node (lf 105563922088092) (lf 1035953265466703883) (lf 105563922088092) (lf 105563922088092)) (node (lf 56629748359235) (lf 1026926274868150312) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857387704518) (lf 8855419045659984740416) (lf 130857387704518) (lf 130857387704518)) (node (lf 3244399) (lf 12349243412) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 116558702633044) (lf 7453340377673756033056) (lf 10000375941)) (node (lf 3288719399) (lf 1035937872303685656) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 9150485875051465343020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007699) (lf 1117024662674407536) (lf 1007699) (lf 1007699))) (node (node (lf 5435957257) (lf 900819985864507399) (lf 13557497930) (lf 5435957257)) (node (lf 855785096552530070) (lf 864791194482769974) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2040009) (lf 1008918478931623990) (lf 2040009) (lf 2040009)) (node (lf 3244303) (lf 909831586185822270) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 1080973869248479243) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624272048) (lf 1053965468576858208) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401323032608) (lf 8265123232001670463546) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227973) (lf 111059801817096) (lf 3227973) (lf 3227973))) (node (node (lf 15235113123) (lf 1117024658043895920) (lf 15235113123) (lf 15235113123)) (node (lf 1477224663142137864) (lf 128656551526440) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407411765419) (lf 9150666030031676768320) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408249) (lf 84672461881366) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40133852274697) (lf 136349911965816) (lf 12349390886) (lf 40133852274697)) (node (lf 1450033) (lf 1053958868151468056) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 8265123224305089069100) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 8855473099850629562452) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1080963975456096310) (lf 7674755370644922777670) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 1008908581582143546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 8634058111277509328950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 6124994647185017716744) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084556) (lf 128656551526411) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 112161729118248) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 9150620990736868098106) (lf 6913024035) (lf 6913024035)) (node (lf 3539285) (lf 828759097855049740) (lf 3539285) (lf 3539285))) (node (node (lf 127005875298467) (lf 100059182333976) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 1053967664244621352) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 8265123239698251857992) (lf 15906726061) (lf 15906726061)) (node (lf 9059893259) (lf 855785094336987158) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1155085) (lf 126453166161960) (lf 7453340383171314171946) (lf 1155085)) (node (lf 131953275027628) (lf 1117019159478976536) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916691) (lf 9150638997438796218412) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 8634103170363527299168) (lf 1941725) (lf 1941725))) (node (node (lf 14295408773) (lf 1080966174479351866) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211759) (lf 112163609083976) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101304989) (lf 9150666024534118629430) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 7453205256490795139080) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 1008926172358901850) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 1116992771199516712) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603345246266892386) (lf 1026932878112227392) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3391845) (lf 8191029990041315360788) (lf 3391845) (lf 3391845))) (node (node (lf 90068884478223274941366282) (lf 954857684640038936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 8633895976193365557292) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194347) (lf 8855473093253559795784) (lf 16175194347) (lf 16175194347)) (node (lf 102263641554968) (lf 111060741341206) (lf 102263641554968) (lf 102263641554968)))))))
set_option maxRecDepth 524288 in
private def p33523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40b89241248549161538f96a48705c412390751fae3c348c681ed017a40b437881151f2a054c38d8688a47b069c91cc5490d011c6e0c0854503411b3e91c86cf0e36416482a8f09201a3d64120807323d70b5405e802d043a47ac100522f84820c1a7edc3270a9a069a38dc2ad245e3eea367d2390e3648e403881710d9e416482a8f5904820b5410e923f04011b3e0b8807100a2091c91e90751fb60b540d580cd04061b3c37f523d848e05c4038923d24830b540d58203247f1bf43e68727061548f67eb8f0d02e2091c05e81ed0de2045491dcf95054e41e291cd061212e406483f8f291ece08fc03881ab017a48de0169235843a47b238dd00d1de640547aa901300a2091c0f6806f043a1c6a096c12d23de080a367c7bb0d9e0422919c48109d148c62ef823aa3df47bc36e522f80e2091c1568fdb1dd23f5c7a880bd05aa06ac016821d23d6080a395c76d0e5548b684981ed1e4148ae82e82ad1fc91d3e396874ea4531abc913c7cb0dad489606481130209488e0d781cca39b4734101406b80aa00ec0355221818a106c04e521f806e44ba360c6c10139487601d912ea40b0144902521b885e02c290cc3290325485e121917c8e971f343a5521580f6092c05843e980fa0fa21f6c07d07d9484e1de844ea41f05c4038920ea4230ab4378520f819a0ab48d0520d8406001c0934085805a0212228c75108a11b16362809ca41712742645209809a045c083517f8d7602720edd17f03b5481e903809c8f671f4c3d98648a31b045c05d81ed047e1bc602691ab0eda1bc40ec8007000646328d5c04d0d5a1b448d552078d821ca63d08728a40b03340b7807305aa0ab409391f52407468c36d5193801202748c98690a4031db4381473f8f761cfa8ffc0d1239d1d163968744a3fb1af404e519585aa02748ca8126a3ab475407551fba3c60cd28fcc3772235471e8e38192a33b06bc8ce51f7a38a1aca8fac0cd020945ce02c9172a3e70bcc1318334a3e3098c1328dba8e3b1f4c38e51ef8f421c028f6c1ff23d702048f4c7030eda1ada8f3c23304f9479603b82332375478e3e08732a3c309340f146638cc6477e33e87bf0fa61f4237bc7ad0ded1996329847509de1992350c6a10eb945ce12691728ec71f4c3b151dd8bde16828edc26b065947668d186fe8f831f0c3e046c38d8602728dcc0e505511d5e3e98756a2831bec8a0826e8e3706ac8dc917c8d4b0cb4352871aa3af06741a151d58d8e1f3435451d3886202c28e7c0570312473a8e8c2a702b9473e15b8110a39b02748c986fca3971f2c37d51c98f761bb28e3c6e5238b1eec35551bd80a207b48de51a1809e02748d08108a3871f7438d51c18a9a0692138c6fd235209c28dfc039224946f601780628d631f3435851138c9219f488987b0a30719248c1877ca377010404751b983fe1bac8dbc7cd0df946d60ce8344a36701448d651b182ce46be04e80830d761f2c35746bf8d7e02728d6c1ab03b546ae0318001020946a63e68710a34f00e403351a5885602c28d1c7bb0d9d468636787bb0d7d45de03b815322ed467e3e586caa2f3018c04e91790d4d467612c8059056a078a8cdc7a10db946660b78104a32f1f2c37451958db2464e3e686bc8dc31b840ca5191832602748bc86e0828701e40a14695813a1afc34a86cf020d463e0688110a31b0414031918b8d961f2c35351898326461e07586e3230b1f3436351838fba1ec234cc6990de1460601b80668f2b1f4c3ca517f8de2027434c86c2828f01e40a3517d835607620a3c0d9028d45ee137809d0e1e45e63e586baa2ef00fc047517580b209648b9c1af03c51eae30d869f8d3e1eaa8b8c3bb0b211c6603c81468d47180434341bb8d461c620dcc1b903761942332c4910eba1994350c6a10f8d45be32c8660a2c3458438d469d8f821a74399832ca2db097c1965165851e0aa229dc67d0a7645943e8516b8eee1a8439b832e8e5f06cc01446a58d4a1cba8b4c1b1008207328b3c72f0e271f7438951658fa61dca8b1c4f70d011d663e187588dab1a8436a47618fba1d828b0c7dd0f791ed632487650f861ed28afc2e905d60a74108515da2b6194213cc2790161456e01180250aed45660df82570421455e12a820ea2ab094c10851538a02179c1c48408a2a3177427b83e10811453e3308537229b1f043e18774a297003c0128392a2930ba4176914780f606c412a8210a28b0c44174512386b6448a8a1c07d08660d6c1f651418f961c3a89fc0ad034144f605180a9005144ee2e986550b0644e633e87810f861f520d9c1b3226f06d4328513582fa067a899c43d016144c627e840ea25f0154033406980aa0f2c034512d81a20402895c4fd082544a62f58680a24f10bc237512580aa01aa891c07d08660f92890c54b0d010f2602a83c900d1447e24184852235447633e832d0fa21f4c398511b8396071401451198bd6445e2828680a22b135433e876122271f743e75111836e083a887c6530cc615fc886c7bf0eff1f4c3bf510b844619f438587ad0fad44262f5910789fa1a02882c4ed09ad440e22d80b0a20303840a050ff8c96168c2cf825b03c5199e3298666a1fb194c87dc65b0cc943e657d82ef15cd43de23e847f005143d62e88be8a1e71754133861ea1e319bc14482f905de0b62877c2670baa088a330c6530cc1) (ReplayFast.packedGroup 6 0x1dda3b4c7790ed11d763bc875c8f271eb43cc478f8f5a1e3a3a4c7ad0e911e0e3d687828d371f7434d47898fba1e4a3b7c7dd0f111cb639687a28edb1cb43b7476b8f421daa373c7a10dcd1a463e686908cfb1f6c33e47258fb219f2385c7d10cf91c0e3e7867c8dfb1f5c33e46fb8faa19f2324c7b90c911ba63db86488d371ec432442f58e4a0bd2004c69b00111a5e34b80088d271a4c00446918d220022347c68f00111b5e16a8171048a0c12363c051242d1af6066804f23311aee0b391d48d5701648f0447780f645621f5c07b22a90f9e03d915687cb01f41f2409580ee0252049c0770125078e02c81e2876701f41f3421780fa0faa0f5c05903d5079e02c81e683cb01640f241e980b207a210ac07b042d083e03d820e842301ec108421380f6084a0a2c07b2221050603d8214827f016c1d9411180ae0442048c0770121023e03b808e81a301e4880409d80f20502036c079027d01a603c814480cf00f403440038006019c8309097203241fc028823f00e206ac068903f02ce030423b8f67043a07fc37e87030f9a1db435e86b7013a0204015802d006601b47944477a12e034481f901920fe3b0475f91a91e520b5e07682d71f410f0e8a081fe85af0a9c854421f89564322076c1ed0182059c0d58071047e01440658119238e00bc8de832b0d4e1aa435587cb0f9a1eec34786d70dd21bec36386e50012475409491ad22fa07fc07681950aba11dc16b865d043e13c488940d1a0fe06ac80c8071212e08fc78a8fa101a23d9c05b821d006247b2068cf151f4240648d48f29212e41fc068826f82e612a486740d1805e07b405e80cb035601c411f8051095612a486481db219d019e001806701a209bc80a905920ea01c40b8824705aa06ac10187030eda1b7c84991d5248909be12086bb0e1640347798f552026401c0f6806f043a06ac0ff83c304dd1c2e0b8870b1ed645ec7864f6b80a205c4038824100ae0b540d592210406044437e870303161f343b686bd0d6e3e5c05e809d017a01c47b5821d01093dae7b8842509563daa7cbc24124323b2a385c0710482415478491eb1eb11aee7cb908c873f02f401780cb0e15076e212809d03b61aec35e87cb0f9a1a9c3488065073e00227cbcf15048201cc7cb8f83201a3bcc7aa802f035602f491a4f979e2a05f4120805702e20b547cb8111048206ac9104f9780e63d647c8821d01963f6a78ac17d0db3015c8c740d180ce000c36c90151e2a416483a807102e20b5402682470356080c37e87030f9a1db435e86df210240c405d809d23aa3e5c06880570222062c8508425095642728eac0710196049a840c05702fa488408846d980ce000c36c901320aa3c340b8908122f740b419491c7247542262b98028a10305f482a9081064e41e40d284bd059d42060be8057022203447ca802f001e07b4028817100e2090405e8077095612a4842908b084a02748bd86bb04321f2c04986a700ca0eec1dc908907fe42028ddc0bd0e1747548de46dd8f5a1c2a36cc06700061b7436c91bb1de6401c906922f9f060a9c80b520d865205ac8e3c0bd0232471c8de51bb83560144039824100ae05c416a82030dfa1f3435e8727241a46ec06881110316490c05e809d245e0ca4825842509564112917c171245d490e0b8824124863bfa906c2410356032c38851bb848201cc0d582d504061bf43e6872702e2490c7c546d980e60904806902902e20b5419491bb0f9a1b6437e920c8ddb04648fa81928dbb019c00186ed0db9496605e91bc8ddb06ac0be824100ae0444011800f004a031c06887111f061bb492bc17924b11bb60be925102ae3bcc01781ed017a06ac039824100ee015c376925703fd49662549022a03f100c89046ed8356014403986ff0dfa1eec3e686930d561bb435e800900ca46b404e839f076a163420a83b3203d1b76001900d02fa015c08880c7001e008c16a817100e6090403b925102ae049c36e87a10e02080492bc219012649560e692538bce1a02928c0770122023c88481a0a49b015c0be811080cf019c0015219816e087490c406780ae00ec0335221818e1c4290cc07305aa080c381876d0d6e1c44000808084df0904060832904dd1c46039817105aa1c428fac0730dce1b8c3d087cd0e021b6490651a9806e0f2602b8066878746a437e4003a43a000a036d0c700aa01b41e483c3219a106486447118e22080a8c6c2a71f153f6e10087118e061db436f81268d9f05c402882ad23e9000e367800320c2425c80c907f1e523fa4028823f03da01c485481ab017a05bc7ed8117022a40fc3888fa09fb73f6c066816f0d9702f402891bd0d4e1f2c36581069fb70a9c7d0471182a645dc38d8219219e07fc37e87cd0d7a1c44910826f1fb64332096c0710259000e367918d20b24154784900d1fa601cc16a8171019a000c09351bb8e4e0c1a36dc07300ee080410c91ba800703340b880bd05aa01cc12086db0db21b743dd87cd0f421b243718701040608040018219249a40a408b9218a49f0a9c7c8524da2ee3e4408a80eaa49703340b8804d05aa0904924c1090da2491e395830aa40f481c185518d8d9e46341568ffea4870ca418352418a9a11ba8c6c24700a24904779901520263eec05e81ed00e606ac0ba918d22fa1bc480386ed022a1eec7c186ff22ee08640ff5241848e)) (q (ReplayFast.packedGroup 6 0x48042ee85e323e207fa1d0d21f24590e7e0a9819e84e30a4417641dba0de06ac11e8271017a076c1d0839f1ead0e860ed827120de000c37780bd035608f41d08f6302fe0144039833923fe06947a8853102de15342a28f6f1ee2106c3e7c6c10ed61442377d06f035609c400183a103b61bbc7b143a1817a08f41cfc073246d076e1d0903b074201cc11e906f035609c405e839f231a0144065802f022a3f2c25584a9208a412c0b981da873f0e847cb839e8d7f049c8f78202873f0e84138906f073e3e2a1d0c271017a41bc0d58073000605fc3e783a10fb23e7408a8fe502fe1f3415d82a8874305fc05e8051047a01cc19c81a5033e13fc0a982d7074201047d143a1805e04542a685451ff63ff4340817308360e847f786bf077a40568e280649f473dec2a68fad0d024054298816f0a8a3ebc340841b080e1de47d187510f6d1f3e0bf87cf203d1f363e68110a03f0ca41cf8f9c8f9f05fc19c81a5033e13fc3e74271a0de09c480f9059816e40c690e8ecaa03f06ac11e921d1d9608740ff92010d6e1f6c356c2a71e4109c613887d68d331ab437f4271800609c4062921f1e763c84229c17f06724702185c32504ba1a12138c00320de487c02082710432024c1858f20878709740588415087a1b0c0b98f3c861705fc19c81a5203e3cec1858ee905af0adc16b430b8a620ce40bf81ab00a208f4039816f0a8a3cf420d86c30ef21a643a881d908a60aac1854271808205fc0d5823d00e607fc1e182710dfe0c9c8e481a503b20aac790830b1e76448480f90158472024a185c6151e82097418583248bf317e47a04fdb8806024a7cbc2a720753dae0c486d88fb73b2c3ed8ed49d83119c3184ebf82fe1baa3eec17f033d1f6e01880808fb345dc0a9821907860c9c0cf47d7a43e3bfa3eac4630c6109c611e827103fd1f4e049850502b91f462ee86808f9f0e7434047cd81b60aa23e5c5e7222d1c9e29884c88d6b03340b386b30d5e1ad48d192270dce0414093819305560b4419383248e1f06ec32446f1810247a40ff46ef867205fc376c19f0dd7069427f81608d8f19f439c832e86b30d641ab86508743010411c840701250e760208239073a024c2ee8a0504ce28c21cec0410472024c2f185dd15010c2e15082ec85af473c06d82ed04030c9412e81dd8a3a1a12001c003055608040ee83a0807300e489741dd84020c2c0ee81ed043f487478641dd800608041859013043e3d7416b907f243a3c3401680b703ba1b1c37541dd82e208fc15581dd005a02dc038823f00a246bc01680b7073a1b6e35486c78d62020a1cec39d00c90b5e83f82c31fae487478681ed055602dc11f8171243a0b5c786430b840206ac11f821f00060aac1858f55043a48740ff8ef30dfe07b4356d1c90d8d0c2e0d5823f0d5a1bfc38091c90e5207640f6830b243a3ca2185c23f05aa05c418546ad840607fc16a821d1ecd087e1008003043e0aac1d0d097202a05c483a82d5048a06ac36f421f843e42321cec3a109564212194c03f02a6494216bc6f1022a09be1538f94843f080490f8003043e09bc7948ebf1d82406416b903e84df06ac11f82ab04de07b477f8ef306520b5436b8273840646dc393426f835608fc15586c70dd61bbc8db872904060b54803832902d60c2210fc1ab00e608fc02882ab04e63ca480c81ed017a1b1c3758699239246dc35681ff043245dc7d080cb005e49643488065022a3fa410f826f0d7d087e1ce821e84e706ac11f82ab0db605f413981ed1de6010492881530e22032c76a42738db605f40d58073047e014436386eb0d32465c8e491b70d5a1c3c10181ff05aa08647799177017a3e0c020802f0126019413992570d7d09ce3768273064e069480f85452042106c81146ed882a0ed430984452482408236dc1ab047e1b6c0f68ef305aa05c436fd23f04051b6e0d5823f0d8e1bac34c91b7040607fc16a82191de63eec8bb80bd02ea46ac08a8f82860b032c3dc420180060aac806906120aa416416a824502e20c147ac821d247e0802182d00d20c2415412282d520b2000c155921f1e1202f4182902906521bb47c882a720b90c16806924b1fa605f40b882d5060a1b7c0a98f90860b09140cf86db064e1c0439483048dbf40340658171048a0b5409392470dbd1f0e0bc92488ddb059c37643c3847a0f0a3ddc0b523611ee612287108f6f02fc90947b1848e483a3d6c16924491e8e0b49208810b01bc0424065809a0192031c04d00c516d633585b48b6719ac2d945b18cd616c226ac66d09a9160632a8580824f01c409341d980a20762044c06f011107fe03981fe825301c409443a580a60e92040c06f01010f5e03a83d68747014c1d143a780a60e9a095c0710255077602881dc8213013c0844107809e041a082c04f0209020e0378082810f01bc04344938cae124a248c6570921080e039820285b319bc16c44d98cda136226bc66d09ad1e86336910485bf19bc16f42dd8cde0b7216dc66f05b5123e32b848e840301cc100479d85e643ba2c1c6550b0515f632a857c8aff19542bf479980ae469a3c6c7c30f191c5e3e187168deb1f0c37a47818f861e02385c7d30e151c1e3e987068d271eec34946c98f761b223bcc7cb22fd1a3e3e5868e8e771f2c3ce47398e761ce2391c73b0e451c3639d870c8df31cec37c47778ef2) (ReplayFast.packedGroup 6 0x62c01c8ecb016a3bfa0c5d21f1e7d04ae375800320de021404c818b02561b3e01c8f208257026401c833d1e523b2c88282d5017205f479d81a505d644840958a228317039403f815303161b3c79046eba0de06ac04291110dd6487c38fc71f01961ee47b380b5207d1c7e7c580b51e951bae837905920de06ac001808522220cf4868921f0e3e05f437551119e520c1476a50d1a1a206ac9028fb08e3f01ac19e81ab01321c7c367819f034e0c1405c80ab219a119c14146cf835643bc882921f1ece1b3c7a8510583563ca477486cf85aa1b3c8ec8202a2031a64101471f83163b52380c6030d090216042908c8ddb0cf40be86ec8257177c2ec8284810b41bc001812b010a1c0235bc27d04320192042c24303561c7c85f8337049e09f410c81ff24021adc0428f728d4f1a9c20d8778a12f015c0c480b0a08b093c8f3470180024092183c307212e405a1cec40320950c1e1ce9016824f14743444001800600040b2817102e6411485490cf067a15140d24001a1a2000c8378307048606ac16a82030e0248048cd86b72202049c00082a701063d8a880c1270002032c0418f4aa1df05f48774fb1860a3dea183c30721521ca68f282330082024c28291d1073b479402082330126141419e87d905090c1e12181ab05aa080c380919b0e52049c0658fb1007e0c1c19391e5046605641ce50ef867a067a864c5dd0b8d428e8b3832ca14327bc84ec5dd222d425e8f282330082024c28291d0873b0a143ec8092825741bc001812b073a1052849c6090d0941d62e388568d7f3ba479091ff1f2e3b5416886bb81961afa1cec243035648741ce84279dd23c84194c189066e47fc7cb8ed505a2080c380919b0d760ca477f439d9e420cdc066824f048606ac03980510d7a3bfc1ce84268327064c34047998f3247f2213c42704f91b868cf86e09f47159c2c54f978312093c19b82b706493d062ec8f338bfe1712752d21f1ea11af60bf833b049e090c0d5816f019a1afc168832505561af4366879984fa46dc213c21903fd04ae0958415a43a3bca095d06f035604ac90e8f290f723a940008fa28317062c01c8fa08317090c0d582d504061bfc38091a30e521b3c0c59135067a1b5c7ce418b80723dea095d06f048606ac039805100063e5c82287991e523b2c77f82d5240a01dc8fa82031dd2065438091b700ae466c8fe812b082a142c79e818b096202c47998251084e3d027cbd06f048606ac00187991e523b2c16a87b9240a080c0658ee90e023b540be872902a63e5a3ccd06f0356487c7b387b9240a032c7a887991e95416685481ab0f72032c7ce504b88021a02183c2d5060d41160b88167207d407e31386809fdf09f411a86808fbb0cec3ee4fa38d5e020a7cbc19f0daf0c9c19e86d705563c54915471f849e4794020871e9ee3152c11b86809d8b06341924ec38a021a02752c2d5048a489c8e58127000e080a751c33b0fb7093c8f280410466055c04982810fb3178c340412785aa05c4093430f861e02c23ebc64d05511f4e127818d24351c7e119827f01261bc62f1911681db063407646e38ada171a36dc34907451b2e0ca80830d621b8a1e4c359072d0e8615d865081db097489940878ace171a001d0bf0006428a032c02d01661bc2001c065000641bc11f83a10182021c8098f55035608740ff86ff238a03b47c191ff1f760f2477981ed005a045c03143c9847e404c7aa81ab01da00e47c140ed818200c43654087810e03b47ae83c90232045c7ca91ff1fad0f2601681ed01821b6c03140ed847e06ac076802d0e3d03b67518ea501da0a9c7a5421fa39e003c1e44087843e08fc0d580c11ee608740ff92010d6e021a38fc0c10d97087437843a1a0de08fc03283a120263d540d5821d016e07fc90086b7243a021477943a187424232032c065214509be150865080cb487c001806520aa3c341379013019600bc365902d023246ea365d01301961aa47eb816f022a1b2a354c33902fe0ca616b81a480cb487c83786a900c9076e11c868083270564200809081d700d40754065a0de487c00182f703b601940ed906f03260a9c19446ef804e0e52002c7790d8a1a9c3a280048d5307b479f41d983660732032cef300ca0a9c7c14065835608f408c802f24b21a9c3549197239646140ec91b303fe080c32e821b05120b6c38f80eb0e2e0324158400580ca00141d143299d8a3b0c0768fb083b741bc90f800303b63bcc803817f067206941948f8305ae00bc7dd8115019246ea373c7790dc111463bc84508327000c83783a1054e064a361d18703290f0e083920302510e760b386ff0e0246dc8d1919b0dce47f409481950a163cf43418f41084e041c79984b11dd1064e0c781ab047a064c1e181ff04320e721e1c0770182059c028823d00e646dc90091fd243e3b540898ee900ae062425483c31e7a10a47a04193835608f40c981ff0432063c1cec0410fa6023a0c9c0c102ce014411e80730e0246dc8cd86e723fa487c76a80cb032a04a40c9850b064e3cf41ce86830b8a27ba1d0d06f0006076c1d081ed03561b0c01c82a724591b0e11e86c303fe480435b9059243a1f6a361c21d2061114e90e8f3a874307b43eb81ed0356014411e807302fe0e8419c921f033e06940ab804105ae114c7748f3b02de03142a28f3d0d02106c11c86c30126))) (q (q (ReplayFast.packedGroup 6 0x4032805d017602fc059809720923d5c81d81ab084e401c0ab8f8b060a036c81f4097812e062c80b818b043e064c7b1421f83161c447b1905900ee05f4127833b212e069422f8f710501062e19e818b1eaa087c7c181150f3e3eea0c5c33d048606ac0c5821f048a3d448ff8f151ece0aac16a9100848b03342a681a502fe1ee47b3421fa2ee054c11b8698831706ac3cf854d034a05fc3568f7b060a3fa204bcf6f21760cf404b8ffb022a3eb48bb8153046e48f204bd02104861aa40c590cc80cb000403280971de6401c02a80b523023d5204bc0650002001c0428003012e0c1c12181ab0d7e087c1e69125006e17e210fc0552302056c035871f049e0cdc14186250c4e118c2e28b1a812f019400086ff048a487c0618f3a80cb025c03286ce812f019480b8065000e000c04b854d20b20cec0bf81a4812f000403286d700ca487c79040658002025c003824303564094032821f1e2a47fc01c82ab04e63ca210fc003067a001c12181ab00ca05f487781a509fe087c888921f02c1087e10f832880cb019400381ab00060c1c19e854d034a05fc3cc911080cb0004032818f01861bfc90f8f3a80cb000412280650002001c00186cf012e00e419e8ee91e7602e4765839f0dbd019600082450002001c00180651e42487c36b406588a602e404b84b100ca05fc90e86df848606ac79482d5055a1b7a032c45301720cf4032819f034a093c27f85450d0a40c419e86810c4608dc14046d7a17602e47b144b19d4a3ba2122ceff243e1bfa032c1ab08a602e4888921f1e960c147b34001810a09140328001200e046408b90171f063eec8ff816589521a22000c065048a001c042800302ca000425891ff217d12c6258904c8d8302340af46bd8aea422235bc6b70836109486f46b7a1ce106487044b1822e3ffa20ac5990ca109ce16a86de82cb055c13980db035601440b2830502ae12a4255877881b7473c7cb80db05d909ce7ce8119207505967d08119207d055e0ab8fcb02323dea0abc115022e3e2a032c245000e02140018065245e045480b8fbb067a05f40d285310a9a1514810902302ae0b5c80c41578836090c028807302f21b043b581790a2101960018245000e02140ab806504e61af40018085000e09140ab827300ca090c0d591c1015605940be8181082a15340d381530d6e3d9a20ac1ab00a2026420a8ffd085240043128282882b090c16a8051019a0ab43e190e884e7090c0d5833b04e501960018085000e09140ab82430356105419d817f033e054c0aa84b100c9152e2bb865080cb0cec0bf81a5049e3d8c34080650a8a086414086230d0912c61538156882b0a9c85481ab00a205c404c87b9019a42ec20a8fe5083612c485e4273867a09cc854415782ae1b5c388817d0fb60cec0cf81a50a961d423edd0590daf055c19e86bd067a1b5c8e047b780ee058236bc1ab02fa060436b80cb022a1ee47f446d7848601447d08f7b0dae3eba3bccfa11f5e3e9c0b884250131055e0ab833b02fe067c0d284ff0ea341140b047118e223f920abc15720b11c4608a8f9c82af0cf40ab817f033e069427f8161067a1f6c0abc1ab02ae1c447d081150dda3fa2388c6ad0dda3ec20abc041067a090c0d5805123ce01cc0558251033e06940ab85310e224334869841d0a8a1a04867823702e6024c3bc84070ea21edc863471182e2026438880cb1f5a10747d946ad819a04543dc8fa0848b001c12181ab010a000c122921d1de61ab435f47dd8a061a0235fceff02ce3b5408986bf22211e661e6806a882b42a485d90b308320262122c0070006091418384148daf0b5406682ad0f8510560d5921d1de6444419d86bc848b0914183c0390d5909ce16a82730dad09160018007048a3c840018007048a405c0018007048a0c1c90f905906763afa183c7dd20b1091620a833d08a6090c0d5805100e6487412281a52222093c1948ee902de151479e841b0f3109160b2817f03023ca41838f3c800f0214806921d1e12013412290290176046408b905d1f223f4c8ff84a920c241b400384250956419a04dc35f06ba1942003d02902ce0264003809a848b487478480850006091405f80b320d63d647518f91032745dc01f823703253a8e08a905d1fa60cf43cfc17d23810916122905c8dd71d141d146bd82fe4702122d21d1e12000c0428245249d1aee0d2819f09fe3fba216c23504f90c1e20d8098848b013480680cb022a41747e9833d02fa06942a6854520d641b40b9841b01360b5c830409b80e609148ca409980e6091416a91cc810b42340428003013602cc04c83071ea9109e01f842703250266042809b01663dcc042809b0176000c04c842d046645da34cc33d2242069a04cc085013602ec00180991d4610b6394903a84070d641c94099a0de06ac04280970132000c39490a91f3a0b5435d418b83560b54840820305561a62095c42d027d026e812808520de000c095809b031600e476580b51dfe3c848ff86ea873f05fc1cf4427846e3f6a04dc1ab0132026c90e8ecb016a3bfc35e84268dff1bfc05a80c31edd1bfe7ab80b9209117e67b180b52075026e90f8ed51e42026404b90d11dfe030c79d80cb0356093c19b83291dd2026c8d181068137026c04c86ff0f3e07fc10c82810c2618942fc50d19e421aa4375c6bd1dd104ae04286eb0256) (ReplayFast.packedGroup 6 0x13e482a48f780fa01ec2e885d711f6001c47b482989e64402269c2cd2176431c414907700fa01ec00384d2a26b13f441e44d3905e215c269828909d6194c83f5077803e086400681cc91af196c32c88d690530b3485d9135218e4504340800d067a007c10c81cd0bc201ec414885b04ca41da8a0c21903f601f4006807b003e073492a800712c144d616690bb218e0bc410c865300fa003403d801f226a0734003882f10ae43ec14485d10f7e1c1c38e822305b2097c17b8342a26b08640fd807d001a01ec00f81cd000e215a899c07d00ee119420751118cb644363298662a20b2114880c07d00f2145c27250ef8c461a1a863c07700f2431c873c4ff033a057a863c9490a0a431a870d1df21f52526178866f0ca601dc03c88c5129e43ec3e0906f0df613ac278816101fa2522837c07d00f617442eb906ea1bf124423a88cca1a701f403c84f52199434617b8126a19f11d424850cd88f6139a85dd0bb10bd431e03b8079054e058285ec67f02bd42ee03b8079054e0584859c50512d542a628484d6a11b1104845c6fd0d3e1862844c5df0d0142062f2823a8e431e4c39047ab8f561bf2429c23b01420a0a428c077050608ea269c2f709d619fc03b807b105e196c17c88370d0e17bc269882b0476420412f885b0cc21f1434f861b0ba6072442644d38bde196c17b86530cde0bc4269885b0baa198a269c2f10cde1a8c799885310ae156c2e881fb03d721442d9400190b620bc144866f014201f403d801f00f20bc42ea907f0cfa215c39185c70ada0b6c2a881eb2226000481184d310894216275867f210220ac83f8f3310ad420633f807700f609ec11d507f8cde0bc480c461d8dfa1a7c30e506f92c2001c4ab502380fa01e48114f3380fa01ec79948b1a0de26ec2ea88b0a0df17342e888b4a0db15542bf49a98cde40624d2c9a50ba6173c4dd49a5934a17344d4506b865a1ccc833c7c10ccd418632d82b10cc241760dd87c8a09301f403d85d10bae412446d505988de103a82ac07d00f212042735049800e2352822c6a1092140fe00e809f022140ee050827ea0631a7c37e502d88ea256e4ad86fa9e1b3c3424750298ca619843df90258efe1c2c31e857ea047120429384e88d57094c0db81e4892f40840d786ab049a073413e827f0bc215942c5833b051e1a0432882a9057e125c0aa912ca0430934806501b8086024a80cc5d103f61c0c8e182d8837b06f40df8650a02f19440df82eca0271d8c3b98538a01b06bc0f2500787660fb4800c4f71ea93ff60bf80b09ff706040584fef849608ac7f5c1b1041d3fa62e98f589fcb15548874fdb8b063f5e88686609fa712044d64fcb8aaa15f27dec04907913eee7ca80b100f20bb24a9c92106da254a7d0cfa1059d3ee62aa89529f67194c7d8d0fd05e6477a7d7c2f304ce44727d6c61b1f4f1a7c3e24fa182fe12f40d2459988761a121afc4a706be1a142cc813e9f3b093c1924f978eee1c927cac07b04aa02c27c8c4f902c13e2e29387189f07037c38c4695809e1a527bdc04900513dce2b786509e5310cc7944f71830a0b8c12a83249edf12d425d83929ecf0d040aa86809ec7141404681629eb3154c2bf4f5789f61a027aac48109c53d46069806c9e970dfc2c54f3d85920afa79dc5d90d013ca61ad813e8f2f1e043cb439b8bc218c21c8c39100260e6a790c6fd0d3e187a786c75d0e493c2627685389dff04e41384ef38eae1dfc2be8643091d3ba623d849e9dab0e2424f45b58dfa1e4c2da43578c96162c024835707253b2e10582ec9d7f06741a04ea589ee0f842704ea389f226b24d9c7730a6d26b609c84e2933f4534330495b8eb2124248ac7bf0cc11dd63b987750eae1f0424886390cc123e607d849e915315ac2b4802890a31e2438147db8922123c072836702c6104c0c784410a7d1f0e23d84e08f7313cc340479f89fa1f423cdc2770161109e27784268ef3181430180b08ed719843a8d1e3065d06660cc80b08e531f0487e471f84ba1842388c5db0d011bfe30886ed84ba1a22374c5cb0d011b7e10585c28daf13ac34046bf8cfa18d43304227844e1afc34046cf85220b9a35fc8510a0a256a356c27b0c59089e11389b30bc6256a354c2570d3306c410842278b96089c4ad85dd0bce26b44cf807500e6114a113c613044e1e4c4ad85cb0bd617742f388a9135a267c33586550dfa0bc417988f9122a189e14883110d121a1c1738257087a1842113c5cb00ea01bc039867b12b617ac2ee85e7115226b44cf85550b6a1e6c38682268bf31984292c7c10f2d12c63e0866088a715542da442788ea13621e6c505016201dc0af439f89ee139a194c5930f1e1ba20bcc17902de0ca20bcc1791f7205dc80d417982ea05c40bc8fbc865305cc0b88fea860f1ac43a143058ada170216ac4ff02c509ce128862508621842122c5250902138210fc18301b201b20c9c5eb0821062e26f80d082af01240e6802701fa0e62082c1830221036e0ba82ad0209025e24084f30a261382043c1cd05260aa2042c0b900660202003c5db010d000e036814301c21382000c003010a000482a921d1e1a001c8168119022e41e47ca8fd70952422c8ff907f048e404c03880510e523d7401684ab210a10943dd406584fe02bc2354007a0f20a9c90e8f0d1f2a04547eb87290dd900060428003000e)) (q (ReplayFast.packedGroup 6 0x397a4c2c25d19c239dc4c1898511dd25f6240894f8c7618dc27184e102420f4416d87210b6123ee0cc88ba8f271bf43c985b08ecf1e4c3b348f791ba23c630680b091df183419180b091d71efc3bf857c91af15542ad8e2c91ab180434248d188f21942462c36d1f9522ee27f854e91170c5434448878902138479484b29107174c278888186da3bca43fc67f02be057401f809290f715942c548658be2156c2d843878bd6023411d437786ee0e1c01447d78bae0bcc13182288dc701f403d86e2825b231409642218f0e1be40f7412d8142007c0f1800122b2134c09688df110608744da412d80024564269807d00ee01ec110812d0fae001c2ef85c710f608ec2e285510ba6097c2f7861b106719042bf47d790fe028c05088810c2217c4861412d91ae00048ac84d30146028403e807b025a41f485f86610f7e1dfc3eb8611135e16bc86147d780fa01ec00385df0b8e26842a885d30afd04b6050801f03c600048ac84d3014601f403d821d025a184400387d70ba62352096c0a1003e078c10e812d21851f5e096807d00ee01ec00385df11aa08ec12f861b1fd219063c087a8825b01f403d85ef0be204b446d42218142007c0f184d3136e238c443821d83ae417a096c5df0b89000600088c512061f5c26988bb0cb640fc41982f70cc2087432d8653111623dc03d80790f7e1ef438982210e1619b4320866b1d663a9c75482af048606ac0b780cd0259088647f888b014201dc03d886504fe09947af822120e520ce00087d711fe134c45d888b207e028400f88d110c9087610e88f5218e20ca468c26503c609fc466cfd920ae0ab484847d789a6000446289030ca622ec44588f70fae23d487e821d0f7e22e4385807700f641f41108f64917319ac4b788fa8faf000441588ea843b13c427688ef21a623c200ad07d1eca087484a4001802a12f400a8001218e217a00ac001118a00544b5850100ee01e4873885e802b000446288b905e2267400a82890cde134c4be865709e2253c4c487d71382175437e879311a226f40fd907f05ee1a1c2f785b30aa215544d585e71382267405188cd1e9611ba466c07d00ee01ec20688cd06fe11244a248d180fa01ec2ee85c70aa215b4889865d136d1f5e00088c5129e267400a84d30bc625f44c484f1117201f403d9011000e26f4468848f09220d9c07287d70b1523460fd82f105121d6c3aa87932386234483a82d891a317bc0fd85d111a216ca4c4c07d00f211cc23a839f13114046006801f0399253e00088c512d523462ad8601136d23360fd907a9193039424848c589a619a2452c5530caa444a44fc6110d09222603e807909f213921a7c34f232520be13f8344802b005441790231199211632782a8905f01dc03c882f2282211242bcf970a712116417888911922344462865709da4124178866f00ee01e40b080e520590056863882e8003000444f8015105d20ae27e88a4802b20ac000889f129e434c42488451eae196c269883d002a0bc4329866f00fa01ec03c85dd10ae07ec330901120f21efc267870a929f20ac000889f129e4212450c07d00f6001c03b8021001a2282842c849210a2102450c5dd1141421684284ef2209421600a865b1e670bc489949818bde1a2a4b7c5d91e65253e000889f226a212244fd155218e227c282894e92931d74247489fa18e234432d807700f20584072897320aa19944c0484d8bc21a02000c82b21be2134000401580fa01ec00a484da1a60bc4329866f00fa01ec8aa884509da43ec3df870b002b17442eb8857000e2132000d0df0002005427584f109da41544b74015802a063c17886530cde01f403b889f0eee14fc22090fd0f7e1c2c2e5906f079b141420740158a62028c050809f002a01e41e689488003134c86f884109e2227c3ae8777000242140c7828905e2194c337807d00f60d0417b907f10ae001c870884ca10b13c403e807700f214fc29c84410a1213944228475091e0d9c205883c80032104278889f0eee1d74144865b0ca6000427b883c800319fc42084f10a6201f403b88450a0e11d42478367081a110429f818f06820bdc8428000a1bf0bc4329866f209220bc8aa88c909e21c943ae877709e201dc03c9181031e057c0ad84f921bd460627885390a124604462c50511894606278807d00ee01e40b084e521bf039486f50e18bae43828bfc70b22fb1efc333517b8ada181c2e45157a0fe42ee2f7907585ee1a1a44fc2f10ca619bc3e3872521fa4122269c2cd2176134c83a882b913e20aa899c66f221922962f19132914310442078461072d227e444865b218e4554452889f09e219843df87c70eae1ddc8ab818f0a7214248bd84f100fa01dc03c816109ca22828bdc5051135455e03b807902be056c27c88a181ca433c4505075a0ea455c41751778f4e186c8b3c5ef0d0d41d68b391770392455c83a85eb107941d632d807d00f619843df877f109a174c2bf906d0aa241d28bbd159067a0a9c03b807902b6216a8b3c07700f608ec2e585eb0bbe17a48b3865b1189459e33087bf0efe25848368956a2b301dc03d827b2101455e153807700f601e40ad8161067a41de33f823a89a70b3485d84d3117620cc8aa907711dd455603b80792283140c873c0fd02c1431e03b807921cd41de32d807700f241dc478866501ca058428288eaa0ef) (q (ReplayFast.packedGroup 6 0x1dec76983b500aa3ea289ac5e50d01437e1538ed29f533ea4264849b1e620edc89a5041a0823ede769805b00aa0a9c78f4fa9876a482a769cfa91f6e016c02a8ed320833b5c8704fa99f6e016c28e8fa89f6f0ed405490df07760ee47da8fa51f6e150c82050e1902a018443b47a3a3161e8a848c6611fc71a6c3de4ed780aa14c42218fe30ef6438476b83b501524242870c531054e438289acf4522673c0434050e19fc64382882c5550b9e15fa880c6671045418e00b800b222e04023ddc0710f753f8e83182a71fc543e62a9857ca12311a478090799d861322831c443076a02a487d83b91f6a3e94820c4691e02211a81bc0a50349406601691789fc73e7c1da877b00b6132424e8f9a9fc33f8408b90369f3742c41dc90b892c742d440ec3b9215d110e1da877b00b6015480c84431e3e41cc40e920b1f35207680c805500b6110c78f80571fc60454072881c8897101c3404443a1f20ef480c8443089611241da877b00b6015c83c910112c6482c7f681172081258e3bd80a500b6016402b801b001606840d2814902aa0ce44b1868121220e547f69063218a1ec480e49638d02179c2f08962a20341e487c901900b6015c88081151ff1440680c90fb80b63eaa848c5cb0bc642444df89a70aaa23ac3335079a1f241e440ec3bd08920ed43bd8823101a199c3df877f103a20642648ed588f2140476a481d904243ec40d8601103943ee2a98580903b016c02c85a70aa215b42be85cf103941e687c83bd0ef6208c40690790cce1efc3e387570eee43ec29c84f1102203f43f650fb81ca14d42498ec3102143e602d901900aa3ce2873c5eb011a104a80cc77b0892439c4df86670f8e1ddc3df877f12c60edc1dd83b500aa42b4798920b1db643e424c8389134e406408985390cee15f43408555212143e61da877b0991439e1da877b099201541dd83b71e6212641da8681212f006c00585e30bc20e52842c0a5002e445c04e4eeba0e63c7a3bdd0390ef6029402b9085034a12fc25c9097125a3aa449290c309e21dcc3ab90e71dd6149c49490cf022a3f3a873cea9014a06947a55097814a069484b8f4b215a044c86f82a721c3015479250df80aa3b6a861c4f10a7142b602b80551dd9425e02d805707763fe408b9046a123178c2ee89b8a10b1dec8429079101a445c3f65085897e202283dc5d70b0541e680c85e310193e2602b80551f1141ce1dd83bd21590b2e1658668a0930eec7a35039859a19a2816c5e90d01406640a84491041405616489b0a023233c4c881d710ed39de3f98e770ff53e267bc8f891da2015c02a8ee382263b8a7c4c0571ef2015477d4f799f12045c08c8f789f133e2408a8fc49efb126c3404f01815211bc2f184689dd73bac08b90509dd7015c8024ed980ae01547758f0102263b627afc4f9027205727a5c0551e053ace08b81191f013aa6496880903222412753c11702323df274bc05b00b218042d2477b8cd212fc166877a9cef075c40d484787f61a023bdc0a91cee1dec75388470fda3a5c40480a700b6016400d800b138241c487181ed0772429486c827d046a1a0428185050725211e02a8191125a211c0308f4501523a5a753c0a9120a200c030883513823a5e23786f108d1270602a8f448ef702940d280a900aa413c23789c10ef6241474b880293833a9c40a477ba09e14f43bd873913813a9e02a892d1d2f018478149c180b20154781902b138207b4199862520e939de05281a50fe621dc4338191209e02a423784690bc6445c41349c180b201544bcc9791e0526f61888342937713e434049b780b2015c18d89b5852e0b124b8c81112e2064448449b380b6015c02a8fe31e3e045c81c49b180b2015c14782c0935f016c02c89ab8aca168a47fc88313651d4e02c8057062a0b0a05cc0b902e61344041922911fd113e22790150ea51cfe39f874c934344f409f499d887604fa4c4c56d0b9125e681981ed2055259e05681a491ff032c09448fd89be1c6247bc1b903c523c619c82e691df120c1b1865091bf011c24e8398848b13dc1ec8244878705bc0668113078522ce0c8885b8ea2199a360c6590cb6049c0ee825d0d82216c6ae88ff11fa23bc649485b824e077412e865b0636237c18f88dd0cb223c467c46c1824e196c16886c110b613fc568831521f1216e36082ef10b60bc428e81dd024e196432d88b311ee44a461548f784ba222c18c88f719f122ce36082ef024e196c66383151b09216e48d90c710b51b0609381dd04ba196432d86c113120c8c45989b513623a5c30480b09167049c32d865903ba1b044c48323024e077412e860d0c0e26e44dd80b08d8325e409381dd04ba0bdc32c865b0c7618d43299019116633e446f88dd1802183466384fd016206140bf86c115a122ce45984fd09fe2c72459c12706460c5431d86530c6a0bdc4bc901903ba147432c88b30862183421b854f18f2067c71b808d0bd644c2459c1270c76194c31a82f712f2406445988b52252259a459c12703ba0974191863b0ca618d417b8979203222cc09381dd04ba258c05848b3816222cc88c8858931333e43038cfa92f3077409386590cb613ac25a89792202120428e8f5503ba025c21b8127030a09744c484b300b602c24c4c1dd086e049c12e9096930b10dc2dd8363076525e612e898509de33544bc897711de) (ReplayFast.packedGroup 6 0x12cc239848f0eae1dcc29f40ef876a0d9c00d800b104603bc1cb84c910221cdc27d83f481df036c184805b00ae125425a881522021f1c3bb86d30a79036e18483670a2203241da811302d2112c29880db0992440424587c5020e1d243669185077e00bc07746d38a1212ca06dc44b0a621444089818f076a016c02b801b00161dec28484b909660e4c8708481210a1a0406d86d2889714440898815097a14440898815076a006c0058823096a0e5c22587378cb226bc40d444b876a14440898823096a204400d800b072e13ec1b383f58cc21efc3ab805b00ae14744d784b3110e11cc40984ef091d0c2628883f5022620341da851107ea044c184881509f6030c0b4806307760154221844b1d99110e01886ca87eb018c1dd83b507ea110c7a580a500aa006c00581a10e6e0e4c1ca84990d0217a40498ecc8e6f002c00c85050e6e1a02221c3f500c60eec02a876d0f463b3422184070d63067435847a3876a018c1dd80550036002c1ca8ecd0016110c049819d0bd21ac23b6c3bb1e950fd603183f509320ed400d800b00321a042c483950e6f17ac92a43f5876a0eec870801b00fe1cdc00583f507251cde1da90e10036002c1c98441014a1cdc898850503423d2a39bc01b00160e4c870840e8e573e5c29f46e182d2030434a40eb82d2032437080eb21b51c6e26883c28da703940ad87ec880b1ddc39b40db8036002c20280da8d4f0fdc1fac3f50d010a060b480c9020d03ae0bb810680c7016c85c83b50a2203ac031833d0501110e052800b034202442a4844a85030a0422181150fbe1b4c19c90370a8a045402d8059009641a4871909f21ca08fc05f925902ee1a9a369c44300b6016483490e3213e432c11f80bf03da3d0a368c5031d8d1b0e19c81268d6b099c1798334867b02a40528f9b0a9a068488b846885031ad419e83b500b63e6c14086b9a1aa0ef48714281814e006c0059097050217ac2f483948d6b0cf4358d239206d018e031805b208d0426084925880c7018c18480eb0a22046405d802f088603240b486c2861314c4184444380b6015c7fc406380c6016c87143698a0613220e8c1190fd9042606487a281b712641c9408389ee103a031c0eb0a22046405d802f076a02a4052805b002e0424234846f08861ac435c85010a0a13dc1fd809d0fc220fc06d836900c61acc0418f6c80c7046405d802f00b6015c02591c500c63fe48d180c90f5a074434940db814e029402d80571ed23fb480e808301921ad435990c52346036a35cc05b203e04640178f6d213e020c8fb92588d6302a41da8f01209611a2221c05b00b241a2084c109076a0ffe2a38962821303ac288811901ca0b543f640eb80b6015428883b500ae3c7c77380c902123bf40898169020e468c37280eb07fe3cd42a386b1016a110a358c53100aa016c02b8ee702d2044c0ca444392c63b221ffc53100aa016c02b8ee702d20324089810723461b94061819481d7015402d80571dce144478f81091dfa05a40648113020e468c37286cd076a03ac79a80c3032a0c26299844281d702a423491850d62015402d80571dce3bf408980c902ea3b241ff80eb1e5905d60188083816a020a084c05b00aa015c77380c90d7240dc193805500b6015c77383391e4e05d402c8f07067a3c4c11f82ad02121b4439583088d73016c02a854d00ae3b9c06486d309fe0ed425a86b88da7016402d80551e0e015c77380a5002e1c6c0cf81a11e6e0cf419c854d02ee3c4c7938f35047e0314156841b0f62468477887e5136a01b227dc01b001613ec76b46b99f521ae205cc03501711446369851113820ed405484691e0201543b68edaa0c71324769c5011d8f11e424f49c19da61b4c35cc05b00aa3ce42a0cf31076e3d12288c6d31da6016c02a85111e72015479880550a8215347814541876e2702288c5310da63b4c2a083b500b601540b690631e3e3c741db8f230a8e144435c89631d8d1ae635c80b50066020a288c05500b63c7c212851092c71a04054840312c611aa85bc05b00b2168a831c6d300aa0a9c76d4fa58a8e1a023b6cf7d20c51b4e3b686d3054e43ea369ced30da53e6e2a68f009edf1f14333476d87723b4c36982a71f491b4e02d8f9a8a1f041c287876d0da53b4e1da80a90036002c85b8ed30726127486f83bb1f6a3dbc23450df80aa0ed400d800b0726127476d4ed3876a3b4c86f4edd80ae01540b681771db9437e8c583b521be3ed28c5d0b700aa0eec76d50b780b642dc7d551878d8a1db428750b7876a006c00590b6a30307ec87846a18d42199a8a0c05b00ae192c25950df87f63edc34045118eda1442857c64f09653ede05483fd212e11aa7a1c17524213b5e27e839292c7002c89a80928a833b5c02a89630a82150c7a34ed3893a437a2a0c9631da60ed402a801b00163edc2a08f43076e42dc79745419da63b5c4b18fb7076a150485783b72281437e86f9062a28301543408f3121bf127487050af92c627024a9c953128d3ede4b18fb6a08313bc86749639dae3b4c82083b9077a0d9c02d89630a8643924b1c05b054e258a820ced71da641042a183b500b6006c00590df216e41cc85750e18036002c1cb85e7072542de24e83970726179c831504180b6410415390b6a0830ed41dd90eb0a8e12d486d8fa98036002c1cb925307253b5e76b90e12082))))) (q (q (q (ReplayFast.packedGroup 6 0x496e02a805b015211b41e75259a4860ba492bc17f02b90bae17482eb00f64922928c07900f60baa927d2490052492e09a9202a4930a7414f80288f6f01e43db5247834a057a8afc2eb00f6457a8a1c0af04fd439e8a183e921ce12ca922c3110681490e0d2815ca48319b43358e7aa47f19b43358cde8d7f1f2435f523d84ce0cb291dc24b0421457e188915f05d648e612b8686a46f0a5c18d92050589407614b901d063648d617384770ca148be14e856b0ca1484690885d10b9a313290bd2170ba21734640522d9c7a1744627522b829245228d6d1ad0b1548a62e685d118d93ede2f38fb68e131c24399832d066a0bdc0c782e702c607d403f8224a44f0a5c18d82e8a44b0a5c18d82e6a38b19b48e252218e620cd290cc6590cb633da90bce9d0baa31fa909c4f109da391a24ac029053a1252908d2111c7544ee276913aa423175462551dfa3be17542e98c70a3bf3a442eb8c7ca15b3a4463e90ad0bae477a907c1110965483671084ed1c5548265a184ed1671481619e82e68e570bcc395520385da0ba412a8210a3ff33942768cdaa3fb178c76151fb95e213b457951f7852e23428fac367093d258e2e78962a3e313d423d8049008a127a8f6c263223947ae2f08628a3d3173c7064ccb999613b466651e798a213b462946ad8bca1ab2590cb2109da2c8a8f0c18f0ea11a7634e8660885b18a4216862e9faf173c7eb8fcaa3b3175c385478586da1e147e5494986da23143c2c9490f091ed632e87b4a3ab13bc70c51cd86da372a8e5c4ef09e239a2597c4ef09e22cba8e4c049072d471e0fa82eca38b11d478651bd85e61c928ddc4ef09e2385a4b1c5d11849206e33f881b12c646de21b8684a3670c7c34451b18ede1ef2887c5530cb2443a8d7c7bf22dd45b617b916c8e57064439551ad8c9a45228d5c73923e53c3632b8f0ca353118c31451a78caa198a8d0c5ef0b61467e0208094902b13e440a51998b9e46628cdce2f0bae312a8ccc5d1188d2c5658884f11629465e0208090a32b173c719518f86c615da8c6c2f70d15462e244813d09c5461621583b288670c6c344435b86b610cc1d94fd388ea3f4a8a6c66b0aaa173c899d1390afd1e4e33585550b9e1e4a4cfc99f0a7123e6280838b11f144c617c87509287018c4a1510180c6241287dc0631271439e0568110880b101419a50e18ba645fa86fc7db0ccd43562248618a18b0dfc76450ada1fa33ea84bc483005142168fd866088a7173c229504b88823b2280ec31b0d191f6e28287bf0f8e1d5c3bb87da9fe31e6c3164fed888218627e9c66b0ab619648484fc78aca169a432c75d0f090fb621b8257042a009c1f645f98cb217e44324fb786fe21ea06cc18301b202727d4c7770a7d3e9e18886889f4323bc1f64f9b8f4e18627cbc029053e3da624286509e9f121408684b29e873bcc3df47718ec21dc279bc53f1e6b453433347518ea243f2797c46306fe0f3a796c71d21e11e5e3cb857e9e4f173474a4f0786da3f6a780c06310713bf603189248b6b19542da4ef181be00a276bc1b704a608522dac66b0b9e15542da49a39d3a174c749444f889e17342e789a6889f268c2e989b882e302fc227409982e20262221c0b5088515062208540918b173c46247d58bc61f5247ec4f911f93b2628290e6914313f445049c18b9e3f2a432c5cd10c926d627c8fd2820b0364082450f830e143a45cc66f1171062e0c3818a88ef16f423b414584a605124d6c3e9076611ec1aa849e92c70fa41d9802706c226b40a048fd8272139240dc67f102b04e4271864f05d91f9617183428fbf067445d47b1894e167a3d6c1af03c51e8e14b82bc8edb0c5434346f38bae3d62126c24d03d107c62eb81f11eb21dfc3794749835e079a39bc61f0da73e9c33346cd8c9e0b02365c3391f411ae614882e8874b0d241d246958a4e3d52320c6250c82174c71746419c7618962e685cf1c6115061dd86b88a7b0db45d445118c82186a287c0e111f913ee0d881cc892b19441ac83ff8ae200a21f5c4f120510cf60db83ea849303648e741078bba15cc1ef85c081d713fc89a40db80e203340b7919280c703ac02b80db00c60ed408383b90776092419e913320050cf602b833d07f63fca19ec057200509261da83bb00ae02a42349002821314140b140eb81b6018c28883b501d6041c1dc802f0a8e150c2a6853100ae1a041ff8fb71f8e3fc47a780bb023205b4365410781b642b2075c0db215a018c06d80570776400a06dc063020e0ee41dd80db21b20ed419e8511020e04543ef80630772036c06480e5076a02a402c80eb08de11a476984c90ef6410c8328177084a02ec08486952136092431290dc87eb140424f40eb8a22041c08a80630772036c2988543208602ec07541078a22018c06d83f502260ed402a85410882041a1fac0db00c614441da83f509f613243bd84950a12450227dc0e508f2127c28187ec892b0ed402a84b90a822044780858b1032112e1b68f3087eb0fd425e882287eb036c28880c900c612d440886670f7e1d5c1fa83b7083203bc29880551026144c79781770a1d0fd633387c50e920efc25a8811101a0db440c83098bce441a077c4ef08ea123a06dc309076a144406d80ef022a041e02a8f45067a3c0a077c0ef097203bc06d830906ce016c02b8811097a20543bd84f10a12) (ReplayFast.packedGroup 6 0x11cc8bf8d6f1b5a2e7c650844903ae41c28bfc4f10f0a35c464b917f17294b566d88d7525aa367a96dc6850942129c47b85a4a5b317bc3068904a5af13c46108c1b184a4b5623a8784920b241448780b0920b2414969c4491f37220c7cd4905920a02c2968c2e3042206f42508688906735a46c68d93183e364422485551e2e20cc30f52cf895a169a956d2131c8e4ab2966c26b18f94b262ad865d0be24b160eb8592a5431a1c92cc43d0d1147e60988fbaa19b14ac1ec84e49d3f03f40b14e09886e3e8222ac4550161292618e868704ae1b3a265d29f0995291e95087a08e8f140c09c90cc89970534265874724ee38623a3c4cb148e49dc70e43bf8e8e0efa523c4cb097e19ac74f91f90caa05348cc8a470cf613ac93b82911b8629245db8e091886018413180fd03e61bd438451f9852235e492c8d7a948f0a4452391f924b313d407e813924b13a7e33584cb029a13c432a919924ee47e2265c14d258a38bc32a814d258a13b42658e9ea58b053425f92c523324b22965c4ed0cda31545e491ab14b54b26276866d0972291a963c35907294b1632b9199258e11d432b84ed0f0a4b12963c4ed0cda29346bf8bbb2356311a962c4ed0cda359c961cc2f146e46ac5d45199a332466a74fd19b1d3d4af65ef91ab14f14ae6278865725714aee32a914c9d3f38743368e9ea573299c5e98c6123563662956ce591b22316452f92a31795291e5238d7918822ed470692a38caa46aa941c291229146f612d88f6a2ff075c132905a9d5719ac2e891bc829b49dc3e5814c912f194c8bf456b8d3e1cd219ec65709e245fa0a6c1c5053a05341489149026a0a440e59263129a15aa14ec3110d9e48e4108414da4c20cf40a6895d0539053619e92612376225c335814c92e34aec111414da4c24a0c148884d2292053414e80a710e2204444e8971121209f41318eab2355225e19e92612546174444b829ca547195c335926123764a8c9568c43176e46ac52452ad9af64a8e335833d24c246ec951456b8ad64ab2951c291229204840e592630bc24ae414e890705e6225a14ec291229204d4931829d25454ae632b8703238a1d841b387a10b1614248a0856a8f6315943d852078bde4a2a790c65305e61c2c3d3873104ce44348f98f210c36447432d816b083a030c2fa9206867b0cf494fc31125371b3c91c8698867b0cf4908929b1c3a312c6c1866d0ca60a440e5926324c246ec7d8927d11b24a7a958c26b0e6d4a6e94d829124c6072c44b929ea0cf419c3b2529b867a4844335929b0522498c0e58907253f15ac95c529b8ca649848dd92b0867b0cf494d90391c554a6e19e8e1724fe49848dd8e0b242238a432b8475188a35f494d82f3249f1c0c88e876105ee1ae4344812121510cf619e8e1d067a493c81c8e20a49f19ac19e92611c12484493091bb0cae47e2535ca6b0cae392219ed26123760cf492790391c79314662885368e57195c395524fa4c2384433692110cae3a7e6258bbf1b0646ac52849fd9cc231f46dd8a8117d2195c8d5433d8522072c93189fd06221b3c19e903912d215ac32886871f4e095c21e84ad0b4618424fed26113fa31044fe9261148e27f492781cb24c2385490891bb050a12fc23891251b822ed403084491d3e4af278bc26704ca2e624fecf1713fa3c5c927929f14a94afe17b92bb83ea1b3a94fd261237612fc32b921125764a7c5144f17a49e49848dd8f17189e2f0c32b866d242246ac6c34f1783964afc5af84bf050a11c48928c2f183a0184224826b1e2d4b061358c1aa57f0a140e5921124c246ec25f86570cda11c489292bd17522e5c224872aa57b19b413291ab1ace01842248f16a49f38fc25f924ea5770a449319149026a4aba927c2910396498c0e292bb0ad64acc92752bb80c624f295cd11f0ca1187613382f30c3947e65db8c43149246ac6bd4a6b98ca2f5c5358d9f23570bcc0c891ab0cf90a761489263039615ac14e91f9053d4ade21a83e8a3f304d48fc52b584ca186a959c4830ca14ac6179917ea55f159485b92ad8ca24aae241911aa553099c3d5529f85e64a7a953c2c922c94a963b084d6a54717841ab86510ad2446a832d06500ce3c2a950c7650eb203ba628c7770f5d295e52b927b1c92099c6284043a502010c0b0529f8cd61c2c3d392a1185e4a7c62452a184ce43cc30d84490be2372294fc5f121a94a76133861a8f4b197423a83288edf1dbc3d2529b988a09945dc529784ce4a5a94cc1af0b454a5e1328b9ca2bf0c448af5295886a0eca8d6c565251d0a7e2f0858a853b17848a491ad053a0a7c1bb46038c061174314529384b6078a948c68f0e7a0dc293ed23724fa4892947c3ad0b3d4a362848688a5171424342527b83220cd28ddd1bb24f54a261338334a50f142446a52858a123e9a941ce110ba231023d0c4750f414a060498160a4ff19b43358e68a4fb0c6c14b84330d0e11dc2578650a4f7382c2768e08a4f31594328456b8ad615a492752778a4e26d293ac2f30df5391e336866b1c8d3f8e7f1916ea4e7196c32c8cd0a4e30994790526f84ca088a936c4f109de39b2935c263065949a673684751ca9499e27884ef1b2d416603b807d01464162404c063101149962768e4aa4c701e400f9202a4c33b1c281925f8b121a028dbc435236d3b1e28180fd1d8d49762ad85f10b65)) (q (ReplayFast.packedGroup 6 0x29741f5833d087e318c7d492a2887f49dc52e814d07d60cf421f85cf254631943788c42887f49dc2e992a318c6174c530433d829a29741f586cf03ea49dc2eb833d087e1d84951929a8ec30bcc2eb84f10caa19ac72f443f94ba05341f5833d0bae49dc9518760867b175c278843f05e60cf431a9028887f175c9519277087e3672951c6b902421b3c0d8821104ae1a3428487a10eca1e0425886370afd10fe27891670f2d0fae1f5843f23f231f43788c4aa3f3173c530488382421e8221fc31b063a0c7c148926309e249dc2e98a6118c62ffc45684750cb643f425887bf22921d943bf88831fd2048421384d71876312c63b83d10a12115421f50ad8f063dba836d15f17f10fae18d84f124ee19542eb83eb20da47e4179929b0cda3ec485686f119894a6e73c86f11c3947e66dd919b8de2360a836c5d70cd641b4179833c99c333843788cbca0db0fac2eb831b1fca196c65386f119311d866cf86f11af50fae2eb831b063a0c7c93b876120da0bcc19e863507d541b618d831d063e0a4493184f124ee3674652891708ea196c33084b122921efc3b281210efe220c26b84271b063fa46b9850907a211546da843f875a47e4306843e8ec3175c148926309e219ac3cb833d0bde17c4179919b08ea1e148a48fe520da048432d877d117a325c6518c990ec20eb422a84d7084e14241e8843f23f148ae8228666a337175c335833d05e632748afc65b1fc9297652e929aa29b11d439286890ed242a272fc7030f12459c5d54a5d83e2297472f8c810de2313a72fc1f114ba282452e81f1063630b40c88e5f16dd40be29686849cbf184c148826b050a0b3c154922b205d29760f885d705ee49dc92084f10caa4a8c52e82f32299297693b84f11b42457c52e87978bae19543cb914c94bb175c27884750f0a35dc48e82912336498c2f785f11b720eb45d3826520da1df43c3877f0ec21be43d381ef0c3e073c22085a71b0e192c2b8856f0a0a2974014812101160e0472f8426a54736f4179911d04c62faa944ce7d0de238828afcdbf0de2361a3cbc79713821e9a531d29f14c649dc927814d255a2986530866691ff196c47f4e4b8ec61e5426b8bab130314244c04a6383e249dc72584ed1cc63174723924f0caa1d9c6ca8a6323562f3a3b3c29122be0c447d381210d0e1b3c28485ef246a07d42398bab0ece135a927c5d70b9e3162902c2f31fca31aa530c7bf13831dfc8364949859e0aa247fcfe51b21219643289c083e34a7c47f81f1029a388c0f8814d11fe368c6348e7f0ba214143ec8e8104ce298473392051c9a14143ec8e8104ce0bcc14880fd098a29b46f5870917b21bd44a4520585e61744335865709de11d4927494980c207ca47fd039097225240f88e5111fe1bc471348ff929207c46d38c6b0bae19547448a6124fe472c47f49499292298425c903903e2311470591bb0b9e19ac32a84bf240a1bf43c188c51b8948161798d7ca0270eb42d247a3852e48143d14949a07212e428287d914c207c495190132512314c277847512914a262e792bb09de362c9448e52a02707c453085050fb212e481c92a30cf63f2c23a90131293252425f8c34a5a3173c135851120d9404e0f885050fb240e480982f31b524a5c5ce85cf20da1e1c37c81f300c212fc6b652a38b9e365c62f8e6b05e64a26133927da0da49ee3c3877f0e721e9c925c32d23bf42ec30d519b8046492a8bfd11d04c62ee28bbc2f3223a3ebc1318bdc94c3120409c8a60a1ab1e047f4501784c62f1a809ca2d05e628027e5cc5305e6362a7d4c5cb222e466a78bc12102b9397e1e8840a9c930db47864e45859219a26ebc0452445366e133861d0a660cd23cbc5550c36086c3cb8baa9ae3099c179927a98af404c3d04c398e161cc49444be1a3be17342e885cf18e52ece27891e6975715542d94a6b93fa41b2530c29114bb405c9014a578cd644e47e549fd8e1a1e1a0f8d29f03e1241627884ed1c8507c625c81f089970bcc13390f3087715ac19641f1a4ee07c21dfc36d238907c61df84bf0996445c2f185cb029a07c432b84f1087627fc53589fd08ea295c3c2890494af30f45218a47a3562eca4ffc66d0cd639e2482ca7b18e646ac5f0443b83e2132c88b85e3050a0efc94184bf0b9649f40a6843a91ff0bcc29dc2671f5e1c2c17b9176887713c432b8a4925a21b3c17b843b0a763ebc419c66d0cd639c229dcb67186e280c030826b00d63c6221dc4f10cae10ec1338ebb1f5d10ee278843b0bde1a1496d85090a761ebe22488fe8a7730ec2f88c3888774b4c4fd8b5d032209ac30d856b066507c625f84cb222e178c0a6927d0b9629241df8e47255a10ec2f7868525b6142429d8e5b1bb6298466a8c5b179a397c03081d703e114ee2f88dd718ae29747228e5708920bcc0c884ed0caa14ea21dc43b0cf613b46e88e4914ae15ac86a443b850a10ec72d8a6118b64a8c5e6443b8876195475c8f1718a910ee21d84490c3a18644ff87af03223ea221dca39186246ac5d543bf897e053426591170b96178c419843b146236bc6dd8ba31ae60db4441806108920efa21dc4cb222e178c142814d0b9612fc41984f1149249f4941813502620444090807925a21b3c96a843b0d0a4b6c284852d120a17c46cd8d711b5a0db4523443ba5ae17bc34192d9120a07a4218843b0966) (ReplayFast.packedGroup 6 0x1a7c3b2d0ef0c351c26369917f0d3a19544da870913fe33ec7d88c7c8e1345fc09892630cbe053427f870918c622b43b28bfe8e13195413382f30e1248fc870470985e63ec487e863f0f7e1f048a68708936b1b4c8bf81310d3a498c32f814d1b3a329448b876588ea196c2588765229204848548fa88da745fc0a6869d24c61b4c4da8c9d0d82198a64ec4ef20da13bc0988c9d1196198c32c8cdd0a3a39ac47e8e68993b099c33d90fd0f8a1f2434f873924952fe685d832c936b13bc4c58c9c8da745fc34e814d0da6457c5fc84750f0a12ec5f946d3829a45dc0a686c11fc91a7632a8e470da639846c88c5904ce31646c8814d22fe334c7d890d10d3923fe32a90e08da7498c0a6813122fe366c4da867b0a3a07740938e6b0bde0bdc47f86d319aa25dc72f87508da7099c369861a91ff23fc64d469d8cf61a726cdd17f02620534931889d17ee196c87e8fd70f7e0d9c3ca851d03ba39ac2f78e091756366c8e3517f829a45f618d8126936b391c32a814d136a45de3cb90ef8bde07724dacd931f6233521dfc291077d1b2e18890ef0685144628e88d4877f1444365814d10ca26d47e583bf1c930c4409343bf829a12ec0a68865233238846278d87077e373a4dac5110d963852462c5ed0d01219628989b48d9712f40a6461d90ca03ba288d263029a14740ee92770262049c73585ef05ee0c4425d84bd05a249048bb851118fe36f473d8e0505e613bc23a8e488a230534931851d026239ac0ee85ef024e0bdc18884bd05a245dc0a68127097a0b4425d831103ba17bc93b861d09de4a246d08c671bd2099c28888c48c3b1bc493b814d0a3a049c21984bd24820b4409892631cd60c440ee85ef0caa4a0c36588bb088223f448e88b70c3a26fa365c1490d960aa28bbcc5d12f636541798e6d11fa399445d8267031e186c2b58330a2cf4a94381514d8eae2322873c9fd045142b60a6901d89fe1a021dfc2f3077d3f2e71084ef1c2904c618f813105d13ea673588fd117605244a44f2186da373a755c31d1ceb18143434e6d8ef21a12735c31d05ce095c3454e698d0a22ec30681989cbf23f4725c18f1175390e2f887969b3713fc47e840b029622ec29080b091fb115c058481b829a498c27f81390a2e0ba490191b311fa1a0418e8019103643340584d9789660eb42644cd981fa2522637d2350d190536148814c94d713bc66c4a63a56e439a52ec65107ff15bc1ff498f82720ba24c5c65b0cc520ce284868a8f470de424f476788f2127c25b876180920e54354c02703990a76856857e83e313c45e2414d829a0a740f845ad8b5a0b3a331c5cf1fc907c62d680fd055207c4167429d853a18e618881b105cd16b691b847909524072299c50907a2135221fc7070e610cf62418f7285a3175c2e78c7e829b053419e843f0a66393494f814d17b205346348e7f0cd617442d68e6709de368c4c7898b05a23c8474086f11c4516b6148898d027213e435c82ed063e388c8668f948a674a7c21f833d029a16b431c814d0a660c6c91392250f4604c452e8c468a670a445fe90fd0f7e1d8c93b8c61229204843d08c470a121bc45f08c730d5230945fe90fd0f921ce417b8b6704d64ac429983328c7310fc0a6833d0b5a13c4329814d0c7236bc7d4927710664af231cc4f10ca6053433585d10ece0bcc531831b244e4894090813903ea198c95c86370c721d82531c6530cd6174417986fd0dba3ec466086f119e61e7495f8fae8ecf07c40a687670636489c91287a3026235fc52ec2a7036207343b4c08b034a04223b3d2770ece3662354c6cf0d521a323b3c2911942196c27884750cc21efc3ab849101ca25222d6cd8d18aa16b44828e0d0272489c66790fd0f921ce417986b90de20bdc91e8e5a8b5b363462a8e590cd617442d68e430ca64b2a2d6c6530272489c7d88cce887f0cf40f8814d1cba4a7c0a681f118ea3a4c2e8866b1d0613c432b8db305e63aac38587690e6249dc73a8475087e1ae4367812103ea109c3d087611c6616b43788d9b1d2910fe17982f7223a098c5f1433da53e1d9c21f833d24ee29746358c5f0b9e13bc23a8a6317f60c6c9139225024207d45354a63887e0cf452e8c2318d6173c93b8c5f0ece49fc32d84ef0caa19843df92050e1529763b3843f24ee0cf493f86550bae298c35c812118de0bcc52e8e692396453252ec6cf03ea175c6cb84ef23761bc452e8e6a9b2f155417986cf03ea175c32a87030f12459c2d94c6f8d9e07d435c812124ee369c6cb84ef08ea29ae725917c94c70c6c2eb927724fe298c179831b05ee175c32a8a6b18de1bc48dd917e98df39ac277917694d70bcc2eb826714d613bc66c869d8cb61a72535c6552239298e6d3915f193d1d9e94f876694bb29ac3ce4767867a362c7e5924f18a6394421f927724fe1d9c36781f51c161bc4729826714d6088a3b3cd8b24ee0bdc18d8ccd0cb61d9c8dd86f11ca62606133869c8ecf0c6c666865b234d10fe93b833d24fe07c47458e551cda49a493685cf087e1d9c0f88e8b0aaa173c63786551b561ae4367812103ea1d861798eab0e061da43c484d7130216ca21fc33d03e2395493b81f1062236ac17b8e8b0b9e49b4637927f0caa38ac7d786f11d190cf619e8a6287d7180446a862b0fa618a219ec291067a0c447d38687094248d219ed277029a))) (q (q (ReplayFast.packedGroup 6 0x1b2109c1b903cd06fe109820f037e170264ec119022e3dda4cdc5670b8526668b6862c932b17fc31549918bfe170a4c6c4490ba63e6a4bfc0571db225fc7c681171efd25fe08a81191f9925362768842925b44d40a640cf819e0324248490d85120aba479c3b921b1228e278899e90ef016c02b87e98902149c25947d58bae0a723a5c11502263c0a05dc0bd01760cca0eac87703aa1d2a3e7d0450cc1163e14482f9055d09a62e7877f1eb107564bf89910cb22454031892d0b1e07543e7827b04d11f3e2c7877f00c624b44bf899100b6015445186f3131a3cbc4a641d58b1e018c49680a703aa09f4134c7d5129907564bf89910cb219843e487390f8a1e3c486858f0fd2016402b8055009626642f785ff132a156c2c98591202207544db88f305de0a3c16282f70d060cb4197826903da063c7a38edd084a1f3a4ccc58f0bca25fc4c886590cbe19843e48739121a0164315825f13320b3c64e4999936e1a1c47982f7219925fe74b858e8b2f016c02c80570b461934162458f8b2e016c02c858f13361dec28488cfa282168a2c7cf79119e018c496899912fe26342e9858f0bde016c02a865b0cc21f1434f861908820f3c1b38fda9ef326644bf898d0b1e17bc02c8057202a0a3c4cd82c1058e3de4486497f935e165e2cb874b9336018c25f892c8b2f26644c8858f0bde196433087c50d3e165c486826b0c3617542e988a3039226322cbc58f0152029c30889910cb219843e2878f0bde1efc3a990110b26154c4c685db0f7a1c4c4678645055e157432185970ec6018c2d482f70d0213ac34485090a4e25fc26a841f07461d0c3a583d68b1f429c2c792dd1322196433087bd0e261db4467901120ea0abc14488f306221a1a36fc5df0dbd4b7602c805b0b49163e02c805b0b4a163a853c99b25161dea2c7c999121a2644053828304d6016c02c90a7213e163c82d51d986ce11041e750cd85de0cb23a9c2c70ea53de62e9866704d63eb21c1c5e1070621ea140c11305011ade28486b69757176496e4193811a064a261c5cf098518e627c8638965f13dc8664b218b9e2eaa2dfcb2f16410fb62df83ec93ff13cc7bc440d89f227fa16bc18905ad102e206867f0815409632a91d891b31954812427584ea02c245dc51d11751dae28e854e8333066446c851d0ed533de27992f48ed71dac2a748db808e452c08046ed8dda1a1246cccc508ca115c27e844111b6236409392f9097a329467e86670f8a1a7c67b53018c1e1a1a97ec26b223909ce139868aa5f7235430086a30fa618aa90cc3eb0d4533de67d90f322522ffa3b5c4fd1989066690c8acf25fa33ec2a286890d0a097497d8ca505ee17bc0c788db11b206643068cf722de1dac3e286790d3e186c1358b7aa5ff063c42d52fd8a8a236c46c86850d121c0412e8199159d486625e8cfc8ed748643b5433185e6099c19852fb833a2b3a7fdc33f04a309447fd52f986320c5c05852f7862e1a1c12891d6a5eb145c2a7403d807a4492979c1450b4d4b6603c807725b1104603b807d08214bc614c8f68a5df0be419652ed8ad20df42c54ee39dc635ea8e2c4ef23893b8608c81131dc10b560ce82d4a5d737042788dc4a5d311ec23f8718a5cf05ec38c52e582fe056a175c029026a0baa971c48306c9469e0e591a69ee70a3c7b952e183f6088a7bcc5131ea93b8e2778d789da33de477d8ee31da14b7e1be847d093d4b762fe85c2a5b738542788e2aa5b3027c92352d78e32057a93fc07d24fd4b560c682e8a5a704d40798160a597307c2788c22a57b13c429f52b989e235e295bc0a104f927fe09b89fea55b120432852ab849609442e152a58092162a951c1b102814a7e14882a8a5370ce435c528985e24432941c1850e3149fe1aa8028a4d72f1c0eb8e4e8d6f108435b526984aa0852931c36107c9493e9028f692555492e179926aa47f09640f2523d9b7a07ec6885237851e0af2902c28f0ca1471e095899d0c5d46ce09984e29fcb18c47f2862aa34f446c14d9176a2ff0a6c328517781e60aa28b3c7890b65457e1a9829aa1d706448f95049a1ca4124875514d894206ca7e9c2890ca63f4a854c0f300510a6e149829500510a6614c829aa0db12943285057890233727f2c43108d10a6e14d80289fb310bc2344fb180c621aa7d4c25b03c9337e66f92429cd70be417787509cd33c9484a81ed20bd397e097815a9c13121414d8650879b02341e64d9d8c9e0af26cdc10f0965035606a80d70ca133867ec82ad20ad337e0c0815c832714140c94cdd89f2138265ec1a502b5327643b88cf043a26424ffc48909c526d62248dc2861f0c3418748c5890e0eca456c3f10d01224e1b68a568e1311d427791668da7018c44946398272139a261c5550b610efe1df814d09fe0a4407e84c3033a058c0208639039916b618882e689870efc14880fd0552053426185ac877f0efc724814c8d3b13bc65e43bf85221a741df81311036053493184ff22fe1a0437885cb0da622b44628e1d189613bc33686550e11231627f86810b961bc409886550cd62314277870922be2fd2384cfb111861c22462c61313163382456c6f122fe3844378898b19751b4e37886d31b051c2628e8e6c8da71bc48bf898b19311a765f083bf029a13fc40d88c50d3a05348bf86d30e1213bc73c8cdf18c6367487e82670f8a) (ReplayFast.packedGroup 6 0x2a9256ac2f305e22b528afc05b22bd14f629e8bbaa7130964762538781f203cc1ff5385808e0f2229ec53d17694e0e2ff876ca7030c2c344537fa62a04429becd19032234029bdc045008205821a7c075069d45e602681ed047e45e20d1c09f0345425e0fd925c81af035c84b4791921a1e448ee47218b661c8416c409181a6027201fc03f012109be13786688ee314e43b884d4936b26d470f45198a3246ca783c5d31e0d0506013820f0282095c083487f8bca21fa011c023001e0732873d0e70afd4de61b18216a6ef178c88353758bfe1a1a1fac5e504f618c21c5c38b07e94dce0fa82d8a6e3199c08d86d50f8d4dbe1d689aaa6db0184792443b8876186a24bc28f058e3de419f8341057a011424b456b84ce0cc42b5861a9b3714bc6cd512b88c244aa9b5cfa90b854da60c88f08a6cf17942f5846aa4bb173492e53658be218629b1c3670b054d8600780f325014d7e0148575041a4d761f090c8a4db49b4014408b81164d74936d0f706f24c32932d26d24ca3952384c6570e110f362f583cca2cf17542f8855b22cd3ff612e8ffca5cb0614972535d80ee022c1754005809a001220bc41708d54d6e2ce8650a6b3166c32850078b7a19427c5c4370b76401a06fc0df1f151b6e1db86daa6af0bbc3524417a21211ba1a5c41706960f5a7bdc3591ef54d560bf86baa6a71514259487f8bc621fa217c0b10ef21c04217862ca69719ac9a55351a2ca4d3e02281008b2b45bc8d88594a69b128c32845958aa61652228c24108a146ce27c91b2a69719b43378d44a693141420453478a421c027b0c04907313d6e176818505cd3b367b08f5b1d99136e0c384db02854d0e9a189c2a68b13c45495343952e06445464f939f323b6c0f68f92a683037c036533f8bae447299ec2ef15ad4cee1668d66880b06442028538a6730bcc554533787760edc7984ffb8bb225bc2ff8ffb0d0a18a428485430ef526a6177828905f226a27c8c07700f23e428b0c2f103f6099c35248498bce4cda420d0fd22c243c203ec46300f920f642084f1107a20ac42449a58b961b8c4d253378a020e2420853358d824432999c2c7062a0afa859d0b325b10dfe03b807b246101f603e807706fe102a8d4c5e323514cc6050809f064a1a8a3c9c6550f25262603e807b1311167e326859ea2cf29940fd91670e093ebe2ea8faea103470c878503580ee01ec8404fdfa06a045c7ef441f9f4a18c21a7c41f069d4cbe138812ca65b028404f8001064910b6050842ca6571d14362427180f601e413846ef8ada1bba994cf290256103a767c5e70b152b6e56f84f115b50e7e0128487073e3b3c2705327965a13c45a1532589e22c92991cadd09de2b6a3f2c7e504754c8603d807d000d4c7633585cd22194c6629386848f57194c3d552f18ba6186a970c3d109854b168ac80008f2306ec3c8442b838629ba1f9c3f3085611aa52bc5cf14ad4a862968700a3d7177c2b685c2a3bb19749624ffb8bb217fc7fd8628a15717848f58ffba62618aa7cad05f1fce0ab48554ef1859a3bc20c0c1811f4d3bc618892a10d123bc434342e585ca062c91a4ef19ff6491253ac56d1497181c2e149fd85f20e324e8c4ad25b90e3633782ef2239070e0e1838c8f3b13a410f84b287b744144fe879c871b274488b8a4a8387292c2f58a010bba29c41ed8a73071a070c53689e904ca44143c3870d14ca287c0a689d094cb0bc49704a59859a0a120f1c6510b4e06e60dc81e28ddf181c2cf42b980221bba0f1c2590572078a1edc81703aa48642f18a4a871b070c53681d50b96173c2e98a4b14e229cc2b685fd1322235435183db031a3e520e1c81703aa159421e8a731496179c2c5837b071a29642ea85cd140229c40e18fcd0c0e266c01492f1036d29664f481d5102e10f453991dd14ea19a452c931d264129660ea8817087a29cc3d885ef0c36075440b8a4b0aca179c2c5838914b20e341bd83670f4e1d5c0778a6509ee120434a865103663bc28eec1d5102e10f453985650cce1f1437b869f263207bc30d81cf23b94c861668a2ca63f0724142531d84d627a23d8c7b10d094c6e17792eea63309940e48a00a5f74bc4014443d8c02178497d862884a310f412853178c0e1a1298ac52f0d114b560c392d49f9b181c2d04db58902498a486c1d7121905ce6138db503f634320b7c16f02ce05cc7e653138d0a1f4c343531190be217432a911b16951cfe1a583d70e7e0dc201bc03701254c3e0208092975715b45d5530d8a06127a2fec5fd0609474e03d825723a51b160b580c30d89496692c8610a617095c10a53098cba075c2c746a5a1e20be43525307a5f21a227adc1ed1eb507960dc81e4a60b00841ca5303837a083a97ac18505c6000a7dacfb507763eaa96ec1bd07cd4a56116827ea42b17542e98c36a34b02b423550cd801e43328b6c025001e17742ed8394a1b30a2416d4ee1a42a1b3a767c18700d9327664e8ee11d9d43360128394967b2cf44ea819115ed06de0db825303c505f6921817d02b9429e14782c7008a0aa2214c429083a14da4cdc5db133541d621485faa08b013c02882b2a02b0f841cf44e389e6145c271501184b607a27edc4f50d293e6e08284b29f1b192c27184e706c64a527bfc43507c93de616391649eef15543c1857e9e5f149c82b4edd82f601e48d24ed982f6)) (q (ReplayFast.packedGroup 6 0xa444c741778a1202ec4678f8901ca015c41a805b0976075427884b308e648aa05dc8cf1f12039402b8055136601647828867106a0ed433480a912f60a9445e81d509e206447e28efb121214242128177228219443f5805900ae11cc366849111c21d7c1568739066602ec002c23f03da0012484cf8901ca3eb43b987572082241e43b898681670be405948cf814a069445ec4bb1069219e25b88358cd2219c1b388bd106a211478048359dfa233c072894300c6241c41a87be920f018c87e89b1118120d63ab9041106922f643383670cd2250c05480a5034a067c45e884581fa211498648bd831e018c4d888c121fa1f2439c88bd0da61ad449e9377124122f61b381c912a617ac8908ec890cf26c4334894300c6230432d86610f7e1d5c45e88671df922f645e80a5096a069245ec05700aa233c45e8efd093a3c747f08808919f015c02a8ed1101122f6334894300c6230432d894300c619843df875710cf03bc41ac8771251185607290408153185405480a700b2015443382831cd1185630a8e971225185630a88bd015226c230ac0a900b2087443340a9a20212fc25d84b7123a075481b89090d4220d443b890b01de0d9c0548919220212fc48e86670f7e18542848685228217fc14f8917121e200e2e789c08c2b1efc3b184ed09ae1414483458d8b9a4d92054c877121602a42c6891d119e14740ea84ed014e184c141910100b2015c02a84b70cce200c16789090f7e1f1c14787570eee0b1482085390a6e1a0c0728c9d0232044c30a8eee919f21dc4859101097640dc25b88030cce25fc48487bf01ca1d5c820458d81524404263877a8153440405484bf1239109e02d80590ada181c2d340a98152244c284805b00b2233a054c6590cc21efc3b187570efe1634309910100c602a405380a5251618442d48877096e242c25d890901de41040ea80e5006a20d428589070a0a490c7f481210e7e109a31cc55d274d15d609c90e31d9615d431c50e38c9e3dcc10682ec91e74be49ca45418a823d1447990e28b3f193432785a3237a167a043c049010d4cde1788aa884af17042e38257260515062a093371e714d0630387b0a60b038494052fb83ae3c2a918d2c90edf1dbc30d44458be6111430c51a386464c5282eceab0d0e18a4342831f243540269c792f90d0d401617c890d20ba45ba7aec70d14c913760ad814d0e3110d626e843524c5166e131826b190101d632a86571cb901ce2cd868680df01cc03780751eb93ffe1358267150d3efe87b849e915b4acc97d43ef87de22b27c0c6511ee7122424380289ea733fc6df82f91ac905be1b08f7282d33fcc8018f531f7e3e0480280b91ffd040e081816902de05dc80450dd97da2dbc1338ba6a1b30a0c057846e8aeb0f8c92442438356090c0ff42098bbe15d410485c2860f082c918404d822a0132042c6db060e0212170c18505c24d0286bc0ad08dd14968b7852524b9420e86e90830b5e435a7eac16d02ee3f3a027c04f00a23f52851c53d21611456279851509c91d460c4811084a3222c18a82c704a11b9632685a085a30b4463a85d11d251b8628b868887870be48519308860b181c182428182fe4c520cac00d2609030617c828921fa1d4483087bf0f92044c0b680c905021c7439c91a321e2436419686e500e608f41e180c10dc2142c0ca53c382fe4e028c3caa104d62d52268c64d0c96043407144218ba634a2038c07109a210848c345958cb216529e0c2f921b14efe7c793bd8e963f3a9ddd34122ba01b29dccaef09e22bca9dbcbbb0ba62f029daca6d0b9e29c2209c79908254ece232863099f733cc2e78cfa94f329e453d85cf150129e62e985cd14f14ec652685d314a54ebe866849ea6934d2459f53a9939a2bac0c88b04a53b2614270421f910e12a410f8f54a2d317fc98c45998a5a16627e6c5d5253905162b681449f4742749d44f8b86c63e2a1cfc3dd073d29962e88a649de309c477843bf8af20efa1f5c3eb0d451b6e20c86da932317ac8b1422f845e45a23d1c5010f451f0e2b68fcc8f0b17644c8415389ea1f0a01fc153007d17f62ed8fa2830717642fe41478306051a35fc4f10f090b5e32986be81b7013c06d424984920b5a1f5ce9707d548e618b9238976714c45d950b586a60d7424f472f808a1cba775ceeb21694d264eb819115f13cde29b84d508820f449a4432b86563cda7a1cf430ccd4eb62809128925b13e449653ab8bca1f729d4d11902994e9e2a9855f252144e632e890ca19f44e437947018c021db2295c52b0e013eb60c890c28f5f13c43d7495b8cae256a78bcfad0cc1135e23a90cf09ae039478b526f8aa6477280cc47b23e207627efc5170d093c6e2ea926e81673f7c78d404d80de01340599018a74b173c2eb8c28a7472bd42e98afa8a5314a48d941458c0e0c142e485df02894e8632a86571ba936d66da8650a73f15b42b88214857f059415f41e5857e0b0412c81e49fa313ac3ec4f05a04e3f4408b8f04a73b110467b539b84d642529ccc47d08fe446a9cbc5e71d8546e68dc8490892f0c5424b539584a21a22927c28f249d4dce34385c305ee4dca9c9c66f05121eca5aec26b16b93a9629384811d494e469ae864b2029188e31186809127173c449538fa5f24c543bc538d8a424e2e306868484a30d0419f82510d0d2b5656a8aa705de) (q (ReplayFast.packedGroup 6 0x8b43448339055102a628289470a0a252c87e87bf0ec61d5c3de865b0ca6001423a80ef01520a447d391450a12220a054c7130eae1414275867f01524e4c47440a986ce0c0c0eb8959084e21ec7dc895c814f12ec13e8653001613ac1da80a500960684054882d0cb643f43df87bd0eae1c4c421883f0fc220c4820847501de03a40739393060606b41a681d70d1e213c39e842706e2155442a400b896e029c25d80a5001645040d080bb046e07447a5882d0fda016402b805502263b7c0eb90b7109d0746053800b017608dc25d80a5034245040e88351216e1ac473b435180b240aa11bc0a7001612ec0ea805b00ae12cc42e8481129a11cc33387bf0eae124441f422d80b6015c85740bba28208da005c0a7000a005c005844f0a12029c25d80a910ee075405281a101760bdc3f6882d10ba196c87e883f0f7a228c389883110860a243328113056102ee00286870bde1a041a185cb04be188c42e882d0cb63c5c42c40a9814a005c43b809d07460012053c4bb03aa0014116818f0152029c4db8fa7118e238428480ba846f001402c8057058e1b3490240a7815208b40c784bb03aa0014053865b21fa1f1c3bb8237250a228a11bc005062208da053c005031e25ec278831110ee029c3448987253614240908c56815308b40538351120219bc25d81d512f613c432b8005045a063c19c88770d12261c28484750ee214e41e887730eae02a41b386810b96215c17888b7032625a21a8c005045a063c25d80a706720d440ea84f10d12142479a853886a30d4413e88c686a3075487e87c70eee08de43b868912da142478440a78836001434080a7067608d4343862304fd08b625d80050d02172c0ea80a5002e0d44228897b09e221dc4c3866d08ea08b44de871912020574072895b05e222dc88c8968845b001434080a7014a005c19b86870c4609fc11682370d9e4b5a228c4bb000a1a041a8827d08a2172c0ea865b10ee135c4b6866d09da44342a2825f066e1a1c2f786231e2e25da2a2c005137a23b4178889d2232251a26bc87721fa1efc3b187570cb60014052801709e2135c4de871923a1135e00286810b96097c19b86890d0e14242f7862309ae3c5c4c1445191c2231c0028681014e029400b88771196114438c86cb137a4a5408d445182ba0394350904086a3001405380a5002e49141a288770e32057c43f823704fd0c0e02c80550c86191424882b30226045477b41d38512074c18182ae82ef1b6c0bb8351091d113e0808f788837016402a8e6887470c4435c427d8ea6001208dc2910b5902a64bd80ef120d006e27a8ee88033002c00c81cc800b02a402a80a70236006c13e8059000a0a9c7c983a30a8a25e2054c0a900360154053827d0032002c0e68451014a016c8e0854924be0f3a054c055014e046c00d827d00b200141538f93074602a43698263089d006e1d180a70b2e029435d801b08363e3c358c05700aa4ef220dc2a70009006e05483a30322075420d85e500b6015400d800b1eae40749bb8f0108ce0f3c0e483988b2f106c2f2806308a23b0480e883888370e8c08d8005014e029402c80550506106c1538f9308a215144bc86b1033d151602b80550226046477644518746046c05480a500b201540ea81a5032225e220dc05900aa046c05382830746001405485cb0bd2177c2f582a71f26106c4d3826b089d106e08d8005054e018c054845104d624f44dc855508360a744df445180aa029c08d828300b23e4c1d1844f80ae015478c81151fb9106e00d800b098e131422843a3874612fc40443a3800a0b3c05489b70ffe0bbc3378823101221dc40984b7102213bc44b87ed101a172c88b411b8fe63ec425d80a903aa064405281a500aa046c781417788320e8a08dc1d5014a069405481910236045400282a71f1d05c6278872a823b12ec7d8411b889e21f47d880a9023606440bb411b8b2e196433087c70daa018c052805b00ae046c08e802f0eea3f240d291c10a8a14c47fa8ff7083605c23bac5970cb219843e386d5023604740178063014a015c3ba81a5238214c4801841902e11dd602b8fce8b2f221425f8fb0889f018c435844f097e2212227ce9700b2016c2d280630152168c2a889af089e24c440c84b7097645044ba81d50d0614240c885971146196c469444f8fce15e402c805b0b4a17bc0548427089e168c3ba8821096e12ec8a0897703aa1a0c28481910b2e228c32d88dc8eeb199c3df87c50efe1a7c3ba47e780c642dc43b91410cce24a4284851d0f8e075475487771e111dd602d80550afa476430c46178cb217342f88f168a1b17a480e44518732496a197d0850a7e0cbc062861708a102ee79a90c2800b001405d88671021109617793c08177001433480bb104505de25d81d4818313bc26b40bb817622f40ea40bb936202a400287ed0ff6196c87e87bf0eae05dc072929f0ffe0bbc06080ba82ef00148208877102502ee27886610f7e1f1c3ab87630eee21dc409866d08ea03bc88683670b963cdc4064005906a02a443388cf017605dc00289b1118d00163f3805700aa26cc02c8f05076a43f43e387c90eee1ce43ba8425097621dc0ea896d032213b42868fc51df614fc15680bf000a0cca3bad0fd0f8e1ddc25d887703aa4da44b64177815202ec4678f8901ca20d40bb84bb03aa13c43ba8fac8fd7) (ReplayFast.packedGroup 6 0xc14343912303c50d8e09d84eb274204746e18dcf1a2637346e08dc71b9211d432c85d30aa606e6886865909d60bbc6b3916f0f9e1efc07293931ef232aa09dd3a1023a04ec1e89123236e0f941b18651050e06e46e18d131b9a37046e38dc908ea13bc2e98553211230bc17884191ace1a042db86850eda142465587b509a91066954920700ad06e632886070b4e06e434343f9823a3eba1d1c2f106a34224617434d823a443209dc13b22f642246e18d131b9a37046178dc909de0bc46e385d527420474867433b85e20bbc60d413b82761a1c14bc5b90d01073e3038686835b0bc432c910c8277095434085df260504763358297027604740e781ad125a2c2a09dc4bd027506b60e781ad060f149c344427d89ee0f849ae92f509c904ee3358297039e0c1c09d8dfd0c024c6209dc3070cd60a5c702813b1bb2073c13e8df7109a13e4585427d8cd609f48e686f116150c1e0e78297060e0cec2b2811d09020a44328433b852e19ac702813b1bb2073c08e86731bfa45bc3e380190eee039419d85090a2e37bc8618b0b031e3d7a19dc297039e0c1c08e8481052207240d68c6e860f19ac70286730c6a19c433a90291bed0b5e6ee8f211bf50a5e0e78527039e45a40d68688845b13cc28b864b09c216ec7ef413b839e47c40e7813b023a0a5c116866b1bee19ac0e7847b09ea04ec24f83670c6a19c431e857d0f061f1433084b91c090a5e0e784f50e2204740e7847b21a613d409d849f052e0d542938152852f00141ca9015027a4d7a13ec6710c7a23ac8b7422d800a11ec27a849f21a63b5496f838f245e49240148651027a3e320dec0050d7904ee0e7811d23e200147ed813b09ea149c8c5815321a611ec1488a5d11de221c01486d9037a48920d6c11d0636073c14881ad090208b498c8105200e0bb2116c4810a4e4c6425986510c120d7a0d6c1cf263219ac70181ad1ae60bdc2f7822c80c7071c031422d8cd619c433a8bb104d610ea0e7c66d0cd6379413e8de70bb2073c1168ddf035a35ac33986350ce219d44ca86291ff6097c2208de905ae453c39c8509231a0cb213ec66d035a35ac0e7868504fa19b43358de5023a097c1338c330bbe082c36f8681060e17142b983f91efd09f6336811d039e1a1c17b8613045a377c0d68d6b0ce219d419687350d3e187c4da8fa31605073e33681ad1ad619ac6f2811d0bde181c2ff8de31bce073c18d827c839f073c336866b1bca04742de86ce839f1a24336866b1bca17fc6f386071bc617bc0d68d6b023a18d431e833b041630cc7e687a90f1a164c0e782970ca212bc162827c852f19b414b811c867719b43358de50bfe379c3038de30bde06b46b5811d05ce0a5e14b827c845b19b43358de5023a0c0c116852121250c0e18e82c38c161a1a116c66d045a12f46f4427d995e2eb4123c6710c7a09ac3b791dc845b0014336866b1bca24ac08e822d1bce4dd418f80b0845b0014336892b045a17bc3428687031a02c211bc5731efd08b631a866d035a35ac3388f1704d62eb20d6c005023a19ac336831124a206b411685170a4614846f286870c1602c2116c66d045a08dc6f4866b1bca377c0d68509023a0c4433986350ce21a1c9ba85ef1bce3c5c330825f0f8e0d0c3bb818f0a7108de0028ef1023908b629381ac83ab001477841d18bb226520d6cfa7023905de7aa8105110d0476337866b1a3a19b468b8ea50cde344a05dd119180d029e8d99380814b45ac29f4063800a205475182071ee5016e344868505ee17bc16c86450b650166973816280af19b488a405586764d52025c00501f242a2005c56d0bbe4bcc2e44005800a002c166800b097a018c005877b0a12075413e804b000a016c02b88c1097212cc116892508e60aa427880e509221d6c3aa87830e261a247d382f711ca015449b913910d501564d784271262441449c404b897e002a00bc66f0aa6194c8b7910d0f7e1dfc9c9848d21f1002e005888504fa218c7d8865b002e039425b80a510e1005e005811d001622147d883b50fe6005c00281d5096e21c4053833704fa218c87e87bf0eae196c3f180bb251a13c402d805900ae0154025914f114604640898edf1dce3b940bb8419048e4caa05dc65b014b199405240a783aa002c4428fb1002e1fcc25b8871000a016402b8f89031e0cec16188630cb6029a00cc6350c7e1f3a00bc0190976006425b8016815306841a24017801621c4054800b002e11d4052c87710e9005e0ea84f104fa029433087bf0eae001400b8345031e267c284822d2371029632d8862802f21dc13e866710c621d43df865b0cca1d8c0728827002e14243d088a30242063c05d4017800a21dc05280170d123e9c19c871901770574282886c8153002c44240199f62002e00589430016018c13e88c10cb602a405d81d51e0213fc34080190bbe17ac2f490fb12a63f5c49840bb80161c9c054c063001602a400c80ba8153002c03180a901773b0c49040a980c6002c2f589208033172c031800b04fa230432d805b00b21b4c054893d21fa09943e28f170f1e17bc00c85db21f64b247e389368153018c2f085d91262262c87d40a79146142411682a88017029c42e80a7001614144b440a78016029c3f685051019029e25b88770016029c28284bb03aa09f446190fd0f8e1ddc05484eb000a063c0aa85390a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3408e8df91ade30dc90a853a87ab08641d19119160e2c342f5868109d6446414685d307aa04745758a8f05f24bf21eac4750bd61a042758219051a0474392875d01960d221a6cd1b1a2e347c68085d309de047405d834d0a76301a1a6d11915ad032e46492a681774cf417980ba80af04ec0658057069a37421b8c6430afd0d3668a832f1bb637746ea85d3124e4e841288cad06e230c41ea82f7069a13b40938dd2869b37744938251195a196c1a643d5924e0944656832f07aa37642ee911716010f56144855503f641fc39084ed0bde07746e943718cb60f54197c2f1186208f688c8b0080af032c09d8057047a0cbc6f48e0709de25149d0825119720a241b88c3f089a38142ee9117161d142e14490ef0e4111368ab879687b70bc461f8371a2322c3a197d3a10276032c02b832f047a0dc46f3894104a232dc32d84ef08ea047488686610f7e1d5c1e9d3930af603ba1b8c5d306e224ac1288caf07a617744c58de487a724ac1288caf0cb604741e943d5823a17ac1e9c68109d64432197c13b0196015c11e82f1065e0e8e619911916050cbe09d832f04a2125c88c883a865f11d417893a1065e0d2432d83d3074630ea1e9c65b22322c2c1d1c55507450d265f9911915810cbe23a867b0bba445c560865b0cc21efc3b193930aa62c241828533262d08f669088e704a2321411e82fb9316347211ec5dd03fb445c56b4057819604ec9d08de11a3637ec6fc80570b96048e88b8b0680af060c2778475126624bc08e86fd0e4a1a7c3ae82fb1bee0d3431b865b1966222c3b6851d0a1217bc6f5870900ae422c30d81eb208211341ea83d3047a07f48e2803502450bee08e911119661db4303834d0cb237d20c1c2f1186e446458340cb8276032c68a8ddb1baa35a40c184eb160242746ec9129186207ec1ed42d98d4a32b20c1cdd5274234546ee82ef089d032e09d80cb030637846f48de50aaa2c0c88c87d51865060e09d80cb03060b6417d84ef051a4aec70242fb8276060c14693a101960b6417d855e85fb174c7bb428d867617ac14642fb8196060c16c84ef023a0bbc17d8e030b9e225a17dc1832742032c17d82d8844b08941b787ba85f70bbc1b842d989de37e46b78df705170bbc08e85cd112e37ea0c1c13b2742047468d8d171a3e348468084ef030617ac60382f30691060e08e8182819704ec2ee80cb222e2c0a065d3a10276032c14582d90ba635d42e98e070bae30f433c84750bba0bec65b82fd1bfe181c2ee856d1c0e0a3c328910714861bbc6f888b3095a463217ec5d3127624fc33c84ef0cb245bc3e387c90eee1ce48838df1148622cc0c88fad05fa142c19742fb823a152432d8dff0cc2181c8f587bf03ea3cb216cc4ef08ea4e8409d80cb0516177408e828d0dfa19f43c1872305f61574700856d060a181c2e183d103ea015c284868d05ee0b64322857e8abf0dc46ba455d89de151608e8896889f04748704371823a0d2627790e085f7047427785dd0516164c146c2ef222e2baa145c5dd023a345c68f8d2109de060e8708d01222e4cf2065cde11bf635bc0658df50bba0c141e884ef08ea4c5c284906709a9032e6f08d1b05de37e46fd84ef08ea24cc49785a9023a19640c187cf0cc244343df85d50eae1d8c06580ef0bee00d439f928b09a9060e6fd86591a360bbc6f084ef126624bc2d4811d0bde0d342ea80cb8cb20bbc27784750f9e19843df87c50e3a1d5c3c780ef006a060c322855f0aba0dc49d387410196480416d82df05f607fa0c1c7b30b220a341458349252104ee0c190390276370c6898dc11b8e359c2a2844f1b95165e7ae87868a8b00146898d6705de370c27789230bfe17649ba868505ee063411b8255037e15146e292a10f3628dc3168191088202922c9c6fb0f023d622a2c005268e486c7f841bf84aa06fc1b192dc884f03948b242379e8208dc3c2418382764e846e18dcf1a2637046e38475084e359c2cb85450c02060c3b68dcb1956196c2aa85928a8b165c23a8dc71b9e37242a986590a8a164c6e5459792460a241288caa8b27047434d877d220915166e78dc90cb2371c2a98475270632ac9c991ae884f00146e184ef1b8e344c4918dcf05de109c46a86a3031a060c6e585cf069a196c6558321254202c20c1c6a30c0215b42a28182884f373c17784ef1b8e372432c84271b96173c1a64427924617fc2ec81d1084e18a22a4c6590aa60a247f14545a2460d8c0f14539800a17642ff862903a225bc34287d326e9109e002931288370d8c328413b8276370c6e58dc11b8e13bc95d84271a26106c33444d7800a23ca228cfad146d113e17784ef257510ee21d861a884f04ec32093a11b86373c6898dcb1b82109c6e3443b84d62ea2213c11d09de11d444b855512460bbc6b382511956196c1d1d393122909460028250824b463416d4123824604948c941b9a1fa32ca0a2c0050d0a4e3434485ef04ba3fb447d400ba62e181c18281cf22f6002c2ef89d0827704ec9d08dc31a2637346e08dc709de109a09dc13b0dde1f0c8918144827704ec23993a1023a370c6e78d131b9a37046e38dc90cb213bc2e98553037204741d1910c86c7498c21a909282770d8c09d84eb2742344c6e68dc7084f2ea4334933b0836174c08e826b223a0be41648caa88370bbc99d4363827619fc1b1856d0c0e) (ReplayFast.packedGroup 6 0xbec0928e0485f7145c27b83e1045a13949ae8f710d1104962aa81fb0a15005e02b8527024a005c6ed813b030602ec02b811d111632dc32d82fb1be213c41a4910d09ee1ba21a4cdf109e219e41788661187a0dc458642fb92820a2e27b8418824b015c29380bb002e35d41778ddb00ae04ec27b8183274204741458df109e20bec31d84811d4a1a542708e0302420f442e787930e0617bc8e1812485f7005c6ed93a100ae02ec0c1813b051637c42788d7505de047488685cf1d4a380a145c0051aea0bbc4a0828b05f632da145c6c105de43f43df871d278243c409081f509c64e442398e03029715549c940178276060c05d80572742052c14585271116174c1a48017195a196c33087bf0e3a1e544c88ea51862376402dc1fb00b5005e2e9842709e232c432d80170cc237b43df93171bde15547eb848d27250d2617883490cb626445f9434985e219841a487be86e317ac1b843498f2a13dc4c883491d4a30ec2aa939308e613841e893190bde130a145c0570a4e052c02b813b01760a2c0c14371811a1efc3ed877f06e10a2e14583d91ad2374c34482f7116628e21ecc28b0ba613dc1ec86590d0a1a242f782f7084e13c46f693170902253c6f744278ba615121ecc5d3023a443433084f10f8a35b434f86850bde4bc41358bae8297015c09d84f70a2e20a420c814a85f73f7c34482f704ba0c8c47e92ff19ed052e02b80bb0276060c2e9814b000a0a2c414851709ee196432d8fdf0d1217bc17b825d05f60c8c47e83d9271a181c47d897d16150f660028b09048a23ea17dc51727022b04240851882970a2c28b85d30cc21f1434f814b0d0a1a249c085ef02fe4e7430c414b800a19843e2869f1052145c2e98fdf0d120bdc12e832311fa33dc0c7814b028a216c575414b800a20a47ef85170d12097419188fd19ee19843df877f0ba6052c1b38fd721f22c246fe860911f5052e27b91510c220f64597840b0296000a145c991067504ee6e7813b0516060c05d80571b9a4bac2e9842705f6108a213c2f1185e248c57f825109f21a0465585df0cb6372c33087bf0f2a4c6479785ef25c104ee09d8dcc88470474886865b195504ee02b828b0306373c2e98517111613cc4148cab02762bfa145c28b1b8104ee87e87c50d3e04ea145c1830516359c6e680bb05de373c9d092eb089d0a2e6e68057030602ec0dc8dcf1052145c57f828b19563f7c2408097130a4812145c5d30cb619843e2869f028a005c6e441b985de359a0c1c0bb00ae4e846ea8dc709ee0a2c2118deb09e21ba46fd811d03061bec3e0893504a206e2211c4f7126a145c20cc88b02ee0cc6002938d260d0a2e6b780571b8e375405d83311bd637e4278828b1d4a37da198c0051ade015c6e38df9126a02ec28b8991186e099c7528df703f64d5c65981fd9fbe1a2412e8323048a02c209dc14502ed02ee02b81fd1a36015c68f80bb11ce3454689813b1a3213c48b189910bba301c68e83310f2d04ee00284f70a2e1bb43448319260e23f48db85150fbe000a05dcd1b1a3e04ec02b93a11a02344c25e80bb0ba6047468a8d1909e22644603834da5520cc62f793188277015c09d81fd9a26178c8b1413b9a42346c02b813b1a2607f464282fb8a4e222a0fecea505f504ee6808d1b1a3e174c6908d1500ae4e8408e8d13027632140fe8d1909e20cc499e90e0866334642788d010ba6047450e937d0cce43843df87c705e63bcc3bb8c0706570d9c825853e83fb001447385171fbe1a244c885ef04ba0bdc1918c070ad623f40c78cf68277174c68a811d0cb619843df87c50f921a7c39c813b1a3213c48868ef31f664cf41b38c071d92110419587368277145c4c88c0721e61ad456b81238882392a02bc123207204ec02b81fd0de22c020fec419024604ec02b85e327422b5c722833116062c1c57581fd16110cc60029331243107f623a8553023a2a3c56082890cba1c3c984412388320cc42df93a10276015c091834d03fa2c3c5839337023a2aa441d85d704a21bec3948ac0869b015c091823d800a456495090088247015c09d823d0662048c20c85bf27422c1c1a685d71551106609d86f100ad048e198823d00ae048c09d43d5842a4c2c12a86868247048c89a84eb0a724e842f19117069a173c585434d8bc6445c587828d0bc6445c57585e3222e047437d87250f821ddc8b7834d08822c1458492870a6d0d3608e867d0e72178c88b8b090c02266435141238bc6048a198c05726ee04ea11ec13b00ae07f62f181fc81971774525405780ae40e402b80cb1bb637542e9813b1a2a0cbc6e893a1047a30c419884ed097a374a198c3311ad1032e02b813b2742032c1a64331823a14ea182c5dd0609032e1ea80cb1bc2379c6b58c3304ce2c0c88b85dd1bca08962cb910481970a342778533019635d461e85d7044a32dc4d48e030bba445c5864225859213bc23a811d084e256a065c0cb09de11d4112828d023a174c38191c305122aa457592a90832113487885ef07a22c2c0fa85dd0b890896065828909de0a3488b85dd044a306c2268d72844b13bc08e82f91f5e4aec61d40cb823a13bc14685d30e4a1d7423a80cb09de0a342e9811d0e161cc437e86dd08ea325c1a488bf15824aa41338419222e17bc21185dd0d0e1a1465a82f70a1207ec52b85f506620894384453389de)) (q (ReplayFast.packedGroup 6 0xd642618f4f082a26722afc0170aea01542af433b867634041798c068abf03f4281855f093e1a340be84b3216a267420a857b8092457a0bec10502f9157e07e855e80ab005c2ba85910a0603f42bd8321051e459492182b725d206cc24f865109860d6402484b300460e542f58f63011a4ca402a939f070d164600b850301fa15ec185413b813e02ac056818502fe04ec2858403217915ee0c292568aeb12d400b455f8c9e252202bd15501fa140c88c81c703824b1c0024017802e015c0ea855e89c34a84270455f8abe13222b5c30304fd157e00b8e4900ad0e8695083a08abb4a84058454996121bcc554405780ae005c950834d04e23aac0584005800a3efa29dc0051f0114de0028f728a67001482e452b800a22b228cc0050e5d1456002939881af001406b450b800a23ea1ffc00507fd13a60028a5c89cb00149c344e3800a45fa270c0052011022e002808a898700147bd44b1800a3ff224ac00524d910be002842e891b00144544489800a3e5a22ac0051dc111460029306887b001421e444f800a42aa226c00523a509d600282748877001497c4427800a1de2175c00505d5108e002927e883700148d34419800a493a187c005061d0fe60028e6c8537001414d43db800a23f214cc00505310f6600284548747001424a4377800a0dda1d0c0051f750dc6002879a81db00140764279800a09e21a8c00522350cbe002911e81630014058431d800a440a014c00500510c1e00290f685b7001487f41258f16477202bc057024a2c0400b8fa31b81049602b812516010aee148831b1e79049602b8dd509fe005c0928dc080af0aec57582bb00ae005c7d18d6685770c1c586830700ae069c1a8831d0ba60b6c00b93a1023a4ea419782bb18722aa2197c9cd0ba608644c88a8f074609ac197837120810cbe3ad875f0d3e1ce4197437180d60a44819874b04563f3c06c82ec86a30c1c57f434d85220c7e18f92d50d110c765838307802e015c7d18dcd002e015c7d1830705b24bac9d0811d063a4b0c6e243498ae64aca18ecfa3063a37146e58a371752064413588030e621e9c197d1df06650c7600281c704e20a442ef820b1d9615d409a81bd0836171a183c0171f46371a053c1251b99015e25e84c900ae2bac05384fd002e049c18f831d05ee147402b832f161e005c219800509fa20ec1838ac0865f44a415d40a795fe015e02b85051b9e015c2828dc71ace005c9d08dcd0a0a13ac22782f3185e0cbc148820b1d9648940a882fa80af005c93b8057014e13bc2788dde814f015c00b8fa31b8e359c6e793a11b9a113c053832fa3f2372a053c2f306a1015e002801724ee1474093843305ee0c7418f80570cf613bc053892b1ad637a4657830791fa47842a74057802e0c1c0928307002e147421993a11bf635bc659865b00ad0c1e00b851d086649dc1838dcf1ace0b6421182f3195630bc87e86810f7e177c4018dca860f005c28e84331bf63784659865b0cca039417dc2cf253d0b662e98dcc85774ce45754125a25242741df40a789de370a02bc11d222e44a425885cb24ea30da00bc0a7002e015c295812509ee1204293916926321a2446a82d909d23e2c1ad83b31b6a12cc01282bb0ea104960538017024a015a16cc18500da12249dd41b98a2e138c46284e4814f005c02b80a70de2149c0dc40a7802e015c37884f90902149c98c8f2f0d12235405389850742221a092c52702490a3627c8f3a85170d6c274418385de2baa092c8d5043d02ee0028689064639b202dc481024e14641004017802e40e402d8125002e02ec580909d1bb2446461881fb1ad2376c133832f0cd20b2416c405b802e19a400b82cd00b62c340c1805b05b6049405d828d00ae4e8408e828b1ade174c33e86fd0e1a1e0c4c88c1b172a174c78d92bb0afe07d46b9855126b90a2e0c1805b05b6049405d828d00ae4e8408e828b242a0d3402d828b15510b6e2788b048517015c4c8812480b7060c09293a12232016c6fc8d751be230f42eb8a4309e20474523405b824a44640c180bb051a4e8408e921500b635b4278867d0e1a446460d828d222e17745ca8d7303f63c6a02dd3a100ae02ec092818300b6446490a9119051613c475293191bde17bc9688bae85170a2c17b8306851704747d78c3509e22d741c6405ba2324854146811d1bd630dc278870323861e242938ea500b637da0fec1fb0e41049602b8527024a015c57f81b989021a2418c888b0d0a337427c840d0d0204442db835b0965060e25e80168007000c27241259b9a005c09284bd25d504ee00280ad234a23ea092cdc11ace02ec6e38057024a145c28493a1023a174c0dc870b0ee611446e241259ace02ec6e386850bde4e840dc811d0ba61c2c3d3843a802f02ec02b93a1030604ec00b81250a4e37740fe8df309e20f6c27b912905f630fa0fec945051504967038d77024a149c2e98ddd1be607f416d8c3e85f713dc2408ea509c238141e881fb0b690b6e08e84f107f20bbc2e982f70d1a17bc95441fd9bba13c40fe8cb905de0474381878923861bec3ac84f709023a9434a84e11c0a04841e885550b6217bc34682f705b6191c247849106ce03941908b0f000a02347b18ec903263b740b041fd85de047438191c309ee4f040908694824b174c58780050a2e25140fe8d7705de32e417c9119187e) (ReplayFast.packedGroup 6 0x24a16dc02706ba0b6a418d0d1249520b65688b5115722bec8c08ae6904f167c1d5829a8317062c32845618ac6158494848238a4e3e6c7aa427384e60d0a198c5cd177d0c7622d843b0662148c980831c90430eb47cd923290332cac2788b408e3f049c38f81dc8dcb193c47b86e4902b0bbc3fd48138cb6196467748118bca1b320c0d24503020682352c6a505e60bbc609480d8cde19ac5c7473da3aa3832397c72f199d1ac639e86b09013368c2788d8c8fff14a429393808ff7443432d865919850dde3268293052a0a7e1bb829e8ad715ac71147f3956a0bc457147ed85c206147a882a88fcf03f442282a9070a0dd414d47e18fc232fa3f1cce909e2334a3f0c4f1197510362948481081a483a3e9c04b05360aa23ddd1730b491ed63da82f305de2fba3dacc8305e22fc23d0c7a117fa173c5ff47a18ba2175c678479b85221a641734797a74a258c6d7479383f62d6a3bec2a900464d3a3bdd29905b51d063a09345178d1de671a8cc31892360439b8d2a8eeb2f945bc8b69171a1cdc5d0472b89e61caa3b9c1c900091dc67488cf318e6355c39b8db08edf0bc4888475f8ebe0bbc1798c168ebf30ac1788d0e8ebb179c8b1475b98020bc46494755890a0d423a9c14d1d1236a46758c6d0e6e35423a8c66f0cd635823a3c5d11f651d062788a968e7f0bc4543473d85de0bcc608473783f6210202dd27700b51cbe2778cda8e57192c28b929d1fbd00de0d2803702c51ca65d991e709de317a393c37b1d9d001e4cd80070c120f92392c0d502011c86020804502c51c3e15b868884b70c0c12d868689b7136c071425b84b60b12386c3211ce91c261c48ece8ddb175462446e99502174450346df9c2613c471446dd81a6452236dcbdd09e22f3236cd0f516d91b4e057846c8da31aac9b546cda32e08ea365c3510ad2106222cc45901611af68ad80d48b730c8c2dc46b1984a0bc468546a5984e0bc468646a1a2b6382234dc02700260732347c479096514a62408528860f0c1c328467389e22ee222ec45d016119c615c84c28b2f03fc2cb463d89de13c469f463b8c423e92311c64b0b3a12ca2fbc67f0c5506fe33781be8b2f03dc014457589de2cc22b5c4f11c1915267a783fe8a8b4c9459d447f81ae19421e9c48309d10c1606981008577178c9d941fd88ea0f4a0dfc2f12049054e21984a9057500fe2ff85d9007e4dd2021c2f903f9005e2ff93750d0a06341928255046d00162ba8005002e47f40218afe8117064489840438a0603f479d91350d0205342f1830508f2127c86685b1008500fe0df8236800b005c25c808b007e13ac0a980050d022bfc2ee8b0f13162c2a045c08b000a20ec1288ac0807f00fc0028b0c88fb154c32e890d21764772181d2590d0d00fe01f8005161e1514002815310762c3c04582511582196c33087bf0efe1e541818311023607d423e86870bde181c5908b0a88fb07d4584925d1616082c2a44303800a005c56b9337275a2bfa01fc0170b963b0c01f42d988f213a2045c017097200145878153161a174c0458597002d054e0028b068117005c25c8575000a022c5758005160e005c32a811d161e2c3458289cd0cce174c87088b309da1efc57f82f716061e54752852702a62c2c34683d10aaa468210fc49f08fe11f40e381c10051060e293821e81174cf40c18d00810b181c3464057a1723d94860808521610156056819e807f0b646e34005800a015c1889251002e00fc7d1819d011500fe0028057002e140c34080550bda00fc74f831124a2065c7d3830302bb14b4058403f807e15ac4de403f807e406c3684055802e015402bc0170972001400b805701fa05722e4c315265a10ea2afc5230abd171694187190b73148c344415d8a061a042ee87b702ba4c3420383f702c2058c797819725ce3e0c328915b0a1e16d6058843b2601143e296938a82bb140c340815d08f611fc02c840720c5016602c816082bb140c0ce82d502ba101c201849f0a1e1f7a02bc0170a061a0402b85ed01fa140c3408479261a45b402185b10b673cbc2db93188b634a0c98a871880af005c28186810bbe015c182c0fd0a063cbc98c84371359015e00b80fd0a060c140b0816302f63e0c02b4305802e140c0ed40a78c1202c2002c305000901561488056800b015400b80051bf2140c0534005802e015400292150b6235bc2cb8d768b63005c02a80050aea05342d885b5029a485400b811d0b6619542cb8a451be630fc6f4819105e613b461c45b587c21d1a2d9cdfb147a30dc6f582f304ce064484286590cb637d4659856d23ed16c690a80171b8e373c2cbc291053a1544468408b81fa1b3c08481b101150bae07e929e800b015400b91550a060a4407e81c719b2070418d82eb06b200122c0c3212601015602a83058972005a02ac01722aa0152041c4410105037e1f0830480ab005c07e80550aea140c06f850f19bd037e00b80550aea165c2d880fd0a06127c1b3811d01be149c32885510b021e0c3e286671c0e37cc89d8de88b6301542ba8dfb1ade199c3e387771bd6142451e852703223c246f045978b2e34841778d768b2f165c33c801701fa140c24f83670cce1efc3bf858281bf337c0c380de8b2f346c1778d6e8b2707ec9ab4591a7024b94344455f8c221a3202ac01701fa140c02a855f051e1a3423c849f0366))) (q (q (ReplayFast.packedGroup 6 0xdde32f82cf0fce196c0aa86610f8a1e3c4c58db11b1a4b246d68d7f1b4602342f587db08ea208c6cc41558cc21efc3bf9105173d03ee0aa80fb06ee1d1c33587930cb619840e488370f8a1e3c28885ab156920de3358793150d1d1e07d81a706ee197c1678155039219ac41b87470f2627123a3c19120790dde1bb865f059e03ec5758a8d13960da603083688b57156c87791dc87070714148929f0b56480a1bbc15501f607241bb84bb0cbe0b3c0d3903d070619ac41b8191139e27142788746906f19ac558879385e61744888877989d621321c1d3430cbe0b3c1c18749043a2cf21bbc4bb02aa197c16780fb0392196c25b866b15e620dc5538aef06ee174448b8ad5055245242d5c1cb06090fa61be829a86d301ac79240fb82aa178432f80fb109a40741b440fb82aa178480e865f059e05542d585e1039242b495181c520fa20ec3a4905f01f60fa410e87788b571c9c03e841a87d3178485681730fce178433586f1109a180c33984f922220fa42d5417385de0bcc5ac40fb82e6075c3c98b8081eb03ec07a848c9067278439b89dc8d77141442641558cbe0b3c4c5815510661aec4278af515c21cdc559484f8cb619843e48739253e4ddc02284fb0d9e0bdc6bf8ab324962eea419c15513161aec89a84fd162d1aee4c581550cbe0b3c0d38647921e40f2249d175036e1b3a0aac65f131619ac167893502aa124424993771a521cdc6234493810e196c33087bf0eae0a4494f90ad26ee452407285cb02721cf47d98c5520823182248c65b0cc21f2439c87bf0e3a0534427892b125a30445c590eb1a95055607591191316197c49a93ab02aa071c0e082cf0c8e0aa43278295226a13ac27c849114c6124c03c86ba8927193432787d30cb619843df87570cbe13241d4836506ce019c07784931e4a350453381191cd51aee03b809f014240d435d815a8c8f196c33081550f7e1d5c072913509d613e424890411a82399c49c8a66892319ac8f48d3705de44420aac5e50cbe0b3c0e3929f203a07040798155055e118c26442af9d92108c1e64155838e197c167827103821f4c94f80f301ca179480e82910cb619843e387770f7a1c4c3e2878f0f7e1d5c469848309d249dc3a48155208212447338a6717a639bc32186471f5a075c8ee8833055d05562f2901d253e296c5e48e4d1cae06440eb902702aa44d249ac98b1269021e07e8087108924ee2809134926f2b0c4c888c2920f327c64d8ca30cb2245a2d5c5ab217d220e32d86610f921ce40a688fd126e24ec483888305f2175450288b318d524ee5408d611d1224e60c88e6a926f297c62c8e611ae23942441c8fd0cb6241c33782f9122e220c1964907982a288c6b88d4e919313f423281270a3a4f0c3b546bd8d7a0402195c32b1aa91d4e2e885cd185501560ee871f086201543b5408b829a19ac32d87531192245c2e886e90116305a292c7950cd6196c0a68525120e24dc2e689171846369484b8d08926f19ac61587530ba2245a483cc1f1b26363c84b8d048a4b196c32986790ebe241c352855b0be217e4292861b07a2086c7978c05184211d49c949358de235fa499c84f221924c617782f3181124be60e82f11a05218e0728862925b1cdc17c88b318d124ae5019181144124a6297815c924f46fc1dc8f24921b0bbc55e48338bde0bdc41948ad921a2afa444cafb03222d021afc59906bd20d632788ac905320a441a45c986221722031c88900c5249632c90048a2b455428a47e7a2aa1f9a27bc5d321f10e7e27b839e92430a3c99947278ad21c9a03ac65300e9247627890de88ab0c3c22a47db89e21f6a0f5c66b03d51e4632e8790869f194c988405380a60d3a05ec0bd22f124662eb90e6922f13c488646bf8b9e1afa48accfb0ba617346784913a692173c487caf513a6064459d490d959206444e3490b956e0bc4572490985e60bbc4fb4907920e307c1788d04920f0bcc1778c0a9203272c17789c886570bbc33d86791a9e23ac5118ef303220cac69648fd85e60bbc60a48fb95f20bcc55b48f385de35fa476cd8305de34b2475cd3905de3642473c8e715d923a61778ae491cf0bbc56c4019912e006472348e5a1b643941dc8f468f47193c15187a291c34d2c8dd889690eb21d444b439986b2011c1cc48dda696225a306c1c7258d135e30684d691a7383458b927723a9233e9b18844919733ac2788cd49193364c66a8e6118b61cdc69d430787fe0c1a463d055090213a2462c2a723ea160a1d1c2710745230e56284ef158d230632787a38f4622b245fc7c90e721f1434f88bd84ce2fe47e648b7999e13c46724885a3962212456c2930b2e0e2c14d48a98e5222a48e581fb0c7922a644281fb114734cc2768d34913b332c2788a6a910f24147264885a4263942411c4f91045220e1338c6a90fb1b3c35c868905cb0b943434823875a12044114877a7861a2243ac66f0cd62b9239fc73f151521c6343852d087521b60ce84ff05aa034c0af40d58cfe194406a930490d72b841788ab2907f20fc5704855859e0aa40e0885490cf280c1788a2090c7396c82092771ce521769c987be90b305343af485589ca11fa427c14d0d61210e57382f1157120fe1778af48ce719cc5da483ba6de4a4c8d6483989de387a28ac0fd0a2a4c32289c513081920d628b938d0d0a183c285435d8466) (ReplayFast.packedGroup 6 0x197c167837701f605141428347273630020a2c1450ba21e8435d8bf4828b19ac0a2866b010e0c0417991f9112e22dc9bb8cc086031bc45fa40fb8cd62d5c17985d1112e03ec275884d16ae1744180437780c6022c32f82cf16e22fc41bb8ca7050a12421bbcbf10ba219ac8fc8ca1028b178485687b50ef2225a07dc6670f921ce43e2869f16fa22f45ab40638392018c0458145122a03ea180ca6116ed05160458063060219ac0a28937112e173c56543018cf203ea0a2c063011603ec2e7893b198103ee5308aca80c7072407d808b028a24540318a61203a17ac660417d8fce071c1d1800480c7197c167817d00c5051632f82cf0bca40749d580630b9e1bc466040638cce1f1c3bb87bf0eae19ac53088b7199e339444b8fad05de14246478063253e185466d40fb811647e40e48ca0811703ec0458145074e272c4ec85cd0cb619843e487390f8a1a7c7ff89c3138a186c85d924a828b022c07d865f059e051418083a7050a3ffc84a436590f64e6c1e087ba8603051404580fb074e197c1678285151a124455341458116051407d865b0cc21efc38e865f059e0e9c180838310590c061b28301011603ec1d381450cb619843e286f709820ddc5868ab900c2098c0f9437786122f021b2c08b01f6222432f82cf034e40f219ac56511a10c0604580fb15f509b620a84b28117051432d86610f8a1a7c04583650b9a09b40e4830104d64ac430d85ef03ba196c33087c90e720534484931d065a0cd417c8535143d0c0632d86610f921ce43e2869f0fea20cc3f889dd029a0bcc35a82671f9a43cc298832d018617d42f983010dcd09b61b2808b01f6197c16789e304da0a1424889f884db05142f4901d0116201440089e306ca17340a2865b0cc21f1c3bb87c50d3e197c1678a2d06ee187c30c826104da17cc1bd815514550dee27892bd229e05b48c843778882112451490c5144d0d96045814501f6197c1678a3313e207241428a07068f098c84a408b8cb619843e2869f01160d1c1b285cd081e0dec1a383650116051432d86610f8a1a7c1bb85cd0ec90dde133830916bd0d961a3808b06ee051407d865b0cc21f2439c87bf0eae1c7432f82cf074e0f34211837d1062159427f8c5b116a30f420d832f00c2009400983b1224a144c78f8c6509d21994077829101ca0d9c1db805906ca0fcc8604423850a425413188b518f2106c10e802703cd0f363358bcd16da1b648c08fb3172213bc148881b17ad0e9e0e48144868f022c1bb814501f6196c33087c50d3e1e3c3df865f059e0dec3a983cd08464b2425d850d068e09943b243478cd6197c1678653111a307c44788911836106c2228061004a004c1a383b1224a144c78f8c2107a60e9c23a8665050e1d0c07480e70f66158c348450d850a309c248c2652129108e0a2837701160dec32d866101f60f343e2869f0f1e197c167886917322d6c20d8025002612ec892842307a60ec4148851317022e6c17884ef2639108e5ca8ba11e4a156c2f891710b190f3632f82cf174a246c20d8013097635d41d1d12526d90dee045850d0289022e1bb814501f6197c16783a303920a14045939b06ee0e8c0a281c9029a022c32d865f059e05cc98e84eb0ce64b6420d837b099215a41be83a90eea4b8c1e885f8811703ec42c808a87470ddc0a280fb0cb619843e2869f0f7e197c0e4852509920df60e2883a86ef051432f82cf02ab21148aa837d0835051607d8155028a262c32d86610f8a1a7c57a8b490b9a103c54c414586ee262c0a281550cb619843e2869f0746173421183cd09224c742078bc9171613bc39b8bd313222d9a248d1190d61108e1d18377131605140aa865b0cc21efc38e83cd08464c74694873d084a04844ff4423931605141778d28879b197c167929f01ca05141d185cd06ee262c0aa865b0cc21f1434f87bf0eae0f34207c26b0ec90f365e4904100b62f4a1d1c3771316055407d865b0cc21efc3ab865f1cb638c41d191090ee10e8e167929f01ca41044328e72870317d42f986e686ef12d40aa414582aa03ec32d86610f8a1e3c4c58db1173e17349648dad0cb619843e2869f122214740a241558cbe0b3c0aa81a71316191a1aac1a7268640f20aac0fb0cb619843de87130f8a1e3c3df877f0cd6197c167815506ee29e41e6853f131629ec2488a6d14b6108c95892c9122e1124282808d0bd6110453b82ef000a1f6c2078ec9144211cc1aa838125a60e8a29fd10513d50f368aa80fd108a021c0e3929f05524414510915f0b3e27ac9848a7686ef197c0be84c902aa196c33087bf0efe0f3432f80fb02fa0ddc0aa865b0cc20b3c4c584230a0a4b6429f85cd256211047648373070207043e9453f8bd602343e387771cb63a043ed81911f5a11d473585091ce6018c6ab44238cbe196c33087c90e721f143c7866b059e1894211826b25924c6c32f89571c5a34a414881c710a9108e32d86610f7e1d5c36f889705de355c431929e82fb0b3c28180fd0fce01ac0be8f251fce04547cf437782aa196c33087bf0efe0ddc1e6d10509210dde32d86610f8e1ddc3318bd9179206442788e6b0a7e2eec5c584410a0a02340e392d31d920f340e0842282ab196c33087bf0efe05548828a2e82ab197c167865b02aa0ddc1b4c36900090dde32f82cf0cb603ec33587e706ee2f844c588091265)) (q (ReplayFast.packedGroup 6 0x43a2026c3bb213e41a47d58f6d1ff2432c12081ed009912468608f25077a42c21e6ceeb079a2074791408b893a0de40454487814611ba222c0af227e20ba211cf2521820eec85c44158c9a15bc2b884118b2e0aa2207c26504490fce0fd8c5c87bb13bc59c43cda0e60edc78e43c198a2187a1dfc55b0be21e421c1c655112506061c18180874f0aa4022912c874716741604383897e2d4a1c0c68303c5060657c8b5303022d421bbd13f08dd060625c8b29161612f40c08b3f06ee2d1a0c0c4bd059a060432b832b03920e042ea8ab68703242c59f8a9d156e2b94224866f24e10df632b86fd0f060db42be86431e190dde3d79207131902ee28e80ba837320e470940038b7213cc1bb85171fbe000c21b83b303720094036437b952a13bc549437786361b821b4c57516490d9693b87fe868f2fdc2788bfa8667243455f432b965213c459f43019c2213c471342ff80ee214a0fec75703f90ab62f283ea849711d442e42318b0e19420bec887120a13bc733416b89de2bc209cc2ed1eb6024208fc72706a1022e41a82a880c7018c0458b7b194a285c33387c90e72047c5ff91f303220664674411f80c6022c567806301164464662408b80c6197c167865b0cc21f2439c808b146227bc08f8a0504c6492c17b82f91446124c3cd86cf0d72092c08288cc823f018c0458a310cbe0b3c4eb865b0cc21f2439c811f14460bbc17c8841065a07d412f838714a1047e40f865b0cc21efc3ab82eb14be4a7c0e381c101ca1f4c8208a6914a213e409c848707ba139a045c65b0cc21f2439c80630116047c47d816b02fa0be457280630cb619843e487390116047c47d816b02fa0bdc32f82cf09261ae40828f9482fb0cb454e8263156d047e045865b0cc21f2439c806302d6047c54e817d0462232458d423180c64d247358ae482fb23a457282f9065a09ac5a8411f8116196c031865f059e4a7c072811f16522c6c33289911669047e32f82cf00c6022c0b5929f01ca0724249811f02fa13041b4417da2122efa08fc65b0cc21f2439c87c70daa4d240d3835526e2047c81381ed055a0cca0b5c08b00c62be20a2c8c10551030e2f28f7c8117196c33087c90e72018c061808b028a05f447e823105fe05ac19582f9061234b217fc65b0cc21f2439c82ff23e6492c0c882f91a9d0bfe60a893918d508c647e865b0cc21f2439c8b8f06020be40b588b317b505f632f82cf011603ec0a280c30cb619843e4873900c605341488493253e45240b580e5020a04e4142817d05e608c4195826319c108c65e5866517a905f662c866518c5051604580c30cb619843e4873900c6197c16780fb028a05f4118888305fe0c04868832ba4964b34196430196d62fa45c7826725dd0bfe1df8291253e452407281390cca39c2118c0630cb619843df87c90e72030c04586f1028a1c1c8cc823117be31c4131924b05ee0be44b88d5484630efc5df8c4b1a5a0be4925417d9cb22f2c62c83bf24960be469c414591fa0bcc1df8c708117072403180c30cb60d1c180808b02fa17ac118814505fe0cac13585d3210a06441b2432b80c60d1c0618301011605f42f58231220e02342f58e89123a26ec23a8e7885ff2f7c2e98be8828b02342f5865b028a0cac17f8365a20e39fa17fc65b011a17ac0a291070cb619843e487390f7e1dfc4cb8e89132609ac9589085065a3c5c220841d05fe3b2436283670e5a43e42fd432b8bd6441c5ed42318cb62f2c730826b210a06448838e5082fb196c33087c90e722efc71d826b210a0cb40c882f705f2389c69684ff0d0208c4367408b868e018c32d86610f7e1dfc32f82cf22aa022c320817c86030d1c03180c30cb619843df877f0cbe0b3c33c82ef02fa0d94282808d06022f7c74883771aa90c0632f82cf00c60dec04685eb0a0a0bbc33d86790f8e1ddc3df877f1de622041b38005225610441958291253e070402583010afd0dee04685050cf22f2c4758e6106ef071c96992b10382110415743658cbe0b3c031865b0cc21efc3bf867902fa38bc33d867900c6196c33087bf0efe197c167836511da4a7c072857f0c861f3a1b2c0631c2105f60be88cf17bd0d1e03180c30cbe0b3c07583470de2389c0c888b31cd60bdc69686b9253e054489a434781d64eac06182ef0cf2018c32d86610f8e1ddc3df877f0cbe0b3c195827105224a7c0e080e500960c042bf8e590cca49dc73843018aa24aca061c063018630a48cd82850cbe0b3c0318ba3092236ea0b5c5e1203903ee0aa80868187018c32f82cf018603ec0e48dbb0cb619843df877f1b5e174c4678d911b0617ac0468145203a369a0a2c9170c7e247207dc06301f607246d740fb8cf619e4031865b0cc21efc3bf865f059e233c6c88ef31102360c1b38d730bd602348958da70afe190c48e40c380c6466a045c0fd11823362031c08b00c6271c04580631416277c33387c90e7205144fa924b23e605ac2e8866b05e6225c3e2869f0ffa1fe407d8a1925623f3406185350701051604580631416277c32f82cf028a28644e386670f8a1a7c13585cd0c3617bc30b8a15256247e450985e9203a0d945088449141905160458063138e03ee045806323f2284c35d8a0e80c7051433387c90e72022c07d8a8900c647cc92590d11159018e045806301f62a8a0a2c0fb01162afa07dc0630116) (q (ReplayFast.packedGroup 6 0x2342032c3fd108d00ae02982cd00560c249cb84c88057014c166802b00a344242f59078805700ac19b861700a600ac19b82cd00a2450c032405188ca0142032c12708dd014e0298065009f1434027405f893a236a029c06503920194015850d0542072c0e2805300de4d3404d8585025604fc4ce805e80df00ac19b80650bfa071491d86cf02ca143415081cb054e01bc3408585012901be33f858b0c96123426d84b280cb00ac032839109321a0411a876080cb00ac19b86170056019413d82351f4a11c2032c02b0a1a1384032405f8c52450a027c2a10b0e0252016c51f0a3609e2015c02b054e0b3405a805f06720b1c016804d8f5a4c043a4402d859a02e402f833900560a9c150850d058e049c19c8525227e0ddc83184c900920de476185010bd6177420383f700461a6492a924d05b223c403781a9229a013c308813f000a3b6482481790d6e02640168fb5009a41c48529003022a02f204ccf2b1e323d142898f0f1dea031404c40b980560b3415d805080bf00ac15382cd00be02d676a80718612132202fc05f068501a675993be80bf00ac15382a10a1a0b341639175017213f49bb91072212001401191cf00be153c253914d0986150202fc04f0a62115c2a183f1061e090404b8069016a017c7599051205640cc826900b1faa08fc03840b5816a3d1a05cc02b054e0a841669063099212640248479225244dc0e640b59db61aec78140958ca24acc3aa4051a3fa1322015c02b0d860a9c01584b505420b1c1a1917500a2072c0e48095016a03b40b48105239e27fc012914b042e1474255854117523e4c7668979022602e20b4c05101da0e6c150802b039614340e28053016a12d428e876b0e3e19fc2cc8357096503b601580510542072c28681c500a602d427080c983ba10c438f40b5896a159c2ed83570ca1014601584b505420e440028615059a1434015834302d203b40e08231058e0a9c25a9175000a0e4429882a1232e150c12080c9094a12ac08288e50ca227fc9bc845f1d9a25e403080b502da3c647858ef51e7e08fc0288070848312d42be423184620fd2076c169054e00ac25a8391058e0d0c8ba82a10a1a008c34d919f228e473c07685ed07a503b61a1841f0cfe090431780ed0a9d090620f84b50a62150c8c2862107220324528824121063f5429e8f931d9a110c4bc40c9872217e429e8f93019217ca0b4c02b096a0e4415081690bbe0f4e0028fa50c290ef62b683d282d30a9c01584b507220b1c1a1917505420b34011869b233e473c2ec8575000a168c2a084a71e5204fc04b80ad013a05a42be86250bf21d2c1de8eda8b471a6c15082c700560d0c8ba82cd054e008c8e785d90aea04ac2a185471f4a12d41c888e51c9207740bb92830b6e15f42fc853d1f2625e406486ba8aeb15b49a685a288bf14f454c8a93153a187454a423188be2044187926880570b3401584c883570714029c56507a500ae01580530672149489f8469046206ac1cd8574835708c40298525227e11a419c802b03560fd42bac6110d0d08c6029913f08d20ce415083350462183430b4231a27e0ce419a846903571d8430b40b99e8a3cc47a38ef501723cfa029c479054215d411885750392072c04a81ab08e200ac16382a1066a1d2423c82a70a1a0c9c00d849f0cfe4bb42c5834306a2085c2a882f7228e031c313835f0b9215042968a8f0d0a3b344bc85ef016a014a0d5c5750bc23f92029c053151e2c24560879115ad014e4728a911f263b344bc803102da462408c8f191e723c3c7858f3f047e06ac029457580560a9c15085750c3207040e392c708f2127c33f8fe50d8a4d3404d85768c3311e401187610d361d9c33f8343239e1864362934d036615da30cc62b238e18622bac2a10a1a19c415382a108f2234428685750c8f11c432380048aeb15d424f46a98c1a127a338d0cd0ce100ae166802b09910f4e7b483bb87a600a2015c2a108f200ac2b38650822704644e64103877a0eec84c40c98192045408c8fc103da3f0a064c0c91f0e07b47c240c9993a045c0f68f7480570b1c15086a908f20a9c28683270daa15cc01581c70bbe18340de801b01921b14255813f01c602b489f8143232e1f92064c5df1fc900ae2b981b50e92008c3b09019039a00ac02081d108e21b142559123094e04fc056913f013a05a400281030db23e4c76689790226032405a91888db3112431289c28dab0a8446846c588e210e235dcef51e7e1c6c77646a98ada23421c0c381096517662ec841e8d23102479485408c8f0d7c2a046438136150231fc4a711a911265dc8449178118967a28ea7209d1866341868e8c2f001434484a70a8118562a085fb86be4d322fcd0431e62045c7f9413b831a04ea2fad155011621122f9c74b1dd910ee8fe839484e710ec13945af893242222d5c271000105fe0bf81a088230a6c208458d892200122bec9d913a6276c4e389cf0cb63c1a023c047072d15d633f83ea8ae301140d986510a3215a40e64563921623722a6ca810baa281229fc6a9072d14d68b99175067d149605581a0890f11c4243811e89af3e941ed85ec8873150400241e380ca15341a2402f8146135c342843903c500b6017802d1e990ede78883b71e25144e79f8f0f0b5e3d22286c2c704e2134a273c64b0ef5023e2f6808f08150906876908f0b5e) (ReplayFast.packedGroup 6 0x177434842afa69a150213dc26726ad01460288c810ba631d2034c0690be63b6a11ec27b0479042636388571b5500be017810915710a8e1c783e8852f35640fd8c74852b15dc9a64239847234c2145c09300b109ee17882f31a2109d673284ef1cf909060328a54847f0ba41738151052d08f660c82ef185908e66c38cc9189e460471e42319cc60fcc69e41a98e32491a0bcc17903523a520a0c5730173050405c4217926224ba0d4c5d31c7d066e0cd81a91cb908561ee8b2c82d705ac57741e3a0de226a0d4c36d1c65066e1b68e14832b129c145417f85e62bf20bcc5d31c6505b62a981698caa44ca0a2c1051ed60ba2095d1051fd23a62057c661015e1efc33a866d0cde23646a0411f8c1240ba08bc527263214dc91983e30b76138a089c66d0cde3522088cfe91d0504262ea85d31565041e32680b9053503b6336866f1a810316336866f1a8d02f674e92bb1d2902be330910d0f7e1dfc05740b987be4322057c86b1fd21fca047cd5505e231c2043cfe914f901c61b983d9079d0196792903d022e3f9a029c0530baa174c62340539c62175c62640518baa175c74a404f82fa22a42298884805f17542eb8b48805701ac015402d894a0b02015c02f009e12d40158ebf236a13fc863901d005a04ec0289109011640b413a83af017a01c2028d0c7236a00b40768ebe809f013c11e81c9005619a40178053001a00848aa839700a1014e017802b00a60bac2644053805600bc027808b00a6021c032408b8382071c3e94087805600bc0cb8005009e009c0128013010e0e1c157844d082e041c0578214810f11c4264850301fa42d4211406580560d12029c04f005e132411a87dc809f00ac334802f0056013c0aa84c8809f00ac02786690991013e017802b010d00be029802b005e3de4853804f068a0a3c25a9351074e12149a980b503c9013e0178053005601940cd804e80cb00bc029802b06820c4c027c4b5051e429c7bc93510e4a0e9c00e82c120421594311808f0a3609d2017c02f009e022c270404f80ca00be029802b005e44240e48535009e39a425a83912145013e0158053005e072488482351eae0e44062402f80a600ac2d580b9067e0d140cd804f02120aa4327864d26a615ec29a8599005e0c242358e6909222ea2017c5990a6a1a6c09f802f09621682084c02b00a602e42d582a50a6a042418484b511b6078c73482a517520f341af8094821312d43be40b9817203b6127827e818b001424880bd88d610c40ee40b9824e014e015866900a61322037c6e30779014e03793ad00a5025e23c80f7036615c442481cc80df125c037408f851e1df2045c271206a0002037c4c900a600ac28087d900de025c04582a90af63b4a045c08b1e5214043ec80ff01ee047c047813f13420704222408f8a020de434d83af082e10242f585dd011d022e1d8808a812f09c404b80008117105441a88d080df014c015806f265e0514015805300de4cbc07b811f0056014c28087d9000a03dc04590d70222449c347408b81161502037c5010fb211e40d9806f0b3e0aa446880ff082a073404bc5eb20b101be76a82a50669014e03782cb00de429c7bc802b00a6025c26440b5851e1c941d383a2812f0a3c04d847901ee06cc4d0935b09560b02029c4c900a611c40378f7900be03dc00289230d9501be015866900dd017e02f854080e30e4421c406f8992014c238802b012e01bc94f82a9025a0a54054800500e215ec2484071805601bc94f8097025a014c1548295015201c4002406f80a601bc07f80f7016a072481d848d054a072481d8094816b0a94029806f01fe03dc04b80b50172070404d89a08173450c34d813e816b014c04cc05f0d89025e015806f00a6025c15482950b3e02640e4903b015102661548471000a1244024819522bd025e015805308e203fc07b82a505b20cd40ca858c80e311c4211406f899200ac037913f068901be0298471005601c4154829300de07240e38097000a104404c87491cd2112486040998762167a037c02b05520a542d5809901521a6c09f806e81530d44976867f25bd026601582a9052a11c42cf83b10af60d442c64071854a014c01580710392070404b8597093a026c3624097813e02a2038c0f708f216ac2b8406f8ec21b12029c05304f6125c029806584f616ac270405380560cfc0bf8344809f3c543e6402b8056143402785050fb2014c0ce84b5220e0c24884800500ca01bc3ef84a700e21502032c04f00a60c24883802b096a06740328071880e0424151938480df450c0ce83ef073a09fc04b886d217a02ac22a871880cb013c01580530612441c03282d5080601ba032c50d0056013c029910723ae14143ec813b061244243cf80f300ca01be3ef84a7087101960ce854309ae100c1f89057061a1c6485e4053809e00ac3e5802b009e143416680530992482c23c88f90f4644640119137092900b627f901f005a1f7a029c2cd0056014676384c8809f0144027805280a3014c015806509fe40b402840658056014c28a82cd0991014e2868053219a0ae415084c280a700ac1668ec70992014c0ce88ba80a700ac1668ec709923e9402980650bda0a9c11c82d480cb177c02840538a1a1382028c2a7261e0b52015c2cd00a600ac03286a700a2454c038405180a60b34028802b054201240e6853f036a))))) (q (q (q (ReplayFast.packedGroup 6 0x108c330830b8f7a1f24389873904b2492c6c2401184ee19bc32981dd0bde061425a8ad50a86004413e87ab0df6099413587c121fa2fc2008c54304ee19bc329851d10ee07742f78185096a2b541bd801109fa42342a7401195aa150c32982770cde12d40c2837b0df61f042ed8567024e1474185818910ee077400882cf225e1c94768916f13d9150e0ee9011050a175454384bb059e01ac7344277824e0bdc13b8d5d182e2e44687916f23c6492a13bc4b5030a4c8c0ee85ef15aa09dc2a1866d0812350c5c382471915150e32986fb0f82150c87e8bef1906098c3d545438ca62d6416a8b8084ef175455242558bca09dc12a86cd0476100431644578cb6115a0a5c6530cb6198458d814b0f7d14fe0e588268a2b16fc544865b0a2909f61bd88c304fa0d1432d84268a7b2b5412188968a6f0fc47d78afc8a6b15540b4452584ca186c75a9030877f0efc6434417a1fa46c496443bf8cc21f143c78d2b259234ba095c65508861bec3c0812a84d335647498e951d1e33d420b83be824b155413481248a3f174c663451b91fe34ba28bc31706321174356450b980631ec32e850a8a2b1cfc406910c8a27071414f450d89b636f21a1c6610f7a1c4c12c84b1221a135c20442599856305c63c93091801093612681e904b20d0a285cc0318f630649c9878b259113d671c84db84ca17c430d87a70f521e543c690972592325226bc26b1d6d12c637685d517ea30244928c1c87cf0f9c5e0445388a62fb214fc48d053d127657e84659576098c232440380c620345f58ba716de4c9c2e88402892b018c6548db91b7e4b246de446595d22b4c2c98b5288bf141c426440397d62f3c5bf8b9303f6195c2014457845a443222acb2d15d22b4c32b89fc88a72fac5f38b6f172643748b3442784ca3c5a13cc42704f217da1a1c525068502b605580ad0632157a1e9c3d3189d11362ea8a52888b05a471943e78baa2d7a1dbd2391fd509b60ee851d04d9061609389ff030a080209dc127203a12ec09d427b87ce2bf213ac23104ea13bc6718d4904f63682081c103076d015627e80548887268c2e78f26810f032425d871f000a0f242cc91bf0a81014611e80510df61e04221823d00a2021a13dcc6722c239ea118cd3d19ae365462e8e65046209ea095c12b0179105e20b8db2888736cc6dc8fe91b7d10e603a805115aa044c10a8b5516962d3c86a86fa886342e449390b088471e7c1f4441f83ba049c28e92a10c0a1884996850a810f1bf43c1808707b90b5e6a88da905f233aa0cdc19b05ad0ef62ff83bd26e9105e6ac82f919e90a5e03a83f123321c0c37e87890f060a5c71c8fe91c7d0a5e7498e951d1e0a5c92e44159b663a4c6ac8cf5135231d214bc2971d251026336866f1a0d101e2e385c10c163faa201c3e721021c0a1adc35b08190ff61fe865516950ff61f389db0e160c3c91042498c960774093851d0b7a092425984bb06bd0fde23c84b7275d0446242915c810f021c0c88e8702223a321eec23d0d8e0f747a94087950a021c53f41958a4e12049c08689096606140ca43f589524e021f9c6571c290ba66c38fcb248201d469882ef0df61d641748e14847308e41f8c66f0cd6358a11cc23d25b601d4916867d0e4608e21f7d1cf26fd0fb65128a851412286c51a916115050fa638f81270a3a02b418543e785de2ba21f1cfaf15750b0e16a8c4e841f083c1f382c287bf4b741f6868687bb19f436387390d6a306417c8c028023004c008860b0c12083c1f285c687b3121425791cf0d11061e0a18185030e1a221e9c5d51c7d04a66bf81291af10f361e6866f15b10f36329866700d21efc48093b10e150ef67628684875f32747c38ef9022a3f0a151c2a311a10e8e9a591bb23320e7e10b8896852b0ea414a40b9837a02e4014439d9efe1a121cbc39f0aee4ab21c8c1bd005223bc2e085c70c16083a1c7c19115610e1e333865301990de61b98379221e1cf21b9c3730d6203b444b437386e618dc31a86590d4a05a21b9c66120521efc3bf837286f3383c2778e1a86ef4ab48c78f2e86e71d7c3588fe90d4905ae0b5866686d319bc69743518cce194c0b5cad5019a05ac13e88bf068b2cac2778b36819b1f0437d866d0cde031468388bf1819016e066805a85bb181c98b93890d0d090e337866d15b908b6336866f1a49060e27a84b7030500fe2ff9169007d06e6337881482cf17fc01fc03f0d0904a66c08d7b0247154c186405b8246014c1a28d290cde225c58b805b0e79048e1a280630bba445c1168ae106d219bc44b82dd169103360298345019a048c3378d2f0cde340c31a86610cde22fc604412391fe4cd2066c351019a321c32d8d2f0cc21f143e4869f0e72340c69184ef1812048c69240cd819a016c77140cd80c616a4066805b0371033633387bf0f8a1ef43e4869f0e261ce40668cbb0cb60be44c08c40819b1c7427780cd0d3a2fd4091c51721e6048c35a40cd8cb639ac144884105f210942c790611302059c066812923de090a1a8caed163a2b0c56c865b05f22604555427d955a13bc557422d8a2e08b413e8688868b018c3cf8216867f13c46a543399aa213c469d43139a1213c4682430f83222d0a186c65308ea4242175d1951c790ba68208e2082ff05fc55d42dd8baa2aca16ac2f325510aee33e911d0e460b7468842b989fa) (ReplayFast.packedGroup 6 0x9f414980af03a62b2c56685d3221d074e33387bd0e2619bc25b85bf0cb60a2415181d30cce1ef438982890cb641143df87570cde12dc2df83b505c223fc12c87f316660c342a881c700520a6c7b441818022016c0158117096e0b5419382692696060216acea50495022612e8011005612dc02d824d030e0c3c13e80890526199c3e282d505fa2b2a16ac66f0cb60a24151841705aa2d14194c55506190c3e2df807502262ba45a78b4b0aa6174c5968b3915422b4c23a82890cba4e4c889871504b107fe2e9816c8113004402d802b096e061c12e824d076a09f414985bf0cce1efc3bf808915963fa456640898cce1ef4389866f0cb60a24151808903a7274c4ea825911fd022632d86670f7a1c4c0e98289208a1efc3ab866f05c2174c47f8f43037e09641b7836b044e2ccc820830d01ce156400486970d261d1490086b3074a07fc0449087045e3db2170cb451662212c16ed04101de0c3401a80e70c710a8e54c8a9b02462a52149c5bf24e61984939866f0f7a2b143898b2515262c9c2e98259221909f633387bf15c62b843bf8fe8815f16fc0e0802f015e18dc14e881284bb004402d802b022e12dc3ae85bf04d24d2c12e8b550ca6199c3df8b5103922ae42e888430e1509769a5802b096e0c9c0c0c25d03022ba45a785f10ab62ce45508ad3165a11d4144865d03ae195c194425d805612dc12e827d05264d2c2df889705e20a8c0e48aa3082e1fca16acb33082e2b1a151c1c90a290a4e2df81c90ac509f62e685d503922ada12ecae50b9a4d2c2df8897039209743f984170a2909a60088117025a159c0e4814103960a6c04a4117822e2c7a0a5c02b075a1bba08bc01104d2143c01583ad0dde167c19e83b309ce045c2938820822f09f4008805b022e141c3408ad9158619bc2e58b150cb644341788b11162611d455585df02962c5a134c269163d09f6095801084d309a454f86670f7a1c4c697827d0a4e1a2417b8ad122722d3213ec01100b604ac1348d2f0cce1ef43898369153e093428381870d02172c5688b150ff609645a64269822e09a429393190d1217bc17b8a9104fa2b0c87e87bd0e2644e458c427d990e34a487e87c50f1e49bc69542698022045c095805b0a0e1a040c3824d1522172c1168b150ff609a42ef8ac30cb643f43de871304fa096458c427d877e34b2134c25d0cb602ba12cc1d722720b4c8074117963e004401581c51076045c58e42138ea2444208bc01100b604b409581170496141c1098681205a172c12c87f31216105c12ecabd05e22a8a12cd34b162a225a125c4810a4e4c64344825d0c22166421b879c8427004402d812d0256045c4068331162a194c283902d0e7e0a8a0c2cbc5122e2f4208bc5db0ace1a0428384810a4e1944344829305c2072c08b412b896e00aa02dc4bb00550046008805b020e018c5aa405b82562bf4109812b00b6004408383f1030a0b3c0d3903d061e276a0c2c127096a061417b8075221208541f1421382562c7a02dc12b00b62bf20f3c2651859016e0f3812b00b6072423241e782562a8202dc0110aca181c16e899b00b6169a095c01100c6041e2b6860705ba168202dc05b0392128c96e405b8762181c4c4856d010a12b40e584e28023016c5aa805b04f600440f38423039209641098db31a2236e46548ba70caa174c33785530cba0a24889812b1d4a041c6d084751b29084e02d801103ce108c12c81c904f6084c1f88443154209a432a824b16a5096699381832411092e17e86fc842700440f3842300b63a940e492091696174c550826b020e11520f3cb1f00b70044329806300b6079c10984231d4a072408382591b6e329c6878db11b3e364c32c916f0aa6092a12ccad10cb619843de871315ce4c245a6421380b62c72104c51f19e5079e54f805b80c6004402d825904fa0b5475281c9081247ec08393a303ce0ccc48341e780c6196c87e8af7221a1f1441f878f24de17bc10481e7059e0872083c5df08f2140425b82cf042601ac82c8e69038e07041158411020e0d2216acaed04fb096402d8011039209f416781a7207a243c8878b3c84fb09ac33c85d3102619843e48739065a2b8417c8aca84ef174c2108e2d124a330212cc27700b7004403185df03ba061488486810c160724275828300b60d542048c990486196c473910c8487174c6bf405ba76e2e5c02d845716e5016e1778a8a802300440318b550022018c90b8aa100b636e42868c2c80b700440318465154100461218b5504862bf40088243154209f47528abb04ca482412c84550022090c550827d1d4a2aec13281132412096402d83fc84fb090c58f42598baa2aea121c243153e2bec568865b0cc21ef43e487130e72096492582f915cd090e0088ad504fa090c0c18ea5162a0b543378d03050a0b3c26b424384fa00441428ad504860d1444b91fb06ab0b3c9cd434584fa17545518ad521fa1f2439c8aa704d60cb417c8aa485ab12c444b42a38df61f04888916f16f109f60088277859e0d5202dc56726420a8c2fe401180222d5425a8185165a195c089821503ba17bc02d8abb05aa2bf202dc42307a500460c284b515aa09dc337801100b6110413e83450d82108c029910c84fb09dc337865303ba17bc0c284b515aa150c13e908a80b7147443b84b50ed613f402d4011824e0bdc00886c1153e)) (q (ReplayFast.packedGroup 6 0x1f1c3bf87570ec61e3c3898777019a033c144904508fa089c7128e0f149e386c186904101de11d42aa85590aae03a40738e350d26047c3a6810781f6453c1a584d481f7142422840cf80560ed41938d2f0a36349c6958d2303ae1bcc93784f706d6165417a84290dd503363de87130f7e1d5c32d822d1a520a248228e0d1c5a255470c82dd149903161168b8316e60a2432d8bbb176a2ef40918bb6816704ac0084017802200ac00b856503920004013c53f0129005e0e4801700a20034008812d025646ec0138035242202cc0628c7919f20bc410940c58cb20314178875b18fa316c7e98c64818b48449a591bb221902ce0968035004e34ba01ac02b109a178430181cb04f2144c049819701e6397a013d34b2376184c90880350112009c3099211237602cc5fa8417189502ce32c8f32811302cc0d68b5716c22d8c7e98b6a806b2e0c6958c87082e34b200bc051002204ac0e480cd00560ed429c8089018a00d433791bb002e31245fa8c43188a196487e89170f7e1ef43b18713019e0b4c89c40cf8bb6159c23a84d907a2101a00bc66f002d0336008802b076a014409581c90a720224062803524e646ec7998c40806b46ec06680fb198e38dc144865b019a075c8b787bf0f7a1c4c15990450eae196c8dd86531c3e25940678475208203bc9c980350c7103ee32985d50dda19645fa88951132310c14481d721fa11d43df87bd0f9e1d5c9c98713091e0acc01a80cf0c71033670985d51881031604485390e9204b40668d2b0a72159c32c8d2301f603146498c171aa2075c48b916f0f8a1bdc1db809503de0a8410d905281f745bc3e2869f076e266c2f7861b04ca3022066cc090baa34ba059cb690ede2de2044cb830cde14e41f391bb112e0bc45af40678bde4dca028c05b0021009e44b82f11891005e178889680274a2462c4011801a0b3c0088063002e009c859801311aa14bc0d283eb10fe1c647c19176802700440068063002e1bc400982eb059e01449a58d871a622f0c17780751f961c2c38a8cc9261238e2013c00d002e03ac20f901c80270034167801700a2004403185e1203a42cc20d8027004a004c14f84c880a34eac07d401780224d2c0068063059e005c02880b30a0a022403a806721664994066808d011600940a0833c819b110c1f6823d082a033408385351b79041e0c883dc819b14d47454089801a141402882cf1f6e0c242f39059011102ce006801700a2004403182cf0166019c85980cd011608e2066c56f05b619442cf83ab06a6066c85840b3801a005c028801100c60b3c03390b30113106c013883b0991019e059800c80a30b3c07d80fd22aa140c66c808b216a167a00bc00d0022018c9a582cf002e02242828067216603349328051011a022c0128059054a23bc1ac819280a30b3c75e8050819b0b3c2fa4089859e005c00880631d7a110c033920d1b0e2f0c71f826b1a620e3417c8cc880cf00441f44017801a0044031934b059e05540e482750462485c1f6823d0cae005c184870b0f16114c24a83dd03223a347438e8b259233b200bc011001a0b3c0aa8063039208c432b823d07da485c13a934b178602cc385878b092a0f740c88e2a8023003400886f1002d0046083800d016600441678067022642cc932808900ea03340b38050819b42cc1678d871c7e2f0c1359095050a177c045857325560a0a044c00d002202cc03392652166044c1678567065e176c0e4808904ae0a141e9823d07be170c70a8c4f0bde195c06685251b7e3d4c8f640cd87a62fb41618ba680cf0b3c00687490166033409485050bba4b640b382851cd2487c033841282530034059813b019a199c3df877f002246ec1168173059e1d240ca8129034219141438349011615fc4884129a376068464c865b025106860dc8c87043a34aa0cad05f032a38dc0eb8208832b09dc1214173842e014c3fd413b819a0b3c00680b300224c840e48089237604ec10b8386827746ec14286790962331c333865b0f8e0c2c1a1877705ee0b5c22686891b0a384c2848fac819b00340598011019a427409d41678a0a02340458025069205061528058827746ec9db8b9703722e0a066c653001a02cc00882cf2642072404483e7237604ec33a80cd0ccd04ee1f38b9702e6225a059c12702760802044c1c90282106a008c2cf01f616bc422400d8022003481184e10022003498c86050a4e1a248b482cf064a1fb40c490010329003600881670a220034270801102ce144430080b3011246a426441678022059c962816709c200420b3c0b30022059c9a5806304f60854596808911922ba45a781a103922d2c59c8ad316a611d4144865d0b9e22920d0c063093a100a0b3c011077a4dd412781d0816700440b3852711aa060a006c00d013e028481f896f258a068c8978063059e0c9448f890311c602cc4124167825600448fe8089802202240318b1e8113059c1de93750bfe095489a4011802200ac04483ad00b612dc0e9800d003a027c81f84d30202068415483410c9e19341c041d3802202240c0c0af0a1e24a4228411783620f52057c31726010226008805b049a045c16a8187005612dc0448b55018a194c33387bf0f7a1c4c573825d169a2a7c5958ad116822cdc5a4865904b207f448b4089802204b402d824d022e0b540c3802b096e02241d48181061e) (q (ReplayFast.packedGroup 6 0x81c105829104e20b3c94f81c9028a12cc04d85971b2e00d202bc0010522015c08d80ae80af031400080b7041609c402b9135038e0724156849b0d79015e00080c5016e082c02b82cf00c608ac02e9094818b02dc000929f040a09c416789291f4d03062b38094816f00041488271016e046c17682cf253e011409c80d3060a11ec2b840b780020a4405982cf228a0c441728fa681670a44138929f008a06c406b84fb0ca215c42b386dc81230244000827100b612d414882cf074e072494f81c1038e035c182810104da02b6765811081230244000805b096a147414884f3090212ec32880ad0aca05da048c00100b60a4404880af82720bea048c001052209c402d84b503ba11dc328832f0159015e1489145063e024200ac01500ad013e0bf92bb11b236f4398804e815b0b3c3be408f8b3636fc044c59b03cd020684e814c80cf0bcc111843f249501768c38afc80a30a0c366404fa4962aea008ceb9223900367588ebb03da3a82004c541079e0012000c001002209147528527001a1bc4206800900561a141d686fe806b06cc2a54031a6f64a02009c4f9026e4d82008c001001a004c008800d0002009e2ef89ba802700340008013051a004200bc4f11881004e009800d000213e434085b30bd9004e006800109f21a042ed80119e5e149c1ad4009801a0d94000c011001a005c88c8001030200240068011002e446428287d10de2485c3e58113025601d40099265004e00c402780510aaa017401a8e7d19fe3a6c0339104806b1554089803518ce11d4285405d96de2fb47218be680a3485c74c8cfd1cf631fc144865d08ea0bc4452404fa42e3174731803585e214d2018d2171726013c60c4027a42e2f8c7478c751d26136c74a40138022003400b9119000214143e886f10056004c056852125ee02c200bc0110012005c4b58180802f00340088009002e009c0e4802b025a00c40968bc3006a38e46648e331c7a04942f785170d0d00d65e18d3100ea044c71c8cc91c4238fc70a8e3d11ae17c40eb82890f4900c617582190056122c07e85030fba087c52a8367070a0dd45e181c11c661d2411a81db00520f2c2c18f931d9a031c3c380310df203c436486b30102017405b81f2804f033400680170bbe1f740e480750012044c5e18d311c7233247108e151c66154c144865d08ea19243d981bb0f1611f200bc009189e009c00b8051001200d2033c65d051211d48c140359a62483408982f1245a38cc29a8e3c804f00440158009001a000400b803500ce159401340679786313c71f922d09ea38f2027cd651abe136c6b14017807e0144004804f019a0f4c00b404f801233240048c4f001238fc004801102562f0c04482f11c2a099432b808905120024028856707a6013c33f920d02261bf4381869f2386019c30d4089801234c2027c05100121a042e585db019a005e90681131a6238cc62782f102da38e2009d0c7033a1f7c18e846708b609cc2e491d70d16182c13f4009801a005c28287d126961f2c378911917c2023c00480130166227433388970f7e1dfc02782f110062ffa027d1051921004e53081988013023c008800d002e14143e8934b0f961bc488c8be100020144044812b009e0304144865b110a004c886866105e21efc6358c63140a22bc45587570ec63bcc23a9041061a0dbc1b580e70ab20024287874f020d013e027865b17c202bc060cbe114c102be4428d391a9e288c6a28d61182a19843328265084e1f142f786f70d0a07cc2848119133d013e32d934b17c2194c33087bf015e0a2406085552726013c5b0830d16c5013e3ca934b05e206fc0c284cd009d030644281bf16d502be3318b8e81130144047800d0022005c3e586f10a0a1f4488c812b011202bc33387bf0f8a1ef43bf878f0e2611f48828885037e31da057cbe10cce1efc3bf8a611eb2356a044c65b26962f8433087bf0e3a1e540578289011219ec02788a9030a133c16f40af97222e145c68b59171e18f4721408f8022003400b85050fa24d2c3e586f122322f84015808f191e2ff417880af23fe225a057c4c10e5e225a047c011001a005c28287d126961f2c378911917c20004329802b076a196c057812b02fa199c3df87bd0eae1c4c060870b10ce023c062828905e241144538c61019e3152062cd571822109c2f788710d0903063298b8b16ce0bc438540af8a0a067426084610fbe199c28485210a461efc3ab87630f2a16d405780c11ce635046308e6f212e39c2057ce571cb22f2420b8e5a802f0044015800d018a02bc00b92c50d46180418c928f0dca1174272862f066e0aa2074c04106b9005e0088017018a04ac066864101d203b45308cc481db03b400b80c5019a196c33087bd0e261efc9a5801100a204ac074850f0c8246ec0778ef306de0dac0918289208a298433087bf0ec638ec70e896112be29443328475061a039c2ac80fb0012453c26a874f088e0f5a091c6631a5903be3208a611c2103b60288cbf00a20314008801702560334074865b2696349c1448e0b1c2e0ca471340e980560ed407686670f7e1d5c660865b1c1a34a44aa8e1912a229347178289019f1994077830d01d2039c2b040cd82960042062c011018a04b427040c5816600440288017018a0334660851f221e330a066c65b045a46ec096802b076a19843df87c50f7a) (ReplayFast.packedGroup 6 0xa3c19e934b00fa16fc03d807701422694141823b0bd6018c47380b3169500f6000802f007607040e387c300361324001cf79051e0cf42dc851d0b024e348848117000601f403b8283033e014483b854f09764d9a00dc02f007607240e08001051e0cf400d82a70b2e0af4160807b00ee028418a8283047617ac25b84b50956015a00dc001051e23442a884b5005e00ec0e487c3038e070419e8f79034e0154183807d021a006c25b803d00d229e44ed829d13a5015623c807b00ee0284141823b20ee17ac25b86a880770004147802f067a125c56a803b0e1a144446a86011fd6149c027901317564d2c325856503b2008c02280490992192c1c5849f233213ac1a7889715762a8452a8b4323562bf201dc02f00be008c01d8001092e01b49a880550902149c3878d9680ab1f0c02a406d80be00bc3e18be1004600ec00084970b72049c03682f713fe031a02fc02f00764dbc2648001051e00bc0e581ab264200ec2b28725092e22c493c848106120d44076403b80020a3c468833508f212d40ec80ff007501569a5807515aa16fc5f086fd0f0614f45a5910516a5013e9679204805f00bc0d7923f1f521a1a017c001051e00bc02782a7057a0b0418a810d074e11e48fe80c3054e01142b892b7225e39a4437404f805e0004147804f008a0a9c0e081c9057a0b0418a8321021a0e9c46884b500aa15dc04d84b7275a015e8df809880ab033c0de404f805e00041478045054e0b04252810d09560e9c0ec8571096a12dc04b8923237e121c02f402f80020a3c7bc80a9005e45940e481c70382013c02b9135243a01c4088805b056e0154956839701e10156264807109d64a8438691a30a0e3e84231805500420d6405b840a80ab01c49a5805b05ee069c03e80691202209402a880680e30d244b7916900f9015e02b824b005e000414781c10152013c26481c900ae0a547bc81a722ca16fc9a580c106460c8415b80d725661544038827b088605a45a54071a43a008403883cc81af04440e081c7006a44f4250889e81830004147805a80af02a402784c900023de4147802f0392069c0e081c722ca0d2402b8321056e033c014807d090a149c75284b3162a0f1403483cd14a901f601480d70a55015e16284a9021a1a34014860b019d013e01781c7039202a40279135243a000414784bb00fa151c00283c90c85013e000916503923de40e38001051e12ec03580050792013c38f80c90b321502027c5df04923e94157403f9b3a0f64162402f800200bc3868feb23463de4054828f00ae008c34d806d00b60bdc03e803f006a12042df80c105a22d2c0278aa081834d2c2df8ad500aa1e5c44b405580aa216a01fc07500023de401f93910f0a07442a8825f01822d2c57e81130b7e2b5499f8aba81832b548358af50faa2a9a03ed2a103ba12ec0358005239204fc31d854080af00bc95080010e1a468c05480c10992015c81180b080af00047bc8ad501ce16fc45c807d00ad030601785e10f7200bc0ee85ff00023de456a80a901ce4d2c415883d00ad01564898896805f02a40008f79051e030434d80ef00aa00bc9568ea5036a0e5a017c02f087216fc1b940558b72077425d80550c1601ac00291c911420f6c15c40ef8182008c05480011ef20a3c07792ad01e3149c02d931906462614036923281df014c1bc8438818300047bc828f018203bc02a824b00023de405485bf01ce22c429e885e81cf0a3c07340ef80020a3c0608f7915aa02a40668b15242221d412580ed80020a3c4b580e78d96035c20c40c1a6420302066c1cb00020a3c28e84bb040617f438f80a30b323d3c36540a980020a3c46881830152072406b80cd226a47f495088d1096a12dc24c806b000a0d7c2348540819b000414788d1036a12d425b80cd1da614042f590590985035e268810d02860c8c16240d38142033e141837e819b072425a84b700d6183432340a988f2060c000828f11a202a48d1814309a206d406681cd0d3600d41c5803e819b4a8425a80011ef23b5425b86cb256e11a41cd40a9896a11e40c18001051e23440da80a9039a00ee1c5803b009212dc32340a9896a000414788d10b0e3b5425b806b08e2061c1af84d10a82248c05440c780ea05ac10a80c6815f15b40578650818f2d5429b8aba818b007c0108576816f17ac119842e81674aec5a940ab81560c8c18140afa62e10d48bd408b8d0e3ea402d40858646042c162406391ce225a02ec6d30505016e0b282c480af25ac0f18896808f15b40c58084802b056c17186868003000402b829104e20174079814500b6046c17682cf029200540e0808b09860d24477819300c6487412040158002015c148805b0236124c17382f700ba0bb40a7814902a2051407e80f304e215c4325832f008e05340408f3b02ae1324167934d050a02bc3cc8014815f0a1403283cf1cd228a422089f109962772023c00100b6046c167827100ba015c07982910ae20cbc241864b01fa12ec0028047269a10c202dc001052201740a2805701f209c402d8207040a012c06b809b012324a4259405b80ba015c000829101660b3c02d8311029a08fc343405d8002015c148813104e24a7c16785ad1f4e48e40ae405780020a4402b84810a4e3e9c02e82ed027a0a4413882cf020a4a7c259809b0a31017600080570a4e3e9c24080b70122)))) (q (q (ReplayFast.packedGroup 6 0x15942f48511061203540e28589002a11fc89784bb08d64d342a08922800f0004147800706364894355805a800f000c00e91190002009400180110006007428280011ef2009c003808d005f3d8c0b0817b0349001e01380011ef2000c00e86f1004a1414003828f0d36008c01a84810156018a013c003003a1bc4012800700020a3c884869b006a192c06484bb096a01ac00291c9055d009600e87cb00050076003800100060a3c012870d201a007415382bd05820c8c950802f004e070489a83d502b241dc1b880c520d9009e00e800301fa0004147802f004a1c3480682a7057a0c5407c80e5000e009c0ec847309020e8c02f402f80020a3c012870d201a007415382bd062a000c07c80fd01e6001c01381c90d964adc45c81e3225e0e6c73484410fee218443c887302e221a200ec001000e007435080011ef2000c0038025004e1c3401784f923464a842d880b1006301dc65e402f803a00040018007004a0a3c89a801b0d36120401a401d80020094386900d051e00bc00e80850ab900be0018025109a13e40e480011ef2001c013802f013e00fa017c6cb0001009e14784ff0b7203ac426869b004600d401380f9039a007c05d402789fe1edc018801b09be0fe2012c0070002000c1478027004a00bc07e839900aa070403980370cfe05641ea9077243a0bfc02e804b0136002201bc0010006009c147807300aa07040038377006d01ce44584a9124100de001802f01fa00948dd8007269601540e0802700020a3c1cc82a701f2039432092d9009600dc04d864b1b3601cc90f80e909920ba41e788970da640347348b8305de2e5a039c0f3035101560138003005e03f400080f9004a001c24b800d074646ec02a402f804e001c0008f79005e071c0e080730cfe0f5417f80370c96456c0e081c70002459414780290136022c19082b7012101ce01781c1038e00047bc8025004e001c00192d900e6456c01b4073800600040128f7925b200bc0e081c7051e00a44778f2f000600040128f7925b200bc0e0828f038e00a404d80370c96366c031c719248500be00180011ef2001c0138641005e13ac27c850306e6015611e8296805f0004013828f000e1a6c01a864b0046000c956801a804b009c003800100060a3c27f901d0bda071c0e081db004a03f4043402589fe1edc0b0802f0b8a00940708034805f1cac29d4027800e0004001828f004e03cc15386cb0142028c8068611058212a434240278002072424b8027000e000c930828f005e13ac27c80551c121344086812104b60bdc10b934b2422238403183f3223a0aec91e8c2c80ab000400380ab0006072424b86cb007f01dc0d284dc805f000c00081c9092e009c0e2828f039600c400a812f012606940b1402780064984066401580361edc01740078002000c147800704e2489c09892250416083412881350d5645f41a486cb009608bc0d292250636005401f9234800f000c00386f11e7617fc27c868503a23fbc11b400d89020762003c00d054e000c00080070bbe009c06983151ecd009e00381c10006003407c80f3037a00da003c0010006001c0068011851e01f2006c003213a000c0068027000600047bc800d01a607040e38073000e00448dd80370aa206f4268812f00aa05e408980890889015690e8054811334c41778d8680ab051c02a822d2376225c14e88f31a5101569d881a500d100de000828f0a5500460008003051e4554281821f096e1832006c003000245940398f79000e0a3c142802300a6022427c8f91203200c40998037255a3cbc2938551037a16ec390868d031e0bdc15a800d047a018c96d8ebb0022361a006c053050a085c14e885b0ad62e5c006805481130004001800700a6008c7bc828f003619fc27580890aa20dcc11e8113088902263288363080d006e02c80410515001e039828f039607240e285db0ace4c8424b801b0a761b44328802501e6037416280e1041e0c8c9218505000d01ce147901d0f3e177c2ed802300e601f607c82a7244600b40ec40738b7213fc3db80310b8a3f7c30580a680e3170432883610739017e96d922d07e2017a037cc6d09e2316a036cb6509e22d82031c08f21b9017e11e895b1c29015e0de92ac80ab014c1cf40518ada032c0574047817a1e9c30d808921b900ee93c81d88037176c00d402f891a14ea00dd3210721000e000800304e2489414792270636006c16286ab008e06c41298211038e0cf403984888037489c06c85270865000e000802f000600f400d803b00a244d42f281c70936040400e83ea807b0a3c3b6888b124212bc9ac401b80060004147802f03be01440e3801b1dae00ec153921d007a015403a8725020202d41d3864b0aa23d3c13685090a4e069c2df934b00ca24040e18a7902d2243c42b4055807a077c0f0828f067a234425a80f70b2e167489e88510bd611b446f83cf00ad0146000802f000600ec6eb803d851e159419a81cb0e4900ee0018001051e00bc8b282b50d0e1a2425093588037177c037400380020a3c017800311aa006c15384a90581006e01d802f0006180480988d50002149c3808511038e0704147833d00fa13248fe8fd90859000e000828f0036000c15383a70581000e01d81c7005e0004147803d075a000c956852720461522001c02f00023de401d81c1038e07243e1801b0006) (ReplayFast.packedGroup 6 0x405c6668d3526ae07d4003401f8002007c72982191ff60534591401f803e2f1c3368e41006e333498c866b1ca217bc30382471c9d007e00682f30c260c9c10c828504ce3ae402e401d8be209ac9184017a45231ac2ea8e88802712f4000400d801a005c00880130042007400f802c801b009c006803303f6005c022935704c61b6c00985e3001a009c022803303f64d5c1318021137600ba019c01700ae004c0108885003e0192013c0170042003410c8057029a004c0338339003f178c4dd40178042003410c8057029a004400986770cf6007c189806d04ce1f2c93e8016803f004402b8013001a0084019801f0f96009c20788088067011402b82890026003401086770cf6099c17c9357065a07ec0fc81f70e621ccc39a877f0e0e1c7437a87170d3e1f2c212806f00e61f5c83d81f3099615fc7e68033017e107431b855701b60ac202bc013213a0082022c013001a08640108037113a0204031805700ee232c133807d116e089403d87e301be011203ec0210f96004a03dc00d00ae00dc03b88cb04ce00840098219113a020403186770cf63fa42a991670efe24643f187a700fe17741f080830c3d01de01086f10025015e01b8011010d011601b8cd109e2339a00fc011003d00de722800080270004006801100f619cc1318219004219dc009814d060201dc0fd8a650e0a470c04487e1006e0bdc164828f057d004e006801100f619cc13191bb0432008427586770cf6004c96c80450fc201f419680370e6207d4383871d045201fc77f8077084a048403a815e808b0b241479165008a015a044c01100f6003410c8021029a0c048c08076810b088437940739cfe13c472c406f97b613c45e5406d8042003410c814d1a7213c46a740659cc213c47444063991213c46464017867e34da006c00d002340e4000400d80020214965800d068e0194037806d0cf6008403980170102018c17c91db0e621c74212812109d61a52006c08500e6008427592d9254e0b2407c80f3011200440064089851e231a042c065004244640424087993613c464f40858dbe19cc03d826b09d640b42b590890602155433b867b24f615fa03ec02105ee0be43f5807680f74ae46be40779a4e13c4691407585020692039c02123764464394406589d644d403240678c7a228a032c0210de2005a031cc0b09e2303a010cb1509d60084929854480431d042df8b1513220084031881904ca19dc33d86d70bba0cac112910515b649ec00a93b880c73f4458a405f9112276202ec5d51f5e4afc885405b88ea1afa02cc2a700d10156325864d01c5014e2ea92b48097012c586404f8c0e011a025c0050f963732021c5d10085011e3d880048083427c79c81ed20d100fe25f806a807712a401d8688807b0bcc8f6403b83120fd201cc03913f209ac1318a06807309941318a32806f098c033403592ce11ba008d165008a07140088418805327c44ee826713c5004632585690532004401440318baa40c495a402f805e2f1c2778bd0805f13b40f8402d9b5213c46c94027973213c45ce402180422ac2012c5d306f9005e00b8c44804313c4556401da4ce007200fcd9109e2369a00ecd8909da362a00dc153000100560ea8000802304340f2400b8c9603d498640078bfe266a001c65f000300041478003000e00440058271244e489409a8015038e081c1dd40158636073c0a6400b80220004001800b0a0a005496c9129092d0056001800b000e000400a801b01e60a3c0e0804b098605bc0c9401b8016000c00a808d000209442828011005d00560018001000e0a3c19e801b002a03e402584e903be0a9c01640158036001c000828f04a2000c005850500221b2c00a85290ed2231a00ac05900c60104191810f0029006637485cd0a99005691182c48017004400380010006002c386870111aa468c90e892900320694153880f09520192005c00b0022001c0008003002a00741638315007a48da00ec07b25b219fc17f4019813e01e47bc8030802b0004001828f000e002c0e381c1002a004419e8029090a04346cb852d03923d8426484a708da48741e7401581fa140c93081c707ee0b62005c0030016004c00a800309f200440038001051e231c24092ad1e5e149c07c89850d1a365c15b9164802b498480c400b80160044000828f0006005403c8497013e00c407290b3000e01ec02881e32376085c00c400b800e000c000828f067a006c00588d50c020074272804b03be013a00ec0070036002c30086a30002000c00a801122ca0ad480984c880370004003828f001e121401d400b8022000424b8007051e0cf400180150016139402581df003a1f0c2d085ef0035007614792ae801700440008497000e0a3c19e8003002a4594365805300ea143c2d883e50016007434286870a120bdc15a85a107fe01040ad818f042e4d2c8dd88e1021100762f780070002125c00186cb051e0cf428783e500160054008801ba69601d402991bb042e1c2c4708046802b03f428192610046006a008c00122fa0054001901d09fe44240088007271a00042c085b9016200848aa87b700723d8415384bb000a4d9c24840158022001c9c680010b0216e400180150046007403c871907b620a200ec4ff26f6073400f80b0802b407400a85110bd9005630381dc8023001c9c68003203a13fc000828f0396)) (q (ReplayFast.packedGroup 6 0x5c001800f0e9236a45ce8c9f1b4a075c0e4905b252e308a00bc00f000200ac166931e8007003c193801b263e00dc00d801700660bbc0018327001e000401d801f0cd207240168025054e0ebc21583c3142100960e5912e8037005c01982ef0cde0c9c007800100560b2425c803b001a006c00f803f00b1008600082c9233a013200fc32700e9006e00d842a803b12fc002401b94da07fc5394017800219a40078327002e2924141401780060094135801700420004018801b064e072400e803f054e00e400d8291003d009600780031492006c01081e91d0a33ac0eb832700ea40ac02f8fa31c51005e00084b9000e2924010800f00620c0c17b8003064e0a140a68017004a009a018c27114920d3408f80b0805b09ac1318c6c8043006c14880510042006c25184e6804300840008003097e0004524801b11ee0a4432884b9064e003c002835f0b4a17bc0358fbd0a8211c401a90d91f4625e402f890f25a24d22010c003064e003c00081c9050a053400b887d05ee009401080278916003432b803d1561009619381a70cd63a249a4826b1d59000e00080031c8a2dd2001c00300662a5c7d18bb8804312e40034003952e0be41778327001e000c0008021065a009c88c8bb880430bbc33788790e6212fc25c8057001a001c012865717b21c2c3e580210661004e02f82650025009e94b8b64803f0fbc08280ad0045004e4e2838f154d003e000800f0de2007c95084bd08d20004007802b0592007c25e84b9001a40e41b282a1006201ac00982a70de201142a0825f01d2002c00285e10392010c0a68591067614246e284051acd007600e8a6e8027003c378802b054200041ac84bf0025003e01582a1000240e40078359009200b43ec83fb003e009c0e4839b0b0e4adc04a402d80920a841ac90390026131426383c7005a07240e28587109a19fc3188507256e14ea009c04909720e4a007c013001e011c8cb84010fb1011e009800f243e479400f804580560a84018854107360012009c0012072004c0d3400f808a007c000802b05920414150806b00624a843f484bd0972003c7fd85411f420014205845e801f01e40c38eab069a116404e80d10a0e003c89a884d03b10116022802b05421ae41a68eab0741011600084bf000201ac25e804500560a9c00082c9207200ec25c8ffb008e0034034890113a6273c1c189d6808f17840e5858b00aa123403487ee808b0004015806b054e0b2481c800b007601a2018d2a1013618fc09f402b8cd2000200eca2d1422075c538881714da4ed40188a0100560074539402b805617bc092402b8bca1a1c3428045005644d2018c263010900ae33f85328043176c2b392a504de07240e2848509060d5c24480b8801700040058a4100423fec0254021800200ac010877313f50086513801504d6002c52082f3006228740108a0d0786013c51f40218c2608641428a27002a09ac01040318062006c50640318c2608641428a270016290401884eb0e220012018c0310bde011c15585d5002a09ac08e8a3f03ae1a1c3a482f71d5e00f2018c2ab05e60054135800b1482047400293410bb628fc3a4868103ae13ac75780308017019c5068063002a002c025877313f6000402987a70e3a00ac5139181143a12f40328a3a80c7018c0024067802a002c025877313f6099400082cb050a0082031c00b009617bc2f880628017002c2f7880b089e0012005c00b000901962d48531029a2732005c00b039227ea005c00100ce002c032802b144d019e32b84b91471002e009800d146e002c4e6406585e6174410c880b087a28fc2ad85e10b5207ac4e681fb215a2872031c7b1147d005603289e500c627ac4e1801525764282032c01313d2270c4f2850500c627ac03280030ba61fdc00684ed01fa279c46082a908f6231425c87831ede27ca032c9c30de22792028c7c3036e014200ac06513ba0bcc178801480cb01944e1401593c200544f14065a2322792031c9c30f96279202ec7cb005f069c9a1802e80072a7c0018bed097227c4033804b00262f745e68657001a018c5d2805d16fa0644032866f05de0be436380a50b96445c2244067800612fc5f6406597223e8c5e04063800640e45f6405d800639145f64057800a2a3c3e58ba8808b1a0c0c68f9d0c55010e2b385ff00e100960068025000d00e67ee8f19022a3e62014c039005100ce00084bf0066015c021804480af34646a88b89143e018402b8c0f04ca01ac78c8a591e4901166a580031aa601740018d530972011202ec4bf1a31015e693911915bd01163348579076a34646a5800706da287c03582a1171201847de8f30808719a416484bf1a322e2450f806100d632340218d4d0e924bea021c8f5087900ce0018d52805f411c82183b91e05002e38483891092002a016c049072a13147b0402788764722003c00718a62c8c88c8e0a80430b2484a401f897e0002003c001000e40e46c54007805a00dc666801f1a6a0be4006866f0042393432a8007004d00b60038037199a007c69a82f90cde003472a8653004f00f45e34021806e333400f8d3505f219bc179800d202e00847298faf26ae0cb431981f503f61ccc72887170bb629d4935858e804300dc666801f1a6a0a2417989731ff610f42278e511c9e17bc2ad8042800f175472985d11ca2175c726801f006e) (q (ReplayFast.packedGroup 4 0x97c15382a1004201ac2fd800b000a3ef40048471006a003488c9129132200bc2008f9312f23b3402f890f02ea09ac13086af13962afc5788aef00361cec02d87af131a075c83a400d854e0004166800f0052008c1f78068801700dc01582a10bf601ac010800700020b3400781c90016161c008400b8016097c2a08471006a1f2c02e801312f1002e02b804b04ca4b02003c017006e00ac00082cd001e0a8403580070bf6002400590d7224e4e02005c007000a00ac0358021002e0004166800f001211c486c8fa3005e010484d83b91e31001e015806b00420a841538017006e000425c800d059a000c00781c9038a17f4142800704e2480c0a68095020a069c325835f075e12cc00a800b003214244bc81030782017a003c00100560b3400782a1054e0724142801700d600dc01d80070c960d7c2598075224e0ebc2a0800a800f194404a84a1000d005e01b802b000212e416682a11f7a161c04a8651013e09c425093808023194404a84a104e2001e99686888007000472280012072000400b87490022000c6d18a2d173a327c6d281d70972001c00e801b80c20db483240178022000c00090390386368c5ce802b0972001c15084bf000a3ef403580610895004601b80110f62183c3d680110aca000433489ab05424d32008c011006e) (ReplayFast.packedGroup 0 0x425e8001097e000401584b9059a00dc001800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33523 : (runProg 6 (evenMask 217) (s33523,get4 s33523 0) p33523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h82 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33523 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3997 u76 76),Z7282,(R u1 Z5 1)⟩,⟨Z1047,(R Z4777 u76 76),Z1047,Z1047⟩,⟨Z1965,Z5219,Z1965,Z1965⟩,⟨(R u127 Z2856 127),Z5700,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4176 u84 84),Z7661,(R Z268 u14 14)⟩,⟨(R Z1232 u72 72),(R Z4898 u76 76),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5310,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5840,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4414,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1559,(R Z4992 u14 14),Z1559,Z1559⟩,⟨(R u126 Z2391 126),Z5509,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z6790,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),Z4624,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,(R Z5102 u84 84),Z1751,Z1751⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z5603 u38 38),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3778,(R (R Z7051 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4038 u76 76),Z7383,(R u65 Z30 65)⟩,⟨Z1084,(R Z4820 u76 76),Z1084,Z1084⟩,⟨(R u7 Z1992 7),Z5239,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2907,(R Z5730 u38 38),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z325 71),Z4224,Z7720,(R u71 Z325 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z4919 u14 14) u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5437,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3337,(R (R Z6023 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4470 u38 38),Z599,Z599⟩,⟨(R u127 Z1597 127),(R Z5013 u14 14),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),Z5530,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3594,(R Z6842 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4676,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1771,(R Z5122 u84 84),Z1771,Z1771⟩,⟨(R (R Z2661 u116 116) u123 123),Z5630,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3823,Z7139,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4084 u14 14),Z7461,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1137 7),(R Z4845 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5258 u38 38),Z2030,Z2030⟩,⟨(R u57 Z2944 57),Z5761,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4322,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 Z342 7)⟩,⟨(R Z1391 u123 123),(R Z4954 u14 14),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u108 Z2279 108),(R Z5458 u38 38),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3386,Z6579,Z3386,Z3386⟩⟩,⟨⟨Z647,Z4504,Z647,Z647⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5039 u14 14),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u108 Z2481 108),Z5560,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3639,Z6873,Z3639,Z3639⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4724,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u108 Z1846 108),(R (R Z5145 u38 38) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2766 u125 125),(R Z5653 u38 38),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3860,Z7189,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z161,(R Z4124 u84 84),Z7599,Z161⟩,⟨Z1189,(R Z4865 u76 76),Z1189,Z1189⟩,⟨Z2067,Z5286,Z2067,Z2067⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z5783,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,Z7820,(R u65 Z431 65)⟩,⟨Z1485,(R Z4973 u14 14),Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z5485,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3469,Z6753,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u94 94),(R Z4540 u38 38),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5063 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z5581,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3733,(R (R Z6990 u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z961,(R (R Z4754 u76 76) u84 84),Z961,Z961⟩,⟨Z1905,(R Z5180 u84 84),Z1905,Z1905⟩,⟨(R u126 Z2809 126),Z5681,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3899 u14 14),(R Z7249 u28 28),(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u76 76),Z7304,(R u1 Z18 1)⟩,⟨Z1056,(R Z4782 u76 76),Z1056,Z1056⟩,⟨Z1971,(R Z5224 u38 38),Z1971,Z1971⟩,⟨(R u127 Z2865 127),(R Z5709 u38 38),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4196,Z7673,(R (R Z272 u14 14) u38 38)⟩,⟨(R u57 Z1248 57),(R (R Z4906 u14 14) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5421,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5847,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),Z4430,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1578 u63 63),(R Z4997 u14 14),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2401,Z5514,Z2401,Z2401⟩,⟨Z3530,Z6812,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R Z5108 u84 84),Z1755,Z1755⟩,⟨(R u82 Z2605 82),Z5609,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3784,(R Z7072 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4052 u14 14) u84 84),Z7417,(R u65 Z34 65)⟩,⟨(R Z1102 u18 18),(R (R Z4827 u38 38) u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1997 7),Z5243,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z5735 u38 38),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4235,(R Z7735 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4925 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5441,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3352,(R Z6255 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z621 u14 14),Z4482,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1614,(R Z5017 u14 14),Z1614,Z1614⟩,⟨(R u107 Z2440 107),(R Z5536 u38 38),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,Z6850,Z3610,Z3610⟩⟩,⟨⟨Z811,Z4684,Z811,Z811⟩,⟨(R u107 Z1793 107),(R (R Z5127 u38 38) u84 84),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2719,Z5635,Z2719,Z2719⟩,⟨Z3828,Z7155,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4096 u14 14),Z7474,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1148 7),(R (R Z4851 u38 38) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R Z5263 u38 38),Z2047,Z2047⟩,⟨(R u57 Z2948 57),Z5765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4332,Z7776,(R u1 Z389 1)⟩,⟨(R u90 Z1424 90),(R Z4959 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5462 u38 38),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3415,Z6724,Z3415,Z3415⟩⟩,⟨⟨Z679,(R Z4516 u38 38),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5044 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2493 108),Z5564,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3656,(R (R Z6883 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4737 u14 14) u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1857,(R Z5151 u84 84),Z1857,Z1857⟩,⟨(R Z2771 u125 125),(R Z5658 u38 38),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3864,Z7195,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4140 u84 84),(R (R Z7616 u52 52) u116 116),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,(R Z4879 u76 76),Z1199,Z1199⟩,⟨(R Z2078 u72 72),Z5292,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z5819,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z455,(R Z4378 u38 38),(R (R Z7840 u52 52) u116 116),Z455⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4977 u14 14),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z5490,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3498,Z6758,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z4546 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5068 u84 84),Z1714,Z1714⟩,⟨(R u121 Z2541 121),Z5588,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,Z7009,Z3739,Z3739⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4761 u76 76) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1921,(R Z5187 u84 84),Z1921,Z1921⟩,⟨(R u126 Z2816 126),Z5685,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3947,Z7259,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u76 76),(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨Z1072,(R Z4806 u76 76),Z1072,Z1072⟩,⟨Z1975,Z5229,Z1975,Z1975⟩,⟨Z2874,(R Z5713 u38 38),Z2874,Z2874⟩⟩,⟨⟨(R Z295 u72 72),Z4204,(R Z7688 u28 28),(R Z295 u72 72)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2159 u44 44),Z5427,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3319,Z5857,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u76 76),Z4448,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 Z1583 127),(R (R Z5002 u14 14) u38 38),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5519,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3546,Z6831,Z3546,Z3546⟩⟩,⟨⟨Z777,Z4654,Z777,Z777⟩,⟨Z1759,(R Z5112 u84 84),Z1759,Z1759⟩,⟨(R Z2634 u52 52),Z5613,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3792,Z7101,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4066 u14 14),Z7438,(R u1 Z40 1)⟩,⟨(R u82 Z1109 82),(R Z4834 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2013 71),Z5248,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z5740 u38 38),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4240,(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1364 u28 28),(R Z4930 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),Z5447,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,(R (R Z6443 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z628,Z4490,Z628,Z628⟩,⟨(R Z1630 u64 64),(R Z5030 u14 14),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2454,(R Z5540 u38 38),Z2454,Z2454⟩,⟨Z3615,(R (R Z6861 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4698,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u107 Z1805 107),(R Z5134 u84 84),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2740,Z5640,Z2740,Z2740⟩,⟨Z3833,(R (R Z7161 u52 52) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4103 u14 14),(R (R Z7486 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4855 u38 38) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u38 38),Z5269,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z5770,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4344,(R (R Z7785 u52 52) u116 116),(R u65 Z415 65)⟩,⟨Z1447,(R Z4963 u14 14),Z1447,Z1447⟩,⟨Z2310,Z5468,Z2310,Z2310⟩,⟨Z3428,(R Z6738 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z685,(R Z4529 u38 38),Z685,Z685⟩,⟨(R u1 Z1674 1),(R Z5051 u14 14),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z5569,Z2507,Z2507⟩,⟨Z3689,Z6911,Z3689,Z3689⟩⟩,⟨⟨Z919,(R (R Z4744 u14 14) u76 76),Z919,Z919⟩,⟨Z1871,(R Z5165 u84 84),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z5664,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,(R Z7217 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4150 u84 84),(R (R Z7625 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,(R Z4885 u76 76),Z1205,Z1205⟩,⟨(R Z2082 u72 72),Z5299,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u62 Z3181 62),Z5824,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4392,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u62 Z1509 62),(R Z4983 u14 14),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2360 62),Z5495,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3505,Z6772,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),Z4562,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u38 38),(R Z5089 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2548 121),Z5593,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,Z7024,Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z4765 u76 76) u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1953,Z5209,Z1953,Z1953⟩,⟨Z2826,Z5690,Z2826,Z2826⟩,⟨(R (R Z3977 u76 76) u84 84),Z7269,(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u76 76),Z7364,(R u65 Z26 65)⟩,⟨Z1076,(R Z4810 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5233,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z5726 u38 38),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4211 u38 38),Z7705,(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R (R Z4915 u14 14) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2173 108),(R Z5432 u38 38),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,Z5864,Z3326,Z3326⟩⟩,⟨⟨Z557,Z4458,Z557,Z557⟩,⟨(R u127 Z1589 127),(R (R Z5007 u14 14) u38 38),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2431,Z5525,Z2431,Z2431⟩,⟨Z3579,(R (R Z6837 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z788,Z4662,Z788,Z788⟩,⟨Z1763,(R Z5117 u84 84),Z1763,Z1763⟩,⟨Z2651,Z5626,Z2651,Z2651⟩,⟨Z3806,(R (R Z7126 u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4074 u14 14),(R Z7446 u28 28),(R u65 Z63 65)⟩,⟨(R u82 Z1121 82),(R Z4839 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2021 71),Z5253,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R Z5745 u38 38),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 Z338 7)⟩,⟨Z1378,(R Z4934 u14 14),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5452,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3380,(R (R Z6525 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z635,Z4498,Z635,Z635⟩,⟨Z1638,(R Z5034 u14 14),Z1638,Z1638⟩,⟨(R (R Z2477 u44 44) u64 64),Z5547,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3619,(R (R Z6867 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),Z4710,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5141 u38 38) u84 84),Z1822,Z1822⟩,⟨Z2749,Z5645,Z2749,Z2749⟩,⟨Z3841,Z7179,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4110 u14 14),Z7582,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4861 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z5273,Z2059,Z2059⟩,⟨(R u57 Z3020 57),Z5775,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4354,(R (R Z7810 u52 52) u116 116),(R u65 Z424 65)⟩,⟨Z1469,(R (R Z4968 u14 14) u38 38),Z1469,Z1469⟩,⟨Z2320,Z5481,Z2320,Z2320⟩,⟨Z3443,Z6745,Z3443,Z3443⟩⟩,⟨⟨Z696,(R Z4534 u38 38),Z696,Z696⟩,⟨(R u65 Z1695 65),(R Z5059 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z5575,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3710,Z6965,Z3710,Z3710⟩⟩,⟨⟨Z938,(R (R Z4748 u14 14) u76 76),Z938,Z938⟩,⟨Z1899,(R Z5172 u84 84),Z1899,Z1899⟩,⟨(R u126 Z2800 126),Z5668,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3878,(R Z7238 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4164 u84 84),(R Z7646 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R Z4890 u76 76),Z1217,Z1217⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5304,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3192 62),Z5832,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4403,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1554,(R Z4987 u14 14),Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z5500,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,Z6782,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),Z4580,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5097 u84 84),Z1743,Z1743⟩,⟨Z2560,(R Z5598 u38 38),Z2560,Z2560⟩,⟨Z3763,(R Z7043 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z1028,(R Z4771 u76 76),Z1028,Z1028⟩,⟨Z1959,Z5214,Z1959,Z1959⟩,⟨(R Z2849 u63 63),Z5695,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R Z3989 u76 76),(R (R Z7276 u52 52) u116 116),(R Z3989 u76 76),(R Z3989 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3998 u76 76),(R (R Z7285 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z1049,(R Z4778 u76 76),Z1049,Z1049⟩,⟨Z1966,Z5220,Z1966,Z1966⟩,⟨(R u127 Z2859 127),Z5702,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4180 u84 84),(R (R Z7665 u52 52) u116 116),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z4899 u76 76),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5418,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u127 Z3257 127),Z5841,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z493,Z4416,Z493,Z493⟩,⟨Z1564,(R Z4994 u14 14),Z1564,Z1564⟩,⟨(R u126 Z2393 126),(R Z5510 u38 38),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R (R Z6791 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),Z4638,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R (R Z5104 u38 38) u84 84),Z1752,Z1752⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z5604 u38 38),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3780,Z7062,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u76 76),Z7385,(R u65 Z31 65)⟩,⟨(R Z1098 u18 18),(R Z4822 u76 76),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1993 7),Z5240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2908,(R Z5732 u38 38),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),Z4226,(R (R Z7721 u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R u90 Z1317 90),(R Z4922 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5438,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3339,Z6077,Z3339,Z3339⟩⟩,⟨⟨Z615,(R Z4472 u38 38),Z615,Z615⟩,⟨(R u127 Z1598 127),(R Z5014 u14 14),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),(R Z5532 u38 38),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3596,(R Z6843 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z808 u72 72),Z4678,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R Z1787 u43 43),(R Z5123 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2663 u116 116) u123 123),Z5632,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3825,Z7146,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4090 u14 14),(R (R Z7466 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z4846 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,(R Z5260 u38 38),Z2035,Z2035⟩,⟨(R u57 Z2945 57),Z5762,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4326 u38 38),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R Z1392 u123 123),(R (R Z4955 u14 14) u38 38),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u108 Z2280 108),(R Z5459 u38 38),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3388,(R (R Z6665 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z649,Z4506,Z649,Z649⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5040 u14 14),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u108 Z2485 108),Z5561,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3644,Z6875,Z3644,Z3644⟩⟩,⟨⟨(R u82 Z897 82),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1848,(R (R Z5146 u38 38) u84 84),Z1848,Z1848⟩,⟨(R Z2767 u125 125),(R Z5655 u38 38),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3861,Z7191,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z162,(R Z4130 u84 84),Z7605,Z162⟩,⟨Z1193,(R Z4866 u76 76),Z1193,Z1193⟩,⟨Z2068,Z5288,Z2068,Z2068⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5784,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z436,Z4364,(R (R Z7825 u52 52) u116 116),Z436⟩,⟨Z1487,(R Z4974 u14 14),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z5486,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3470,(R Z6754 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z704 u94 94),(R Z4542 u38 38),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5065 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z5582,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3735,(R Z6995 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4755 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,(R Z5181 u84 84),Z1914,Z1914⟩,⟨(R u126 Z2812 126),Z5682,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3903 u84 84),(R Z7250 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u76 76),(R (R Z7305 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z1058,(R Z4800 u76 76),Z1058,Z1058⟩,⟨Z1972,Z5225,Z1972,Z1972⟩,⟨(R u127 Z2866 127),(R Z5710 u38 38),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z291,Z4200,Z7675,Z291⟩,⟨(R u57 Z1253 57),(R (R Z4907 u14 14) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2136,Z5423,Z2136,Z2136⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5848,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z531,Z4438,Z531,Z531⟩,⟨(R Z1579 u63 63),(R Z4998 u14 14),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2403,Z5515,Z2403,Z2403⟩,⟨Z3531,(R (R Z6816 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),Z4649,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R Z5109 u84 84),Z1756,Z1756⟩,⟨(R (R Z2607 u116 116) u122 122),Z5610,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3786,Z7076,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R Z4056 u14 14),(R (R Z7421 u52 52) u116 116),Z35⟩,⟨(R u82 Z1103 82),(R Z4828 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2007 71),Z5244,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z5736 u38 38),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4237,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1341,(R (R Z4926 u14 14) u38 38),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5443 u38 38),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3353,Z6305,Z3353,Z3353⟩⟩,⟨⟨(R Z623 u14 14),Z4484,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1620,(R Z5018 u14 14),Z1620,Z1620⟩,⟨(R u127 Z2441 127),(R Z5537 u38 38),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3611,(R (R Z6854 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z5128 u84 84),Z1794,Z1794⟩,⟨Z2729,Z5636,Z2729,Z2729⟩,⟨Z3829,(R (R Z7156 u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,(R Z4099 u14 14),Z7476,Z88⟩,⟨(R u71 Z1158 71),(R (R Z4852 u38 38) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,(R Z5264 u38 38),Z2048,Z2048⟩,⟨(R u121 Z2961 121),Z5766,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4338,(R (R Z7780 u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1427,(R Z4960 u14 14),Z1427,Z1427⟩,⟨Z2295,Z5465,Z2295,Z2295⟩,⟨Z3422,Z6725,Z3422,Z3422⟩⟩,⟨⟨Z680,(R Z4522 u38 38),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5045 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,Z5566,Z2495,Z2495⟩,⟨Z3663,Z6895,Z3663,Z3663⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z4738 u14 14) u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u108 Z1859 108),(R Z5153 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2772,(R Z5659 u38 38),Z2772,Z2772⟩,⟨Z3866,Z7196,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4142 u84 84),Z7618,(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,(R Z4880 u76 76),Z1200,Z1200⟩,⟨(R Z2079 u72 72),Z5294,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5820,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4380 u38 38),(R (R Z7846 u52 52) u116 116),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4979 u14 14),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2348,Z5491,Z2348,Z2348⟩,⟨Z3500,Z6761,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z4548 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z5069 u84 84),Z1720,Z1720⟩,⟨(R u121 Z2542 121),Z5590,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,Z7016,Z3754,Z3754⟩⟩,⟨⟨Z969,(R (R Z4762 u76 76) u84 84),Z969,Z969⟩,⟨Z1922,(R Z5188 u84 84),Z1922,Z1922⟩,⟨(R u126 Z2818 126),Z5687,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3967,Z7262,Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u76 76),Z7337,(R u65 Z23 65)⟩,⟨Z1073,(R Z4807 u76 76),Z1073,Z1073⟩,⟨Z1976,Z5230,Z1976,Z1976⟩,⟨Z2878,(R Z5714 u38 38),Z2878,Z2878⟩⟩,⟨⟨(R Z296 u72 72),Z4206,(R Z7691 u28 28),(R Z296 u72 72)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4911 u14 14) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2162 u44 44),Z5428,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3321,Z5858,Z3321,Z3321⟩⟩,⟨⟨Z547,Z4450,Z547,Z547⟩,⟨Z1585,(R (R Z5004 u14 14) u38 38),Z1585,Z1585⟩,⟨(R u107 Z2428 107),(R Z5521 u38 38),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3572,Z6832,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u14 14),Z4657,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1760,(R Z5113 u84 84),Z1760,Z1760⟩,⟨(R Z2635 u52 52),Z5614,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R (R Z7105 u52 52) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4068 u14 14),(R (R Z7442 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R u82 Z1114 82),(R Z4835 u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2016 71),Z5250,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2933 57),(R Z5741 u38 38),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4242,(R Z7748 u28 28),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z4931 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5448,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3375,(R Z6455 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z629,Z4491,Z629,Z629⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5031 u14 14),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z5543,Z2463,Z2463⟩,⟨Z3616,Z6863,Z3616,Z3616⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4699,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1814,(R Z5135 u84 84),Z1814,Z1814⟩,⟨Z2741,Z5641,Z2741,Z2741⟩,⟨Z3835,Z7162,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4104 u14 14),(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4856 u38 38) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u38 38),Z5270,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5771,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4346,Z7786,(R u65 Z418 65)⟩,⟨Z1450,(R Z4964 u14 14),Z1450,Z1450⟩,⟨Z2313,Z5469,Z2313,Z2313⟩,⟨Z3430,Z6741,Z3430,Z3430⟩⟩,⟨⟨Z689,(R Z4530 u38 38),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5052 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z5570,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R (R Z6915 u52 52) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z922,(R (R Z4745 u14 14) u76 76),Z922,Z922⟩,⟨Z1885,(R Z5166 u84 84),Z1885,Z1885⟩,⟨(R u62 Z2783 62),Z5665,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3875,Z7221,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4152 u84 84),(R Z7633 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1207,(R Z4886 u76 76),Z1207,Z1207⟩,⟨Z2083,Z5300,Z2083,Z2083⟩,⟨(R u62 Z3182 62),Z5825,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4394,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1515 62),(R Z4984 u14 14),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2377 126),Z5496,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3509,Z6773,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),Z4564,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,(R (R Z5091 u38 38) u84 84),Z1739,Z1739⟩,⟨(R u121 Z2550 121),Z5594,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3759,(R (R Z7025 u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z4766 u76 76) u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1954,Z5210,Z1954,Z1954⟩,⟨Z2828,Z5691,Z2828,Z2828⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7270 u52 52) u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4030 u76 76),Z7367,(R u65 Z27 65)⟩,⟨Z1078,(R Z4811 u76 76),Z1078,Z1078⟩,⟨(R u7 Z1986 7),Z5235,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z5727 u38 38),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4212 u38 38),(R (R Z7710 u52 52) u116 116),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R Z4916 u14 14) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2175 108),Z5433,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3327,Z5866,Z3327,Z3327⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4460,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u127 Z1592 127),(R (R Z5008 u14 14) u38 38),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u107 Z2432 107),Z5526,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3589,(R Z6839 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z794,Z4666,Z794,Z794⟩,⟨Z1764,(R Z5119 u84 84),Z1764,Z1764⟩,⟨Z2652,Z5627,Z2652,Z2652⟩,⟨Z3809,(R Z7130 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4076 u14 14),(R Z7447 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1126 u94 94),(R Z4842 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5254,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z5747 u38 38),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4316,(R Z7754 u28 28),(R u7 Z339 7)⟩,⟨Z1379,(R Z4935 u14 14),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5454 u38 38),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3382,(R (R Z6527 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z641,Z4501,Z641,Z641⟩,⟨Z1640,(R Z5036 u14 14),Z1640,Z1640⟩,⟨(R Z2478 u64 64),Z5548,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3620,Z6869,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),Z4712,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R (R Z5142 u38 38) u84 84),Z1825,Z1825⟩,⟨Z2757,Z5647,Z2757,Z2757⟩,⟨Z3854,Z7182,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4112 u14 14),(R (R Z7586 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R Z4862 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5274,Z2061,Z2061⟩,⟨(R u57 Z3022 57),Z5776,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R (R Z7815 u52 52) u116 116),(R u65 Z427 65)⟩,⟨Z1470,(R Z4969 u14 14),Z1470,Z1470⟩,⟨Z2325,Z5482,Z2325,Z2325⟩,⟨Z3445,(R (R Z6746 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z699 u94 94),(R Z4535 u38 38),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5060 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z5577,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,(R (R Z6969 u52 52) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z940,(R (R Z4749 u14 14) u76 76),Z940,Z940⟩,⟨Z1900,(R Z5174 u84 84),Z1900,Z1900⟩,⟨(R u126 Z2803 126),Z5669,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3879,Z7242,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4168 u84 84),(R Z7647 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R Z4891 u76 76),Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z5305,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3193 62),Z5833,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z484,Z4408,Z484,Z484⟩,⟨Z1555,(R Z4988 u14 14),Z1555,Z1555⟩,⟨(R u126 Z2386 126),Z5503,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z6783 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),Z4582,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R Z5098 u84 84),Z1744,Z1744⟩,⟨Z2566,(R Z5600 u38 38),Z2566,Z2566⟩,⟨Z3764,Z7047,Z3764,Z3764⟩⟩,⟨⟨Z1032,(R Z4772 u76 76),Z1032,Z1032⟩,⟨Z1961,Z5215,Z1961,Z1961⟩,⟨(R Z2851 u63 63),Z5696,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z3990 u76 76),Z7278,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3999 u76 76),(R (R Z7290 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z1051,(R Z4780 u76 76),Z1051,Z1051⟩,⟨Z1968,Z5222,Z1968,Z1968⟩,⟨(R u127 Z2860 127),Z5703,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4182 u84 84),Z7667,(R Z270 u38 38)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z4901 u76 76),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5419,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5844,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z514,Z4422,Z514,Z514⟩,⟨Z1574,(R Z4995 u14 14),Z1574,Z1574⟩,⟨(R u126 Z2394 126),Z5511,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,(R Z6808 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z745 71),Z4640,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z5105 u84 84),Z1753,Z1753⟩,⟨(R u82 Z2593 82),(R Z5605 u38 38),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3782,Z7069,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4044 u76 76),(R (R Z7386 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z1100,(R Z4824 u76 76),Z1100,Z1100⟩,⟨(R u7 Z1995 7),Z5241,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,(R Z5733 u38 38),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z327 71),Z4228,(R (R Z7725 u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4923 u14 14),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5439,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3341,Z6079,Z3341,Z3341⟩⟩,⟨⟨Z618,Z4474,Z618,Z618⟩,⟨Z1600,(R Z5015 u14 14),Z1600,Z1600⟩,⟨(R u107 Z2438 107),(R Z5534 u38 38),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3604,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3604,Z3604⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4680,(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R Z1789 u43 43),(R Z5124 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2664 u116 116) u123 123),Z5633,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3826,(R (R Z7150 u52 52) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4092 u14 14),Z7468,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1143 7),(R Z4847 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,(R Z5261 u38 38),Z2036,Z2036⟩,⟨(R u57 Z2946 57),Z5763,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4328 u38 38),Z7769,(R u7 Z344 7)⟩,⟨(R Z1393 u123 123),(R Z4956 u14 14),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u108 Z2282 108),(R Z5460 u38 38),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3390,(R (R Z6667 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z650,Z4508,Z650,Z650⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5042 u14 14),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u108 Z2487 108),Z5562,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3651,(R (R Z6876 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4734 u14 14) u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u108 Z1853 108),(R Z5149 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2769 u125 125),(R Z5656 u38 38),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3862,(R Z7192 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,(R Z4136 u84 84),(R (R Z7610 u52 52) u116 116),Z164⟩,⟨Z1195,(R Z4876 u76 76),Z1195,Z1195⟩,⟨Z2070,Z5289,Z2070,Z2070⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5786,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z440,Z4374,(R (R Z7830 u52 52) u116 116),Z440⟩,⟨Z1490,(R Z4975 u14 14),Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z5488,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,Z6755,Z3471,Z3471⟩⟩,⟨⟨Z705,(R Z4543 u38 38),Z705,Z705⟩,⟨Z1706,(R Z5066 u84 84),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z5584,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4757 u38 38) u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R Z5183 u84 84),Z1919,Z1919⟩,⟨(R u126 Z2813 126),Z5683,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3915,(R Z7251 u28 28),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u38 38) u76 76),Z7326,(R u65 Z20 65)⟩,⟨Z1067,(R Z4801 u76 76),Z1067,Z1067⟩,⟨Z1973,Z5227,Z1973,Z1973⟩,⟨(R u127 Z2868 127),(R Z5711 u38 38),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z293,Z4201,(R (R Z7676 u52 52) u116 116),Z293⟩,⟨(R u57 Z1254 57),(R (R Z4908 u14 14) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2141,Z5424,Z2141,Z2141⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5850,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u107 Z535 107),Z4442,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1581,(R Z4999 u14 14),Z1581,Z1581⟩,⟨Z2405,Z5516,Z2405,Z2405⟩,⟨Z3534,Z6823,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),Z4650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z5110 u84 84),Z1757,Z1757⟩,⟨Z2613,Z5611,Z2613,Z2613⟩,⟨Z3787,Z7079,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4062 u14 14),Z7428,(R u1 Z36 1)⟩,⟨Z1106,(R Z4831 u76 76),Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z5245,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2928 u128 128),(R Z5738 u38 38),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4238,(R Z7741 u28 28),(R u71 Z331 71)⟩,⟨Z1358,(R Z4927 u14 14),Z1358,Z1358⟩,⟨(R u107 Z2226 107),Z5444,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3357,Z6307,Z3357,Z3357⟩⟩,⟨⟨Z625,Z4486,Z625,Z625⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5019 u14 14),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z5538 u38 38),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3613,Z6856,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z827 1),Z4695,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1799 107),(R Z5130 u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2731,Z5638,Z2731,Z2731⟩,⟨Z3830,Z7158,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4100 u14 14),(R (R Z7477 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4853 u38 38) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2050,(R Z5265 u38 38),Z2050,Z2050⟩,⟨(R u121 Z2962 121),Z5768,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4340,Z7782,(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),(R Z4961 u14 14),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2300,Z5466,Z2300,Z2300⟩,⟨Z3424,(R (R Z6729 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z682,(R Z4526 u38 38),Z682,Z682⟩,⟨(R u1 Z1669 1),(R Z5048 u14 14),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u108 Z2498 108),Z5567,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3665,(R (R Z6899 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z4739 u14 14) u76 76),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u108 Z1862 108),(R Z5154 u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2774 62),(R Z5660 u38 38),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3868,Z7199,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4146 u38 38) u84 84),Z7620,(R (R Z191 u76 76) u84 84)⟩,⟨Z1201,(R Z4883 u76 76),Z1201,Z1201⟩,⟨(R Z2080 u72 72),Z5295,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5821,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),Z4382,(R (R Z7852 u52 52) u116 116),(R Z462 u14 14)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4980 u14 14) u38 38),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z5492,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R (R Z6762 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z4558,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z5070 u84 84),Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z5591,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,(R (R Z7020 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z976,(R (R Z4763 u76 76) u84 84),Z976,Z976⟩,⟨Z1923,(R Z5190 u84 84),Z1923,Z1923⟩,⟨Z2821,Z5688,Z2821,Z2821⟩,⟨(R (R Z3974 u14 14) u76 76),Z7265,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4022 u76 76),Z7347,(R u65 Z24 65)⟩,⟨Z1074,(R Z4808 u76 76),Z1074,Z1074⟩,⟨Z1977,Z5231,Z1977,Z1977⟩,⟨Z2888,(R Z5715 u38 38),Z2888,Z2888⟩⟩,⟨⟨Z298,(R Z4209 u38 38),(R (R (R Z7695 u28 28) u52 52) u116 116),Z298⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4913 u14 14) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2164 108),Z5429,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,Z5860,Z3322,Z3322⟩⟩,⟨⟨Z548,Z4451,Z548,Z548⟩,⟨(R u127 Z1586 127),(R (R Z5005 u14 14) u38 38),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2429,Z5522,Z2429,Z2429⟩,⟨Z3574,Z6833,Z3574,Z3574⟩⟩,⟨⟨(R Z780 u14 14),Z4658,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1761,(R Z5115 u84 84),Z1761,Z1761⟩,⟨(R Z2637 u52 52),Z5615,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3803,Z7112,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4070 u14 14),(R Z7444 u28 28),(R u1 Z44 1)⟩,⟨(R u82 Z1115 82),(R Z4836 u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2018 71),Z5251,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),(R Z5743 u38 38),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4244,(R Z7749 u28 28),(R u7 Z336 7)⟩,⟨Z1372,(R Z4932 u14 14),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5450,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3376,(R Z6493 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z631,Z4492,Z631,Z631⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5032 u14 14),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2469,Z5544,Z2469,Z2469⟩,⟨Z3617,Z6864,Z3617,Z3617⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4700,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1818,(R (R Z5138 u38 38) u84 84),Z1818,Z1818⟩,⟨Z2744,Z5643,Z2744,Z2744⟩,⟨Z3837,(R (R Z7165 u52 52) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4106 u14 14),Z7572,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4857 u38 38) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,Z5271,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5772,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4348,(R (R Z7801 u52 52) u116 116),(R u65 Z421 65)⟩,⟨Z1461,(R Z4966 u14 14),Z1461,Z1461⟩,⟨Z2316,Z5470,Z2316,Z2316⟩,⟨Z3437,Z6742,Z3437,Z3437⟩⟩,⟨⟨Z691,(R Z4531 u38 38),Z691,Z691⟩,⟨(R u65 Z1692 65),(R Z5054 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z5573,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,Z6926,Z3707,Z3707⟩⟩,⟨⟨Z924,(R (R Z4746 u14 14) u76 76),Z924,Z924⟩,⟨Z1888,(R Z5168 u84 84),Z1888,Z1888⟩,⟨(R u62 Z2787 62),Z5666,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3876,(R (R Z7225 u52 52) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4158 u84 84),Z7637,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R Z4887 u76 76),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z5301,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3183 62),Z5826,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z473,Z4396,Z473,Z473⟩,⟨(R (R Z1521 u14 14) u26 26),(R Z4985 u14 14),(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩,⟨(R u126 Z2380 126),Z5497,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3510,(R (R Z6777 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z722 7),Z4566,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R Z5095 u84 84),Z1740,Z1740⟩,⟨(R u121 Z2551 121),Z5595,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3760,Z7040,Z3760,Z3760⟩⟩,⟨⟨Z1023,(R Z4769 u76 76),Z1023,Z1023⟩,⟨Z1955,(R Z5211 u38 38),Z1955,Z1955⟩,⟨Z2829,Z5693,Z2829,Z2829⟩,⟨(R (R Z3979 u76 76) u84 84),Z7273,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4034 u76 76),Z7370,(R u65 Z28 65)⟩,⟨Z1079,(R Z4814 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5236 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2902 u64 64),(R Z5728 u38 38),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4214,Z7712,(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R (R Z4917 u14 14) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2177 108),Z5435,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,Z5869,Z3333,Z3333⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4462,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u127 Z1594 127),(R (R Z5009 u14 14) u38 38),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5528,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3591,(R Z6840 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z800,Z4668,Z800,Z800⟩,⟨Z1766,(R Z5120 u84 84),Z1766,Z1766⟩,⟨Z2655,Z5628,Z2655,Z2655⟩,⟨Z3818,(R Z7131 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4080 u14 14) u38 38),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z4843 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5255,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),(R Z5748 u38 38),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4318,(R Z7756 u28 28),(R u7 Z340 7)⟩,⟨(R Z1389 u123 123),(R Z4952 u14 14),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5456 u38 38),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3384,(R (R (R Z6561 u28 28) u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z644,Z4502,Z644,Z644⟩,⟨Z1649,(R Z5037 u14 14),Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),Z5549,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3632,Z6871,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R (R Z5143 u38 38) u84 84),Z1831,Z1831⟩,⟨Z2758,Z5648,Z2758,Z2758⟩,⟨Z3858,Z7185,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z158,(R Z4114 u14 14),(R Z7591 u28 28),Z158⟩,⟨(R u71 Z1175 71),(R Z4863 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,Z5275,Z2062,Z2062⟩,⟨(R u57 Z3033 57),Z5777,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4358,(R (R Z7817 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1471,(R Z4971 u14 14),Z1471,Z1471⟩,⟨Z2332,Z5483,Z2332,Z2332⟩,⟨Z3446,Z6749,Z3446,Z3446⟩⟩,⟨⟨(R Z701 u94 94),(R Z4538 u38 38),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5061 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z5578,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z6976,Z3713,Z3713⟩⟩,⟨⟨Z942,(R (R Z4751 u76 76) u84 84),Z942,Z942⟩,⟨Z1902,(R Z5175 u84 84),Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z5670,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3881,(R (R Z7246 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4170 u84 84),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z4892 u76 76),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u121 Z2117 121),Z5307,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 Z3194 62) u64 64),Z5835,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4410,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1556,(R Z4989 u14 14),Z1556,Z1556⟩,⟨(R u126 Z2388 126),Z5504,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z6786,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),Z4584,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z5099 u84 84),Z1746,Z1746⟩,⟨(R Z2581 u52 52),(R Z5601 u38 38),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3775,Z7048,Z3775,Z3775⟩⟩,⟨⟨Z1041,(R (R Z4773 u38 38) u76 76),Z1041,Z1041⟩,⟨Z1962,Z5216,Z1962,Z1962⟩,⟨Z2852,Z5698,Z2852,Z2852⟩,⟨(R Z3991 u76 76),Z7280,(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4000 u76 76),Z7301,(R u1 Z15 1)⟩,⟨Z1054,(R Z4781 u76 76),Z1054,Z1054⟩,⟨Z1969,Z5223,Z1969,Z1969⟩,⟨(R u127 Z2862 127),Z5705,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4184 u84 84),(R (R Z7671 u52 52) u116 116),(R (R Z271 u14 14) u38 38)⟩,⟨Z1235,(R (R Z4904 u14 14) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5420 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5845,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4426 u38 38),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1577 u63 63),(R Z4996 u14 14),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2396,Z5513,Z2396,Z2396⟩,⟨Z3528,Z6811,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),Z4642,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R Z5107 u84 84),Z1754,Z1754⟩,⟨(R u82 Z2596 82),(R Z5606 u38 38),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3783,Z7071,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4050 u14 14) u84 84),(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨(R Z1101 u18 18),(R Z4826 u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1996 7),Z5242,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,(R Z5734 u38 38),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R (R Z7732 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z4924 u14 14),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5440,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3351,(R Z6195 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z620 u14 14),Z4476,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1606,(R Z5016 u14 14),Z1606,Z1606⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5535 u38 38),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3608,Z6849,Z3608,Z3608⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4682,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1791 u43 43),(R Z5125 u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2665 u123 123),Z5634,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3827,Z7152,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4094 u14 14),(R (R Z7472 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R Z4849 u38 38) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,(R Z5262 u38 38),Z2038,Z2038⟩,⟨(R u57 Z2947 57),Z5764,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4330,Z7770,Z387⟩,⟨(R u90 Z1421 90),(R Z4958 u14 14),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2285 108),(R Z5461 u38 38),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3413,(R Z6721 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z651,(R Z4514 u38 38),Z651,Z651⟩,⟨Z1659,(R Z5043 u14 14),Z1659,Z1659⟩,⟨(R u108 Z2491 108),Z5563,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3653,(R (R Z6881 u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4736 u14 14) u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u108 Z1855 108),(R Z5150 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2770 u125 125),(R Z5657 u38 38),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3863,Z7194,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4138 u84 84),Z7612,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1197,(R Z4877 u76 76),Z1197,Z1197⟩,⟨Z2073,Z5290,Z2073,Z2073⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z5817,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z444,Z4376,Z7834,Z444⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4976 u14 14),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z5489,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,Z6757,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4544 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5067 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z5587 u38 38),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,Z7003,Z3738,Z3738⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4760 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R Z5185 u84 84),Z1920,Z1920⟩,⟨(R u126 Z2815 126),Z5684,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3935,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4008 u38 38) u76 76),(R (R Z7330 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z1070,(R (R Z4802 u38 38) u76 76),Z1070,Z1070⟩,⟨Z1974,Z5228,Z1974,Z1974⟩,⟨(R u127 Z2869 127),(R Z5712 u38 38),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4203,(R (R Z7685 u52 52) u116 116),(R Z294 u72 72)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4909 u14 14) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2157 u44 44),Z5425,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3317,Z5855,Z3317,Z3317⟩⟩,⟨⟨(R u107 Z538 107),Z4446,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1582,(R Z5000 u14 14),Z1582,Z1582⟩,⟨(R Z2423 u43 43),Z5518,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R (R Z6827 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z758,Z4651,Z758,Z758⟩,⟨Z1758,(R Z5111 u84 84),Z1758,Z1758⟩,⟨Z2632,Z5612,Z2632,Z2632⟩,⟨Z3789,(R (R Z7080 u52 52) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4064 u14 14),(R Z7434 u28 28),(R u1 Z37 1)⟩,⟨(R u82 Z1108 82),(R Z4832 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2012 71),(R Z5247 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z5739 u38 38),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4239,(R Z7743 u28 28),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R Z4929 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2228 107),Z5446,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3372,Z6405,Z3372,Z3372⟩⟩,⟨⟨Z626,Z4489,Z626,Z626⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5029 u14 14),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5539 u38 38),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3614,Z6860,Z3614,Z3614⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4696,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u107 Z1802 107),(R Z5131 u84 84),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2735,Z5639,Z2735,Z2735⟩,⟨Z3831,Z7160,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4102 u14 14),(R (R Z7481 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4854 u38 38) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2052 u38 38),(R Z5266 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2963 121),Z5769,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4342,Z7784,(R u1 Z402 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4962 u14 14),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2304,Z5467,Z2304,Z2304⟩,⟨Z3425,Z6737,Z3425,Z3425⟩⟩,⟨⟨Z683,(R Z4528 u38 38),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5049 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u128 128),Z5568,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3670,Z6909,Z3670,Z3670⟩⟩,⟨⟨Z917,(R (R Z4741 u14 14) u76 76),Z917,Z917⟩,⟨(R Z1867 u116 116),(R Z5155 u84 84),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 Z2777 62),(R Z5661 u38 38),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,(R (R Z7200 u52 52) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4148 u38 38) u84 84),(R (R Z7621 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R Z4884 u76 76),Z1203,Z1203⟩,⟨(R Z2081 u72 72),Z5296,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5823,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z464 u26 26),Z4384,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1504 62),(R Z4981 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2354 62),Z5494,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,Z6763,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),Z4560,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R Z5071 u84 84),Z1732,Z1732⟩,⟨(R u121 Z2547 121),Z5592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,Z7022,Z3757,Z3757⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z4764 u76 76) u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1952,Z5208,Z1952,Z1952⟩,⟨Z2825,Z5689,Z2825,Z2825⟩,⟨(R (R Z3976 u14 14) u76 76),Z7266,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u76 76),(R Z7356 u28 28),(R u65 Z25 65)⟩,⟨Z1075,(R Z4809 u76 76),Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5232,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2894,(R Z5725 u38 38),Z2894,Z2894⟩⟩,⟨⟨(R u7 Z304 7),(R Z4210 u38 38),Z7699,(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),(R (R Z4914 u14 14) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2167,Z5431,Z2167,Z2167⟩,⟨Z3325,Z5863,Z3325,Z3325⟩⟩,⟨⟨Z551,Z4454,Z551,Z551⟩,⟨(R u127 Z1588 127),(R (R Z5006 u14 14) u38 38),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),Z5524,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3575,Z6834,Z3575,Z3575⟩⟩,⟨⟨Z787,Z4659,Z787,Z787⟩,⟨Z1762,(R (R Z5116 u38 38) u84 84),Z1762,Z1762⟩,⟨(R Z2638 u52 52),Z5625,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3805,Z7122,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4072 u14 14),(R Z7445 u28 28),(R u65 Z62 65)⟩,⟨Z1118,(R (R Z4838 u38 38) u76 76),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z5252,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z5744 u38 38),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4246,(R Z7751 u28 28),(R u7 Z337 7)⟩,⟨Z1373,(R Z4933 u14 14),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5451,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3378,(R Z6495 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z632,Z4494,Z632,Z632⟩,⟨Z1637,(R Z5033 u14 14),Z1637,Z1637⟩,⟨(R (R Z2475 u44 44) u64 64),Z5545,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3618,Z6866,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R Z5140 u38 38) u84 84),Z1819,Z1819⟩,⟨Z2748,Z5644,Z2748,Z2748⟩,⟨Z3839,(R (R Z7170 u52 52) u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4108 u14 14),(R Z7578 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R Z4860 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z5272,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5774,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4352,(R (R Z7806 u52 52) u116 116),(R u65 Z422 65)⟩,⟨Z1464,(R Z4967 u14 14),Z1464,Z1464⟩,⟨Z2318,Z5471,Z2318,Z2318⟩,⟨Z3441,Z6743,Z3441,Z3441⟩⟩,⟨⟨Z693,(R Z4532 u38 38),Z693,Z693⟩,⟨(R u65 Z1694 65),(R Z5058 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z5574,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,Z6940,Z3708,Z3708⟩⟩,⟨⟨Z926,(R (R Z4747 u14 14) u76 76),Z926,Z926⟩,⟨(R Z1894 u38 38),(R Z5169 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u62 Z2790 62),Z5667,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3877,Z7232,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4162 u84 84),(R (R Z7641 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1212,(R Z4889 u76 76),Z1212,Z1212⟩,⟨(R u57 Z2100 57),Z5303,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3191 62),Z5829,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4400,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,(R Z4986 u14 14),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z5499,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,Z6780,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),Z4578,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z5096 u84 84),Z1741,Z1741⟩,⟨Z2556,Z5596,Z2556,Z2556⟩,⟨Z3762,Z7042,Z3762,Z3762⟩⟩,⟨⟨Z1025,(R Z4770 u76 76),Z1025,Z1025⟩,⟨Z1956,Z5212,Z1956,Z1956⟩,⟨Z2831,Z5694,Z2831,Z2831⟩,⟨(R (R Z3980 u76 76) u84 84),Z7275,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4036 u76 76),Z7377,(R u65 Z29 65)⟩,⟨Z1080,(R Z4819 u76 76),Z1080,Z1080⟩,⟨(R u7 Z1990 7),Z5237,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z5729 u38 38),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4216,(R (R Z7716 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R Z4918 u14 14) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),Z5436,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3335,Z6009,Z3335,Z3335⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4464,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u127 Z1595 127),(R (R Z5010 u14 14) u38 38),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u107 Z2434 107),Z5529,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3593,(R Z6841 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4675,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1768,(R Z5121 u84 84),Z1768,Z1768⟩,⟨(R (R Z2660 u116 116) u123 123),Z5629,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3821,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4082 u14 14),Z7455,(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z4844 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z5256,Z2024,Z2024⟩,⟨(R u57 Z2943 57),(R Z5750 u38 38),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4321,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 Z341 7)⟩,⟨(R Z1390 u123 123),(R Z4953 u14 14),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5457 u38 38),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3385,Z6577,Z3385,Z3385⟩⟩,⟨⟨Z646,Z4503,Z646,Z646⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5038 u14 14),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5559,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3635,(R (R Z6872 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z856 65),Z4722,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5144 u38 38) u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2761,Z5650,Z2761,Z2761⟩,⟨Z3859,(R (R Z7186 u52 52) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z159,(R Z4116 u14 14),(R (R (R Z7595 u28 28) u52 52) u116 116),Z159⟩,⟨Z1182,(R Z4864 u76 76),Z1182,Z1182⟩,⟨Z2064,Z5285,Z2064,Z2064⟩,⟨Z3071,Z5780,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),Z4360,Z7818,(R u65 Z430 65)⟩,⟨Z1472,(R Z4972 u14 14),Z1472,Z1472⟩,⟨Z2334,Z5484,Z2334,Z2334⟩,⟨Z3447,Z6751,Z3447,Z3447⟩⟩,⟨⟨(R Z702 u94 94),(R Z4539 u38 38),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5062 u38 38) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z5579,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3715,(R Z6982 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z958,(R (R Z4753 u76 76) u84 84),Z958,Z958⟩,⟨Z1903,(R Z5179 u84 84),Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z5680,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z3895 u76 76),(R Z7248 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R Z4172 u84 84),Z7654,Z247⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4896 u76 76),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u121 Z2119 121),Z5308,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z5839,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4412,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1558,(R (R Z4991 u14 14) u38 38),Z1558,Z1558⟩,⟨(R u126 Z2390 126),Z5506,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z6787,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),Z4622,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,(R Z5100 u84 84),Z1750,Z1750⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z5602 u38 38),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3776,Z7050,Z3776,Z3776⟩⟩,⟨⟨Z1046,(R Z4774 u76 76),Z1046,Z1046⟩,⟨Z1963,Z5218,Z1963,Z1963⟩,⟨(R u127 Z2853 127),Z5699,(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z3994 u76 76),(R (R Z7281 u52 52) u116 116),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33523 ok33523)
