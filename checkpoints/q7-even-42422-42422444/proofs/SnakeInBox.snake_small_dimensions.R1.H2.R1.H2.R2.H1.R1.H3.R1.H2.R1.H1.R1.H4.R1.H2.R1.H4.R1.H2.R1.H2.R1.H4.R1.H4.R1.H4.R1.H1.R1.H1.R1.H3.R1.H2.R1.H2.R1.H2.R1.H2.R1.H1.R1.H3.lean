import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 7453232287984164061210) (lf 90117)) (node (lf 2885984291) (lf 126457528238091) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588751548590) (lf 9371810780636921724982) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 141302345490641) (lf 855771894291628040) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 614411) (lf 3490145) (lf 7674755349754201849888) (lf 614411)) (node (lf 127555161342116) (lf 15302230040) (lf 127555161342116) (lf 127555161342116)) (node (lf 47834058006599) (lf 9371981919621785370682) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040681643) (lf 1071984262045827080) (lf 16040681643) (lf 16040681643))) (node (node (lf 3422724115) (lf 126452897726488) (lf 936856486981271620) (lf 3422724115)) (node (lf 3557187603) (lf 1144014372453990454) (lf 3557187603) (lf 3557187603)) (node (lf 16040730831) (lf 123158993305686) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7674728317161321299980) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 100061329932299) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184565) (lf 8486322028001467220020) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224209946) (lf 134703328313412) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 1044916484390305812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597573) (lf 3375425) (lf 936849887898239002) (lf 1597573)) (node (lf 1315079680977813508) (lf 15301926998) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 106115691323553) (lf 1026937275487518774) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 101166210138120) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 828755801064947750) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1144016568389681176) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 981890277923536960) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718415) (lf 8781316788803793485836) (lf 17114718415) (lf 17114718415))) (node (node (lf 29138736029715) (lf 13691617415) (lf 8191237178713918963774) (lf 29138736029715)) (node (lf 29140480991253) (lf 1144019870012129344) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329751184) (lf 1026943874570649684) (lf 123159329751184) (lf 123159329751184)) (node (lf 17249018041) (lf 7231799298206673846292) (lf 17249018041) (lf 17249018041))) (node (node (lf 12684894349) (lf 112162668757003) (lf 12684894349) (lf 12684894349)) (node (lf 105015911211163) (lf 98961818452020) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 76970511663112) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 828750302432985110) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 7674584212968361459744) (lf 4630585349)) (node (lf 125905692565637) (lf 1144034161448697946) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 9371981917422762115126) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 999895880608120840) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 11543830539) (lf 999890383050162214) (lf 1695889)) (node (lf 3154468903) (lf 139646433148952) (lf 3154468903) (lf 3154468903)) (node (lf 13893198019) (lf 13690912840) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 828750301761896460) (lf 974899) (lf 974899))) (node (node (lf 47830433718291) (lf 136350985707640) (lf 8560289157077627813956) (lf 47830433718291)) (node (lf 34638307581975) (lf 139651668344958) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647172) (lf 9371954915616207143002) (lf 186922681647172) (lf 186922681647172)) (node (lf 141304358887615) (lf 8560009907512451268628) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375596059) (lf 105558888153099) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 1035926877187522612) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 936830091722391560) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 765694404723032086) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3490133) (lf 909828290536620064) (lf 188423)) (node (lf 15503581351) (lf 139653278580747) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 1008918479200059450) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166999206) (lf 909834881834975240) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 2214731785) (lf 100064618266648) (lf 999900284157935664) (lf 2214731785)) (node (lf 1450033) (lf 1008905284121002036) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 139646433149000) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 7010528436916257636364) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 981883680853491723) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1144034163663290458) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 134701314785288) (lf 65427317907479) (lf 65427317907479)) (node (lf 17248821441) (lf 8560081965106489327636) (lf 17248821441) (lf 17248821441))) (node (node (lf 35736342700049) (lf 123154362794056) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691405487) (lf 837769592020877366) (lf 106115691405487) (lf 106115691405487)) (node (lf 9371954918371161129118) (lf 999881586956746760) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 765696603746287642) (lf 548871)) (node (lf 6644097059) (lf 116554004594699) (lf 6644097059) (lf 6644097059)) (node (lf 9371806279240076607646) (lf 125356539969590) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709890896033) (lf 936836688792256520) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1663115) (lf 3457383) (lf 828753601907441700) (lf 1663115)) (node (lf 1400875) (lf 125356405587992) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 125357211058240) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973564586) (lf 6051198665889813790732) (lf 15973564586) (lf 15973564586))) (node (node (lf 5570224147) (lf 136348770959384) (lf 111063023042630) (lf 5570224147)) (node (lf 3959840787) (lf 981886984891613242) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 125358956970074) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 1071933684510670860) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 1008906378532012043) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8043618184630142189620) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 134705073340486) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 8560226080294565445652) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3522881) (lf 7674701303260138422298) (lf 1597575)) (node (lf 12148056227) (lf 126450683002891) (lf 12148056227) (lf 12148056227)) (node (lf 106115557171361) (lf 1008906378532274230) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859779) (lf 999890383049900040) (lf 1859779) (lf 1859779))) (node (node (lf 647185) (lf 3506553) (lf 882806693175001126) (lf 647185)) (node (lf 103915460059277) (lf 1035933474257109016) (lf 103915460059277) (lf 103915460059277)) (node (lf 12101532526851584983048) (lf 8265123235300205346880) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 909417) (lf 7010438364923710062604) (lf 909417) (lf 909417))) (node (node (lf 10182836929063844724740) (lf 116559776407636) (lf 8560199081786545356862) (lf 10182836929063844724740)) (node (lf 169328347742228) (lf 123156845822024) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107603027) (lf 9372062998708729348180) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 8559964871516177481748) (lf 2105565) (lf 2105565))) (node (node (lf 990879889287708812) (lf 981886982408585274) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 846779546229620890) (lf 1144013269854912564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 1044912086343319560) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 7674566193072293806102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 7674593220167616217120) (lf 2483200005)) (node (lf 30239724199971) (lf 1035951066443415563) (lf 30239724199971) (lf 30239724199971)) (node (lf 5033746499) (lf 7822284280641524072506) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 12348604424) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302663) (lf 105562176487435) (lf 8781587019075087368230) (lf 1302663)) (node (lf 7449468967) (lf 125359358738456) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 136353133035592) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 8191075021639542636556) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832446984211) (lf 837768495797583924) (lf 1071971067906097222) (lf 47832446984211)) (node (lf 11437512780695877238806) (lf 125358554054740) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 186922681532436) (lf 9371981937213971415130) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204310257855) (lf 7674584206371291693076) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805829787) (lf 125357210992651) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956091) (lf 8486484157588052852788) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 693636807732150280) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 855785094336987158) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3424599) (lf 1071957877122252832) (lf 1368199)) (node (lf 11879637157) (lf 1117019160754192486) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182403) (lf 1144026468021420090) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 1071964470836232200) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 9060286488) (lf 8191237171017337569328) (lf 5436088337)) (node (lf 11879702701) (lf 1144013272942362676) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 1144034160575987784) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 8560054939110678544396) (lf 2023543) (lf 2023543))) (node (node (lf 1261021641035644936) (lf 1116991672695062580) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925158) (lf 126459139424358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 134704133701640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884619280) (lf 15301959752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691372703) (lf 8486340043499488362550) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 765696601867108360) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 936831191234428950) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 8560054946807259938842) (lf 286739)) (node (lf 15235063971) (lf 1035944471588290644) (lf 15235063971) (lf 15235063971)) (node (lf 175926223028256) (lf 112162400550966) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345375905) (lf 792723697592205320) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1206973497100812292) (lf 3482023) (lf 101166076182564) (lf 1206973497100812292)) (node (lf 11745468587) (lf 981884780365135896) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 981896881838440512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927759) (lf 828743704692031500) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 100067101294603) (lf 130854232637510) (lf 14161191059)) (node (lf 12148170899) (lf 1144016571477246010) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 1117015866581385312) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161192) (lf 8781559983183671934988) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12684894363) (lf 1116992772206690358) (lf 12684894363) (lf 12684894363)) (node (lf 1414164371814563866) (lf 864790089333997620) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410684874907) (lf 693631310173929480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3227973) (lf 909811792090808346) (lf 1335443)) (node (lf 125906229436579) (lf 1008926169741606923) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 1026940574022451254) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474179749) (lf 93463186325512) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385055) (lf 3416479) (lf 999900283486847014) (lf 385055)) (node (lf 846773498580123788) (lf 15301410840) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12175256455500754599946) (lf 1026943873228472384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449944113) (lf 7674521151578461880332) (lf 7449944113) (lf 7449944113))) (node (node (lf 117110136283283) (lf 123156846141536) (lf 8560289153779092930622) (lf 117110136283283)) (node (lf 101716973625493) (lf 139649520484424) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 1144037459110920278) (lf 6107586627) (lf 6107586627)) (node (lf 140753864720572) (lf 6051252713483388846100) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 990895282853150860) (lf 1116994971229945914) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12685107373) (lf 125358017249332) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 738671705165299720) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 738672806958759958) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 828759099197227040) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1144037459110920203) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 8486367067296275890234) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 127555697704968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695903) (lf 123154362793995) (lf 936849888971980842) (lf 1695903)) (node (lf 12819243183) (lf 136354743648280) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 125358553333832) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 828753600296828940) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 864790088797028363) (lf 8781695128555888640080) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 123156845822038) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 1144039664711090272) (lf 14832804037) (lf 14832804037)) (node (lf 1153061708849987774) (lf 7674593213570546450452) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10671579287) (lf 1116998269764829248) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 1035953270701211700) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 765694402843820040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 882793492593016864) (lf 79791760533807327459983364)) (node (lf 15637815463) (lf 100067101294616) (lf 15637815463) (lf 15637815463)) (node (lf 125908377182341) (lf 1144016568389910586) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032777) (lf 127550328717320) (lf 8121032777) (lf 8121032777))) (node (node (lf 14026940557) (lf 9060401176) (lf 8191291214212866113584) (lf 14026940557)) (node (lf 11879686289) (lf 112162401255478) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 126459138850888) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 101164465569804) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 1144013269854748683) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 1144050656337707128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644833492) (lf 134700107087892) (lf 16644833492) (lf 16644833492)) (node (lf 3285391) (lf 7674701299961603538964) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454623) (lf 139647037456456) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911309487) (lf 918839889314185270) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 909811792090447880) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 8191291199919214952470) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 855785094605422618) (lf 1106053)) (node (lf 12013887651) (lf 119855827861590) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421873) (lf 1117004869988712502) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024035) (lf 999889283538255880) (lf 6913024035) (lf 6913024035))) (node (node (lf 11610988677) (lf 3506547) (lf 7674728330355460833316) (lf 11610988677)) (node (lf 11745452195) (lf 864793387331960856) (lf 11745452195) (lf 11745452195)) (node (lf 57729796874311) (lf 8043735284817523802176) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538181550126) (lf 7453151215494289850380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 105564659515403) (lf 1044949475108126800) (lf 12013756563)) (node (lf 12550824099) (lf 105564659695680) (lf 12550824099) (lf 12550824099)) (node (lf 123159329751244) (lf 1117019165116268646) (lf 123159329751244) (lf 123159329751244)) (node (lf 141303956299961) (lf 6051207677487115059220) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14832328845) (lf 864793387331960843) (lf 14832328845) (lf 14832328845)) (node (lf 105016045559963) (lf 1026926280236859444) (lf 105016045559963) (lf 105016045559963)) (node (lf 990912328639266970) (lf 765688905285599240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 8191048005539336503318) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3227975) (lf 8560199061995336056858) (lf 1089541)) (node (lf 12148056197) (lf 1117012563415990362) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 1035953270835429430) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099004218327990436) (lf 101166881308680) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187979) (lf 3441023) (lf 7674728331454972461094) (lf 1187979)) (node (lf 3288719403) (lf 136353133035544) (lf 3288719403) (lf 3288719403)) (node (lf 13893214411) (lf 1144039662563606592) (lf 13893214411) (lf 13893214411)) (node (lf 663601) (lf 7010456379322219577356) (lf 663601) (lf 663601))) (node (node (lf 117110136283269) (lf 15302230155) (lf 7674755369545411149892) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 123158993928288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 1117019159478976598) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 7231844334202947633172) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228128799) (lf 105562176553024) (lf 4228128799) (lf 4228128799)) (node (lf 1581245) (lf 9371900851529957670964) (lf 1581245) (lf 1581245)) (node (lf 53332690001951) (lf 855765297221763080) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 7231871356900223533078) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8191147090228696973344) (lf 13221798021)) (node (lf 11745419427) (lf 136354743648263) (lf 11745419427) (lf 11745419427)) (node (lf 1017928978064244931) (lf 1035930175722291258) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407143526567) (lf 936853181466918920) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 11543830552) (lf 882806693846089776) (lf 1140957193)) (node (lf 16040452267) (lf 112162267037748) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 123151745466440) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 8191102043237306908684) (lf 1859795) (lf 1859795))) (node (node (lf 100065692762246) (lf 954862082686615563) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669463) (lf 1008926174841929818) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470535) (lf 1144050660095803512) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249067233) (lf 828759098391920660) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966579351) (lf 116557292929096) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608856825886) (lf 9371981916323250487348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699612319) (lf 882787994900283400) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 7674701301061115166742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3342687) (lf 909815090625691680) (lf 1138699)) (node (lf 15637880997) (lf 13691617304) (lf 15637880997) (lf 15637880997)) (node (lf 1026937276495052932) (lf 9371954898024021098554) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016101) (lf 999913472794427400) (lf 16712016101) (lf 16712016101))) (node (node (lf 936845490254913676) (lf 123154362794008) (lf 999903583229689918) (lf 936845490254913676)) (node (lf 1466419) (lf 1008906383632629814) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 1144040757645852744) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 1044936278015803404) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 864791193341919286) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 7822239241346715402292) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8191237155624174780436) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 123158993305611) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551866527) (lf 8265006136212335362102) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025212113) (lf 738678302235164680) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309873) (lf 720660607472500762) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 6494019610548032061466) (lf 155653)) (node (lf 6644080675) (lf 136353133158520) (lf 6644080675) (lf 6644080675)) (node (lf 9371810785588751548574) (lf 112162400436278) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025113761) (lf 882793492458504200) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155211) (lf 3514795) (lf 8191291205416773091360) (lf 1155211)) (node (lf 127555698213028) (lf 136350985551896) (lf 127555698213028) (lf 127555698213028)) (node (lf 56630151028807) (lf 9372062984415078187066) (lf 56630151028807) (lf 56630151028807)) (node (lf 15235375275) (lf 5534689831825006821388) (lf 15235375275) (lf 15235375275))) (node (node (lf 5570207763) (lf 126450682494987) (lf 999906881764573252) (lf 5570207763)) (node (lf 3959873587) (lf 864793394579767354) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 136353133035606) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 909804095509413900) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 981884783385329718) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 9371765743541136310324) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 1103503967650562116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7674755343157132083220) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3408193) (lf 999900282681540634) (lf 1138823)) (node (lf 160531180961796) (lf 15301525515) (lf 160531180961796) (lf 160531180961796)) (node (lf 141300197744817) (lf 8486457137089800208438) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892579) (lf 882796790993436680) (lf 1892579) (lf 1892579))) (node (node (lf 139275) (lf 3424633) (lf 828759099599880230) (lf 139275)) (node (lf 97318390292621) (lf 981890277923356696) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 125357211172928) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718383) (lf 5903633720499123699724) (lf 17114718383) (lf 17114718383))) (node (node (lf 29138736029701) (lf 13691617291) (lf 936853181466984510) (lf 29138736029701)) (node (lf 169328347856932) (lf 116559775957064) (lf 169328347856932) (lf 169328347856932)) (node (lf 123159329734800) (lf 1117018066141511764) (lf 123159329734800) (lf 123159329734800)) (node (lf 16712016057) (lf 675621312663830548) (lf 16712016057) (lf 16712016057))) (node (node (lf 14832377997) (lf 954865381221548043) (lf 14832377997) (lf 14832377997)) (node (lf 855787295844221098) (lf 981883680853655604) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810651) (lf 909804095508938760) (lf 1810651) (lf 1810651)) (node (lf 3293455) (lf 7010483406417541988374) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 828753601639006240) (lf 1409392645)) (node (lf 125906229436549) (lf 125359359058016) (lf 125906229436549) (lf 125906229436549)) (node (lf 4765294659) (lf 9372062982216054931510) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1044931877552914440) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 98965106622475) (lf 1044926379994955814) (lf 1302667)) (node (lf 4228243499) (lf 1008926169741606936) (lf 4228243499) (lf 4228243499)) (node (lf 14698537163) (lf 119860458373192) (lf 14698537163) (lf 14698537163)) (node (lf 811091) (lf 720652910891106316) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 139649520484363) (lf 1044946171204288582) (lf 30238650343447)) (node (lf 65424633159703) (lf 116559775973460) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922681647124) (lf 1035953273251348570) (lf 186922681647124) (lf 186922681647124)) (node (lf 141304358756543) (lf 6493992585651732906004) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4228112407) (lf 105562445103168) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 1144013269855027252) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 999880487445102600) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 7231916392896497319958) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3539285) (lf 936849888300892192) (lf 319495)) (node (lf 15503646887) (lf 139653278687358) (lf 15503646887) (lf 15503646887)) (node (lf 1459205866317692932) (lf 125358017298490) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108013067185963174) (lf 936856480001851400) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 3288473609) (lf 102263641554968) (lf 855780690921766960) (lf 3288473609)) (node (lf 4362477615) (lf 125356406571060) (lf 4362477615) (lf 4362477615)) (node (lf 990906280989720716) (lf 1008926169741606984) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007269) (lf 765688907164893196) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768329) (lf 125356405587979) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 125359359361120) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 134701985955848) (lf 65426780905495) (lf 65426780905495)) (node (lf 1157564758855778496) (lf 855785094202769428) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 53330676293657) (lf 15301410823) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405471) (lf 8043618185729653817398) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621381278) (lf 1044917583901540360) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260711) (lf 8191237156723686408214) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 7453250302382673575962) (lf 155659)) (node (lf 11208532131) (lf 981901273039798283) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 1035927976699035702) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 999887084514967560) (lf 17248821457) (lf 17248821457))) (node (node (lf 1155085) (lf 3260783) (lf 747687702794911780) (lf 1155085)) (node (lf 10994520702000933650442) (lf 837769590141796376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 98530627489893313900199942) (lf 1035933474257174592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15168258218) (lf 6124985642184786214924) (lf 15168258218) (lf 15168258218))) (node (node (lf 10134659219) (lf 139647037456408) (lf 114361557975110) (lf 10134659219)) (node (lf 12282405043) (lf 1008908582655885370) (lf 12282405043) (lf 12282405043)) (node (lf 5436465225) (lf 1117012568046501978) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371723958) (lf 7674755338759085572108) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 8043618172539877081226) (lf 125356539822091) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 1026922981701926964) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 134705744511046) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 8781587009179482718228) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8560145018799807512602) (lf 1204363)) (node (lf 15369281699) (lf 136348502523990) (lf 15369281699) (lf 15369281699)) (node (lf 106115557105825) (lf 125356540084278) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859747) (lf 1044926379994693640) (lf 1859747) (lf 1859747))) (node (node (lf 253963) (lf 3539321) (lf 101166210400294) (lf 253963)) (node (lf 103915728511117) (lf 1144019866924613656) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532530700077023240) (lf 1026940574693539904) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 909393) (lf 7231799293808627335180) (lf 909393) (lf 909393))) (node (node (lf 10182981044251920580612) (lf 11543830614) (lf 8191291221909447508030) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 15302230088) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107619411) (lf 125358956036182) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 693635711173345300) (lf 2105533) (lf 2105533))) (node (node (lf 990895282853200020) (lf 981886979388424203) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 855786745484361882) (lf 112162266333236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 675621309442588680) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 8191075027137100775446) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 8191102054232423186464) (lf 4630683653)) (node (lf 56628540137507) (lf 1117015861950873696) (lf 56628540137507) (lf 56628540137507)) (node (lf 5570617411) (lf 864793388808405050) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 111063023042568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 9060286475) (lf 882806693443436586) (lf 1433735)) (node (lf 7449600047) (lf 1035951066443415576) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301387) (lf 139651667968072) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023669) (lf 6272631652368769122316) (lf 2023669) (lf 2023669))) (node (node (lf 84022336846697872777953286) (lf 837768490630152203) (lf 1044957166320730182) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 1117009267364134996) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916741) (lf 9372063002007264231514) (lf 14295916741) (lf 14295916741)) (node (lf 140203773386943) (lf 6494001592850987663380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829783) (lf 125357211607104) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 9371927873127721943092) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658223678075989245982) (lf 720658405899026440) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326235) (lf 882806692101259286) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 7674701306558673305632) (lf 40133852209157)) (node (lf 12416508069) (lf 1144040757645852683) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 9371900854828492554298) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032807) (lf 111055641034760) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436219409) (lf 13691314200) (lf 936845484885590064) (lf 5436219409)) (node (lf 106114751783085) (lf 837769597792239670) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 125359358738504) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 8781415867995595816972) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261025489527685128) (lf 1116991671687872523) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651925142) (lf 136354744074360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 134705073340424) (lf 16711950549) (lf 16711950549)) (node (lf 3219847) (lf 999900282278887444) (lf 3219847) (lf 3219847))) (node (node (lf 10625756967207516225552) (lf 126452897726536) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117047) (lf 9150422830154240180278) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556818512) (lf 101165404733448) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 999881586957139990) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 8781415875692177211418) (lf 548883)) (node (lf 11476983971) (lf 1035944469373550603) (lf 11476983971) (lf 11476983971)) (node (lf 1441187619047604256) (lf 981896881167351862) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005126304) (lf 101166075904008) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11611021453) (lf 3359091) (lf 936849888569327652) (lf 11611021453)) (node (lf 102815948431523) (lf 1008906378532012056) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 125358017347648) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927727) (lf 7010429357724455305228) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 100067101990966) (lf 936859785516154954) (lf 10403111059)) (node (lf 12550856883) (lf 105564659580992) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502259728) (lf 1144037464345657440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924214) (lf 8781650055176219508748) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094669) (lf 1116992772475125814) (lf 10403094669) (lf 10403094669)) (node (lf 1414162721943142426) (lf 918839889179967540) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867210) (lf 720652908340805640) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7231817313704694988822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3293509) (lf 936833390257684506) (lf 1597587)) (node (lf 12148121765) (lf 125358956036107) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 9371927874227233570870) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004484) (lf 936842186350477320) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 647199) (lf 3359103) (lf 1044936279760633894) (lf 647199)) (node (lf 846771849111306380) (lf 119860458373144) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1486230763019452426) (lf 9371954901322555981888) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7449747505) (lf 8781325796003048243212) (lf 7449747505) (lf 7449747505))) (node (node (lf 12147925125) (lf 123156845821963) (lf 936856480001867844) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 116561924161620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 126459138850902) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 6125039689778361270292) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1116994970222805003) (lf 1302559) (lf 1302559)) (node (lf 1548475) (lf 1117004869854494772) (lf 1548475) (lf 1548475)) (node (lf 53332690034775) (lf 747678904554258440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7674584207470803320854) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 7231916398394055458848) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 126459139121254) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 130854232637448) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695919) (lf 126452897726475) (lf 999900283755282474) (lf 1695919)) (node (lf 16040468655) (lf 139653278580760) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849485) (lf 1035944469373550664) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 7010510422517748121612) (lf 2023651) (lf 2023651))) (node (node (lf 100615985488019) (lf 98965106786356) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 15302230102) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803989) (lf 9150621011627589025888) (lf 14832803989) (lf 14832803989)) (node (lf 1153061708313116862) (lf 8560036929110215540756) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12819095707) (lf 1144019867797536832) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 1117018063994028084) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 792716001010696200) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 7674728328156437577760) (lf 9740205138888510980100)) (node (lf 15637880999) (lf 102266124582936) (lf 15637880999) (lf 15637880999)) (node (lf 1026937276964839618) (lf 1026940574290886714) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835916005) (lf 130849266253832) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 5771558923) (lf 882809992917844030) (lf 11879587985)) (node (lf 106114751766673) (lf 954863188104085558) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 136354743648328) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 909828289194442764) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224882845061103626) (lf 837769590141796363) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 6863008549512073887796) (lf 106115288719541) (lf 106115288719541)) (node (lf 2031828) (lf 1103489670912180246) (lf 2031828) (lf 2031828)) (node (lf 3293443) (lf 8560145015501272629268) (lf 3293443) (lf 3293443))) (node (node (lf 12953329809) (lf 13691314262) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309471) (lf 7822284278442500816950) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457250336) (lf 936833390257324040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 8560226081394077073430) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 882806692369694746) (lf 1138821)) (node (lf 15235113123) (lf 119852807929867) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421857) (lf 1144026467752984630) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023779) (lf 1044925280483049480) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758472325) (lf 3539315) (lf 936838887815823396) (lf 13758472325)) (node (lf 12550791339) (lf 112162668757016) (lf 12550791339) (lf 12550791339)) (node (lf 44535120453641) (lf 1026937276158607424) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 7674512144379207122956) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 11543314439) (lf 1071978769453793374) (lf 14161240211)) (node (lf 12550824083) (lf 981890283426496576) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 1144050658485190776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130793) (lf 6124994653782087483412) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805747853) (lf 864793392365174842) (lf 10805747853) (lf 10805747853)) (node (lf 103916399583387) (lf 8486367063997741006900) (lf 103916399583387) (lf 103916399583387)) (node (lf 999919527894007962) (lf 792710503452475400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 6051252714582900473878) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3260743) (lf 8560226083593100328986) (lf 872488965)) (node (lf 15369412773) (lf 1117012562409111563) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595480224) (lf 1117018064128245814) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867796758692) (lf 882802288551657480) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1187975) (lf 3506559) (lf 8191237165519779430438) (lf 1187975)) (node (lf 3288719399) (lf 119852807929880) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 9150620994035402981440) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047094321) (lf 7453178237092054122508) (lf 7047094321) (lf 7047094321))) (node (node (lf 954862087049461892) (lf 126455380754443) (lf 8560199085085080240196) (lf 954862087049461892)) (node (lf 1499191) (lf 15302492332) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1144040757645852758) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 720657308937617428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375612447) (lf 105557948629003) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 981883680853770292) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701855) (lf 882786895388639240) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 747680006213517334) (lf 3326231) (lf 3326231)))) (node (node (node (lf 882795696851353733) (lf 3391829) (lf 855785095008075808) (lf 882795696851353733)) (node (lf 12282290339) (lf 136354743771256) (lf 12282290339) (lf 12282290339)) (node (lf 1613893) (lf 1144016568389795898) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 999903577189629960) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 11542921227) (lf 101166881488944) (lf 2214731789)) (node (lf 12819226791) (lf 954862088592457780) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 15301525576) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 8560036924712169029644) (lf 1859763) (lf 1859763))) (node (node (lf 100066162565254) (lf 98965106901044) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015642841255) (lf 125358956707930) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 9372063008604333998182) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067201) (lf 792714902975676436) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966841503) (lf 9060401224) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608588390430) (lf 837769591081353270) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621479630) (lf 82468069883912) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309861) (lf 8191210135125922136086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106507) (lf 3375457) (lf 936836688792567840) (lf 106507)) (node (lf 15637881009) (lf 11543429144) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276964839556) (lf 1117018064396681274) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355080093924) (lf 1044949469739221000) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1204243) (lf 123151744958475) (lf 1044939579503476798) (lf 1204243)) (node (lf 3691421747) (lf 125356540788790) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 1008922878454530132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798647) (lf 855760899712466956) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579283) (lf 100064618414134) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184567) (lf 819754093999734836) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 134701315047462) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 909808493555925012) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079184) (lf 15302492295) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551833775) (lf 1026926280371077174) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321425) (lf 747685501624123400) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 7453205266386399789082) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 828755800259641370) (lf 286725)) (node (lf 2886000675) (lf 136353133035531) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751483038) (lf 100061330079798) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101305041) (lf 87965628104712) (lf 15101305041) (lf 15101305041))) (node (node (lf 1269899) (lf 3539297) (lf 8560226086891635212320) (lf 1269899)) (node (lf 127555698294950) (lf 139649520484376) (lf 127555698294950) (lf 127555698294950)) (node (lf 56630687899719) (lf 112163071524928) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973761226) (lf 5682263784414951669772) (lf 15973761226) (lf 15973761226))) (node (node (lf 1812127763) (lf 136348502523928) (lf 1044942878038360132) (lf 1812127763)) (node (lf 3691405347) (lf 102266124697658) (lf 3691405347) (lf 3691405347)) (node (lf 16040714443) (lf 139651667968086) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 999876089399001100) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698373275) (lf 981884780365135883) (lf 14698373275) (lf 14698373275)) (node (lf 16711688377) (lf 7084387492795500675124) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 1103509465208782916) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 8560199058696801173524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3440961) (lf 1044936278955327514) (lf 1204359)) (node (lf 1315079680977813508) (lf 15301959766) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 141300197744801) (lf 9150539923744552026166) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007363) (lf 91264163037192) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 3449251) (lf 792724798580326438) (lf 253969)) (node (lf 103915460059301) (lf 1008911876090232856) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874249) (lf 1116998268757917760) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 6272568601973985820684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 13691617419) (lf 999903577189695550) (lf 46732801155093)) (node (lf 169328347856916) (lf 11543429192) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728595) (lf 1144039663905783892) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 7674521155976508391444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684796045) (lf 102263641784378) (lf 12684796045) (lf 12684796045)) (node (lf 855787295844221082) (lf 125356405751860) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305045) (lf 936825693675814920) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7231844335302459260950) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3539273) (lf 7231871362397781671968) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 125359358738443) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 864793387868880954) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 104465953177608) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433739) (lf 100064618266635) (lf 8191291208715307974694) (lf 1433739)) (node (lf 7449468971) (lf 125358956036120) (lf 7449468971) (lf 7449468971)) (node (lf 14698504387) (lf 123158993305672) (lf 14698504387) (lf 14698504387)) (node (lf 811059) (lf 7453205258689818394636) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 819754097288069172) (lf 999913472794427462) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 981901278542774356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531270608053633044) (lf 1117018066544164954) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388959) (lf 828752501322055700) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 1008911876090232843) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 8265123228703135580212) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364418591) (lf 1044916484389896200) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 792716002487304214) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3359063) (lf 999900283084193824) (lf 581639)) (node (lf 127005875298467) (lf 1117019160485757030) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289283) (lf 1035940076964331578) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787996326) (lf 999906875724562440) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5435957257) (lf 102258473893899) (lf 882802288686039088) (lf 5435957257)) (node (lf 4362477585) (lf 1035926881885274164) (lf 4362477585) (lf 4362477585)) (node (lf 1695823) (lf 125358956036168) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 7453250294686092181516) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 1035926879402246196) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 1117015864433901664) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672326) (lf 16443179016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 882806691967041556) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293649) (lf 15301926984) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200686117051) (lf 8264979114614571089974) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 1071939182068416520) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309863) (lf 8560172038198548529174) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 7674611231267590848538) (lf 286731)) (node (lf 11476967587) (lf 1008922873824018516) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 1144014369366540342) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101206689) (lf 1044923081459761160) (lf 15101206689) (lf 15101206689))) (node (node (lf 1206973497100812292) (lf 3285391) (lf 7453250307880231714852) (lf 1206973497100812292)) (node (lf 1342097980609806346) (lf 864791188308672536) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 98531217785703672605851654) (lf 1144019866924679232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 98967589650443) (lf 122058139484230) (lf 10403094675)) (node (lf 12550840499) (lf 125356809224250) (lf 12550840499) (lf 12550840499)) (node (lf 6510223433) (lf 1144034165810774106) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 8191264172823892541452) (lf 2039929) (lf 2039929))) (node (node (lf 10805797013) (lf 1035927978913873974) (lf 10805797013) (lf 10805797013)) (node (lf 1414164371814629418) (lf 8486340042399976734772) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 666609712007053320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 8560289130689348747284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3178821) (lf 7674728324857902694426) (lf 1335435)) (node (lf 99517413499043) (lf 139647037456470) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 1144014369366655030) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425541) (lf 101166478606344) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 385035) (lf 3187075) (lf 909828290939273254) (lf 385035)) (node (lf 846773498580123812) (lf 13690798104) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12101532530700077006856) (lf 8486484164185122619456) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 909361) (lf 675616914617319436) (lf 909361) (lf 909361))) (node (node (lf 12147925139) (lf 119858310889483) (lf 8560226103384309628990) (lf 12147925139)) (node (lf 101716973740181) (lf 126455380754504) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151171) (lf 1144034160575987798) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 7453178241490100633620) (lf 2007229) (lf 2007229))) (node (node (lf 990895282853200012) (lf 125356808290315) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953559227) (lf 981896881033134132) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 693635708220506120) (lf 1810645) (lf 1810645)) (node (lf 3277077) (lf 8560009908611962896406) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 828755800662294560) (lf 4630814725)) (node (lf 56628540203047) (lf 1117015860944044043) (lf 56628540203047) (lf 56628540203047)) (node (lf 6644359235) (lf 8265006138411358617658) (lf 6644359235) (lf 6644359235)) (node (lf 65427854647335) (lf 114361557975048) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695879) (lf 13691314187) (lf 101166478835754) (lf 1695879)) (node (lf 11879702699) (lf 1144037459110920216) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 116554004594760) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 828752500785184780) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 837768496066019380) (lf 8560226109981379395658) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 1144030865128407124) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 1035953273654001760) (lf 14295916693) (lf 14295916693)) (node (lf 1153061708850118878) (lf 828753600833699860) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12819112095) (lf 1035933476472012864) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956087) (lf 1026943872423166004) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 738672804676943880) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 101165136658454) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 8191210140623480274976) (lf 40133852274697)) (node (lf 15637733541) (lf 1144050653250650123) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 125356808519738) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274569) (lf 114354578571272) (lf 7047274569) (lf 7047274569))) (node (node (lf 10805715085) (lf 13690404875) (lf 999895880608301104) (lf 10805715085)) (node (lf 12953460911) (lf 864791195556511798) (lf 12953460911) (lf 12953460911)) (node (lf 7449747535) (lf 1035951066443415624) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 828759097855049740) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261025489527668744) (lf 1116991672963498036) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076626847213796245654) (lf 139653278957694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16644833492) (lf 134705744510984) (lf 16644833492) (lf 16644833492)) (node (lf 3227907) (lf 1044936278552674324) (lf 3227907) (lf 3227907))) (node (node (lf 87046201075363972919787536) (lf 126450682888203) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200686117039) (lf 9371783759039157452854) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457250336) (lf 882790193923571720) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244331) (lf 1044917583901933590) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 792718201510559770) (lf 548899)) (node (lf 12013854883) (lf 1117009263874179083) (lf 12013854883) (lf 12013854883)) (node (lf 175926222913568) (lf 1008918478931623990) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 90164651393032) (lf 1859683) (lf 1859683))) (node (node (lf 13758505101) (lf 3391859) (lf 999900283352629284) (lf 13758505101)) (node (lf 11611234467) (lf 125356539822104) (lf 11611234467) (lf 11611234467)) (node (lf 57729259987013) (lf 1117004870659801152) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735087) (lf 7231790286609372577804) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 102266124582923) (lf 1044946176573243466) (lf 12013723795)) (node (lf 12282388643) (lf 112163072344128) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 136354744336504) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924200) (lf 8781695091172493295628) (lf 25233924200) (lf 25233924200))) (node (node (lf 12684845205) (lf 1144014370239397942) (lf 12684845205) (lf 12684845205)) (node (lf 11584834533905444192282) (lf 864790090273521716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999920078253867162) (lf 738667307118723080) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 693636810684973078) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1044919782925189146) (lf 1597603)) (node (lf 11611185285) (lf 125358956437594) (lf 11611185285) (lf 11611185285)) (node (lf 7121298999747529801888) (lf 1026943872557383734) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099005867797004452) (lf 999892582073188360) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647215) (lf 3383707) (lf 1071957877524906022) (lf 647215)) (node (lf 846773498580074636) (lf 123158993305624) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486237360290619402) (lf 1035953271506518080) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 860241) (lf 6272586616372495335436) (lf 860241) (lf 860241))) (node (node (lf 14295408773) (lf 123156846174304) (lf 999906875724578884) (lf 14295408773)) (node (lf 9002857885867424759956) (lf 13691617366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 136354743648342) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 6493974571253223391252) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 1116994971498381370) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 1144026467618766900) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701915) (lf 792714901499052040) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 8191093041535610290198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 792721500045443104) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 126459138850827) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161633475) (lf 102260353335354) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 882809985133166600) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7600842271574581133446) (lf 136348502523915) (lf 1044936280029069354) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 819754099771097140) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 1144030862041055304) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 747674508655378444) (lf 2023635) (lf 2023635))) (node (node (lf 819742003734659206) (lf 98960878764043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 126455380754518) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 1117019166726881382) (lf 14295802005) (lf 14295802005)) (node (lf 1148553160883421374) (lf 765693305211404308) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966579355) (lf 13691314248) (lf 14966579355) (lf 14966579355)) (node (lf 69823216672815) (lf 1144039661758300212) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862815) (lf 101165136265224) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178789) (lf 1071957876451164182) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3277151) (lf 8191237162221244547104) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 105564659515416) (lf 12416589989) (lf 12416589989)) (node (lf 954875284410613892) (lf 9371927876426256826426) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257893) (lf 936859778536783880) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027071633) (lf 119855827861528) (lf 104465953243198) (lf 14027071633)) (node (lf 12953460881) (lf 100067101556790) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 139653278580808) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 936849886958714892) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404368998033136959498) (lf 837769595577647158) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639157) (lf 7084369478396991160372) (lf 12416639157) (lf 12416639157)) (node (lf 2031840) (lf 134700241305622) (lf 2031840) (lf 2031840)) (node (lf 3318163) (lf 882786895523250196) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 119860458373131) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866551) (lf 864791189785149494) (lf 140200551866551) (lf 140200551866551)) (node (lf 193520556703776) (lf 999883785980035080) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211569) (lf 8560289131788860375062) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 101165405093914) (lf 1204357)) (node (lf 8338730055520019054755) (lf 123154362794070) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389105) (lf 954863182332723254) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876195) (lf 765703198936973320) (lf 1876195) (lf 1876195))) (node (node (lf 112711552835717) (lf 3252619) (lf 999889283538534436) (lf 112711552835717)) (node (lf 12550758563) (lf 102260353220632) (lf 12550758563) (lf 12550758563)) (node (lf 57729259986953) (lf 9150539929242110165056) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 8191020978444014092300) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 11543830600) (lf 1071984267011932264) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 125357211877440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912791199888) (lf 1144030862041071700) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130745) (lf 6493929535256949604372) (lf 16712130745) (lf 16712130745))) (node (node (lf 12684894357) (lf 102263641669690) (lf 12684894357) (lf 12684894357)) (node (lf 105015911276715) (lf 9371810779537410097204) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 101164465094664) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 828752502127362080) (lf 1409359877)) (node (lf 15369281669) (lf 1117012563684425818) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933327044768) (lf 1144039661892517942) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 96761721257992) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3539327) (lf 909818389160575014) (lf 1302673)) (node (lf 4228259887) (lf 123151745466392) (lf 4228259887) (lf 4228259887)) (node (lf 13758980291) (lf 9371981922920320254016) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 8191048000041778364428) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 136350985674872) (lf 8191291225207982391364) (lf 1237015)) (node (lf 34638307680279) (lf 126457528811622) (lf 34638307680279) (lf 34638307680279)) (node (lf 981901281160872082) (lf 1144050653250650198) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884026638398) (lf 7674566191972782178324) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2080595991) (lf 112163071459339) (lf 2080595991) (lf 2080595991)) (node (lf 1548469) (lf 1008905279020646452) (lf 1548469) (lf 1548469)) (node (lf 52232909938767) (lf 81368558239752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408153) (lf 7674593214670058078230) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3424597) (lf 882806692772347936) (lf 1105927)) (node (lf 15503515811) (lf 136354743648267) (lf 15503515811) (lf 15503515811)) (node (lf 46734143692867) (lf 112162668986426) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108016365787996386) (lf 1044939574134423560) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 3288473613) (lf 11543863320) (lf 909828291610361904) (lf 3288473613)) (node (lf 16040452263) (lf 98967589929012) (lf 16040452263) (lf 16040452263)) (node (lf 936861435992506508) (lf 126450683002952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 8781397853597086302220) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 98961818288139) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1035947772606201946) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317907527) (lf 134700106678280) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249018081) (lf 7453277320681902964756) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 9328836680) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 918836590779252790) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 909809593067159560) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 8560145016600784257046) (lf 3162407) (lf 3162407)))) (node (node (node (lf 221195) (lf 3408225) (lf 999887084515278880) (lf 221195)) (node (lf 101166882275492) (lf 119858310889496) (lf 101166882275492) (lf 101166882275492)) (node (lf 47833655337027) (lf 1144039662160953402) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040878283) (lf 1071971067906097160) (lf 16040878283) (lf 16040878283))) (node (node (lf 1543675923) (lf 15301926936) (lf 107764488126532) (lf 1543675923)) (node (lf 3959857203) (lf 1035927981396901942) (lf 3959857203) (lf 3959857203)) (node (lf 14027448523) (lf 125358554316884) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 7453340366678639755276) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550660251) (lf 100060390408203) (lf 12550660251) (lf 12550660251)) (node (lf 16711622839) (lf 8043600170231632674868) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 16443179078) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 936830091722801172) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 15302492171) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 8486367065097252634678) (lf 140200551833759) (lf 140200551833759)) (node (lf 17248821471) (lf 792721498568917000) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 6272640667264605274138) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 7010528444612839030810) (lf 548869)) (node (lf 3422871587) (lf 139651667968011) (lf 3422871587) (lf 3422871587)) (node (lf 9371810785588483047582) (lf 981884780365283382) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101304993) (lf 909815090625380360) (lf 15101304993) (lf 15101304993))) (node (node (lf 1400971) (lf 3359079) (lf 8560289137286418513952) (lf 1400971)) (node (lf 127555698294948) (lf 112162266054680) (lf 127555698294948) (lf 127555698294948)) (node (lf 56630687883331) (lf 105558888218688) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973761194) (lf 5903624713299868942348) (lf 15973761194) (lf 15973761194))) (node (node (lf 3422740499) (lf 136347495104523) (lf 1071964475802632260) (lf 3422740499)) (node (lf 3959840803) (lf 112162669690938) (lf 3959840803) (lf 3959840803)) (node (lf 16040845519) (lf 1008926176989413466) (lf 16040845519) (lf 16040845519)) (node (lf 17114783927) (lf 1044912086343794700) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073901723) (lf 1008906381149601846) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120780468) (lf 837768491569725492) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610379350219) (lf 134704133701702) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 8191291198819703324692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3506497) (lf 7453340374375221149722) (lf 1335431)) (node (lf 11611185315) (lf 126452897726550) (lf 11611185315) (lf 11611185315)) (node (lf 106115557171377) (lf 9371900852629469298742) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 936839987327189000) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 3473785) (lf 855785095410728998) (lf 385041)) (node (lf 95119232770189) (lf 125357210992664) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532530700077023300) (lf 1144019866924793920) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1144045712428351662) (lf 828744804203675660) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46732801122309) (lf 116559775957003) (lf 1044939574134489150) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 119858310889544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 9371981933915436531796) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 8191029990041315360788) (lf 2105589) (lf 2105589))) (node (node (lf 846764701211852940) (lf 102260353220619) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 855787295844155546) (lf 1035926877187407924) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305037) (lf 999876089398525960) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 720658408449245206) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 747685503771656224) (lf 4630618117)) (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 5570601027) (lf 918839889582620730) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365607) (lf 107764488110088) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695883) (lf 102263641554955) (lf 8560226090190170095654) (lf 1695883)) (node (lf 4228243495) (lf 1144034160575987736) (lf 4228243495) (lf 4228243495)) (node (lf 8043708269824413548682) (lf 15302492232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 7674566187574735667212) (lf 679987) (lf 679987))) (node (node (lf 47832447000599) (lf 819754091852234763) (lf 1044949469739221062) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 1008922876307046484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531270608053633044) (lf 1144039664308437082) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388927) (lf 738671707447132180) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375858207) (lf 125357211574336) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244511) (lf 1026940573888233524) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 1071938082556772360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 7674638250666331865110) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3408215) (lf 1044936279357980704) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1117019159478976523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 1117004870257147962) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 1044942872669356040) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604689) (lf 105562176487448) (lf 7674728336952530599984) (lf 3288604689)) (node (lf 1369129474381430800) (lf 1116991675178090548) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465227) (lf 1117012562409111624) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 8191120057635816423436) (lf 2007221) (lf 2007221))) (node (node (lf 1261025489527685140) (lf 1035926877187244043) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 1144037462198173792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 16442245128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 101165002440724) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808763408) (lf 15301410827) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691372719) (lf 1026922981836144694) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 720660604922314760) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 909809593067552790) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 8191120065332397817882) (lf 548875)) (node (lf 12013838499) (lf 125358553333771) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028272) (lf 954875283403079734) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821409) (lf 747687700647411720) (lf 17248821409) (lf 17248821409))) (node (node (lf 1206973497100812292) (lf 3309935) (lf 882806693040783396) (lf 1206973497100812292)) (node (lf 10994520702000933650442) (lf 100061329932312) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 98531217821735768226848774) (lf 112163071639616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735143) (lf 6493920523659648335884) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 98967590363188) (lf 127555697705030) (lf 12013707411)) (node (lf 12148170915) (lf 1116994973712973882) (lf 12148170915) (lf 12148170915)) (node (lf 53331750363153) (lf 125359359623264) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161192) (lf 8560199054298754662412) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805797005) (lf 1035927976698888203) (lf 10805797005) (lf 10805797005)) (node (lf 1414164371814629402) (lf 9371783757939645825076) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 675616911396012040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 6272586621870053474326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3195205) (lf 8560172040397571784730) (lf 1597579)) (node (lf 125905692565667) (lf 139646433148939) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 8265123229802647207990) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 882798990016725000) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647179) (lf 3219847) (lf 936849888703545382) (lf 647179)) (node (lf 792728653582860428) (lf 119852807815192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 9371927879724791709760) (lf 1663051) (lf 1663051)) (node (lf 7449944145) (lf 7453160222693544607756) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295408787) (lf 119858311290970) (lf 8781587032269226901566) (lf 14295408787)) (node (lf 103916265447573) (lf 136350985551944) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 125359358738518) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 8559982885914686996500) (lf 1810621) (lf 1810621))) (node (node (lf 990895282450497676) (lf 1035930175722176523) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107381) (lf 1008918478797406260) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 720657306387382280) (lf 1810637) (lf 1810637)) (node (lf 3293461) (lf 8781370837496880168982) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 765699902281170976) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1144037459715145824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 1026926280639512634) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 122058139484168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433759) (lf 9060401163) (lf 909828291207708714) (lf 1433759)) (node (lf 11879702695) (lf 126459138850840) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 981901273039798344) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 6272640659568023879692) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279848181766) (lf 864790093561856052) (lf 8560289163674697580624) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 119858310889558) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1117018066946818144) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061708850118846) (lf 747678906701889556) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14966595743) (lf 1035933474257109003) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956079) (lf 9371954894725486215220) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862875) (lf 747680004065902600) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 936849887629803542) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 8560145022098342395936) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 98967589650456) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 1116994970223034426) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 122052099489800) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 116557292929048) (lf 1044931877553094704) (lf 11879456909)) (node (lf 12953460909) (lf 100067101442102) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 1144037459110920264) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 882806691430170636) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1144013270459334708) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1117019162968784998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1835220) (lf 1103463281961631756) (lf 1835220) (lf 1835220)) (node (lf 3252619) (lf 855765297758978068) (lf 3252619) (lf 3252619))) (node (node (lf 15100813471) (lf 136348502523976) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117023) (lf 864791188845625398) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818464) (lf 84667093172232) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260715) (lf 7674755344256643710998) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211583) (lf 7453277323980437848090) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1117009265149542484) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421881) (lf 125358017265718) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024067) (lf 936838887815544840) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552868493) (lf 3424627) (lf 855774093852000292) (lf 112711552868493)) (node (lf 12550774955) (lf 1144014369366392856) (lf 12550774955) (lf 12550774955)) (node (lf 40136939708425) (lf 954868679890862144) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 666609715362562060) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 102266125246522) (lf 999913478834339920) (lf 14161207443)) (node (lf 12282388627) (lf 954868685662224448) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 139653279219838) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 5903633724897170210836) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12684845197) (lf 864793392096739386) (lf 12684845197) (lf 12684845197)) (node (lf 105016045559979) (lf 8043645206227906461748) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253801626) (lf 747674506507681800) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 7674539171474529533974) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8191264180520473935898) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1035947767908483083) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 9371954895824997842998) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003056068993060733092) (lf 1044928579017981960) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 855775193363628070) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 15302492184) (lf 1433647) (lf 1433647)) (node (lf 12175256455500754599946) (lf 1117018064799334464) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 860209) (lf 828747003226963980) (lf 860209) (lf 860209))) (node (node (lf 14295670933) (lf 15302230027) (lf 1044942872669372484) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 119860459044954) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 139653278580822) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 828750302298767380) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214846487) (lf 1144016568389681163) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 8043735278220454035508) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 101165002031112) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 7674638256163890004000) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 126459139154022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235375299) (lf 125356808405050) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 104458302767112) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 139647037456395) (lf 855785096081817648) (lf 1187857)) (node (lf 12819226795) (lf 98967589814324) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301325) (lf 119852807929928) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 7453232280287582666764) (lf 2023603) (lf 2023603))) (node (node (lf 86871553228934) (lf 112162266054667) (lf 86871553228934) (lf 86871553228934)) (node (lf 135802102669479) (lf 139649520484438) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1144040764491153510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067257) (lf 7453250299084138692628) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095703) (lf 13690798091) (lf 12819095703) (lf 12819095703)) (node (lf 69823216672799) (lf 9150620987438333214772) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612367) (lf 855766396733407240) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 855766397270605846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143287027277830) (lf 3318163) (lf 8560172043696106668064) (lf 9740205143287027277830)) (node (lf 15637815461) (lf 11543314456) (lf 15637815461) (lf 15637815461)) (node (lf 1026932878448541828) (lf 1026943872825819194) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016103) (lf 1044946171204288520) (lf 16712016103) (lf 16712016103))) (node (node (lf 14027202705) (lf 119852807421963) (lf 909831590682116158) (lf 14027202705)) (node (lf 864788446912544912) (lf 981884785868357686) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 1117019159478976584) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 999900281742016524) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404369013426501148682) (lf 864791193073483830) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 136901614297269) (lf 918834391621746740) (lf 136901614297269) (lf 136901614297269)) (node (lf 16644833492) (lf 134700912394272) (lf 16644833492) (lf 16644833492)) (node (lf 3326211) (lf 7674728321559367811092) (lf 3326211) (lf 3326211))) (node (node (lf 15101075617) (lf 123158993625184) (lf 15101075617) (lf 15101075617)) (node (lf 140200551866543) (lf 8043645207327418089526) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321437) (lf 1044919782924828680) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 6272613645666841002010) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 909828290133966874) (lf 1335429)) (node (lf 1351717) (lf 123151745466379) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 8043735279319965663286) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 792724797103849480) (lf 15369789635) (lf 15369789635))) (node (node (lf 13758734477) (lf 3375481) (lf 8191291207615796346916) (lf 13758734477)) (node (lf 6862972516324592599178) (lf 125356808290328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 9371900858127027437632) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 11543314443) (lf 7674728344649111994430) (lf 1220629)) (node (lf 1482805) (lf 1116998272247857216) (lf 1482805) (lf 1482805)) (node (lf 1008921229322190992) (lf 9371927890719907987540) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018089) (lf 828744804740546580) (lf 17249018089) (lf 17249018089))) (node (node (lf 14832378005) (lf 102259413696523) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276699) (lf 112162266218548) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 882782497342062600) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 6493974572352735019030) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 738678304516898848) (lf 2483101701)) (node (lf 99517413499013) (lf 1144034160575987723) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 9150620988537844842550) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 936845484885409800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 9059893259) (lf 936839987327451174) (lf 1433745)) (node (lf 7449485359) (lf 15301525528) (lf 7449485359) (lf 7449485359)) (node (lf 14698520779) (lf 9372062987713613070400) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 8781343810401557757964) (lf 974931) (lf 974931))) (node (node (lf 30238247673875) (lf 136350985551883) (lf 8560226106682844512324) (lf 30238247673875)) (node (lf 30239992635415) (lf 136353133461624) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1026943874973302874) (lf 1744981) (lf 1744981)) (node (lf 141304358887647) (lf 8191075026037589147668) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112411) (lf 105562176667712) (lf 4228112411) (lf 4228112411)) (node (lf 1548461) (lf 125356405866548) (lf 1548461) (lf 1548461)) (node (lf 69825364451415) (lf 909808493555515400) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424537) (lf 8191102048734865047574) (lf 3424537) (lf 3424537)))) (node (node (node (lf 73735) (lf 3473749) (lf 101165807747104) (lf 73735)) (node (lf 12282355879) (lf 136354743804024) (lf 12282355879) (lf 12282355879)) (node (lf 46734143692805) (lf 981896881435787322) (lf 46734143692805) (lf 46734143692805)) (node (lf 9076870068535266394278) (lf 107756837699592) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 98965106622488) (lf 936849889374634032) (lf 5435957261)) (node (lf 16040583343) (lf 981883686356729908) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 136347495612488) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1108019663920054450) (lf 828755799320117260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768341) (lf 981883683873701940) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 1117012565899018330) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 134700240912392) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 7674638249566820237332) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342749209) (lf 119855827861576) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405495) (lf 7822257256844736544822) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144037465621479582) (lf 936831191234035720) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211559) (lf 882787995034877974) (lf 3211559) (lf 3211559)))) (node (node (node (lf 352267) (lf 3440993) (lf 1044923081460072480) (lf 352267)) (node (lf 1044936280432230564) (lf 123156845821976) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 56629748359235) (lf 9150620990736868098106) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040878251) (lf 1044957166320730120) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812111379) (lf 15301959704) (lf 909834889216999492) (lf 1812111379)) (node (lf 3557187619) (lf 1116992774689718326) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 1117009269511618644) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 8191210129628363997196) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698143899) (lf 100064618528822) (lf 14698143899) (lf 14698143899)) (node (lf 12953526453) (lf 1026920782678638644) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275482) (lf 134704134553680) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 999880487445512212) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 126457528508518) (lf 2617548835) (lf 2617548835)) (node (lf 7084410014100092207262) (lf 9150449851752004452406) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321377) (lf 101165807435784) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 828753601236353050) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p38168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b263b88782a58f017c040877525614b163e28836a4ff49fc0f652c3889212da912d225016d4af61609206907303dc41c5227906e212645788489073021c16680d48f3f02dc913814c8f3702dc3cd879f115a22743c18839257a122a960c36108114afe03482cf01a94ae60df807d25714af60038072a5770d0490a52b9820a4ade1a0924c812300ec04852b581c613bc95252b189ce017c22492b0a567017c958c49b09194abe07184f50c864a9292ac2c124a94ab606880bd25411e963d280b6a55702dc3cd88ad0f0601ca954c5550aed4a9e02f816302994a9624e876f80be1dba940c16325014a8e3cd80b6a52f482412848b1a52e02da44ac8b1112a1b223cbc08d0f2e1f92950c60d0a414a7602f929ca53f038403bc05f00ed4a7601f806ea537058c07082bb24294a662f48a1ea45b017c901521580be48b443b87e5049e00440029214a45b017c3c587b9245948969128254a52f1e8440dc88d103512c600b80b709621da23f8c8770fe14a560698520a527019c0ec8156906322744185291841a0ac241fc81f107d1de63bc80b68f3b1e7405b476b871602dc3b58172825300f402f80e100e21ea4094528fa4f210520f3d25303cd4a369288792a51714ac2d9857ea513074c943c2d108090a2e03f828aa50b0f242075283916e203e458880ea503017c07081b703ce052c93fc7b50fa11fbe44687eea4fb1fc43cbc8770f2d49ee37585b5101549e64518824a4ef21dc3b951fd8a5247f23bec77d10c149d63758710a4e722dc436c8b110d9228e45288a28f471e8c05b527190d6220c45d485b9162216a937c15f064949b617e8324a3b3103c406d1d9101949ae8f88322a4d31bd42db873aa4cf0bf4191526583a61022931c803105622ac8af5261900620ac4558712a4bf0c0c1e9838e8f531ea44578784a4bb140406a525b8a0e1782925c2fd2495496614687eb816e12c43f547e9915a1fa292bc2050c96095a92ac0b7244a481a3f0c89d0fc1494e3e89251913a1e1a922c0632489493e0b181e6a49b018405b922702a1492e19191c9071d492645a880ca48f47c43885245807a01ba3c8c8af0f2148ce03f8063040a48cc14692438fbe490645787eaa44b48943f0523f83ee10fa91ec063246548860da87dd816e023c3bcc79b115a1e3a3bac83f016e1de43d247678fba1f943b387750f0620f4910523b8f3e02da3b7c0b70f361e7c3b3876f0f0620e4910d22100e548e644e8838a46f1f9443b883ca46b140c2f25233840a0942918c4490abe1242917c0f50c1a07ea916c06f0006052a3fac08d05ce1e4445787f4a4570224914c4fd01a9488e91180b68f6b22743da52278f6a489644e879ea4471e848ca814a8ff31dd43fc5221800e12323d8c8ad0f61487e030803f01c2058c901c06f016e480c3c1521d911a1f22908d2110fb921360de814a906b22b43ee47c5915e1f123b8c8ad10691dae3e284b1915e1e72004c1750f8a1f243b587710f3a213405b80090961486e2108404a4331f24446884ca42f1f340f447b78f6e22343f15215829601bc909c7b1242322b43c1520f8f9e483645787a8a4171dd43f252098fca02dc3ba87a2831702140c55207840a093a0c5c1130315481617380b70fe6480e456879aa40345943875169810a062a201c6eb22d1100620180cf0801469e06884049017143433891a68eff1dfc40551c9a39220328ffc215042e1b7a8fec54310c21c4c3bec77d115147ee3c091d291671bac8f987818f0222ca8fcc09509c547de376866f0e1d47d643082fd0efa200419251f38dd61cea8dfd1bf101947c645087fd91621ff28f7c8a10e251dee451877b104a103a3c0c781113e1c4a8f6c2e1081d47ae2938542a3d30ef439851e78df212142b251e583b610148f1c0d30bc5478608f8324a3bf1b1c19251dd8dd61c4a8edd18f006d47663c08820a3af21742a151d591021df44138410a3a71bdc39d51d183c610428e7c821100b22d440251cd8bd6216c458887c8fff1ffc208877b1049472e45991c9916a1fea8e3c2fb064947160a38346912f225c364485d914a21728e1c6ff0e9d1f063be87c0a38321c44418812a37f22d444f51bd8ef620241a351bb8d9221bc4528896a3732164432c8b510c946de45287fea36b16bc04a81f5035946ce37e91b1828e159a8d7c3b90e6146b616b829e85cb0b940f08414a35716ac23584daa353168425f84daa34f1c3c291c5eb1146229443f45198a32030429146338dc618ca8d2c7570e49468e37b83cd068946862938540a33f00740198474841f083c10683a8854b0834152829ea33b0ec41d4519b8eb646661db8730a32f20ec8cac88d0f6d464e1d7830d0665464606380cd006d463e10782110dbd463637f85daa3171c8c2bb51898a0e03528c3c1110a7946162d384dea30713fc8c0c1cf0bb945fe2d384e2a2fb180c8bdc4ff0a41184607982f68c130b4c35346018c22182439845f98c0217e439845df8112113c8bd45db8bbe03442ed517b899213f426351798d9e45de2d79175877e1cc28b9c5af0e6145c6109829ea2df169c398516d8222046c0d5516b8dd6198c33386690d1a45a638891678e72459644f9163916a22ca8b0c6ef0e25457e3788712a2bb14d429b8036a2b71c4c3608322a2b30c0c1e1838ca2af084c16a8266a2ab16cc8a9c52b0af9) (ReplayFast.packedGroup 6 0x14cc2c953bb8daa164a9dcc6e30e614e6603e807f07620eec9cc53b787621cc29dac583146d4ece3778713276349e420853af83ea07bc06a53ad826e0cda9d5c6e322e94ea625f8a00a74f01f4040859d0b4a4e9a9d1d3a30b5e28029d3ca37271a284a9d2c2970d0d4e8e52a86e30e624e861df893aa73f0e4c4d7539d8c3a18d29cdc29707454e664d78967272f0bf41c9539585de10da9c9d28b272321bc4518712a71f0c0c1e98394a71b14a42c1526585ae0e84932538b80c620f491c920b271348ec0068250a70f020c07680d4a70b16842cc538387160f729c0c449093a4dfe246937da59201ca967c1cf01ea4b3a8cbc0610abe225c8cb8150a6f7010407184a300e54de63118684a6ef16a40d853758082125c2469373a59201c29b8cf110c963c0a9b7c40d0372079a9b6c1c30682052a9b5c047011d4da63c18072a6cf067c9b2c19d25dd1f963f28250a6c707340fd536183421cc29afc4ff25f949163159244a6bb1b9c398535b8346068497753598b5a1cc29abd23d07164d569a687dea6a70b4417b535180fe0b0c3b5534f877a0cca3d0c07f05860e2c3d0534da4820a2a219d2c308e910ae219842b0e614d2e09d85ad03594d260ff929d268f484412753458da61c929a1c30b06654d063c1933f89d6211a99ec06703ae0352213c4270e614cee01d84a1267301c4946808ea66f0b4c17b5335883a0ffa90bc7b1242d4cce30e8632a6630aac17b532b880a101c1d9932aa6431f8499047eb80ce1faa997c0d9007601ba996c5ab0e614cae18983a8a6530f8c06a532785a2076c968518983b646223f6c201051a1fb411153258c461a2a991c44309154b5e0eb806725ad4c8619d92bca63f07a498ec08f0f221f3a98dc4430ed14c669618478a623141c988531786ca0d7436f518985be462298ac61d0d151eae3d58792a627188c3315253a4a607a2988c74b26014c3e17e838ca61b0cec1ff530b9e06190c787530986461ff4411840ea52f03b494b53078dc21cc2982c55f02a14c0e4239216a6030b7c35352ff825a08a401b52fd8bf61482976d2ed07fd4bee0eb815aa5f31a2c30e862b04894bde1c483fea5eb463c12252f3a4a201ca978c63105094bbe3078730a5db0b7c3a652eb88861232974c0d307fd4b9e16f874108094b963a582df080d4b8e0188115066a0912970d2bd0f6e2132435c63108f121464358850a5bf1ec442652dd8712102c1ff52dba4a201ba96ac0f109aa0282022c045040249f6047927d05194b1e4148410a587114c22886dea573070442352b580de484c42652b385be1d0420352af900a1fea3f6c7d90fd94a9e44085eaa5470aec3fac0dd008a1fd294dc0f50a354a5e3008520a4af481c0fd436f8fc2093a1b3c3670dae0dba919c255246e1232004c08100111fd603d87f48f2f01ec3cb523180f61f72912c063252d48860319224a43f036c91048b581024ad2457c2bb255d22b627792c68ecf01943b348a5836e487a147c2c3051d227604092c291370b1c95c489980ca495a44bc4f1246104a607f8128912706dc96a4891836e4a9a447c1b72535223627492b2812301ec0484889858248ca039c05f00e501be02f806e80eb017c03a407180be01c20b9c07d02e5093e031824e851b01fc146417580fa05d20bcc07d02f11236032848c89670204259448b80ca122a248c0650921123e032848e82ef01f40bb425380c6094a12bc06304ad0956031825482a301840a8414d80c205320a7c061029d052e030814a896b020425a408f80f6023a25bc081096d220e452889690d322944344809914a20223dfc8a50f7d1db644e876c8fb322743ec47ab913a1eaa423c8ad25451d964568764905722b44234829905620a240ac82b1029200e415880289f7220c27d488191062202438c88310e121ae441886a90c3220c43048439106210a443c8911111210644888408eef22d43bb4879916a221a40fc81f10f1215e40f885690ef21dc44747db90ee1f6a43ac88d10e91f4e44687d28ed322bc3b4482f915e20ba3ebc8af0fad1b2644d86c890a32264364477791261b2227dc85109f5005e3bb80168ee71dcc00b476d8eda005a3b4c769002d1d963b2801683cf038402f81e6a57b018c95e484d820a01844265277836a49da8d6c0872359469637091a4854b021c152517d81ea45f2263c089098d028604180a08c6b1b8c31a43378dce0cda133c06904cd0a7e043829ea2e3021c8b8415b80ce056a0aec06702b90566033815882af019c0ab463b8dc618ea31bc6e30c6d18e637186388aaf1b942ab43358dce0cd219cc6e706710cce37383328e4b1b8439251938dce464a8abc06922ad4b663ac8730a5af0b7c92e41e783ce01ba93bc07d01fe05ca922c629006d1fde26a851c8f0f1e1c44e87f705cd06a6071924482ab019c0e58154834f06a439781a6a40f10c43985183857a039c20682e6851f01fc0df838b051e05ca458c6032305207631884768fdf16fc2de88b107b91f2607a8520851f0a3c3f787c8887b21dc40e4435887a1cac21a484f903e213a3e1c8ad0f851e5e15d80dd0f2e481a046c07b01ba011404647e5802e49dc3f252d581fa057c0a552d3810a075496847eb839603523d0c7eb051d09460318250816f1e8405b52d181ee4b3e27f80d4a59b0bb406a47ad911a1eb2965c07f2499)) (q (ReplayFast.packedGroup 6 0xffa509c3a1235928068db882493db0f4c8fd49cf8b5e027c0d849af83ba17ba4c7c5b724d2259e2f78881117524ee177843e920708cc19943818b4a1cc21b9c93b146e0dcc524939f14d616d4040807d27aa21b443e85eb0a1a27b21b9c37314ce24ec51b898f139e1d7c1dc939f14d601f404081f70ad6240c5148a130dea16fc9c693d910e2049445d89670e760e041e08438931f0dcc533939f14d601f40408a01149215ac4818a2914261bd429385bf271a4f644378871024a21a445d89670ace1cec09e814707820f244c789af0e060c4c1bb836a94034e7c535807d010216d49ea886d10fa4ea42f7493b86e6299c2d193a10dc21cc43af89cf0eba29249cf8a6b00fa01fc49d8a00a753078c481493b830a4e8449d807d010201ec9f593a91d754fb616b8406854b0b64152493b8b460dcc53386e1273e29ac03e807f0e621d743af893b1492273c0d78185140326bc1e48391102a22f49348a28927724ec04f8a00a7d7168c0c9939f00fa020403f8a01097e16642cb900b0db21a1416c85070d4d4fa6078851ea7cf19e4319447b813e0ad2239c473004211ea9e8c0f101414f3602984d1276b113c23a53a78b6a17ba52ac30d07510dce1b98a54a73316fc2c2437386e64e7c53593d11142227c42d886d22c64e6452493a714024f9c51b93b5142618749e684bf0a4a4c5434282d90d4e14042a0845b23514ed69da93e0a7cf01f4040938d0b06284c29293e0a7cb14cc2ab53e387920e429ebc60f03554e669cc8a00a78b0c3419b5399927602049e888a110da01f41b993e314264e3451b85a11152220442d880f00fe4e6404f93e5278a4f5c4d753e58b42027c0c281aea79b1684375861d097e164c9e68684a7c74e7c535807d01024ed49ea8a370b3e155c2358a00a7c311ac2ab53cd8d1a16c439b53cb85f60f341a351b58db218d4319805908a211d21dac3b50e611606235863886e7047c2c08a49236a28dc9e58967279a26bc1b993dd902246dc93653cd8b52234c03c807d00f601fc1d993dd14261b943988a0112764f3452a53dda73e29ac375807d01024e34294886f236e228c42e83290e22151c10f866908b618ec52a53cba36a28dc08f813727b2284a9e0c297233946d62c08a49023e4e7c53586eb236a14942998a130a8621644309163249222a43878373135e4f2c3548738a36b1604524859d023e4f042ce939f14d61bac2d88a29236a22dc39d93dd135e0f244e78761235e01f403f86e70dca259c50982fd0a4e0e4c2a1885d10214f769cf8a6b0b621bac8da88b727961cea9e9c61d0d094f2e1e0859d273e29ac1d98185074a1b441898731131e1d841e689cea36b17342e887fd101e0dcc4d7818523690dce9cf8a6b00fa01fc1c9925f07220bf44c783c10792259c4e78373077a1d849e3c1f7087146d6469807907664f1c1d283a905ae03548da8a00a78f0be418693caa77f0f041d24581a7a6284c08f93c7023e16049e98a1327ba4f6451b85eb0b624f44450880f10b6150c36393bea7bf168425f8592a77f01f403f93bea723168c9c853dda73e29ac29285431452216c2db93daa7a716049cf8a6b27a614cc9da8a3710da16d49edc87d0bd54f4e2c0811f273e29ac37585ad026e259c38988a111521ff4440926d0bd626bc2d885b5146e4e460c285948b034f4c509811f273e29ac375807d01024e4438788a1113e1ff4436916327b6160439d8a37078204dc4b3926d135e0ecc0c283a505f20c929edd3d3142621b49da87fd023e4e7c53585b10b6a28dc2cf8595026e06144b3926d135d4e469e98a13272228dc9ed85b10aaa19a428488d300f2154c2a685950b2604345008a5509c612ec319804f0c4200da9edd39f14d61bac9ed8712a7234e7c53586eb00fa02042da93910b014f6e44f91630d5e1cda9eac5b50b014ed603e80810a4a14cc9da53d38a12047c9ec8a3727a621f442d854908b646a450053d3823e4f6451b93d527a54f6603e8081271a14a48ebd1d710dd4f5608f93d5135e4e7c53586eb23de01f403f880f10b6150c9ebc6c707254f562d185e903ba4e7c53586eb076606140d6804f0e26047c9cf8a6b0dd6234c03c88a1113e216c8b185430e7614941e08599074a043c18c8037097628029e9d39f14d617bc2db8a28a77f168c1c993bf0b294f469cf91dd14d54f3e16b8404a78f21f443f885b1146150c35f8712a747078c2fa539f940229549d1872911a601e403e808100f624ec04f939f146e12fc98a84e11d760a54233846f030600da9cfca5527464e7c4098871102246dc394807d01024f1c2c1938d0d8e284c2358557023e04dc9e553cd8c3a027c39582970d160acc75a84bd048208bc0c08036a7970c944b353c9826a155a9e1c6210c3e00da9cfd3a30eb229243ab8a67273e28a437785b1101627b29cfd3c3146e4f24450939ea7934e8c3ac8a4900fa21b49458a28a73f4f0c51b93c727461d5c533872b0e4e457c4c78707273e1b7c9e489af07ea1d5433f83a2a79301f403f83930d821c4a9cfc07d00fe0be4189939ea78f4e8c3ac8a490e561ca403e80810a4a160c437886d10ba21f4500893b14aa027c9e28a1308d628a427185b30a1217aa9e2c5430a82047c22d81b109c6077428485f4a7874e8c3ab8759278614cc2b653c3a7461ca49e0d3a90b254efe0c289aea77b) (q (ReplayFast.packedGroup 6 0xf0c47183b3137e23d44e6c5a3138f06140d549bf843e216c294854108b652ca0a4d4d5029217b41be86ff0e465164a6b89bf03c6033405d8067143a051c2908dde937f1bfc2f6872328b20df4a6a94d70292271c4e68067137e26e40a394be938f17b437f872328b252ac4e354d7930e078c4bb54d58292032405d86ff0bda1c8ca2c81fb019a534e2908e08a9a31ff419254cf843e0b8414054cda94646caa65c69b0cc9532679186431e51531e4f088e903c626e20a4c1490add53160b181651e49052605d86ff0bda1c8ca2c837d019a14840a454c3943a078c4df4149819202ec0fd8067298605244f088e9137225ec4ed81e3028e3ea2a61c06900ce453c86391471fe642140b188e113f60d04332874b2259052629f80c9017607ec033849d09463fa483d913301c2058c2aa88e111e23df40a4803d0f5304ac3d4806ea98352ac23c54bf890a376aa5ec901297752ac47e54b9877a45caa5bc3e5075a10eaa5ac5a30e6152ce31d88fca96301a403383f506260dc22f6c5ed0dfe469406680c90176019c33b85211f9e442c72689fb295a05847b48555220207ec24b949d13b6051c4bd54af80ce3f34724816320bd27ee48088e9090a23c22f6c6ff234a033406480bb0052006433b86790a4211e447e94ad03ba07eca4e80cd0176148403480671f9e442c8578e4d220227ec24b89d913c225ec4f589df0bda1bec19f86490a52220c43f54ad80ce3f3c726816320c552ae03494a98c36198aa53c67908f127ee33c91a913f5529637c885123cd528e432887aa943445ca4fc0cd01761482a4ec06900ce0fac1b3549b824a47aaa4cc7891076126c245800700e1525e34086830cb95256909814ea9270aec91254918ece0942a47d1cf0821523608c810f0355522e1648250a5e7144c9798854906320c4425548981a203040fd54878d3a188c32e52c185b64b02a42c4d12907113c26354818e0e1d3aa3fc58d22d151f6050947b876645caa3cc57b02f151de0de810502a151d603081c50f4551ce22b86dea8e30b0412b43d98e661d2c72c840d07b151be23880550c7151b60f193b10e2951ae1df81ad26ee04348b45469a75e5172a33c06702ae00ac06a5465875a1cc2a31c7050e995186376870ea8bf1d848cc54438d7e1b04a21545d8b52184aa1cc70707d650e2a2dc1cd27e151661c29448854b187498a82a50d09515e25f84e0a76b18d431980592769515639484b909bd514e1888131066d51461df809f0561513e1e68410a64b02240439324a89b388485484972155512e38094498ebe1c9248bc2330671237646e891690b32164432856691bb285c46e52078112020c8c248dd91ba498c4a044dda40e1372983c75f260d50ee04480850b46165aa19c2c1108d498e1dc875f0ade1b849ac5207818e02e42904a3d818e02e40448083286525d60448087262a020c017801b12e926563ad8730925316bc26f49138d1a1ce2487c089010e4c5246ec91311ba24a418186f1121d24be2ce8a3c921f022404387131142249448788950c2a1a2a487c089010a14942949385125d237648988dd010602141dc81af023e04dc8af890f121322843fe926c91bb16ac4924327870a2424193899512260dfc90385ad121e23741818929024a5122903c37f121e237418186f1240e24a4092894ca40f0dfc37283b9240e4d2a4bac47909c125369308324864f245c1c2890912ea50ec10f944b023e0cc44a682fb24c60c9aa25c3b70106021c04281a7085a0ac250bc3b90106021450b5449a4c60c92a23c3d30805471645087fd24cd28f604480850b9e165a50bc5a903ee06b24dac5290a85264e04480850b3e50f24b6c6fd238924264da899306060ee4041802b003602141bf890912da4d2c2188a17035e04ec3728730942f16b42d18a17147a511629481252887150ca20c325287f200c431534b810600ac00d80852696069aa1ec5330b3150ee1dc8083010e0acaa1cc75b0ea1194e32986de93a70eeca1c4995876e020c043943a92f3274c4ca83c912f1274e1e183d313a54e062779380a8770bbc158543984660acaa1bc6f1286d46f68de88b8a86b50d41a35437868e1c4ca1ac77f11550ed637383b4a867148426f54318b6a15fa3bec77d0a8550be44188b892770edc49d47758eea122aa16d213029550ae02980a08d871af43618564a853086410d86dea84f21b443e85eea84b0efc9e8522789de11242489227096d508e2ff85e2a843018c0ff876489e713cc224864b0921507e082879ea83b02042788846a8370b1c0e3923aa83303740738d92844307fc11054178de61ce2a0ac0f32827073406a541181e6503e0e780d485430b34150940d841a0a7aa05d05f21b643d40e682d108420ffaa04c42d083e438aa03c105037a01843ce923b249a1da43f0848704ad456e2088823104a1ff4451915aa80b4fc406a80850751500e9d8915ea8030ecc3985373a6e6122a9ffd2730afd4ff607a80ed1d354df6274849b26fa123a9fdc57b096d4fe602a813aa7ef1d743984173837a04140b953f5a5b61e4a9f9c2791cf54fc604382d701a94fbe07e81051d094fae08c9168a7531da43c2479f80c21e7a9d0c059006d4e7e3ac874ca3f70bcc1db8097056129ae15c82010519299e27b863f091929260e8811302b928de18583bd066928a60e983a105ae) (ReplayFast.packedGroup 6 0x36fc6d6858f290936d60348db3057609ec6da4a5b9b6e1c8c0348db303fe081c6d8889f0c621c3c52d4db9836e4892103c209040e1dda326c0691b66019c6d5805d119e28ac2258db9058e0d0491d924d2472004c08381090922193432495589b7336e46e3444b8c960b2491d92390922004c226844b249a0d0c19f95598e1e1ddc44f4db99b72100c3a58a2ca97714846e053f38bce546a70bc5ed019a02ec2908e172552398c24a93f2a3ef125473146e9920a1c4c8fb87150dd2240433494baaaaf148473d55558c3618d2aa9c0692552388a529c66f14a54a8e0128019027639f637394b89087210c45440af815e09ec71f40af80ce377c0db80691c4e07fc07380af07b30aec02e879d0f46524c3b4920b0c9a19240838109049e1ddc09f889f0e1e2412057c0691c4e0aec0338ddf036e0334064805d004a02bc27b848309de39f41288e750fbe1f8c3b4881b020a37cc2c785e122d20e241ec50158bda4aa480a4f0180d241cc85c9543085a3c0280ac0cd017601a42909073217209ecaa18f018336439c20592a31e013f06033805d202a3ab47e287971f8140560708163111e4ad480a555190921f7aaa7c2c725755536aa785ed019a02ec954954d092e552aaa7c4a3093a17b406680bb25521484899554d819a02ec2909146aa97148489f55498e96242aaa3c5ed255155162908f888ccb1ff419446618cca1b4c3304f4984f23d22aa1c0c9017607eaaa0c27b1ebd54fe2f685770aaa54e2a9ecfcb02c64172a9dd53b0946125c887553ba1fa12748825539a93e54de8859535892e4402435c029003221aaa99c00f092154c601d93f5a7ea023aa97c6c70d821592a96c7b1029554ae37787150e62228444f832f0ffa219446f83250d8e1592a94c16320e1549e0338fa702c23cea9f0c5ab27c154963758736aa4712fc342552180d2389416482c71ce61d2c72b551f813e138aa8ec41f03f5546e2f68574aa3307fca4955178bda15daa8ac3c923e554461d98404a83f06f4a0f550d81920094a3d9168aa0f032c0648417080d541619783b9070d27fe4f9848513fd24264848714a9fb032405d81fb29dd1eae04787ab0255530e03d8081119a36742688e4aa94f22fc3cf45ed819202ec0a492630bda1c8ca6194a703f653f424d84931c8e1554a7794f6a9fb1c8ca579506a94f00a400c94fd1c92529ca7f54fd8052006424d84932a09535ea7f8e48a99714344c354c38bda19e44f2537f9c92126472847679b8a12646de45edaa1a530c2f68767028e25ec7d7c37d139f542c4e74767a986276a2f6c5ed2986032493180bb03f60524a63876690b31bf429388590a891d9e07280cd019201a40338fab1f5a3e9c7ce85e309d2190c3b391a51f5e09428d2c015000a4dfa7d7c2c9058e3ebc3a58fa28bdb530c0649263017607ec03385ed298e372a2f6d4c32a1a53e40649263017607ec066806929ae382c7068dfb1c0a17b42f18643234a0df4a65898ca9af530c93194c6a987032493180bb2a1a07ec0a480cd29fa17b42f191a52a22543ca619513028e0df4a6b551380ce378c24c8ddaaa23019c252849b1fda058c83f550f9c1a1264702550daa0e0522a85c6ff234927361d989ccaa1312847ef5507a9ee23a2a82d4a71c8d540ea81849b09423dd2a81cdbd092636eaa77c06729dd54063af86e107724d6209fc143027e12c2a7fc49b094243f2a24c70306f65122a7ed4fb2296129473754fb8936126473f54f9828e276aa7bc50d11f153d694e8783049a211a984c2fb26114dd62219374a9e70f041b845ed819a032437f85e28293033406481490bc617b2a77d4eb29de36dc03394f182be3752a77c06729d637faa76c02500320ef409d54eba9d6058c0b28f1ea9d73cdc0b08fa0a9cb095c3db815092cb52e44b254d99bbe057c6e054a182c23f3a2f6c0c901765284a6f85ed29b25284a7587210e461b84a7294dd0aa61cc2a75c72329c253947378e7f1c1653742aa8e65092a0ee4a6354e5a9d60e14a7254eb82c6421c83e849d13b6051ca74c37d12f5539e0b19064a9c3032405d83b903f55366a5085ed0dc2033405d802500321c8c39094e129ce39e4a6e94d90a35539e1c2802500325394a6a94e2a9cb019c7fa8feb1f561274a6354e382c2058c79f54dd80ce3784a6e8e0aa9c3032405d94df870a07eaa6ec15f1b85536e7278fd102c23daaa6cd4b9027553561c1813a8bdb17b40a488f91216533e37985eb10f6458ca5fc68f0e6d17b62f689010ce623f2a59c70126254a9e50e873a8bdb052406680c911f2242c2f689cf11c252cc3af94490dae23c42f194bf07824a9aa5fc8f921f20f4c47183ad074a10e40b781dd0be6061443e88f510da4a2aa59c8e111f2052448588e7079a4a9e8e98a1da54e22ea4e7c0cb019201a403383670e060db4a248313080917b60a4890b0e3a17b24e3c3cd23a623be2078885905222f22f6c069070651641be88df11ce238417d83cd0dee1cec45b88bd0ffa20a419194cf081d052606480bb0dfe1d5c2f68723070651641be81fb029223e447388e111be23bc2d688850bd526fe1df89ce910b0bec06680c900d221f444287fd10520c94191811f043e0a04170840f07820f0c3a888e30bba0ecc4e348ef91be0bec0348025003204ec47785eb10fa22143fe88290646087c14082e1081e)))) (q (q (ReplayFast.packedGroup 6 0x4262ff8e0501d2019c6ed81b7019a03240848e570bca019c6ed80c9004a54843a58749119e25fc73994b109da45a492681051bdd04262ff8e0501d217f40348e2500ce376c0648025078204244bf94810e0e52c44d291691bde226c1c584e71c621a047354109819a03242f2410793ee39247388723015e39bc2ff8e0501d2019c6ed81b700d2389402e85cf1caa0f745158a2d0dd649d4450889f22c61cec39b82c7068213b4926923b0022041c08487e1112a191c12b43dd93ee019c6ed80691c4a39240578e6f0bfe38140db80e91ce21c8c2e78a430af2032c0648141028e0f744c8852d13a209ec13c8e3d1c2a0aec20681ff1cae093c20287df071206143e281791bdd14b61bc8e4887bb27dc0338ddb00d238943268e49015e39bc2ff8e05036e03a473887230b9e290c2b985551cbe1bbc38788a1113e1ff48b188652a5e15942968e7100d2389472483dd057609ec71e43dd80ce376c73780af0b9e19341ee873b026e49bc4b743dd80ce376c0a381411cde395405785cf01d206dc32693f300ba362428580b710360f74936813712dd36267378e5501d21cdc2768d889cab020403e8e6b0b1e37ba6c4c0671bb606dc0348e251c920174423923b016e1f3490e8d890662385402681ff0ed936262bc80671bb606dc0ba81eb1bde0f240c283251291290e02e88bf120a23c448586ef24ea227c8b188650e761cdc2b282c7068213b4297922293ef02bc32693f300d2019c4fb84a10946125c52186e50ad616946c49145217e3fa42ff907b01c2058c0db890511e21bbc387889f22c621942b2852b11ea173c485954f0e75362603385fb0c1a182c8868feb20fa058c482952b11e1290e24b84a108b6290c2fd86050c1636246d74a4380ce009400c9537228a3fa42ff813b20f60cc40708163036e290c84d4a0d81c2019c24d84a51f9a443c0db886b148642424fbc0af27e6193450685fd0bf600a400c89f7149653fc88049f78c9a02bc9f98a0d0bfa17dc4fb8e550dca15ac47889050dde1cc419788df0766238c734d26124d93956012801929da4d7409d4d83a0c6126c82f4a47a0e2126c8394a0d805200645238d830936283470b8a4b8aaa292a70bd13d0c1a41d2506c60f0c1628326c1c029003244d483e855508ea183c9514a4793ee019c012801901c2291c89a910d1fd615540db813b0662290c84e4a4781c227dc03480670936127452386050c16360c2b5855511e222fc48291411fc6440c85d848509021bbc2ad870f113e081c6dc82bb1b8709ec8744d83949e360c6d7d4ed0e61293e014801914974a8c23a4a4781c2019c89e8ff1229e15540db886b213e290e929929c93ef019c0148025003227dc2aa847908ea04ec37194b90c1e182c2fe8a0d02c63fac24d8ff0941b420c24d907c93ef019c4fb849b226a3f7c2ff952893ef27dc89e8fe10bfe058c83949f78bf618347f1816320e9234688085fb220502be32693f30bda27dc5218a47015e126c24b953f149619bc03392a911f2234413c949f1fc242640b18f0091a34aa406680bb2a9502be9f989f71486291c2f68a4b0cde193406680bb015e4aa46d740afa7e617b45258a43148e19bc376870f11521f044fb88d10c9a283495488f902d205b4527849308fe17b470b804d293e39e4a4f80ae949f06dc2f68a4b148e19bc376870f113e458c45388410906234402e95531cca12b432580e91cd209ec71d82bb016e206c6e18737149d370e15d81b70e661d2c72a8341081a0f6a506d3f30bda292c5218a470cde1bb438788a110b627dc326949f1c9a124c72385550a9228326b8c32f0e61290e32693f313ee35c433a8a429ae335c42f68a4b019a02ec95486711b5f399c24995569ae3126caa68029003235c42aa8dae9ae3125c24d80cd0176019c29095371fc223e40b1901504f242624fbd5170c9a370c4fb8669094a55324fbcdc30c9a154c6b893f314863de406680bb0a4227dc8a382791eff187431c49f7819a02ec29088f900ce12847ef89f702c641c40cd84e29ef353fca9f4931877e24c26e1cd7127e617b452588f90ce2370c73880691c4a019c6ed8e491496234406680bb0a4219ec73685110a1618f413c827b0e2a385471e88a903fe524c3e081b702d9370e5258e490ce239c406680bb0a4239b438a88a7110e09e413d86750c7238f452386150d661bb43274d71aa8e19324c3c8a10ffa471a326cdc30c9a36f44c38f7d094a3e047b387232a0635c40338f2327e6032405d857711f215440b18f3b29c2495a6e1c64d1b7a261c7be84a52a063dfc0338f230bfe3cec0b188eb1b7a019c7918f7f0bfe3cec0b18f811ece1c8c2b98a5b88d623f24c3c64d1efe17eca4f464d819a02ec326849b093a261c7c492fd1f19261e32693f314b6527c24d80c9017601a40338f251ed23d4447c81631e7a07ec20f83791ee20d044c34a5b8c9a125c24e849b00ce296c2fd8f690e4617fc79e80e1298a01a47a880671e4a23c445f8905090a156c2b184810e1e227c1038db905920b1c7c58f71080655226d7c67508f1296e0338f871e4e3de43068f3f29c6296c6d6c0cd0176147252dc0e109aa54c474e4767a4262242326cdc32a3601a46d980671b5636dc06685ff1b5e06dc2fd8dc12a061d9c274849901d21c8c32684850ab6158c52d8db51b7201ec040807d1b1a) (q (ReplayFast.packedGroup 6 0x3cc2527c05d1e6a3d747a18163112e4b2494e4a2d9ad23d7a217c0671b563c9424e84d50c1a3ca47418f17037610bc13d8f1c885f019c6d580d90076127479480691e3601742fb82791e310f662888225015e019c1ec855f293e3c921ecc511015e089427a814f00d2019c516849d149e1c8ca4f8f251ea207142178e9b09a23e0c224827b1ebe0204125c2bb01c6127402e89a9247601ac91c83d909220044125924c885f527c6b49540884f10bc2134d6981b200ec0348f5100ba17dc7a44a4f819a02ecaa24a2d819a02eca5d4511815e089427a814f00ce126c24c8dab1b8a157c516846b0a22179c8c545119ad218c46d88511149d35a603d80811b1a13446df4a4f80d236cc0ff8db500ce36ac0e2805d0f4a207c2e492250e660334065863d0d1e1a9c6e34a2d844a126c0a784991b8a36d439180af00ce36ac2af81c500d236cc27a85110cf618f413c938b1b6212440ff800f244908960a78107015e032405d8a2d149e3df46de84a51f0208942f385e91e7607ec8c594e10862358e2a88730844b36f42528f811ad21c8c0338f23038a13ac07280691e9e01746b58d6324761f643f082250cf618f413c825103fe3d1a112c6311e8e00fc0ff8225114a093c18f8f3b06760d041c3841f1edd35ae6de84a51f02019c7918d6b1e76058c47580671e4636f40b18d69038a03942d8805d0b42361c74b84d11ef6164ca0e85330f0621ac94e8f469b0f019c7918dbd1ad2071427580e500ba00ec9184d6b8af236f42528f811ad21c8c0338f23038a13ac07281070b6201746b5923b0f4a1f8440f85c70ae615d42d2854b0c1e16546c3819122dd361e6de84a51f02019c79180691e9e00a400c88eb103a051c7a381ff049d35ae03d807d1d2e063c7954d6980d23d3c15d827b1eb5358e066807b01023a5ca428f7a949f053c01480190aaa11d4084c1090e4215ca521c68f079a505a516c14f015e527c3058a2d0aaa293a516c605020e182c398860d0bce019c01480191e463cec0e28a2d08ea15ac6de80671e46058c07080691e9e032c01383b3077e0ee41de81e9053e0e1c3e893211ea928e60648025076645a2516cdbd00ce3c8c0b180e1038a179c26a8e9700764c7a0a7c0cd017600a400c814f147211d426a8a2d1de2290c2904a4b90c6200c1944a439c92036430694af2a6128b6516814f1472527c3058a4e945b053c05780cd0176019c5164a39829e02bc06680bb00ce15547b38a2d9e3e157c51692a11e6d28b60338f1f1b6e058c478414f829e1554506cdb71ece126c7b4414f815e01a4033805d141a13d45168f691c9a3f3c857849d038a157c88c886b1486424ca569063007e038403787830ee21ec40a788910016004ca7a8490945b02bc5068a2d0b62126c9bf8db7148628e4309871f0ae528e651c8a4e941b02bc7b38e49221612948878a4320be17a45064a438052006423a81090c1e28e638f8576941b3924a578a0d20bd28b601480190aa216bc23a49f7819603243b08759080d26a607182bb108e1e7c3c1800300dd26966c384a11b01260e102922492ff0b0491e496f81c601a48458ed5007e4fd24afc28922b1256e0e192ba90370aec0db805d0682103412788c9241119362d384748bef0aec0ff9231011e120c3c987e104a1111e03482bb0572387219fc6f1248e471a083c02900321b943718478815f02bc3268029003227dc08385fb0c0a182c7278e6f067e39fc24a8a4b1cc90cfe19f827b1c810cfe6b591af019a02ec28e872300d238a46b580cb00ba009c0848e650e620cbc1c383bf034a0ecc19d8da7053e011c3cb8e3482131554951410793ee02bc326810702120cfc73c8e4f1cfe124c3918e6507bb15542b9433f8c9a02bc4fb8107021217fc2fb85fd067e124c0148019088e0f745258e46888f01a401480191496388a1eec4e9005200641ee8001000a292c296806700ba399c6ec8e030e621c8c0db80e90c8e0b04a82923b06760dba1eec52d07ba1cc439184470c8d14b601280190dce14b2323c0cb004e53b42aa83bf07660a7c71743dd9ada0f7473344478c8e09ec223464789d203ac32386e71ae1191e10282c100fe019c012801902761b942aa87311bb20654a828ded0676501a296c6e50275111e71d8d6307bb15546d7433f815e17f42fb864d13ee041c08480cb00d201740138d691c4e393473d8723067e15547318731077e0ecca8281a5053e0cec6d28e33008e09ec3cb8e3e8687061418983a4867f35a42fe85f71b5d04260148019093212547318e790aaa11d42fe92a2820f27dc057864d005200647368e6f0bfa041c24f8a4b1cbd041e084810713ee39247388723015e39bc2ff8e0501d217f432680691c4a019c6ed80cd019215cc2f29521026e0cfc46a8905147225a40a3852b13221c1ca5889b124da0bf43fd924910ca479c53283430d1a13b43a78db9078208141c643438d3639ca19fc6ef0e1e228444f87fd10ca159429588f512be051c9368983135204fe38394b0821327dc7248e710e4628ac08389f71c9239c439180af1cde17fc70280e90c9a01a471280671bb60334064805d02120cec1a1833f06821c3c72b88a1114e1ff442084a90bca233c47895210e961d2473984ed07ba2254223852d0662385402681ff027d14b64ad838724da0f944d243dd80d218543238667144d) (ReplayFast.packedGroup 6 0x210c25440af80ce376c06480bb0aea17b4a4f8e6d015e537c70240af82be17a447c4047819a02ec0238521015d042632182bb01ce4e2c248800f002a524a057c24b021202bc7248e4709263932057c109049602bc2a947999c0638242498e048aa714b472f8e6d093e39c2296cd611cce124c73d40af9b5e011e1258109015e011c2a985a90a5a38149b28dbc8a5b16a42a9852d1b764d94701464784f637f2296c0670a5a18346e5855f0c1616a42a98db28a5b124c2d485531aba4d94704432f80f60aec06e87a4808f14b42f3824b021202bc0dd80471aca36dc7248e470926110c7268605065e191c6ce81a51ad5191e3cc80db26d50cbe72480671baa157c27a80cd019620fc40f84910b9218f432587330d4e394a023c52d0496042405780cb00ba009c2a985a9065e397c6de86471ce21c8c40d8da1008e27dc1df827b0766541471e829f06761e5c71849f7903635ac13c84e3124309ec15a89209037019c6ed81dd0b62032c06481a51ad6184c73687610eb213ac074827904f6385471e81ff0576206c72b89f7080a0cec1c4824f0fbe1f140c981731bdd35ae30587308c8f127c736860b0c8e36840d287308c8f127c736860b0196009c06d80470e6253b41df856b0766541414f833b1c620b04102824f1ad61f7a197c5a9015e0424125852d065e154c398860b1ae2157c3234d7180ce37642498dde9ac312648fb46478212092c2a980af0a5a0cbc398860b0c8e27ca6aed5031b81191ea8f892a8aa7009400c86e70dca04ec6ae432f89ea06ec065806700ba009c19785531bb236ac6f1872304f20efc1d981a52a0a373413d829f1b1e0cec0268dd30f2e3742197c643092a36ec19794ed0c8e06941dc856b00fe0b046cf838701b628b22a9c55f1b6114b61258109015e01a40338e251b9e388c2af84931c4e18143058db100d23584398424b80d2019c1258d710942128c29690ab1e9e3eec85f8d7b21861c8ca4f85530c1a182c82381631c5f1cc41df88d88a5b35c402084a3049602bc7178e350bce1814306860b1c7606ec29680671f9a38fe0708e1c8a5b03842f380670a5a38747f6452d81c2182c30285e700ce14b470e8f228a5b1c8c06580270a5a1cc41df81a504f60ecc0ca9505053e0cec7e04e3b819601740138f3b20be41fc6bb87230e620efc0d2827b076654147619055053e0cec3cb904e9c6b527c717cd71094612841258109015e16c4033910b1efa3fa44d29147038a1c8c13d90eb0aa638bc2ba4e338682223a717c2bb01c6019c7f480cb01924d9483d861302c6223c3b0875925760cec20391229c3b058c6e3d25300dd154e2a985a90aed36d63c1806e9ae3092c08480af21fa3dd46c08d71226612946da8dc726ce41c26e3d0fd226e1c8c8998f7500ce3f7c2d881dd02c624142b985530c261d843ac827b11ce242c8728dbf8d6610342014db5a266129489b8daf8e4615d26b8c0cd01761484084824b21fa3dd40338fdf004a0064306907102c635c46d389050ad653526d3c6690cde240447e8d898c3618ca6b8c1090496019c7ef860d20e2058c28490fd226e129c39188d3908224144538714849704240338497093635c46d3824b2a6e36247e5424b9ae201b424e849b092e02bc27a810900d2019c4698fe1217244fc0e2855f0e46233c13c827b0495234e6d38d71092e0424033860d11a63c840b18f3891a7369c305860d11a6169c6b8806b093a125c08480af0a5a36bc2af8db38e6236c61df892a9b5f13d40338fe51f4a019c0348fb90a5a017439881a504f606547558fc31f2601ec15d921e9b4f35c424d84970212019ca9c8da71b5e058ca4f8fe09b5f14b406480bb293e41cc0ce819f24ad36b613d90e69b4f527c7bb4d718212125c24d849d015e234c6b88da58abe23c26b8c0cd0176019c7e58d731fc23c847f28723120a148438a85a70c1622843fe8d7111be49b4a0088e29ae335cc6b848d38936125c08480af019a02ec03388d311e2157c6d248d38212125c24d80cd0176019c4698da58a3a3f82516c33b2441234e03688d3145a1c8c24d8497015e13d40848069038a157c467827904f636b485c824ba132439c0ff824a9b13058c6c3c60d20b928b624d8109019a02ec28e95368497092c23f949291a7127424d84970212033405d851d227d0896a55861b07721c2431a823b070d04260148019021211d42aa80af044a033405d806711a6126c28e83d91e49234e00c8029021211d42aa8225015e019c6d583d98abe27ca0a7c2bb0c96234c9124109829e04241ec45118e4615ca217c067037607146e541098aaa04221ecc0af044a13d40a78107019602ec034805d0a220f642d3842f038a157c5168d87093a3e247a984c90c1a3e147a0808102c626a47b08427137e0bda6c3c4f500d201746e08db31b8a13243218dbf112e112441b8d69909212ca516c0af044a053c28883d9085e157c22d86690e4628b42568841114e293e38a8a2a945b053c39180af044a14441ec842f0abe071427a806904f628b452784d509a23d447af8f83010211241254a4f80d2017474d8e8b1d1e13243068e991d0e02040b189a8945b13d421781c504f6157c034805d00f6036451684c90c1a09e46b48f4b1e6a3d0c5278163253a53d4a4a4d6981b200ec6b4816327e935ae3c8808e9ad301a402e8f330bee))) (q (ReplayFast.packedGroup 6 0x367c23a42ab820e033400c929709aa5092036c9a5008e02bc12582ab007a047c03389f711ea1c8c13c84a702c201b47e28fb112b63f5c3fa8ead0a16063c07f8f948feb019c03481611f7600f4110c1ff05761fd4047840b0f261f643f08221049e0c7c19d83868a17019c0348fbb0576041c4fb8fe900ba063c4b78f95243a01f40df850b016d25be03380691f760aec066805d031e3e5403e81bf02ea15e4a428fe709ce4814205845c92b7019c0348fbb04f23ec40ff82bb0e46041c20f8d810676093c3ef8791011e117475644a7815e011c12582ab134a27dc47a82790e4600f408f8067094e039403787830f6225bc4ad8fc501fa4db4a0490e32a8636042ff833b21da07140a5496f93ee23d413c8723055600f408f806900ce3eec85280fd00ce01a47dd80e5117e017403787830f62368485b82bd0386211c27388eb12de134485e4da180ce01a47dd841f1b02550c19d85ff02960714860495b81ca24140ee803d023e0aec0d487830f0a1ec441a87d704f2256c19d8d811b42019c7d8909701fa4db26c0c0cb0192107c1ff83871aef0ecc9e2495b80ce23849a4824f06f20dd47d8801111ce237c9b6915a894f011c057824b134a27dc47a8723120a19a422d82ab00d242fc87584a70576038c42088a704f21c3c84d86f1269123d615580cb019201a402e8d7702c203f445f895b083e550c2ff8d81094a42fc87591450576038c0d481c50f0648543d887c3108e0cec0a685bd07fe05d447a8185206536060b0806900ba430c8a390ef22960aec07281a9038a4d024adcd7700d23604861914721de449c15d80e512b5360603484a5217e43ac89182bb01c6256a6bbc0671fd212947f649a5849602bc4d289f71acd26963918575015e011c12589f71aee05844d286070c1e38ba6bbc0672a123fa24fbc0cd01764a82155c9f704f60aaa6b3cd670942128c8a34d67a266129489b49f784f610b4aa18607085a019caa1860d0c1e1cc41df8d67094a27dc7f44d6780ce3fb44fbc16111b111769ad95428557041c6c584a31b01092e05780470496417c22e905513ee36cc1558d671b6235dc06680bb094a41ec421851a9b6702ec00c80a11acf359c6d8c27b20fd27de01e8ec301b227dc3c9808e93ef3b0c06c811f2a4e27da6d5c1c32a9d1176023824b20be11740574d67894a128c83d84d520e123363ab873088bb019c7d380fd023e549c034904703521e0c3c287d7241a1e44071803d025614fc6b3907b1b5641c4251845d20fe023c7618279207e508404088cd099a41e26d5c029003211d426a8d7b811e3b0a6b3c069208e142425084a5148e41fc4358da1207d092e02380af007a01a403381650496359c6bd80b1036e06e47e68fbb1fd23f1425084a503523f7c7f687830f0a1c8c41a920d0fae36ac29f812b002204041279437120936ae03380691f7621ac7d88da183fe088a6bdc0af008e0594070803d00d2019c6d090bf1fd243ac07e8d7b03513686057804702ca038401e89011b8d367e29f812a9acf02bc0708047007a019c6cf89011b42359c7e64da19b3e240405784a5008e038401e8d671b4124062f389009b43019c13d8fec9b3f092c057804700ce3fa40db80fd02ca038401e806f1af738743c285e7241a04ac29f856e9aeb154423a4d6b8b42137a6b3c1b71c3935760db8e3e8497033406580c90176019c12581b7036a06e40dd8fcd1f2a3f5c7f58d5d1472105c1cc84050b9e14826aec24b036e019c0dd8feb1aea17e4a4f424b819a02ec125852093ef00f496d47cfa51a06a2125c0af008e0594070803d0f9e092a421c6051ad51f3e96d87d08497179c057804702ca03840f440af808e032c05d8d671c92092c4218e05015e27dc73686050f9e036c0738da11c7a35ac21393308f9f18142f380671bb6057c6b387cf1ad527de2f380671bb606dc07e815f029a1ed43e880e903d124062f4951a91a7036c047484380ce376c07e8d67019a02ec421954329c210c44698e6d22e6146a469d54300ce376c20f8e57038601a4712842d1c7a0aec1a080eb0a16493444d807b1bde063c6d0484380ce376c30685ff1cde0714421481b83221cc2326c02900321694326424b903639b4057804700ce376c6b3824b028e057c0a28e050c0e183c2ff8e6f09d61cc40348e250196017401381a107660efc6d0829f00f6037c92a8e30908739b42ff8e6f09d6183c30380691c4a359c065805d004e1cc40d083b3077e368414f807b0086037c0478e310aa750cc3c7424b903602bc72480290032092c303860f10861c8c38e856b1ce2154c23c94ab0cda2402421c0691c4a019c6ed8e491ace032c013873108520ef41d983bf03220e1c14f8def06764b84718424b903639b405785e71c92011c08f8e0501d21f3c46985a50ad6241437788430bfa1d64737890b0b7e092c47a845b27c9234e6b3857311d61d748b74843808e392405785e71c0a206c73680e90f9e359c39847cf80ce376c0db80fd00d2389406580c900ba07a43e887cf0f6a1f14449936d0676395c20b83ff07120e6493b8dee903702bc0338ddb008e1834702815f103639c47248843120a1c7433694bc908719c4738481b815e183440d8e048f57010c06d87aa903719a402380671bb6057c2848e490e46234c25544a98db2155a057c047015e3922125c6710e1e) (q (ReplayFast.packedGroup 6 0xdbc46c45538052033408384c710361652288c04700da02bc2678029019a1544045849b0032154c23b84c70c6217dc39585fd04f6144470545f7808e022c284811f0c26163c0d345538936133c2a8808b0a12041c70a86130aa6163ca86436f83fe0aec04785f70f26050c1b74e158e5617f413d8e0b04f2144615a855f1255133e0218511099d37d630785ff22de10a40c894b9011e0e1c3c9833b0f6a51dc0a881c51be9133e083849b0052022c70a801908ea133c70e80df00f6126427480cb00d20174013950f1c56183c2ff916f29f607141df83b3011e0a7c3c794331c6d38762bb87230e42543ca7087309c2b00a400c84750a1216bc014801909be11d26e1c27b1c3d36060db80fd00ba36040f4486b89d203f402e8e072a1e0204224886b1bf2012400bc1ff002e370642784b29b7703a40db84e91b02488c0f68341081d1f960ff87e49b6717ec6d8c5790bb9368613c8df88e5b1cb439580bb00320ec4a3e4d9f836e039c3cf4d9980fa01ec03f80cb004e367c6c88d9907360efc14f4d9f80fa020400c8197284a13346f84d87867628a26c0c7d10f9a1ed44238481029935fe371945e9aeb380c24a827b1c1935960d487850f2200f404749a5836e03f490b88f51b8645024b7c1b701c203f40d482bb0f0649443d8883511221214240938889b3125c24d849d007a03f4034805d148e412484284d91d8e01ec06c8279208207fc4b7929d08fa4ea226cc4d904f2410226cc069209200f402e81ff09b2134413d908120ae020422493a9035125be0ff807b01b24a743c187b1106a50840a6847f016209424adc1b701c200f470e48c58a7a1b7a3d7c8810be9154e08f81a68493220441340af808e047c05794ef00da019c1248dd5093627dca504249808e02bc0b082490aa51db60fd92630ae9154e023811f015e53bc0368e47092627dc72642498eda02bc02381611aca047ca77806d13ee3934274824929fa193430785ff1c9e0714a61873100d23884065805d004e06841df83b31b3a0a7c06f808f0aa638b2124c0af008e058408f94ef13ee39340148019118a1ebc23a8551049123160578047023e07dca7747af8b5e092603480af008e05847108d65023e53bc03394e104921cc23b6c069015e011c0b08e211aca047ca7780c90176019c021804b1b3a391c0a481a105561cc4726860f03f6092621283671c8a0d04a6540af80da011c03380af1baa03f43d78e4d09d24dfc12481c50abe1db471c895b134a25bc057804700ce375407e87af1c9a01b42498e47118a1ecc906879126fe01a4710805d1aea21ac70981ff0ed2112472584d11b3a35f606f808e9aeb019c6ea80fd1b3d2696057804700ce375407e87af1c9a01b42498e47118a1ecc906937f0052006423a84770a7e18c47098049025525be057806d0f5e393424994c31c8d1db60338dd500d2388415d80eb294d092612480af0ed9231612480af00da011c0338dd501fa23d43b6ce4f0bfe546a124c0af0f5e39349bf806d09d2011c0338dd501fa01746ff88bf036e03a448088c50f6a224c0a6847d260622fc0338dd501fa01a4710805d0576092471c876d12b7012413b8e12918b019c6ea81b70fef1f440f447af819a02ec2908067015e375403688f10abe17ec72742ab819a02ec3fb40af80da033405d849b093a02bc06c80e1055654ec88c8ef920ce1354285c60d0a350aae05780e101c60364036849b092e142c86f90d91dda0aac828450b815e038406c806d092e033405d850b0a3a14843d784d51b0d1ebe3068ec08a1701b424d9537015e036477a8149008e019c7e780fd01c2360c03490af1afe00f406580bb04ee424c0ff84d90856027c17b44d98a161ebc253c7db04450526014801909b235d2057c047007a01bc036849d0936033405d8783105602bca9d91190292183428d84c9222a13bc125c449096502be3c280af04962314023806d0936019c7e780fd241a1e4401e80290032129c268808f1de92316023806d0936019c7e780fd00d242bc3c2920d0f0600f48898081089250848498d9f10d5092e05789f7029305240238067117e1e0c3d8878500da126c01e806900ba418c7e790af112606dc07e814d08fa120412587688293011c03387850f2201b424d803d019a02ec4ad851b11f213544b788c50b62052429186e892df3e844698ea692b71e243e980670bce17ec4628fa11fa206ec0f448c5808e22fc3c187b100da03f4462906511eb0714468c55f0299231602380fd0f061ec43c2803d00da01a402e8891112606dc23e855f09021da4858824b8492211a057c7830f6201b424d8497008e019c8808fcb01fa02bc30688d120ba157c44840af80da125c24d949f220101b606680bb015e092c03688c529fe23d2462c0af00da092c06680bb118a443c25288f5a542442a462c04700ce01b47e680af02c2092c01e89f7221603946da806d015e011c0338fcd02c203f412589f72216039447a85ff221a071427588c50782183c3038d7d03ba1ec40a5833b12b65004a05495b80d242ac02e802705c20aec423807f00f601f48668ef1203a09f41538a1291eb01b4057804700ce3f340b080fd007a092c4fb910b01ca23d429f87a891eb00a400c84790cf215b2462c0671f9a01a4855805d06ce43d41638341118a488a3fac5b12a35142e0148019094f) (ReplayFast.packedGroup 6 0x3ef4398842908ba0884758422580ce35c424b849b1fc1005e0368017044a125c24d832f06de136452385ff0896385a26cc0af00da089424b849b093a005c197913f00d242e4023816100ba25bc6d6436f80da0894023816106dd0cbe4fb80cd01760cbc29044cf8b56155a197c047044a058445f806d093a125c00b80af00d201742f385fb065e038422590bb12de2692225c047044a05846d2806c865f01a402e9075208a41dc0e284f50abe09ec4d49052844b005c02380fd015e01b408f822502be133c22585730dca16942ab8533065e1e642ff852d09261364732452d8bfe39e426cc55f13e6183c398917f08521172197c0cd0052183430585fb1c1635d42af8dfd14321cc451c8de70af6381c26384cd1b26506419744cf8aea112e391852d0a1227dc2fb84951c050896036822506dd111e2d6855686df112c2ba4225802e02bc0368225120a1c8c29688f10bf6157c73284951cfd089600b806d008e047c034870d1b4e23c44fd85730abe158c2d285570e1e1b5436c889f0cce458c34687370d36242a00bc017008e08940af806d13f619d447e4017815e0894391804700da005c223836f0cd2116c26784ad1082229c37444cf808e01b40578017044a111c1b7806909b20aac13d84cf11e217ec2af904b20b23b240718d64899f011c03680af002e0894223836f0e46133a223c0af044a1c8c00b806d008e27dc13c844702c2133c0b088bf007a03f403485ff11e211f42af90c5213e50843c181a904f643c2223c0af044a27dc3918669002e116c03684ad1082229c22385ff1cf2157c5274447820e1c8c2bb843129c2358a1ecc5290a810dbe034805d02c237ec70482ab04f6364c6fe80432832171a197c0691bf60aec03d805d0bce210c2fd94dd038a13d42af832f249a207c19d83410b9238043999506844b005c057806d008e047c06680bb00d20f641b781610bee191c22382250e5a37ec704864314ca294c235851b0bf6289c2af94dc8e5b01a44fb8e270c8619c4532422582c2089406680bb0e5a10c4a69422582c2191c2238551020e00a400c87310f02089423b4781820e058432385510e62111c07e811f00d24c4c31e81070e0a1c242ba95070f0210a4a5c83868f0301a46fd8e091c0213242fd81c30682381c8cb94dc8c8f041c014801908f211d43c0864729561c742b947818e4215dc396c60b0c1e3822323c0690bee191c3218e2713ee37ea323ca11024a2592223c71d0ad617b42af8447144117de73d89f71c19111e06680bb00d211aca55851b144e39ec3218e2686df01b41b784470ad6112a223c0af06de1c7403680290032111a288c87d0be90dbe2b983d9002e0dbc267c8f90dd21ebc45443d987b2179c2ba83d90bce011c0af806d089736942f643d9808e057c057806d0052006447c83d90e3a15ac223d4c113f50f66023815f11f215cc1b7ca5b00da01a4014801908ea11dc2b588f113f624142af85630cc252ac34687051216022e3c08736802f011c045815f11d6011c045815f120203a40db806d0932126c05783d906de36a42688e770d72390c00b804904ea386a00bc06d0892126c24c80691c56011c0af88bf09d203f4057805d1c8609d400b8e1a87b3010c98f436f808e022c0af80af0e46241448088f9117e03a40db806d093213a424d80fd00ba23c4242847d0abe158c2ad870f113e22ac414827906de01241ec8447284236ec3e682c7081e07b2223c0691b850f6632681b702be041c0658069004e54646cb8e291b0217f439884470e5a0aa414f436f80d2383c13d82071c220aec6dc408b80da126c057808b06de36bca87436f820e00a400c94e108620dbc6b1847486df041c8b9408b811601b424c849b020e02bc023864d06de183c22583d91b51112e08382790e4613a4034873104f610a422e83bf077a06446cb8d951b360e1c6c8804903fe03ac15d833b1182501a1ecc1f708b90dbe32684e90936041c05d8069005200646fd950f1b2609ec6fe80eb05760dbc23b80a10c620efc6fc8731009207fc2fe82231c161f6c2af88cf28e90dbe24d950f06de01246d0436f8936364c2688e07089201a46fd950f0e46142407e836f235621aa1b7c08100d237ec13d8dfd057601a46fd805d0cf618f413c87e51bf1022e036849b0a12011c07e80af0116010c06f84cf089614441ec950f230a01a46fd805d0052006423b88eb0c6237e41b7864687b300a400c85ff0bee11dc1ec867513fd0f661ec94fa8bef022c28491848a231544083851129c2154e21887308a23154424d8029003217dc23b85110aa517de045850909bd112e023806d015e133c2a880430936041c22585f729c2543c13d87d51bf917de06f849b0e6210c4a87827b04f237f40348dfb011601746fc82b50bed1f5624d950f00d237ec06f805d29ee171e1b78da0886310c4aa14553803200a423b808b2a1e18c4490451180f6126c03494e11bf6543c318827b1bf237f40ff82bb04461f5441a942108fe0942225c04700da02bc26780df008601ec24c84e90936041c07e80cd00d2017401485e70ad61444a878e2b0bfe53ec0e2855f1456112c7408df5098e15e434085c71c6e21d416080b68a23011c03680af099e15ac2a5855101be010c24d810701fa01a402e851104f2183c2ff855322de37d413d855f1c8238a470c83bf0bef))))) (q (q (q (ReplayFast.packedGroup 6 0x36fe347866b0805286638988a10ffa216c50c4dbba87e150a6dcd26b0e2936be45187149b5b19cc30d8da49b1319cc6c44da98e4637fa6d3c6f3297d3696380865c9b43437c82885e921c1199633288a09b37280420a4d998d961cc26cbc0cf03f536569cb91c924cd364e1e48c7a9b230bbc15a4d8f8cea18d26c0c05909c5261e4c3915e9aeb11bc6b9c2410c7135c645192749acb1b141924d638d1e505a6b0c1c901a9357e11b863894cb0f249254a5b802e254a529c2370c69293e5258548948f005c4ec4a398dfe1d42515c2f10569289e1e9925f14434a0c39c4a19a3be150a508c0e525e527fe2d4946a93db1bdc4f6481d80b220724fdc0db263d27de11c92fe81bb037493e49f3837e4d423d0c1bf0f41269608592e28f2f018c3cb497581ca52624b7c06328352596072937c927b07148cb493185864e0a456c0e51159109e2848426925712746b04921838251e2485c5a128ad2406168941491fb073ca1148f98a564e62478c0df26752276277889c91330b1444c489780ca225a094c16502511f662d187d88e87167c3a1410783aa041a469c04311a523ae2d7951e91b3169c4ba48d78396055a467c1d7258123261e691d29183076c972489380c2224a45fc0d9012117de3ad85f68b8f0c342e342ab83aa0aaa435c7572385206e16a91708fcb014412247dd8f5e26b23edc64b08fd1f660c285968fab06143e7c5950dba0ea23d7c07d00fe4e5a3ccc50705b203523c0c1f728b91d0e0c282248c9b19e4326472d86260da2374c6772a1519361c2950a8c8f0f943a745f787d652022e3c3af0745154e8d282528a831b6c331452d82c6553a26cc0e308fd135e0b2803d26dd11fe8d2949088fb141c0ed874b0bc11176102947088971d643a844318df21bbc37a8d5a885f19b43388d54884f126c6b3439b8e12186c32e432f99e619ac678430580760522155c11b28fd0aa60ff82c7049d089629985948353189c01b416b8dd6480439b414f8812101c1d683a8829303649fa4109823616448b441078a06163c2f040cd8c5212f434240af8416099a036c2970559011e325948a802f019c00b80af00da04240a78047019a357c6e589f7086208946ef95131ac6462a066c067019a02ec0148019092e126c08381490a3608947d484750862358a0a4c0cd0176148424b849b0b5e041c03385531f51011e0a7810900ce005c057806d008e01a40b5803d093612740b28149293e3ef47f98eb104f6234c3e78fc682930aa40d4814909ae08920d4c0cd0176148424b810702ca038424e849b00ce0334064806900ba08947de8ff309a209ec3988fef1f8e02042778449057606a43c1882b108e12dc0dc81bb0af23f647f887430bc10aa60b280e1093a126c01e8067019a02ec03480290032146c1128fbd1fe611dc3188fb303fe4a743c287d7044508862d781b082d7005c0338109015e527c6ef951304f61ae46e9414f8212005c03680cd0176053c22d84970a4235c20a7c0af02125384033801700da011c06680bb029e372c6ec816b1bbe146c15584c91b1e377402184ef0892234c3c78209905612ca0b5c9011261053ea708067023e00f424d849d293e3fcc13c8fb31f525314070929d0f061e143c8844b106a019c0348fbd03fe0aec128847f011e3ac40cb8f9700fa03fca104109802e02bc0368047029e042424b816b1086041e03381071ae505ae24e8497007a17ec30680cb019201a4033816b016202941048165036a06e40dd8ff51f323f6c7df82790732105c1ff8fb506764d22104c0a500ce01a47d28f9d1f5a0aac391827b04f23a8c7cf82211f3505ae24e8497007a17ec306806700d201741048fa51f3a3eb47d582ab04f613d47518f9f00f603640b5420982ca038401e85e71b8d04260a785fb0c1a019c00b806d008e357c6f0842f108608246cc81091b1d082627a806700320aaca1281971bb213346e484431bba03fc2bd84b7243205d2084c067002e053c6af806d015e210c30685fb1bc210bc27a8dcb0c0a179c023804301b60aa46f183bf002e019c0348dcf00da190c27a8d5f015e032c05d81091b9a54646e9842705ed042600b806700d2373c036864309ea02bc02e82751ba6042415d94930aba156405b9221060a082436487d30efe07ac20683468553019c0348dcf00ba09ec6e9816b85761f720a7c067002e0cbc6ef80af00da0894083864d2a261c8c13d8dd300d2373c24c82791b9a07fc0a78731077e005c197806d044a041c32680671bbe126405795130e46011c13d8dd300d2373c13c8dcd03fe053c39882a9009203ac274805d127a23640b5892a86df1f6411142a98196019c013807f00f601f46e88d8f1b920aa41cd829e829f03ac274806700d2373c30787610eb217f46e58de1085e053c31e949311aa23246df88d6829f019c0348dcf019a032c353814f1bc905ae15d848508fa1bbca4982510e1e1f7c44f88a90ed221943e0810302d606ec2b3432f80da005c1128067015e011c08f803d093612747f98723065e3ea4a6280e1002e01b424e806709363fcc057890506de112e13d8fc686df22fc00b806700da126c0348fbd093a3fcc023803d015e017415d81a90f0609e441a8fb303fe4d2412886f108fe192438787651142040c0808894865f1c8c033864d020e09e43078fb304f63f1c071806700d2) (ReplayFast.packedGroup 6 0x314e8588e4f21c23f44447906497ff314c1e98bfea5c3514c19b830f006d4b6e09b8338a3fb049437691fca58f14ac2df91e69ef71ff47bd52c18b6205aa510c09f12510e461e48a2107212f861e483cd17c14aee1e4838c95870f0c5504abb95762b0c2df8abca5472b1c624c5b315812fce62483d317e52fae1e683c917d54a5e0bf8598a51f1c0c93e410f821e044436f52838ce61c04331527d862e0da2937c1cf0bc549ae2d784e0a4c345a40d352578b46164a92ac2fd05f62f92929c1fb034d48668e292749abf18743458505046e357a3d0c2050f41466e1e48d6293ff4ebc06a809313fd386629d85949a771bb469d4d5f877e18d415686750c111f3e5ba83d3170900a61df861d052e1a1c0148d5f030a168c3e783a705be1d2c0ed932a9abf38646af4fef879a3fba70cc29714070efc04f8237056500a630e82970d0e1a2c2828089077e486401486d72336494c0c285a30f9e0e9c70f91891c32280a929cd5f23371b8c90f82970c3a1a2c3438505243200a436b8089077e027c2d78d7528a212f4159919b1f661824a5586310a42138a70cd2190d1a0efc37181850b461f3c1d3919b0b62462498894ab0cd205ac70c4d5f852e187434586870a0a357c263523d87c24ca290fc5a928bd00a604483bf233a0e8c0be818507c2035401484c71eee108ca285219877e024c17982b0a3d700ac8f54169892e05a290bc1850b31483e05f80bd080d482610f827ca40316a41d992d8827b1bd409e51b18b7e46c28fcc761076947de1688406a3e70f3420751f18a52149c65051b18a5646c28f6c3b31be947ae00d813b1f6147864428738a3bf0f3471b8ddc9e9f14ac7a751c9818217928e1c3b3237f16a46fa46258a2e145406a41a98c4a06a2822c627208904f643291630a5616fc2b3873b027a53ca8d9c185074946ae37a81471192469693885669e63228444f886d22c63cc42bf5197845208e401b518b85be0b6c3304fef8b6a3fbc93991d2a2e3047c8f5516790561e3a7a7c6fd1e9d456e37b86fd1a61151ea1f85469e9f051c7a7857ea26b1bd429585bf27fe1cea47cc5bf11f249cc4644d018b7e3402873c7571472439c2ee511581360882878c2fb024a0c92877c16f0355259e4b3873a9eb70e147ad50eda84e4552875c6f50dee2dea55dc5b50b6e2aea874d1d114020c92873c75710d6141c51c50e5803e00c409d50e3826e06c27a7cf4f0acd431628185dca18716b40c2943ca18316cc2f750bd824a510285dc1ab035a42e6027813aa16f03042f150a5a2ce1c4a84fc6ef272542760f18a7ca137045c0ac5099a99a17aa84bc7050e9d147e068851ea1173d3c8aa50838de2047c8fe50818b6e369a83cd01520e7014c0d750598a5616cc8d9505787524fb41d250558de63372829c67928b13b0e0928ec2a09f0f046b15049824a26d2822c25d0cc541063b2882d905a118a81fc5b10ea140ce0f184148a47148c3895015835606bc07680a09feb007c01a84749fdf14a4a184fe78dee1ce27f2c64b29253f8e28185e291d3005c4744023810a008c7dd4fe19f660e8a7efc6eb0de21bb46204fd782ae0d9a7e3c621045618e25cfc50d173d3f1628185051d553f0e7e08bcb0b662f0a7e0c5b70b6a2eea7dfc3b31f2e0e947dec1cd03553eee1d283a7010e3eca7dcc085010e0e9a7dac0b9018607ec9a54fb386320c6c01b4fb1810a020c0d74fa58c4208727ccc1fb03593e5e0d581af01da07ea7cac4e101e214827c9c67f0dbd3e2e095920f03d13e263ad83e50ea13e1e375894c9f0709ac3924e018b6638048aa4f7d8b6e2874a924f5f83e610ea292c5250d8e3d7a7bdc2f9064523be47787389ef316fca924f778dc651ea7b7cddd079a23ba7b0c5b702d53d7e8f085569ebb19dc3924f5b8cee512a7aac31307ea0e927a9c31307ea0e8a7a8c6792a153d3e434886e9d571d5c7554f4b8b56026c23684e29e931b6c1d14f4780ae11da7a1c621045618d279cc0e72a313cde2cf85331e6b0164799c0550aad3cc68f9816f277d3cae37083130e061b7a3bdc77b0e213c9629192749e470f349844eb185c23ac2790c5af23f1150e09285429e3b016423c4e4384c6390a50cc12514313c6ea2085488e6f16dc39b4f198e060dec1b4466f890a19bc78c871290f321e444f4f19914e221c3274f1785f61bec3bb4f01878247b2764c3131d8f1c241b64dbb8a4e36ec8e34e319c62457a739c3b3030a39ca761d44129353ac60ee84149d5b0df43924eab8dfe1d32751c2fb06451f562d183b30fa93a0622a94729ce7165472ac6cf0e61390e384872c9c830b841564a19a886286271fc21f064538f629d81890b2938ee1fa87070ea138de96388bc9c6b08dc1564d5f889e357a4f0c01713c138c617d926a9c5f49b419282fb17cd36461db8d908ccb19943894e2b825e00da713c0d1080d38962d5846d2791388e1bc83669c3f0edc9834e1d8786500a70dc7571471386600b89f09c2f005c4f74e15802e26e2708c2a7054609f2707c2d71c0f074c2024e0190da4f6a6fec16f272d37ee0198021027537e601891689beb1b849fb4de7a51e1c4a6f2c12523f9377637b83cd0e7137663ac94629ba71d6c3a64dd1a3924c3a6e7c3c924ea46fc9874dcda4da47c493a4dc98e0a199a6b8c66b1b4e35c445c4dc78cd651826e1d1cb0e71)) (q (ReplayFast.packedGroup 6 0x46f48e948d58392021407a9228918f068c9b048c3839a486a449c05f2555208601e80ff01c205d4a1a80708feb021c16a80d48ed313bc224848a8be703fc0da817484370a7c10d86848bdb109420d87308b73071498245638c3a1a1a2b0d4eb104508962cf82248abb0b84904455b8eb60d1e1dc82078dca4d62051d4cd014652f42ba8a5b11d2051c3ab94bf0bda16c43a883c113c216cc37e801705f60d1c4038809101e216c412949b13b2277c2cf85330b2a05bca69899d1f1247444dc41e58772530a0a0c3c1207d02b6071807281471fd400b94bd014650e44bd40a3802e531c70a81e5017603240fd89e1297a23a452d85b30b72005c0128019014615842af81411c0a52bc0b08f3b02761554838804129d20e1c09f80ad01c6379c6cd89b0815b381403987830f0a1f0c3c881751ff2064c6bd40a383ca02ec06481fb00ce3e9c2ac855d1b963e844f088e914b6156c00b805d0ac6474441288210f7e081c0b381230242028c0398783106a093c12980ad090e4ea2051c067040e372c7d3805d014e028c071824f1f3e1f7c13a87691f36113419087768ac752f41e08e1b0ae9156e03480671f3a157c82343c78dde39a20f2c017297a278406480bb00ce17b41e3890511be23843779161287204fc450889f03f6239c47187fd10ca0794734926729e601242b8853f02561e9c3d687b10f1201c470588931bc10f1e2f68017297a278406480bb00d2019c02e8571078e17cc4c888d5287204fc4e881fb2a0626c40f1811f0aaa366c7d58e0b209641f483a926d01c6156c0a085630082110c3fd8207275117ce1e386e522c21bbc2f985ad11860ee44ca48c38bda278406480bb070e25dc0fd94f08be722843fe89e1002e032405d8069287204fc0fd8f27023e15547348997118e078c0f283250652382c825907d20ea0c042219368878f27842f680c9017601a4033805d12d2230c4a291610dde50e409f889f115222ac4a781fb1292220441481e31e4e379c2088fab0be6382c825907d0aaa0af407183c70ab6050427490750f3a081c020931aa9bb0f04a504f3f8c464e92793c06729ba541479f81631e4d54160b081651f55540e4f080c90176019c0fd89d129ba078c79f81611f5552f64f094bd2a3553f637a91bd24d153de189836ca9eb1b741d24415910a4d420f2c8ab105222a444081e50be603ac20a54f381fa14bc2b354e79fa2539c72754f183c64192a77c3b3074952fea5f94ed8e1a15d2a75c80f29a5538e3868570a9c312fc9c254df8b4646baa6ac6cb2969534e17e838ea99b005c4ed54cb8a4e1592a61c5a3260d530624b913ea97b005ca5e54bf93c2005c70b85ed0dfe52f64ed85b713e152ee0af8410a97305840af8e0ca9631b6c369836ca8430bf43bb5369807e50849b454ad8b3e1cc29d4d3a900e51df63be870ea957157c4ba54a786060f0c1a254a180d2019c38494230db60dc29cdc3b127354a0e30d80692505527e9d282971e9124c60df8930a927057ca49526b813e49aa90bc5a3242d1e063b0878080db0ec40364a398eae28e270cc5a31c314e4e1d79392a933042c46b549580c653d2911c061244548de32584f3246e0952a49c1b726fd4dce250804100e11f8e3f1878900de0014128497582c625d424d91951122004c00193729b37366c93642eb85e60bac06a546b8eb21674a3550bda9360bf485e4a398dfe1d3416f8a38a9230efc8df49038776240a352c7050d4a1d3aa45c3bb0e6151fe02b8474a3df1bbc8f7547981ea4972a3ac1f928e14ec69d8871087031d641c0547385a65042a38c3ef07da0352a35c5cf0c2551862da91d29f3302140418f98a8bf020c04484e0a8b30dac1358370a4a7021404180b90186494aa2bc6d50dae0472a25c46b0c65008e1d98085010e030c062932b0045510e30d870904c6198aa20c61f08d218caa1fc6210456096c18a821ca87b1b6c369836aa86b1f143c254338cb61b7aa18c3b903ee4dda545c3c9151550960ed8404a8471c2433153419f664d02971c47125c5507e9e781cd03a606b29a0c5ad268200daa0ec0bf1b2d506e0e49168a83306c40d6810d27f1505e02b813a997f0c5c8b44c83990632faa0ac1cd034d34ee01b81811f7510c62188d3a9b870f246e19266a81753ac6ff94f11b6d502623485350aad501e04280870751500639581b09bf337e414f4f998172030c7cc53b5a7a613249da538381124e0a2f0c5e1020e4ffe0ed83a4a7ef0f341e48aeaa7e7165c9f6c4ff0bc54f6e1e18b82a7971b543314e19830638629e4c2cd05a61a1a28fc0bd0a3d4f161e08402a77f07440ab539980b218ca9c9c30d06694e260e99168a707113c01b537f81fa05329bec36d06d24db60eb81569abf18746af50cba19638b424b90cc8fff1ffc19151c9817a47229b5cfe30b314d9e0bd81ab039604729b2c6f727954d6e2af941e9907320c1e18c42a6a30f242084d839b0637fa957cea3255e4f2a9a5c17f0b294d0609781811f7d4cee375943523b92ffe38492f30dbd2fae5f58bfe97b70f245ed5331807a01c2994c36d2643045c36f531f817e02f420253098932129472452ff825a00da97ec30f062200da971c3bd08d24b8a979c31525e54b5602992d49abf357c34352f3862e00da972c4ff0a35429637590a481171bac04549a980c626a2971c13725c1) (q (ReplayFast.packedGroup 6 0xfc24e80730f061fa40098a6b1d1d004e07b8e9b2b4a03cc74380f71d36035c06080bd0f621dc401f863d00fe35bc74b849b12ca2234ace80130f121f4cadd80b105860b147498ea10cb2196cade8e8302c6157c0a58e9d06761d2c46085e30816179c0f655bd86c20574990c115264156ee02f88a5108e3a0c0da81b91d0a3a4c1b08a48a423484403954bd81ee3a6cad28e9701e63a1c6c68163036e01fc02f80f71d36035c24d89750abe52f474e878324a2211cad382c51d264c4475055b9883a2302adbc1632b3d4b7615c950325ba0a2aadac55f2b3d56ce3b8959922ae3a5c31e8657091e127474f55b183b61d2c34095530bc94cd699a8e90ab5f3a441358e88ab5b18f435355ab893617ec74d55a983720af442355a780fe0b0c91d55a589d23a5a41cc2bb05823a3c41c8e8ca7434b0c9d05585838a0704ac28e82ab474ff46c6959b007e5672ad0c03f2701567e0ae8e82a7cb16b49f2559d81ca01caacdc49b1b190d561aa8e90ab330d44748559780c61e94912884f002a12da4c1c07f1305560e7468a291d091d2602c8d6f036606ec0dc81b7036a3a747498e831d0a13fc2fd8067010a044c2f185dd14921d242c6835d231e560aacac0eb1b19564e00a804681d703ac164849b0fb556463a588fcab1f06cc6b793111d2606fc0e18e851d06163c089916903ea51ec39f8106ab1b09ac748558b9d1e562c3578e9eab170afc075849b0fb63a2cac4c2731d21561e0d9815aab0b29247425583a58600daac0c0471d2d4fde325844309ee12426c9d3dd29a519561cb83bf2359194e32a865299070efc04981b097fb17a48264be99b2632da590cbfd19020f0c6204b11987a32e41e18c7c96072c0c5fd83d3189d2c0e1e683c917cd2bb65fe83cd07922fa2561cac315da2c0c1e98b2095874fdc58083c316212aae5458ac315552a5e057828695172a2c54b4beb97d6320aabfd15f187931365fc83d31899493e070924e951b0ec4546534b8b464d2aabec5af09b555eea9e8e46aaf30b049a455778bce15b2abac01309152a368ce81d307452a2e5458a8caae7087c03651d78a52475c2be4be587920f345f244298bf603d421481cf03f52f6e1e68bda993f309c63583c3193d329e6388c2d0786329a82ac6f520a955c624d84931ccd55be00f803508f155b673c849d228955ae09b83bd0b5a3ec2ab4c23b12d10eae0448087010a0e9c1d5872f0dba16624e9c083010e274aab3c5ab08d6517aab2c5a925b1513ea2788c8aac71ca43958f98aac3020c043872b0565501e1d69406a59300ec96494c6aabf1b5c36d865caabb243c52f555b82c23d8a6b3c669093a359a4c9c0c70186264c2b585dcaab3021c04283132339550e4879542aaaf031406188dd07fd150636b8540aaa7178c2ce8598aa9b1f2c42784b6aa970224043868aaa93155423c5547810e0214aa24327810e02141bc83272a8b0eb41d34a55810e02141d78a54a58b225c9628920aa2f1c143119516aa874c9452b866d13d1550601a8033063912a62d5846b09521602a9fc3b105460b441d481d301a954ee01b81891f7554e623284bb09c135ce2388d72aa6f18841178580aa6308dc2c0552f877608cc15651e1879247849a8552b879215849a855298a0a4c02a93c6e10dca15caa92c58f2301094e0ff8252a48f1bc49238ea2a60b13340789304aa4303cc15a537381ca4dcaa8fc3cd11bd4a8e07781b095772aec9518accaa37188c34350fba1663f4c1a090faa2b3188c34d86869c830f0c8ac840f051239029acc6e5077e4d629cac75b076e0fac9ca55178d361972a89c0e32539543e34d85f6a8e7141ca394ead8e063ab2a86c4bf0fb109fe1c3827ea7ff07549ff55098e0a1a6c32f550580be5412a83c2ff0649541603080651bb507ae2f481ea805b0ecc1d4832d063604ea013c035005a009c00f83b31fc1540e3c3929ca95b1b94a5654f19d564c9c43554e98b6a54928d2c6f5234a1ceaa68c5270dea49a42db91a49f1703f40db8f8a90631114259883108c5044608681110b2953361ba9342a023021c16c9478997b43d432190a698a301fc03e901097fb32f462883d317f91f6e27b87daa98f036403954c3837203a43d251d9a2b20f0c8ec54bf8eb651c43a8544f910a513a989d3130d4d52f601f8070a88f04140a6542f877246fa9f4c10502e94efe1dc81aca75350a414f53698a06520a9b0c44927f54d163188d8ea63750a48d6530589fa1472957c03b00e14aae05e80d10a3941d600e9074a4ff0c0c1c7522983b2056a90dc059006e11a46c7520980fe01f475a51bd8c5e363a83ac03308ed412e01a8033063a4b0a10dc21b0d11411e0db903f24fe052a81fc15f1d213fe6264851c9f57186c33986349f4f3e5c0e581aa9f3f044c9df4f9da71612347cdc00f1e77005491244ed89f213b42f5469989f21a62793c06100c60d22734c59d0b9e1652705c10b02b1378609294d09b970b740574d8f80b20912199c3830476363c199872b268a18d26c7c6db0c6935ee1d7833693c3468459a49d9826e28da4e8d42f0e7526e628184c693631a3c3359446932f170c05b49918a4212e4270497785de01b24b4c61d1b1d253e262859292933d6c1c28679289225168ab827e920b01649c148e7899a4fa2471c6f7255d23862bd8ffe89b30aec26c48df8dee) (ReplayFast.packedGroup 6 0x18c08a81171e761e94427844900c605346b784b70af2571c36f867f0f41571e3a285e4ab7b1a6443b81131d0a01f417981bf06aa3a2c0318115022e3cec3d2884f1d3a56f474c857b2b8712dc2248e96ab7b3a14a55c0630d021e863d08e8c9e77571c6b78e971e7613bc74c4f3b8d4e19f4445c7450dbd21de012802b029a035c13b80d50a023a6a34cc1131d0a06fc1aa8e8b05e603ec012802b029a3a8443b80d704ee035474d84ff1d2e3a7432587351e76222c34c4f3b84ee3a6c27f8e9d09fa3a642bd921d02e921de43b8ea0945b3cec248487782263a1403e82f3037e0d5474580632baa1e8c43b8a2d1d3a575c39a82f30d3128b6aea8e9724520d54745864b02263a1403e82f3037e28b21aac355091d1dbe27b8d8d2b16126c138876f0c7e3a7a823c849096d230e1368e88891f05340ad42f3806235bc15b82f311863a848238267091e3a0c08a81170969123e01582b7004a05344618ea100620bcc82382670d3a035432b8e9f0d3618f474b80b5016203eca55954d1b1a1274ad0814702c6123c7488e87107e09ac3c695a31d1156860a688f51d3a178c2ff85fb2b7e03e2aa6c14d0b72052c74e85e30bfe573c74354ab80560adc012814d11863a8401882f3208e099c34e80d50cae3a7c31e8e97016a029c3dd9195107e1e24a198499091a001c0398d8ca8674ff47438d8d02c6127403b504785e656fc74782bd2bb5248674b826704d218f41388e891b1a568474f48c385e60afcae5465992423a6225ac65928650bce74582c11d1a0b1c74982f30742230c1648ea1029a12d474e87cb8e9656c429d85e4896b3a2c1608e8d05923a843408e99058e3a4c17983a11d0a0e2405a80fb0af624843e5884f09690bce74582bb1d1e053401582b7118636341638e93004a240474380d510723a6c1608e8d05923a8405a80a7006235bc8d682f307fe4f3c18b874b1f263a7408b8e8329563a5a461c0251d1620e474d82c11d1a0aec74782c71d260b2475080a7056e03ec0a68d6f0a0e3a74ade954d0812230c202833b062e3a1c205841d0cfe17a49948365208e3a0aaa6c2c91d42141474c8e970892141c74e82c11d1a0b1c74980b501f60e241d08e850af6553449055bd85921a84750483985923a840a6850110713e4e3a38f92a8ef1d343698684a7df0b242af864b28ed20663998e87036e0cec06b80b91d1e05340b180f91d220d4474995bd081a0f6c40c925104d6570a956c1c300c209dc3c1800b108e0b1c15e95cb1d15497601f918384d23a227cec2d324b925d6905845c8a5b1ad474f427781ca36320a6c14d1d2d06ce03f80810f163a320a6c2771d3614b474181cb1d0e03a427481d11d0a01f40d9814d1d16018c0eb8e93058e211c42981d91d3a17a46c6849b0a25234624993228a5b09dc74d84e9029a3a2c0d9852d1d0e03a4468855f1d3a076c0ea8e931d0a4fbc163834100fa573c91148d184ee3a6c2968e8701d213a43f9c9751b1914b613b8e9b09d2053474581c9039e07346c68e851d3a3a4c072855f113509de6c68e970fe63a4c0e98e8500fa073474380e103b63a740eb8e8327de574c2968e9f029a3a2c0d984f50abe23d44d491951d1e1e2494e82768fe7234474181cb1d0e03840e88e8500fa076474e814d1d160b1c2968e9f00c606cc7488e9709ea211c3f9827b23063a3a468c0d1017a23440b192a11d0d23460a68e8b06820b1c2968e9f1f3a577474380e11c664d24468427784ee3a227cec7b92416053474583410a5a3a7c0d9954f0552038c468ce8904ee3a3a296c52d01c24ab4743452d8a5a053474581b31d2e190c24e8f9d058e3a4cae988d1242601daae9c1cd03ae3a1c0b18e828a5b02a429695c79d3a1fe627a8e968a5b053474581b303b2076c0e78e830a5a3a4a3c5c6811d3114b62968e86829b06cc0a68e870392073c0e68d8d1d0a3a74749807d1d2209cc137826b1d3e3a3c74480e3057a1e2a0a6cd8d029a06cc0b180e11d063a440eb81d103b209cc135826f1d263a1474e8e9f1d123a3c15e807d0f1700fc74b849d09ea224a2dec5211d350f2e264851e829b572c0a682e781c636320a6c3cb1d260af46c695d30f161fe4aec8e9d24a2017caef87c30f62571c743814d05cd0f2eaef87b111a23a5a0a6c1b3039607240e695dd1d063a149f78e9307960f0c0a6807d02f216f491d48d18366075c0e981db1d064fbc4688e9cabbf1e0c6c695d3aba63a7c138826d1d1e544c74455d3ab96038cae98076abbb072c0e48e83109a3a12aedd5991d2557660ed81cf2b8e3a1aaebc64b1d2d575627b8e96aba7127474b55d18abe123aae7c1631b1957363588e9eab9756fc74755c9ab123a7aae3d5bf1d1e57166c68e93081a0af40709503ab1a540c74455c3a53a3a22adfc26f1d2152f6072889280270b1475082b91d1e004ca5e40af893a02d405382b700d2550c22495bf0c7a455c13380af1d1a00c474482b9007e3a3c03987830ee2122cae08e830abe52f48c48e9cab83075c0ae55bf814e4e0401f95aeab7b0af41658e8f1d4203dc28092be8aa7127432185528fd703cc3f544e789ce111425954e584f63a4212bc1c300c20d04a72923b249a1f840088256a9cb002c00694e4ab770b6caca8e8aa8ef095c3db9476ab4b56dc0f649659d060d8474940139b1a3a5c32b8e9f01ae)))) (q (q (ReplayFast.packedGroup 6 0x105c74387310bd2132c74d46599d2e092c741814d02de1f7c7508e8f091e1e8419d86571d160d047498e910f963a742af82e7037a0bcc03e806111361e9440f879d0f8a03ec32c87330b9615ec3c54659829a102434083890cb11f2e0158025006600743a588c10812105c7d987cb0751226e1258e830cae3a2c3d083411d260cec747848f0fbe3a840b78e9700660074012802b029a13d42778e9d1d321d2c44cc681029f10247d9814e8f433a3c24786571d163a5c1258e83004a00ac0a687a109ca13a406a93fd1b1a223c74347a19d1e12dc74982e70fbe3a841258e83037a01f474b82f301f649342af876ba6223a7225bc48f05ce1f7c75086571d16092c74181bd00fa3a5c03082f3004a00ac0a688990f3a1e8c44d876b109210f42af8e8d1d3a1e8406a86811d32112425b85792392177439985ff07b6103474348999d2e092c74180250056053427284e901aa4ff46c68e331d0d123e17387df1d42195c745824b1d0606f474b82f301f6053416f82d91d263a341c5848f0ed605e427a84e90af23a7474d86a30bf6496a3efc6571d16092c74181bd1d2e0bcc32584f7127a1f7c74782e7254a0d049aa8e928fbf24f40698e970cae3a2c1258e83037a03ec0a682cd05a23a34749820507160d049f78899254a3a743ef82770f8a3a6c6d98178927b3a5c32b8e8b0c96092c74180fb004a00ac0a6893d257e035c13b82e71032035474d8e8f068213fc27e8e931d223a7474c841d25ee4b1295fce9709ee195c745864b04963a0c0de807d00c20bcc3d187a5241620fc95280471b1a00540028491028e480a952ce9709ee092c74181bd05e601f432b8e8b0c96488249ece9709ee195c745864b04963a0c0de807d05e60cec91088199d2e092c74180fb004a00ac0a680d704ee035474d84ff09fa3a7449e8e988caf3a5c1258e8301f600940158031029a195c40c80d704ee0b9c74d8e8f059e4afc7ce92d104ce13f47508e9d067609c474c8e9f0c7e24f240cc16f0cae20641258e83037a01f474b82f326c23a8474882731d3e363431f92a4a86713fc2fd85dca6c301f41258e83037a0bcc030816f0cae206405b91950f4610f4a2b8e9701f600c40a682dd04ce0cec18b85b9023a3a7429d85072a9a1774399874b0bfe3a4c1b58e8707b609bc2068e8e90333a5c1258e83004a00ac018814d09ca13dc27a84e91d423a7474d82dd28f24b4413380d5062e04746c6853b1032472232bc16f0496195cac493608caf564c74d816f29560b6caa9824b1d0606f403e8e9700c20bcc07d80250056053432b850128f23a7c06a8e8728661e0c6c687b1108e058c27a95a10e963a72ac9d5bf1d1e05bca5582db2aa6092c74181bd00fa3a5c179876f1d42195cac0c6bb1d3d554e12582e710ee3a3c1389360a95752acae4476b84963a0c03e81bd01f60bcc030876aa95705bc74b824b1d060094015814d0cd24d8416e94ab09ca13a406a8e9b27fa03dc7438e8f1b1a058cae254ab849605bc334936105ba21dc31e824b1d0606f403e8e9705e64a946c65361a8ae557c32e86d902394d5616882d71d1e3a341738982a64f092c74180250056053499380f71d264afc1a08e8aa69b0e847464f3b85e6455c746807f11251ede3db807293e702b43dbc005049d1a663db845c8b7b56fc745448f8f8e1f8410283558682093a125c24b06aa3a8416e8e8b0b7a0b6474692bd0676123a2dec24b06aa3a8416e8e8b02263a1416f8e9305b23a341c5820505e64d521aac5bd0fbe092c1aa8e8f059e3a2c1668e8d040a56022dec1131d0a092c1aa8e8f05a23a4c1668e8d07160b3c745820505e64d321aace9706aa3a2c6c6805f02263a1412582db1d260b5474682e701f613dc4f94355abaa0b9c1aa81131d0a01f4179814d1d2e192c910833b02b50d5612580d3017e044c74282f3004a00ac05281c1036a06fc74e8e871d26462448082db1d4236347478e8b1d2e1f6c07595ab0b79092e74b8f3b1d4200ac012814d0496035406b86991d260d5474581131d0a0bcc32584f729563a1c0da9360a957035c9fe9357ab361f6c6c64f3ba6ae092c3538d6f029a044c08a81170d323a4c79d8e990c7a52ac74b4f3b8cfa1a0479d86dea95700ac012814d0496035406b86991d260d5474581131d0a0bcc2779361036a3a1c9fe959b08fe36329b0c07d24420cec97d5357805600940a6824b01aa035c34c8e9306aa3a2c03181131d0a01f408b811505e635bc3a3874b0dbe3a740e0867d1d3213c42bd87a5109e570a79dc74706ca053a125c24b0d323a4c0a682771d36363407180e11d1e3a1c210922e84971a64749824b1d220d4cac3424b89ca0d54745806302263a1403e82f30f4648ec3d2920b2472213c3d08ea1049613f474b8e9b0c96564c4468d8c8497044c74283551d163a64272807d05e6018c3d2884f04963a5a3d0c4e50a0e141474b8e9d26c23a6234cc3551d16018c0898e8500fa0bcc0df869910ee1e8427285070a0a1e9474b8e9d1d32213c9b047a18d3221dc0898e85037e0d54745807d022e0454179814d1ade1e8431e8e9726ae3a3479d86811d3a3a6427a857b2b2d4d5e179820526ad3cee33f86810d361b7caa995c68f431a6443b81131d0a0d547458117022a3cec3d094ab1d311e8634c95bd1d2e21dc0898e8500fa0bcc0df83551d16) (q (ReplayFast.packedGroup 6 0x8147f241ed83da06cc12a8ea083db092c74181ed028e0cec21e8e931d2e0184179923b24a209bc0038e8b029e3a141258e8300c20bcc4c192251d1a07fc1d08a291d120a8420592051d1d09be24280771b1907b621e8e93001e3a740f6826f1d4206cc283874b2b5a0b5221ece9704963a0c0038e8b00c20bcc1a0826f1d4206cc91d92510fc20b5424283db8f6e363216ac2f3000e4884745426f83da001c7458e9705e6192c91082559d2e001c745864b0d1a003c74e814f1d0a0094015814d00fe02041b98e8d1d32140c2c780d523921a0c6e441ed800e3a2c0078e9d029e3a1474b814d01a607b403f80811d1a3a6416c858f1d421794341864b1b920dca0f6c0071d16092c741806105e648ec3f081ed1d420b6495e8e8c83db3a5c179864b04a9001e0078e9d000e0b54746807f05e60b3c74782e704963a0c03082db1d26070c3d2884f06c6211c3e687a3087a48ec3da80d301f605341378e87081a07b44488d8c83db070c2ee85e50bce1ccc0f6814707b50d8e0a78e851d2e15e42c7889d1d3109be00380d3001e3a740a78e85029a17fc0c185dc800f003c74e814f1d0a046c08c824b1d060bcc07d8025005600c40a68d6f0516001c1378ea1096a06cc283826701aa0cec92681b703863a1c749874b2392178c0c481f9080909be1b18d8d1d2e56fcac5400786c6003c74e828b029e3a1474b824b1d060bcc003814504de3a846c681631d0e17fc2488e9901021dba137c24b1d06001c0a2814706c614240078e9d0516053c742811b02323a5c03082f301f600940158031029a35bc25a81b30a0e099c42380b701aa1e0c8ca954d0e961c1ca2c836b1d1209bcad180f8800f363474b824b1d060d8c0078e9d0516053c74282f301f600c42478007036e070c7438e930bfe124474c84b71d420d8c0078e9d051600c4acc86b312423a3a25bc5072b2112462819524891f3a5c24d800f1d3a053c742814d0102000474c80710a06163c3c685dd10ae179c289400780c2488c3d2922d067620fc00382670c7a22321b1c00f1d3a0a2c0a78e851d2e092c741806105e60094015814d1d364b3c27f8e87036e17ec2ee85790b1e3a640408449208e1e72145c0250056053406b827701aa13fc74d400f85163a2c00782e72b95003e0a78e850b6212dc007833b00620a2c74582db04ce35bc08d8119096a0d8c746807f1d4218f41258e83038a3a5c2af806105e603ec012879f0f4a1dbc41f8e9b2ba2225c2478e99207e23547434363945249943ad9462801f0a2c74584b705b6092c74181c51d2e157c0a78e850236046417980fb006235bc2dc87bb107e172c926807f0102003c7468e99092218f4133868306c61b7a2e5ce9705ce21dc40c8e8f0cae3a8225bc28b1d163a5c012802b029a12dc2e580d704ee0b9c74d8e8f1f3a0b3c75088190caf18fc1388e9e8b973a4c2e58e9701f6092c74184b70b721eec41f87b505163a2c0e2855f029e3a1408c806105e600c492695a7001e3a3424882d50c7a06cc1338ea106d61c1c39a8a2e8b9712dc74b80fb04963a0c2dc87bb107e0a2c74581c50abe0bcc137848f1d1e122c173800f249912de1458e8b04963a0c0e28e970abe0bcc19d95bf1d1e3a44173826b091e3634744803f00e61e3479d8893107e18f4a99448f84e63a7c24e8d8c85170a2c7478e97091e3a84325865704963a0c0a685cb096e206419d8341266a3a4a32bce9704963a0c07d82cd05a23a3474983410d3216e22e5c14f03023a1225bce97091e3a84325824b1d0607142af82f302f1123e1458e8f04963a0c0e28e970abe053c74282f301f60534169887703664934247833b06823a1c749842103020ffa247c28b1d1e0b4c43b824b1d06071474b855f05e603ecae7879e85170a2c6c644178c9605e2145c2e704963a0c0e28e970abe0bcc0bc864b0c863a8474f81b304963a0c17981c51d223a5c2af814f1d0a046407d814d0f3e49340b1833b06823a1c3918e93083e0e1c16f83ff04f235ea0bcd38b1f3612420a7ce9704963a0c03082f300fa06f432b8e8b082e3a3c0a782e70c7a05e474e855f09ea1e9441f8a2c82f312dc749802b082e3a3c2478025029a0b9c14580d50fbe3a8432b8e8b049605bc74b8e83006600743a5817909de13a474c93fd1b1a3a1c447833b113105e63ef8ea1096e3a4c3a5802b082e3a3c2478025029a0b9c14580d504963a0c0de807d00c20bcc07d879d0f8a172c19d8409071205e42bc91c88b9701f432b8e8b04963a0c0de84171d1e0b9c0a7863d05e6488225bc4171d1e195c745824b1d060d0425b44178fbe3a8432b8e8b04963a0c0de807d1d2e0bcc07d80250056053416988770516035407980f71b1a3a1c74d816309d23a449ad92231d3a0cec1a095b91d250a2e3ef8ea104963a0c0de807d1d2e018417984e50a0a141c28087a51d323a7474d883f0515053e3ef8ea104963a0c0de807d1d2e01841798e8f05ce226c3d2883f029e141428385011d323a7474d828b8892157cacd848a829f3a3c173824b1d0606f4179807d00c2226c3d2881f0f3a490432b8e8b0f423a441a08e930676123c3ef8ea102de00cc00e8025005605343e58e9d0cb23a340a786571d16081474b824b1d06157c3ef8ea1037a0bcc019814d1ade1ccc3a085cb0b9215e42bd8e99098e0a2c1c483ff083e) (ReplayFast.packedGroup 6 0xb3413ac05f108e48ec449879b0f061f840028077028e093a12bc1c304ea3a4a129c0471d16363400a82bb09d20b9c24d847f0c7a03ac7508363000e094c74982df04ae09d4741933d010a3a140e0842c84eb07143b54257808e3a2c102807f09d2363424d801505760b9c02f8007029a211c91d879b0f061f8403b824f028e09ba129c0471d16081403f84e91b1a005415d82e700be001c0a6825324761f8421e824e84a7001c0a681c304dd092e0e18e830676561a023c04705ba3a8400a95892b99011e034814d04963a6c9158e991d2e092c74d8069029a011c74e84ff01aa550c12a8ea11d3e13fc00a8d8d0a4256ac12b88c2808f092c74d80151b1a001c0a68253093a09547508047089213bc15f82e70102363402f8dc10f49094e277808104963a6c034801505ce36341298e9f04aa3a8415f82d5112600fc4614047808e0714acf4253802a36340a6954301aa1404750863f057e0bcc45a424b802a07b6170958905163a7a00ac0151d1d05e624d959c802b005412540a9ab6e3a1a00ac5bd002a190c74b40159b1a07b403380691d0605e47458e97093a02a4129898d06823a4c74882751d1207fc01f80730f061dc441a801504a23a8405a95b92ba23a72129c1ed1b1a3a5c24e80691d1605e419d82531d1209d474840a99b1a07b474b849d00d23a2c03381790cd21504054833b0e120db413a8e8904a7094c01f921081533a440f680a900d219a42a086611b1a3a5c24e80671d06032c003814d2b72107474e83ff080e13d4ae895b5038a1ccc41d82f710ea09d41d885c9066e179c05140a99b1a01a47458e9700ce05e47418669000e053474994a1058e070c247954f09d256dc7488e9b01523a1a0f6c5bd04ee3a846c682c903da3a5c27b848f893a11fa13bd5431b1a053403082d31d36035413b84a509ca14142838e971d323a749588081107a48e441f920b0f1a4e0401f8e8904d23a2c3508d8d000e05344b7855300ee3a4c19d95b7080e1084743445d857e48ea21ec33b0682567a216d2931d390f6e274849325d50d8e74b8e8b0576019413b84e5000e0534aca8ea10a0a141c74c8e9d01021124acd82f30f46211c91d920b0f0648e424595b506760f6a179c1c503663a0a16ac0472b090a2e35d8e8e808f07140e38964802b20d43b88047002a299a12bc03f057e0b9c3ed80731d161e0c03487e9029a0afc53587db1d1a1fd474542559d3e092c7478e9104e63a2c13c8d8d1d1200fc15d82551d0e0b9c003814d04ae3a5c14580730f061fa40ab8a6b1d063a3445282cd8d02020474c428b85760b9c003814d051612140ab8e8302c6229494e800b0ecd0a2e0ff82bb05ce001c0a68251106a1e0c94e816304df055c7414257800e1fe474e800f25263a0a12ac0f50a024a82125d4e51d3d07b60bc8d8c8367001c0a6815682f3038474382e71d1e09dc74d814d1d2202a6216922e80c303dc7ce400f9d0e36340b180a9016602d40308069001e3a2c7478e9102f23a4cadc833b242905e605480b300d2053eaa78e8a80c3053c0a6806105a64b420a7c0891d3213bc74b400f82c602a40598007029a01a4745888f1c66005c19d8e9300ee23043c4840b0fa656942f3800e80c33a1c6c68e8f00c23a2c0a78e93081a36340b180a9016a540a0a7c5fb029a003a030c163015202cc05a8007029a223c719833b1d262304205800f0bce569498887d30c7a1f8a007c74b09ca178a003cd6f1d2e053c74281190236001c27b84f509de13a47508e9d1d323a6c33e86df0e8a17ec0834007829e3a141258e8305e603ec012802b029a003c74e81ed04aa05e475081b30a0e03540038e9b27fa4b4c7438e8f1b1a058c6cf400784aa003c74e828b03da3a5c1258e83000e1fcc743400784aa05e475081b3001e3a7414581ed000e3a2c74b824b1d0601841798025005651ccacd8d8d1d1e1e6c12b883d107e482c3c689f3028601da12bce97000e3a2cacd802b004a05e4750800f1d3a51cc7478d8d09b218f41258e8305e601840f68255051606cc3cd814d0a0e03540a78e8500661da474c858f2b1e131a0bcc255001e3a74012814f1d0a05e474792d31d363a5c0038e8b05160bcc9ab41799d2e001c745864b001e3a7412a828b03da092c74182f3004a00ac0bc81b71d0e4b3c6c680eb1d3509560f680071d163a5c1258e8305e60954166826f1d42192c12b8e9305a20b5c7478e8d2b7625fc74d87e7107e13cc9fb8e990bbe3a52166c0d303da001c745800f1d3a3a5c1258e8301f6029413b82e71d363a3c99382d3059a05447508e8d0f72192c4ba426f83da001c745824b1d060bcc07d82df05b23a4c74681c306824b2a12ac1ed000e3a2c0078e9d029e3a141258e8305e603ec2c78e99010209541378ea105be3a4c0e192b684df053c742800f1d3a163c74c857903da001c7458e970c96489a12ac0d303da003c74e824b1d0603ec052827705ce3a6c747932702a21ecc424836283db001c745800f1d3a3a5c0a681ed04ee0b9c1458e9b1d1e034c2fd932705a60b342ee8ea11d1a192c22e955106c507b674b824b1d06001c745800f1d3a053c7428025005607b40db81c31d0e3a4c2ff84b71b1a3a8412a92cf1d3603ac74794110842522212ac5ff01a6060c8c041ed800e3a2c74b843d1d2607b416882d705be3a3c7468ea100fe))) (q (ReplayFast.packedGroup 6 0x3a347498e9704aa084c24e8077001a1e0c96f8e84801f002c745800303663a0c00a800f1d1a004c8c1400f801e3a4c0058e8b03663a0c6c680051d0e058c00a80d7000e0534109800d1d0a497495a400f802a03dc74d800b1d1606cc7418d8d000a3a1c0b18003016a02c406b925d00de1e0c956952c801b0e8450991690b46320a005ce910006005405d88391d360aec747827b0a590016001801501e63a3c15e8e9305723a3415f8ea105763a2c05a81b31d06363474b80050f0656cc2af84b71d39001600a80f31d1e3a5c00182bb1d16568cad7400380063a5c0d98e83002a13a427b84f51d364ff4750800f1d39000e0028e8b000600540d98e831b1a058c74380f303da3a3a001c1b31d06000c023800303663a0c0e28e9d01520014745800b029e3a5c00a93fd1b1a562c25b8ea0800702a40028e8b0016053c74781b31d06005406b8d8d00be480c01c8003008200fc9118e951d120cec129400b83663a0c00a80d7017e3634003814d1ade01fc040807d015600040058e8d1d323a14037821307421e0c50991690f6216240a58c830bda4c32002c0a903663a0c6c680ad0f121f4c74880050816107c74381b7249d00166c6814d000a3a240ff801501ae02fc05480ad0f0620d4127833b001a1fa40e18e8f25ba3a3412881b31d06092c5149495037a3a12006c1b31d06001474481ff015a1e0c41a824f1d2202a400a80d71b1a017c0b181431d0e211c20f800c815b00147448d8d007e06cc741801501ae01bc0b18e87015a4ff2002c01503663a0c6c6800502c63a1c9fe80f31d1e3a4413c9580801b01fc03e800d1d1a3a146c3824e800b005406b81c31d1e03ac2058787002a035c6c6806f0166000400240eb83863a3c05481b31d06005405f8d8d029a092c00281bd038a06dc7428e9d1d0e4ff40598783106a3a5c0758ea111821d2c19d8405257a4d32059c01503663a0c0db8e8727fa035c0598d8c800b070c74781b31d06005406b8d8d00be211c91d920313521e0c3f0800500ee09442428e96849706cc741801501ae363403f807d01563a347428d872429070e05481b31d06005406b8d8d01e63a1c0db92151d220cec20e814f00fe01f4ac1414f83663a0c00a80f31d0e06dc07b8e9b01ae363402f88470f0602ce03b849b1d2d02a60d98e83002a035c6c68e93038602a474780f31d0e058c0a795cb0153005406b8d8d00be06cc7418e93038602cc91d87e1108e1f343c180a91d160d04aa789f304ae01ac056c1791d2d02a605681b31d063a4c0e18d8d00be005406b80b3108e1e0c0548e95049600e401f8e8904a7082c00a80bf0176363400382670c7a4e0c74c826d1d2e22d474f424b815a06cc7418e930386363402f801501ae02cc4238783000e053490195b71d0e3a4413582771d1102a66c68041015102ce0568e9303663a0c00a80bb000e01fc0408001001a3a3474c824b1d1208344828e9501521e0c41a83552b1a3a2a054c01501ae3634003814d016601bc9fe80a8849706cc7418e93002a092c743826f1d160d0415488350f06094a137c0151d26092c74381ed83da4ff2125cd8d000206cc741816326dd02b60d98e831d26070c00a80d701763634003833b015a3a2c125807f0102002c7468e99042609bc74a89051d120a2c9fe8e8702c609d2145c00700fe3a3410980811d32005405d89051d1201f4742800b067606cc74185092b7e03e413b87830f623a5c2dc8e9d0bfe124213bc253002909d60a59213253909be125800b00020cec0d98e830386005406b8d8d04de3a3c07b80f31d363a1c2508163285a01c2137c24b00160cec0d98e83002a36340f693fd1d0e1034940424b83663a0c0e1801501ae363402f88470f061f3412b824b01663a5212bc1b31d06070c00a8d8d1d364ff407b8e871d1e1034927424b83663a0c0e18d8d00be005406b88470f0602ec05c80071ade1424adf80f91d220d341ab824b1d12094ead18e968497082c9d040ad83663a0c74981c3002a035c6c6954f067606cc7418e930386005406b8d8d02c63a1c9fe80f31d1e3a5c24d8275000200349a380ac802b005474b40b380821284ace4047836e3a1a00ac007029a00540598256802b001c0a6826f0676567c145826f04963a4c6c68015008e3a2c15d82531d3609dc173847f029a07140db8e9d1d0e3a44ad5951c82870cec003814d0286567a137c28b04a63a6c6c6801505ce011c74582bb04ee123c12a8ea108fe125c74a82cd04de48dc74c82d589fa3fe2137c007029a051413742cd808e3a2c1298e9b04ee363400a82bb05160b9c23f84971d2a001c0a693491d121d2474381571d0607148be8e9c8517001c0a6825782ae095a13bc64b0c860954750425784a63a6c00a80471d160aec6c682e71d063a4412b863d04ee3a8412a848f116a13d474c8e9d001e094c74d8603116212442c38429035d09de00a80471d163a0c1298e9b05760b9c27b84170abe4d7c74e42579d0600540238e8b05763634173805f04ae3a8432584f7082e0dcc9129221108e00140a38db484af3a0c1298e9b002a011c74582bb1b1a09542808643093a0dcc26c88b5115e3a6474e800f0c061a04746897f106a1e0c9bd8e950992146a129c015008e3a2c15d8d8d05ce05340758363093613a4750847f0c7a094c746808705b203540338e8304ae) (q (ReplayFast.packedGroup 6 0x3262210c4210bb943be36f90698a7641a2874c5a9068141a629c8036884317943ac874e81e703cc21082f6a07f18747fccdc10f353ab633c8eac9fcb053428293a49fc70b84ab94fd581a2131a7d6c5f3286a01ba7ced2d90ae93e6e31582950d0d3e3eaad8e449f070ec414b82b0922f0eec48b4799810e1e627afc07d25713d06071805f057e13dc9014bcf817a03442904bbd979e16fc5de4f3b8b6a16cc6704f25a38a1c3a78cc6e526593b8e8af91651bb93a7e2618e9e9d4310047d990569d3f16742e685969d3b069c0d885a3271101be01e80e102ca01ba74dc07f057248ea74cc0f70a413a5e03f807b1dc53a563ad94b69d270a5c2b14a3786ea28da748c6dd0a6a14dc8cb82069c6f38dc6b14e8f8dae1b6c32f4e8d8e0e173c2254e8b846e3dfa744c16f0ac13a1e29585b329493a16315821c8c07180c2084e838c3a54c2739d1c127a937a61e190e898b72f6c62d45ef879237a20a0c87d1046078c8e881410bdd15862b084109c6b0b04102828c9c6714142634e2b839a12da6fcc2df080937a6208927924e9370634f93789b6b089c11a80369b6747d44da4dab879a0f245b94d9fa7b62e3a6c6c0e11b55361e1e1927e9af73d04a5c8fac911f400c7fb8ffd1f1e223c6f44d6f8c3a19e452942c78d061b7a161c2c7058642826b5d15704ce0b742b14b1186961002532c21f14c92c0e5818b109a770f24a694d07822a5702671c52b0b7e159265fc3d323a5323637886eb18592fd62868d06913706d444d4aab83c622122dec1b50b791cde37a873695331264ab84a8b8b3e54e2533c3b91ebd28b636c93ca8f4b03dc3d248d189d22342509c0f7266d27ce0e5922e93530de49ca49a58c465422108c2112379263606c92ae930700eca6348e789fa239a011c02f004510c6386843092ff167c9de497580f648220c5c1d103150cce33c83328bc3140c2f0496f876634ea4b2c317265119be377866e927b1bd48d8492181c64e0206ec2b901b9244e00e89a48047006c01144318dd610c2461c5a31ce522d666b8ce90b6e338a457ca9705090a2e2c7828a914b01548ed489b81b607a244cc1bd288d225e085936c9127014c22784d108ed1e8e1d080bd017e4e246fc810d1905108e0e993f088331064211873085930b243d14891a9ae442a446c135025e06a2442d35124f2477243bc5b7254d21d60cb8d6a90af0f0c3fc484988d6510431986d90c42111c7128e2a868b20241a246ab8d563c9241ec619208120e61bc843683e70ee417a81f3087d10de3ad8436906b16d495348218e02555413594a8903f45ec27f80bd0bc52066842872320c50996132821c8ff30c0c4b647f58dea0f2494287f3910a1cea3f3c5a725b11f8e08f90ee8fbf1c043edc61b0ce63eac7c186628f97169c9db47b9876e0bbc71a47b7a0d23f540b18e528f4b140429047a389ee192c91947a18d364de23cec3b30b46061480a479b8d161a1416c86a68b1315542c4478b80fe49623c3c0572a911dbe07981fa8ed70a7410e476780ae15548cf813a8e934a4c70d47418cf2512235ed0431f6e058c710469984fa196e16d826686ef0ddc9a146578e3e1cc221bc4370ea1180e8e783448b97185435e89130d0d17268e291dc896b0f24934447d84c6196c25a91ff0639053e0a787270c06172423e865705be076c3a585cb07721d2c0ed82df2392061420483790cb1053e3a5847d0cae0ee4283814f0ec21cc232cc2f5087d180e16f81db0e9611f42e586570cb21a6433483c10d1a180a34ccf5b2621196698880690e96076c16f85070bca061420487092625195e16f81db0e9611f42e58507080a06142f24603802e385c20189f08ba306dc0f445cb835a4efca88447d8b4616a423e45c98e96076c16f850723124fc4042932b277e285c2d1925a8b7b059441044378eb610e421b94730e9d16e61de91be8b13015c6fd84788b0f015c98c455386624fe2296c6771d5913ce029931889b31d84a3244b7a5da1d42248c3c307a63232247c4fd098d11fe27893fa88bb06b402781aa887b015402881ae885f2f845fa442d8b6a509c2bf44298d160acc2829484865f10bc197441f8ba24d2a20ec035053e0b64066441787420aaa1b1c29707620aca173c13305cd0d5675191cb1bb90d3623684ce86830efc0d542f3877608cca6642e7847e35da166c0890a06503a154cfcf1ed20584726428b83aa431213bc1d522d109be1898cbe84af1b5436e836a84ab1d841dc93c684a73e7c2ba870306d509463af94491e3209c421b424f8dce522a125c3130365081e1de93ac83ff131434241b3876606ca0f6c3d30606051c99d41b3a72206cc90b41c385f637848f741b3a7fe3f8a0a7c1db0bc5053614b868a828700dc315829d01d712fc34540bb88ca111a05ac5ad013611b427040b38766081a058c6db0da60da2057c23712d102b616f94128157039c22e40a995162aac1e683d3153101de1dc843a808f1ca4a00401583a65052009c0e9267d003e029938280171a9c282868a800f12e49bc400589a250aa001c00300163a2c0028e93057a572a002c00b1d1656fc003833b00163a2c6c680050006005474780f9057e0ae47508e8d1d2e09548ab80af0cd2196ca4b8e98800f002c74581b31d0636340028e8702c6000c00a80d7000e05340078e8f01f20afc15c82bd1d42) (ReplayFast.packedGroup 6 0x5c7dd4dd9802e516a6e4c01727e136be00b94049203005c4804ce3802e4e1a65ec017275d296e00b91889497005c96940d5802e035201bc017006d291e00b915c9433292ca4d428d8ae61b84146875713e351ec66349ef9eaa20f67cf836a90731a5c9d2483384660bcc6bb908318111fc69dd8488851b118c14647a1897e165a3bec7571cf917de00b809f137e23ac93588d5035d0c263838308851b0a3466385f70ad91a460b781dd06822caa2fbc7590b9e2cac8bc93de8afb0ee42d79306851b0a34231ccc716560f163ab86e122ed0a361468cd08613005c1f58838851b0a346638ce519e60c245d283c5181217dc34d8cf123fa2ac21e2cba50de2379455843098eb639f2146c28d19a10c1e04f82b2851b331c6728c5719e632244f78c09051a33c4183866904c62692183c7a1095e14a418385b10afa36bc43743078d361c1c6ec875519d60f04a368ab0851b339462b89ef18121c1c679852913ce278c33586ed060e1df4387811f11422cac42d886d051a0f64348804b106215f42c185b102de1d34394872b013e06ba183ccf318ae33944f389e30d1a0a3637685290efa1c3c45088a7101e216c44383d900960c1c36286190c2e118c41e883301fe1fc41c78393078a0a32183c8950c9e0c241838443208127be679830307862cac8af88a11156203c414838d13d7103c14482e128a127964dc868493bf1a8475549dba28244ec2bd902e93ab0ec48b2414388ca11b40a148c18db60c4c4608686939f0a5c7a4814c933b11c4a37855692f74f2407782f6929f253c1d094e092a7141c2f1494f897e03ac3448623262123a62d188e88abb04dc2ae48e9802e0ebc0c288e9272204cc8cb491d802e41a44a7803691d335dc18683af030a543421e93c12029232e2ce85cf0db21b4c2c9867d0911050e00b847729c206240a146cb8dbe1a5e00b92448ccb08ec9ce44898b9e4e7a230c0931f050e067c486cb075a55921bfc69b28c50d0e8ea85f484eb506c0d841c381c609d2065c01702664bfa02ec10b02ad00969908156802f01740128385002d006609b9392802f005c012805d00321d7c034c5ad0769006600b80cb0049005e0128019002e0ccc4f2406788861182012c02500ba005c177891c804b070c2ba8e170b4a0d0c02e806900ce005c4748a5b13b600944bd83791c4652741ef827d13e2267410f85c8804b458444f880500ba1d8417d896d004a0f0403b4343a3f201720e1ce170686017400b8a4706f20dfc474897b12a6070c4ed43438aee0174164c761077248fa103c137040e1b7422341459bfe393c2f48e4c81471b941c0402583ee017200cc05d004a006409d80a303ee273a09fc137088d03261d9834280bb005c6e489eb00ba032400b837512f638541c189ef22be227c8b18a4313e20ef43738573070215d202ecdc90192005c4f58a5b1f5e27bc1c386ed0e26227c8b18a1900ba047c09f86d50e0e27c44ed80171c2a369c8cd85b10b7e26749c889de827f005c4f786ed0e26227c45087fd13b604fc4ce9267043e32f425489d4827f0c4c87d405d8192005c6e489eb1f5e0e1c4f78e150dda1c4c45087fd14b649b44ce813f13e20c9418086c711521f044748fc32a0e199444f88650676232c034805d13b646cc8d889df0b7e338c04585670912121c1648697028a12c401f8e28a36716c46b851b194b6005c6e489eb1f5e27bc3768713143222843fe926d0e86267287dc017027e27c4034806706e204f41e089df116616c43a14a199b92005c4f58faf13de296c4748a19148d3ebe0648a5b11d2005c01280190e463ebc065897b148e04ec17d90f1024a1fec40294f90df6019ca6483489b93005c0348dc9236252cc70b4ee38466081a6e4c01721f63b8c6e489f0a1f7005c31e90fb13c946c633b89eea1f719d44f54ee380d2198434680171c2a3b8c85294dd12f5425e17d8ec288f71d5c9ac4413877e11ea124c2490825029605280709d931d6484b455d8bfe27321eed5650ae10f1e18691b2819303241ee845b078e45c42b943c794b615740648e1711d2273c08f801700d2019c35e94af13b61bbc1e3894d133a0bec4bd83671d9204fc1e089eb13e2192c852455d87ba116c0648e17002e38540ee90fb236225ec8b8855d14b545c609b83bd088e1b7419a50fb83ba005c52391b112f6005c8af855d2806228452d83c310b626749c9917113b50f7670a80c921f60f740ee8e172363019c03483670782005c9d989da87bb273c47483dd00ce55ea87dc0c90ae623a400b89e512f6019c4ed81471f9611ac4ea49cf80ce502c474455d8de21c4c45087fd00d20bec191855d1bcd032606490fb139d032606490fb8cf232f600b89e4819715ac05140c981960324a8584071c2a005ca85806912f627c44f283cd250643ec65e89eaa1f701a403390fa9b9301a4311869b1b91465e36e906923070a741d4507380ae41ca8b2c29727820e9c36886db0626076c39892b327491b0e43486c2884f109c73d94c1228d2a66342868b05b24ea2213c427153239c27e1c1e11bce038c0b64ebb8d3636b26e9d22925f6386a105c621041618d24fbc033004a28dc4fb94cc9ac30efc1564bc5810a35825decfc3177a2f12204c3ff1ba61022646c07b01023aea498c6ef1919205e8ae85568f8b06fc498838b102e1f140bb4c998a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f160d79489178948ae1dc85a90dc64b62913c14726c9489627f85010811488e0e992b2a033406487b8e4521f2416c7b18b218af63eb20c3c1871642165c36e93fe9643061c2cc4aed95da2c828edc6d923b64502910d19d047208a46ec519d877a4d3c19c81331e9137661de80cb1e920cd2212c3bf030225bc0d7919d0356024c3078425291237620d9c70d036508c61188a469acf186ca25492b9ace24ac72f849f1cd9486e9848e4d093a442a90ac6e30fcd484e771817f0b9e12da908d04b08e9482e4c38c3ca413042c949462f8dc618bc85b52058e1a15ca901c5d301a947f62b193150d42131a8fdc05100aa06c25ffc46917fd47e6334933294a714d429b91e8835347e40d486690c3a294c338866b165947e60d48669288547d613194a8a35f16a43b091aea3df08eca6651e9847a08ac01b46218c3e18840984bff8c3611c45ff51db825e111a8eac0cb146d45660c1811ca16f152c36f4df983a637e2852c70707fa17543a8504f8b3a1cc27d7c01d01413e2e22e80a1277d390e05e90b69a871b9429986de97ff1b945238bfe99e30fec06a4bef87e20fcc06a413986160d4c0ab810b066904c609c81309557178c0ea859889e73f3c0b18e4c89b7136c27984de8a471bac2da8522945b01641404a018a66390a4fbc36906da075c3118024916716fca8a47f387821fcc2084131826200da21fd26714024a120d4c70d03520cba1f3c16f29d506a613186710352550c3348a2d07720de43b081f7087210fc1e083e707d20bd406a8c0d19b627dc67285bf116528b633882630e1230346448a2d19e2315c1e0831306e253ba516c3c919e127de2d48a2d122717342618592835306a45f743719f3e0dc2064c3f5019117261e080c8835317241de866b0ce2550c4fb82f316d20dd4185870904c606a41b4836d15560fa40ab45c98e1a0cbc6a18379122619c4334826318ae30345d285c9043e0a0a7bec12f006d390e3728f3725e9379e09788169a87244c3388aab98ae30346448aab1561244e6f383df01920ecc33595430612244c6ab8d430dd616d404586af0a45379e3388c890ce2303455886eb03c6379a678d1dd115620a48528cd18d62103a489c3df06f2390a0d4d19304720bcc1d783132a8619a4384826306da244c0d494228d6b25949be46a98d6a1aa47be4bef8ce233aa4bbc9a511d3206c8ac48338762527a32cc1f90cb1171e08f84468367171c0d98cf516560cbc4f483ad05de331c14b806d1e7e188c34591fb046a1a7425e8faf1fc1171e67a81b30b8e2cac5d2828d17de22843fe8c0905f60c8c10f89768b8f0a346068bef19ea2cac44f9163052e20cc2e3904f19e120ce14b8f3f0d1a4f142e345f78b5e17da35bc297074d157622e8016878f057c7c542e7861a0b9c9e08181107106ce6068c0919ea32240d98ba516560f1c66386b7013e3c8c10f8362878f0f3437884030d5a1dea0d9cc0d181232241e68cf5051a0f1c0d98ce5116616fc66d43c799ea0c341468023076633442ae8ce5030a0f1a2aec83316550f1e1e3905703b623a20d9c5330e860c342ae81b28a8f14a42a3926c99b322d42da85bf19b13a46ab58e90a39f0efc8e5c09f0b5e06b267accf519e547260a394fca38b051c2df88de99eb315c604828d19ea2ac40f68cdaa3830bbc8dec76103ee01da62dc5a7049d30361468cf497df1c4493a86f118192f6e34e869f01a912465ed849117dd311601f8d5c89232f6c2488c4497b7316c1e18bdb181946ce83a88168bb3176470d81d3044938760f18e1c9bcf1adc6f35197823a0d3401b50c385d20bc406a502f8eb2184c95584b69f7b072c0ad499586b609f2226c17d05d50a3622683b9051a16b437289949f4f0facaab902e9dc74e248b485d5089509d613a81ae9d6345a49df446387da27fa226c44d051a118c3ab80b288c7118c5954e31897e430a231c4631911253608f89e288c7118c22683b319e6253460482971ea5253617d915f1c621bc44a688ab043e047c41489e3198d118e226828d174a0c34771444d88c611326f4c3c303c6523c3fc49e785fa37a24f1c9bf1d62104a183c3bf060d225602384b7002a1d423b9cf9f1f4d113622685748d231b643334565a36232f406a80f126ed129e0e98fbc889b315c6798c891562465c5d282fd051a336c37789e713c61d642d691611142227c455894d0ffa203c4328829023e048409192670d220f041e18c090e0e1d442d885cf19ca14ac44a85650406113425387728d23534c3488410a32f0a343ac85ad0dca47a289dc2f522750e062e78380802f005c8cb4817802e205a3ccc0170f312f1600b8bc4a1df005c8775069802e41a2452c01711493a4600b8e909b6b005c6da4ea1802e3a82446c0171119108e00b8422886f005c21b4849802e2122166c017059946c600b94688353005c0d45189802e48aa007c017001d45e600b93a0920b005c4824061802e0182056c0170159459600b953e97ff005c5ff515d802e54ea8a0c017278544ee00b92cca1f7005ca5f5083802e53c2820c0172435404600b90109fc3005c7f042eb802e0baa817c01728e13f0e00b947491ab005c46a496f802e25ba7ddc01726813ece00b93829f5f005c91e4f49802e4bf2714c01725c5189600b86249c47005c9704e17802e4bca4ffc01713fd385600b8fb29bcb) (ReplayFast.packedGroup 6 0x31a219cd16b072a31c4550896d17d90986045813f1bc60ef43738137026604b466c8473006a210c922408b84d2378c1de85a91b4a3ec46d7813f2482022c13586610d3e1a7465e937711263702045c06904d20e0c9208cf52442378c1de85a91b4a3ec46d7813f066e514c17c86d7061e464419c815920f205bc130891d2abe16c42fd85ff0d1a4b3c97b867117d631ec1c78811102a202445e808b1a7a25b462152cf8802327c6bd80a884c3188c2d48fb100a6198c9bb8261290e32f2920c0692442378c1de85a91b4a3ec46bb822904724b748f84da584d20e0c6d24daf827e378c2d483bd04d20e0c13c8da51f6235dc19b92411b5e2cea920c5a908e64646188830f0db60ef47d8930d097e0ce209fc269027e464291cc23316d548861349191870615ca6f1c269070601a48c885ad077a4bf26bdcd7b1bc6371219cc3bd0672014c13a519184d20e0c2bb50d78c560cca7b1d3c905ed389e38586de9bff29249148224924324841e983cd188d24865ee83c917e1245e97f85568667464434b4269877a0ccc8df8268920737fc970905c84d309a400c857284d30ccc8df8917066a04dc48182690666248491088d912492486385934f0476240c37392c31d024cb459d49178db6552c9108021122e08cc96c92ce922f0ccc8df923d0ae50ce6188827525b2405405080bd22d109a61348019067109a613492e306690ce691c833284d309a4992922084d34b8c19c89171c4e0ccc034854104d21504aaf82dd004200bc1888159080218f42d485e70d3a4b6465e924126ee502c05080a9017a45a426293351c8a3d8c87a90d721ee00f449053359cba41bc7ee895b1ee54b8e1998137247315cc3ae8f5c9c4f19dc71392212ad615ca713c6751c4e245c010802f25c5389e33b8da5826e15ca29cc1850b4614e4262859893a7034c7134333866600642b7433380d20ccc9108f990b5e274a5f0d48911f90cce199862917c21a12625c6771b49274e4e989248e7b08ec7bf433398960ccc2d780690dce1cc499692390e7a114e01a803308a64c3411992450f4a104a996c5af28be49ac976d22118f318a420ec41d25a530de63c8cb3078630da39ed56324410cce2ba833318964bb448182330e7a48f423952eda5da15d2653c0bf01821a9a39ec6dd0db61164aa59220885f10bc653408b8e7a022c5f54c4b811248845f0c44f22e215ba1a2c6f70e720d1445c442f885e0f4c5f08c4aa65355b425294fb1cdd4c9e14d92d2a643131422c4c9f9cba44b424d912697e7327c5f983c9079a2f7a852c287214a0a0a8c8c087018a464298cc23b1a294c3634590d90d0938f62ce8e3ca613183c303824ea5ff1b64aa58a46a5fb1d8c9ae52f78ce22b42979c5a71be94bb61998b3aa5d7210c44852e3a5b22cea970c49720bd4b661868f49083a4b6296fc0cf017a0bda96ec0bb16754b6e3508752a5b31b6c9698f48838b071481151918c5233bc8c886a6a5a712f434552d18336138295fd36b0b2937063118dc1257d4b3e11d8b3aa59b394483381631fa5467614f800a9bb306cc679423fa33a08b411f8dd89f1f3e3c7e444dd8106022426e52a9947a1a5a794c67b24350cb69548577065a0cda73bc57b1ced35ee6bd816502c63ca2965d4830f354b1601984788b73011c74e843a80d34b142dc92c50ebe01a42b752c58dce46bc2ba4de3a972378a95fd40d0d1504c691c8089089e04c295cc2a11e754ad636b8a98956b143455a50dba1b63882950c1611f9904c67a481309a0316ac2704bf597ea143468051059efe3ecc98a50dba156126c857400b80161a1a86cc2d9053d3cee6778609001618a48c84cef8d0e1a24044869699b3015c23c492ba1b6436424b8e38916b336445a8f3b19dd109e49584269c8f4a8488284a5093e391a882ce5109424412956cd351a8a16fc6ac46598ec2196290dd21b2569224644892ad2a6a393295bc46b0a314ad672891190936443a098c13106694abe3368acea55b53fc2498e46a54b528c82c52a1a232393425191009ebb1c041c18f5c9b5336a4706529d8b464ee2941c72b0b5a4f5a8edd56708d6476a43cc8790e214a063838488a4ff0b743a7527987a6358a932cddd0d5a47ca92ec59d25b1496e254846b2a6e090440b524d94521d4a8f8c96f249a00da78bc52b1e2d325e8f88c96a46b163c0ea9234a4b347a44b4524f82b2502a8a0c135025e4502926c181094e3a82922c8eb1f6628828b2c50d167105a60b48568a14b0b3c133416982d2151209fce91027d081e11d82069f4f05640ad811526cd18862c095670c4212a252ac485221d0b9e52a82e699330f947d341eb81d207aa103cc992ad6081a4e7c3b1139d03ce16880f29a0f1d648524c8d80fa3232214c35d1a0d02ee29a80ba86f710a4343425186f60942006c1d30019457628395b09fc3020c8b248218ce620827dcc0e72b51004e0dd801287570eac8ae41eb837607aa424d567109138a67dc8fe09acf19d46b34c99aad638a2348c6d50d2128ae04b8a2a865b1b741968c98a48332f40d5454f8dbe4b0c2a7947ea47f026c02d523d877a4b6a91cc23900ae0ce26d7c6dd193302ec1878131069a3d221fbc3f907ee36ba64bcc99192d38ae715844aa46f07dc2d49431021a4efa121c3b3036108c639582ac840f04dc1038447048608c2919c18520ad)) (q (ReplayFast.packedGroup 6 0x6438691c7023e25a41eec60f077e16a41a0937703060264385904b006d04b61ba86f10e1e22ac414889f22c62284407801912d21cf47208b9d13622e6a045c5a900321b8c386890f1efe18748d7808b087a1d64ab28dc10766206c1958469070e04b49e986a10d4632f435292ab00c209f206ecf7f08e211a448783b31c2a03742aa91f081bb18743b589690dcd022e37191af0c3a3dfc48783750de21c3c44f880511421ff42d485e700321c3400b873f05f6471c7518049087a1d64ab28d3d0b9e38644af86d50c420f744ce841f1cd2022c29f83871f66065c0c88681045207f4a358fa501ae03dc1238349078e3b0482680dd20a118867bf845b06ea1bc438788a110b6188221ec3750de21c3c37191af113e458c4b4843c8e7f006456c473d971e2e345218b84802f46bc2d483b3030a14e492e90731bca005c20f8ea08dd3143468946e78c3a455c6b5825900151a96309854b13ca4ea2332c3b1052e0dea32fc4bf2a4603ac14a803720d24e149ef8119111512462178491090a2bb2310c9e116650cae7bf861d1fea467c19c86a306560a7c882443d967a2d0458a8a4315e10f766d293d28777152c71343af852a357a1c1cc911ef2323a1bbc761209d0dd6334939c8673158c9e9829f01a6520a199c69b0ac50bce487822885d317ec31283fb089509ae95e92431c6909a628084ff0ea508ee1148688846710f480a42298d461a8406a420781de069a09cc75b07da1a92099c4bf0b4253842cb86d90e7e548a098c5a5281104b61748c4c81170eec2b14019803204b41d7830d01160dd446c408b8032022c09883830dd104c6373812d011604c409b83af07b904c60968d7701164e4c1358018825b006409683831eba1c04395875701160c2c09c412d8aea04c400c8709061604b413186e713ed04c6098801901161d6462d83392ad22daa098c019067204c400c88e9011504c60578d14825b0ce4099806906720dd4098812d0cbd04c619c8131026708ec91c4131867204c41ba808b0eb2316c0968b6a82630ce468a812d92d20066099838302620c348c99393040e00640968dd8826304cc1c18131077a081c179830b146e0ddc09682291541081e09881330efa022a099c133075e081c8f782f304d1081e0998131040e08cc04f8362865b0254270420786722dac0458133075e04c431092150aed04ce099808b06ea0bcc1038333026104ce09883bd06721b9c3f3813316d604c437383bd0fce04cc55080690b5e3e6411d832d0e7912ee2d7906909764e1492b929703264fb4494413380d216bc1de8f99046628ac04f841302660c1a103c3390262081cab581371d220d341de80bb2472388a310c23b0c410cd6237863884d30ce45b541318cca04c41869193272600640968beb066a09a46ecc2290add0cd6332813100320ef4373833497d70ce43328e7d02610cd6ab2856e84733ca41464131847204c42b74239877a19945f5826905e647bc59d42298e061d74392826d26f904c61de86650dce48f409b91711d22081c2d68229046608e419a81311bb24ad273ed319232538768ce80d325952fa65f48d589bc7096c12f919c986f30dc01b4dd98db218a423b85569b8347f4227931492bf257c8174d3d8b9e386436e86d71a7936bea6294d88cb7099c32d927e9b4b1d144bf495f8bfe3692332c383067234544af86649b4b12dc0e687508cbf197c65b4d3d8eb2484c734495f87060ef469e837501160e0c4af4d3d840e19ea5e2d38922d207543a9465f8cbe353a195c021003e1a8c350829f0655114e914875087771cbc395924d0b290ba68d682d707fe00d47ea413385d20a541dd81330196033425e845324d50eee2d78bc504410ce619c82f301161b9c1dd956529d92ad62a88f9c92bf1b9c1ee4179956a2ab201fc03f02f10ce64af870d067133d63518752918b4b0c46249e58e8a2792626c4c726d24b6a61bd0692641276612f89d8883b1a5c20e803693b3381ca12859483ff33bc043869703fe00da4afcc3712be276490248d98e1204e61318ec706d2075c09c433386164d3c1148a37026604b455088d9066610748ea4c438a0e1e6a61bc08b29da2fae37383bd2ac923a6382869b0c4623a43334aa1877a01a42d78f9925d9257e1ba808b1542257a5f2c303078650da550cb3b0eb239f24afc06906ea1c344af8a81163a2c345b18e1d15f5257e373808b075e15d43f38b3a84d709e413589a4924330dc5f28c4c8cbf2b4461d8c7b1bd234d2203c1e30685087630e821d22090e569a891e110461a34407895f0ac5022e045826907060ce61038572866f292482b81d707490cae263868a8623107c06a430f8c461a1c40d865e84f703dc7b1424f8746101c09fc3a303a60ea2045cde30b520ef41348383011601a43738da51bb23ec409f827b045208cc11c832b049e47c438592c284f737641de832f0cf61b9c6bb824f108610042d483bd193e02a498482619af629240d5424f88020cbc33d8ac3193e4b5430693768117022c11983bd04c20cdc188830f00d209a41c18d7719ea378c2d48fb10dce093c13d9309108617f40ac9377259e4ca404c8671123a4ab213dcde30b52022c11983bd04c20cdc12786db0dae0be40348269070635dc09f827b04e6104ca97847305124a0c0b78d1512621c4c450889f101e201419c89210726) (q (ReplayFast.packedGroup 6 0x2cf4599442d8a5210b25e0cfc112ce1bcc37a8bc09323264428c46678afa2cea2e6c12f036111863118bdb0ccd0fc6189939b07ea4f041f88e550b9a0bc42304e7d80ba1dca72ac62903021a5c6da809906c5387e49d86071c3d39060058de3281a09f271ac965006d094618983df075a0942718c5ad026a41cc2234e29a51e3f5a713cf9f257d10de18a825b231e50a474242ed9e6e0a1a0f9c761059209540f982ed07d210dc1fb4e238e061b8435ac6d90dba1ad2195cf9f0656360270ed3e5026a04bc34b8c36828714cc6bb93df29c21b6c7218f9f22f60dac0a191e49bcb19dc13186232845376625e926a9b8338947dd43cf879e12c26d2c31327351cb6383872c9b03167c6b843f586260fd49cd4d77a7be548c07594e11c8607543cc4d718a664afa69ec6e5069a222a678c46d247d32469ef84bf167931a62d781ae98cb098c763405580aa091262fc4b9043527be383831307660fd44f74c5b81de25ec9a980b08e1f0c4c3874c4d99de1a2c28280ac988f0a0c143825f18870bdc30892a2982b0a5459942e99a0e1c1c1744c11813209d2396c3f50e592fc6018831504b64df25f5c465097a55f25eec7fd101e1f8a5dac5af0136360251bc09f077e16bc4df8a3703592eae14a83069727091410692f8971b4614342868b012a1e625c2c1810751047631586db0db2026c0cb81a5023a10725bbc893167b310c3424983897a00da4a9d28d130504ce09983b313ee1b644a947458dca14cc71884bf1c4a53849ef81830d2e548c3a28a98826716bc1d981331caa27da099c18502652cce2d18e19075d244e36a891295fb034c25c821b15d712e4280957c956b1b948d74aa1826a4452546ca470d95071654681c51f212a360de81c11fa128de0869416889b11347c14a19819a1a1c14e803693ef12fc90b49538b5e12fca91950d030e254a4f0c5af097e05fc2cb47e3a4da1f8ca69455d830a168c2ae93908d3f27844b74621a9de0c6c85d44378a660c421fbc4370c4245a209fcedb0c963c1a04ec3b1052e1df434f88d9063636d204bc3b1052e0d8c04e809711b2020c70a8e29027e0fdc11484b90d111df61d8829700da0d8c46c8083013a385471489d30ef9279614b824e93c30a7471441438a66050c8d449b19d462b5a4cec68d1e7d221625f814d139e1b64442495f8a66548c9ef868d25811a7e14b8f3f0d3e093a313c3190c4d1d363ac8d070e0e08a43a694810ba633c24a7d39b1e0201b248ec2891b9d19be347866e8ed7049450c46278c561daa2fbc3bf0bed0996313826491d318a499348d98c524b4a460c0bb232d11f600c847c84ff006413f488b80324bd21cec39d11810ebe1d7891c910b253ca86487781a640fa125c6f510ed0326064824a8efb03bc7f0473f8d363b22188ca170b52244c188473d829a3f94263444d852e273caa288330a0a11322e6c297274a2a345ed800a887b384c24b909088630b7c21d43af810a02242cb4383877e4a721acc969002d0a661d98f52802f1c3400b8574843b15540d34017802e1b8c386890f1efe187410e87070e7e15ca10ecf7f121e16a41bd801700320dd4902847108d210c438888a1101e10f410e93ab1abe0ebc14480370aaa183c2fe83411c3205bc14c939717264f8c5da4299886231a43888c471142203c6328c5f0e7a16fc6b8421d8c3a3dfc9028017087a378c487846908e2385c1bd83750efa07740fa8f6304fa0e0c2998d430b9a0d6465e821d025e456210ec90f006e0a6410e438388621c4444f916316822c1c4428b3d0d1e0e0a2e6c5cd098625fa3bec017240a18747bf843d0efa00c40978e1d233a060c05f942b034d1df630e8f7f240a005c21e85550efa4b2c06080d1285649823bed2051efe0dd400c80170c3a10f46f1890f08d211c470b821d051200dc0fe84310e22228440787fd0af21df46348bb51e4a4e5c936930f01fe06fc024836f82ea0dbc3e3477d80320dec00b92050c3a3dfc21e83751bc6243c23484711c2e08741448ad9160e373c58a443d921e3dfc23484711c2e18741d980290e1e10f239fc47108d2385c85b473d975634ec62e470f84b61daa385c52b28411b9e06991a68d4b1b648a0844684eb16b400e813504e918867d783ba886f07dc2d483b91f15099618a826487bb49f49498366877707dc2d492371d610dee38680dd0ae90cae0ec822481bb1b8c8d7408b87d61c1c21b4017802e022c371870d1efe2bc41df8ab50116037460d86eb182a300c40585b71821037600b808b01ba1d649ac8af081bb1b8c38680171efe11c4234861d121e16b406e83bf26b20ebc01b860f015e52341dd40dd8116005c37191af0b5a03741ba89690e2a227c8b18aeb17e2306c8cd8afc802f538c30e8f7f011600641ba86e3235e005c1ee832b077e0decab2828917e22ddc5ee8dcf18350cae1ee80171efe18744b4832b1fea38721eec08b00522bc200bc6e30b523dfc48780190e1a005c31083bf275655941d780af233e505c1ee462181162bc2212ce150b5a00dc2aa842481171c340458574887b16b42388469006e1554096c18120f1022e21e808b0dc60efcab283750b521c347bf861d005246bc9d5812d12d24b2c068833f023e183c2d4834122d24fac1dd919e887b022c1df86e32aca0ddc014812d1efe4a74ab083af06ea1bc438788a10ffa) (ReplayFast.packedGroup 6 0x5320c3c3b30b4612fc4fb950d030e1b3c36c85f91719136698a88772819133e7458467015e18740759523097e197c148828f1441132e05f80bd07fd12ee38385e4873f0e7c18e44a7873e4faa230c7b10ee2157c27a957511e910f6265873087d307340e78e1a87bb52246538d970d4d0d8691985e486bf0a44159434da0e21274701432b894a126472b4305a9124a6a176c1b11f2206ba168c01d25890a0e74084c684eb52243e4426f85a221aa129cf3d1c1205847d442079de2367424b8eee828b017c0328e4881f313e427b910c81933d9c6db84971ec9011e06481450aea1c1c5f880471c4603e42b7858907fa04d4097805d006e52c422c8fc5051a224428c8e99078a015413e41c38f4a420a0a2c0c9008e15d4711856f088e16b407c83fb07fa1d5c370870717e20a3439681f3028a41d40ab81c3040e065c39842078a32436c2d6820726b21f92103c519067609f43b78e9d28160efc32a817905ee393484990d101ae55e20e1c5ad1f2e0efc3f2827d05ee03cc10341458b5a03e4711870703e60f1405d834d0fca385c13e836d18b603cc7cf81a681f31c1c1ee8e1a819315d46f281f3008e15d43818bf10ade03e40648135025e4df436d831326b21c7c1428eb1050503e62d6870317e2388c370844701f20efc3b9836729620db42538f2b12ca3e5c8f2928704de25fc482827c81f316b43f2827d25be38a43b79353250e03bc12140c98e062fc402a827d25be38a402e94f7250d011e2ba86e101f2011c3ab828d0ade032428c88910aa245d2064c575078a011e2ba81c30ade1c0c02385190dc2096c0f980c90b12153409a812f1c8e387428c85db08c222d43658e4f2206445c1af804101ca01cca73878503361e440478ef68193098c2ba856f0e061c9439587290a32096c3b981450a664f94064921b20ea0cac129828705da14a46da42538ade1ca43958773028a14cc129940b1559094ea44876f11fa4d2a0e1c5750ade0efc37085ad0cad051628c85db08c20aa4a6d88b517ea1ba20a1c16520c9011e2ba870304be096c0f981450e4a15bc39485750e061b840238135025e162401b9245179e48bc25d4047813e15bc3958729008e06bc2fb80bb02860724137846d1f76094a0a1c5750e06050a0a2c27104da104a07cc0f9028a2cea07cc5752a1603e42b74145828a15d42b7825f04b607cc0e180550b120a1c17b80f71e41070e38187250e561ca4131825f188e09d469e83131f7e20f436c83a1001505160a2856e81f3098c12f825b03e609c4136867b028a0a3407c8519112241d42c48361038652241f485d919c60c148b282a8860b14640bc8e4d060a3bd21f4c361230229e459a8b37167216cca6d41c38a32283419d8d83281605e472690df21263f3c07e81b703850d861b0874881f30fa44f78a4701f2133c097841c84af54f40b184971f99054e21e908e823b140475540f993de0a7c1f48a470b561d5c38186e50a7e0cec2328589006e385c07d86df0e8a3c640a9811d11820dac0e98191281603e4a198eab0452035c12b84d9037613943d58ecd1d4e3bb40e18d9c89cb0cec6db8f451eb2070c78f44d9a0a240f48268ec109af0ae402242579ed63bdc3d5906481f3137c07c878a82a70d840a990e6828b095c0a243e9826a33c212bcb3b04b6291c131867b04e2097c1f4846d0a66176c37287030db21c7c0058f19072e095c01280d1179e1a9c44888b521c2445c359911a87d3098c36c827104be39020a2c14507d22cea230c5db0a3205e455d911687d3098c33d8f2b04b607cc3148dc0851f14043534145967607cc131867b04b61c7c712825f053e1c0c136827102863c646f1841d0bb6185436d80fb025e094c4608361028a22d4869902321f24254100828e828b176c097844707d2025400292d5034240645068d8316c6051426b8da087d304bc0d381dd161a2d8c58e83e917aa0f245e043e985fa2da45a98e8716b5094e703825287bf1c1c1f583dd287107ce03187410ae6018c3a086e306f215d43b085a51afe13641dc917303e5005e00b846b0c750b06254801681171b5435a406386f2022c0318f9904c63ebc1f4870905820bd423042c186f20b22031cfaf1f32199c7d988cf07be0fa41bc833b127644ec33d832f09ca42cc1418e5120ce018c15080e121aa01fc95e82c10fc248ec0db81b51fa63e7c812493b8cf60a12467c3df06f21d8449d88cf0cf60cbc9668a809f673ebc20d8f990ec2181c7d8d5270e613ebe7cc837904a93e7685584f521613e6633385749c3f06a420146678e1a0de493186670ebe387a102c06304093d869e79287056119ce33987248f173f1406a4205840a0b043c544bb877e027c93584bb035a09bc74049b58b6a47344da46ab8d563d827c8c1c90edd28ae4758a2b13213e2e20983588cbf1b8c30e8d750cbd3d7651b88ea9ea71c0c3ae87249e771d7475644d98dc61362333c66716d53cde30e800a9e67116c9994f29a37226d24b3c6f312cd022e1dc808a9e4b19d4a214f0788de3dfa780c61d2a453b6e2db94ce9d9318b43524a01a55e2ac24ecc7030ce647d2195c6d9065650f44ec94b0907b0c4c41e83a48fcb1c0c5f88e23048a363c79942758e0628045f882450fca09d2672cc0d0b6a3392763c46708de385a758d3c925713a469e48f3a9d0b064c1584529898a)))) (q (q (ReplayFast.packedGroup 6 0x457408c819300191e4e3299043215600fc07790a313de42bc27486bb00be3ee43c185128daf000408a92928d77194c00086db0dae02f46bc80250d79194e05e80bf0182214a289ce21086b294c94f40018002144a01fced11c4200ec01f879313d500060008a5301da388482188ad253e1e0c3b8800101da22b427390a9208603bc8518e2113de42bc85584e900ca294c6bc86b30d7642d48598435214e4c4431e86532562152c9e690ac886b0f042068fb9086a26ea273c0ed208603bc8518e2113de42bc85584e900ca294c06b804126ea01c431e878324a220ac35990b52622429c0dc95a709ce287485048ada086280c7104001800242c405e80bf018227bc85785e92086214e67185139da20ae67108a5312a622fa000d0b100022c94768403f83ba294c05e925113ed000685590b113de42bc07790a3000200fc35990b4807f38844f790af2162294c15c803f21510ae62758041142100fe85680ed208606ec07790a31c4227bc8578a53007e428415c88ad0c7a329c98a828c807f014c85680ed208603bc8518e2113de42bc289803f054e4bc4106403f9c4200fc84445138892020403289ef215e13ac52980bd1af21e0c3b88fb92562122c853863d0abe329c7db87470cfe0092009c681216900064f790af09d6294c06b851301da410c710806513de42bc2758a5301ae214c00980011ebe1af442acf9f1ffd004e07790a3057e0ae450690b48003017c42a885324a2004c0008070964b388401d89ef215e13ac5298a1094d320ac2734a6589423882529c9ef21b5283634090a093df03c47688e21141a27ba525c79111a5287634090ac941b388407a9043017a2772501c6bd02ca48247a649ef93de4cba4fbc98d13bb1af40b289dc93df1e143c88e2101e23b4401d89eb81ae023a4f2c3a12141277602e8f4c91831b843ab947a90eb12fca918c91167a1e6c36785970a0221d439846cd813e242c29d84bf2a463e6c34486d90db61b34369829129c223048bc82b4921306bc1448dfc887f061414b843e8fcb0bf438a89091b721f9445549d5a4da1fec92482fd077e0c1c209828905c20e4c6cd816f03ba472a4dcc23706b1259645b81dd17b914ee0c1853b29c1089e1138b32855b0efc15a82ad013230524a6c21f06e924ee3808572919f08dc9ce861d119d10866e487990841233e11b85810cf21b8c2bb83bf22dd0bce17986a6918316bc5108a4b0b2522d61df88b5239626fc086893a916b22d4467893b025e230249dc93b0c3a35d44878241175600da49dc4671bb1233e2d7890f24b622d4460cd6f0ae122d648785af0dc60efc398809f2aca18046af9455052232f243bc50d1c011ba634b8c90887f27543ea43e187c231fc5b780291aa90f865b783e1197610fc61f83c300321ba45eb47e5843e20a44a647558e520efc049952119051c9e393811f24da1fec3fe9249104627ac98747278b5e027c1df89bf035e0774744443f887e0f045b7801917ae0f8465d86e98dd20a246aa8d19261e204440791b7104608dc4a6926c887f10fc6ad87e529021d6439587290e4e1c1c3aa8b6f1f3629a46aa8d190c3a35d49e980cd09723c0470b80370dbe46048b647e5887e356c3838b6f14d21a841df86e91aaa3464340867f052a1b8c6ba85af0fce288493584671d8e00dc3e4916d0dbd1ba65b78d551406346221fc7e5087e499c3fe88230dd110fe5b7843f043e0b8445a443f87c232ec1e4840f087e208c10f880f261e0a245b783071a311ba61f08cbb16de0efc68c9351250a077417091cb082605bc53243e19a320f843748c7f16de29a46aa861d1aea4e6c14b88d91c290f863748c7f16de0f841f28d55052e3cda374c8771ab635543748d1890ef355443b8c3f07a6037467b8d530a1a092c69c48b58826346243bc7491aa91f9600c8bd68fc336446fd8db485cf27949cd82df05cd1eae07093028d574c945ed46a98b6e1aa435547378b6e287439b447f8b1e26e2222c44508fe459c04747a58aaa505a12cc33b028e1c8c1278fbd1c1641fc7c081651ce1093e3918fec842b096410a824e8f17152c23c476f8af2176a3a4c90f03e51cbe50b81f288371d84397841b0c251d16189940703e51cb609a8a468dd30ee4371875b22e51ad60ed8dc88ce73744936466794a61b7a32fc7010ce5151e10f939c828304940a084cf8ffa216c26744b58dd20a3220ac4150969025e3338097190e151c2be8cc08a8f025c6438cdb19be2c942a1c2ef046e3e2a267c3250d8e150a04bc65f19ba1cb466f866b0dda1c4459288ab1052336c30e86b519c22774745823708b60d642c084cf012e333466b8c55129a151a396c74519b51ba63ab8eac8d6b197c66e868f0d6a315466d872d06aa30143748cdf0e8b35bc59246e99c3e0f04374472d8d6a315432f9055043e1cb447782e100da2c92396c3cd180a0f0435a8c550dd3369459246b58cbe415417e83c90d6a370c39c821f116e22f4407882925764a1414482e11ac22c9235ac65f0d1e3372333c0191741197e32f8cda88671c243718bff062610ca32fc0af1649195e1a583868c771c4493a86ed19f10906120822f006d17e62db87f48bef1b7c8c7811912091766032808109de48ea294c88d088d13de7258e4f0af637aa1a6c34d092a128c702420d841a006412244f587ca1132272d3c10db6) (q (ReplayFast.packedGroup 6 0x211c15b80d50a0e057201dc011215a42ac27790a9001a3d340258011106242b2010c2090f05004e55585da80230044768805f2086037c27e809101c50046855800d1e9a017c82180fb1ffe06d403e80670076008426690af002242a4044800102520adc06a81db0026429a094c49309d2110c03280e90096211c41640fb80ce00842698d79032e1cc42fe828a80cf008426690af00be05dc821403b80421334857805f208603a4004803a8043017c821800901c642bc07480210077140c01d4021a156388407190af09d20044854844300ca03ec0cd85b100be410c074800d1e9a012c257800926e64dd43c187710f86234437c80210bce0a2c7ff807d01fe06d4094817524ee1d948a9852b05fa18648dd40218012038c857801121524dcc3c487d309d201940cd805f208603a4044800100ce035415b819d1ffe0a2c2c7847f0bfa1794019802108ae08a45e293a50141067603e81b50f55066e02f904301c642bc0bbc0e9001200ee85881bb0bd207a40048011007642a207dc01114ca42a202fc00102ee3b4402f84fd099a142a009c2cb00260b0a02fd0af2156002400890a91c424dcc3c1877124a2039402f800107b603ec7db819b0396056c7ff807d033a07040df90b1214e140c16683fb11f906762748089000248ec15b80d50a0a057634990b481f713a407d8009002242a471093730f061ec492880e500be000447a90b10bfe0a2c1668fff056e01f40de923a81f700347a680fb01fa05720bbc0df09fa05da06dc8f50abe1eec41f93228023004476880db01bd066e08988d68023014c00084d12856113c23a9359002242bc27e860b0a35004600084d12856014c2278475112614fc0068f4d1c4200f485580890012126c07280710f0a48343eb812b01f600441208223211105de30687c8807f00347a681cb03a200fc82140dfa15e037c0068f4d008600249fa8e2081b7132407140d9801a3d34a498a4b0f65024600084cd01223b443ca80db0fa6036429040e389fa000428e40d98012179c2fd81e9037642c2048c00d1e9a1334047c8d31da101ce2bc85de80cf00240ec81cf1f6e1744821403b8fa249449b98e20801b00ec76881a5001a023c01d8ed10336410c0c98fff036a00342f38009215e03a40f487d124a2388486d929e807738840399043007642bc86d8066807700ec7ff8195001a023e6bc8842807701cc8218e210076036400685e700124c7444d4073801a06340f781f71ffe01cca4c8fb680e7183471080d900be01ec857808f00e613a4855408f9c4203643c7809080e706f400487b10f86211c4268173056e0f4419d838907fe429a033c0e9001200ec99c400d8ade003485785552152299429f80091c4201040339372801b146400690430a7e155471090a9289a01ca033c785105e019c855400d8b5615543e484fd25a10026006904302ee42bc30680e3031a06740cf8fff034642a40048ed11c4200ec06c8177215e00048bd8521216213f404741a38c1a15542bb930704e9038e00690431c423d340b08fb702ee42bc00480011af227cc1dc860d0aea038c28c811318d1038e306827522f614845e7851907721d7c27e85af035e51ec8b4897f0add00267108177215e07ac26690ad03ae0034821818f1ffe066c7a680ff034635e40b08fb713e60ae414f85ed085642c485390a309e215ec15e80e3001107ae0eb81770a3242ba0bbd0ab09d205dc284800d208600040cd818f03463d347ff8e2121b6058401e8fb7039607ac0fd82b904310a7e0e592932452045c1ef829e857300348218001039607ec0e081bf2162429c949922907d6045c14fce270bb50866710807d1af217b421590a721460af4a5e41eb82ee075e00690430342068c6bc92ee8217042c3d241779c4205dc768803b2b3a1e143c88d7c82ef142486d415d91ae3eda006ce21001a07740b28f4d0d7a057400c81d702161e94854944d02b20da438185730a7e01ce855804101c205dc3c2807282ef20bc033415d83ba2772047c445215900360ee88ad02ca3d3435e810b001a3b440f5833b06ba0c2c3d290a9043242ac7ce8855007642c40dd80e1088a42b4044816f214e00ec858805f02ba023c85082c302ed023e03d8681216a023c16587788433042c3d2944c83d707740b28f4d1c161af20aecfff2162057485480570aaa04ec7a48441089e122c85688370af6411a0aec4432592122a006c1dd115a05947a686bd01c2017c0068e0b03a23ffc03e81d7214e033c0278083216206ec085833b06260c541858e17027611042aa815d21420b0c0bb90ab1f3a51343ba4177871601f43f7838b00fa05dc3e2921d132d0576708829e80030ae40008ed0801b1af408a8156800327bc857800d216213ac00080d7017a03bc0768e212146410c02f821902ba429c20682bd03d61f347af885482bb04541ae815c843327bc857800d216203b482185e901ae3edc35e85d10fa24944289400d801a42a44f790af1c421aec47884e71da100360068e20815706e40db90a708523eda01fc5bd1ffd003632990430dae3edc0db86bb00be00044f790af01ae42ac274803f01de428c21a92511d36428410c800d010201f48568fff0232003a006c0010ca6410c855803f01de428c02f86d71f6e06dc4f790af09d2035c35d843524a23a6c85082190dba1e4c85380ab216a) (ReplayFast.packedGroup 6 0x234025946b007e00ec49785cf0222341c3838e8d00c2232c2b986e50a6608944bf93e51a8617dc32b8994822300ec00c808d007e012ca35892f0b9e0e1c088813105ba04fc0308a968263044404682dd04ce085c6e59157003200ec1c3804b28d600fc138867b0ae64c540e88dff260a502c1578a828223006401d8387011a00fc025946b125e173c088867b0ae604fc098897f27ca0184264881d04f90446025946b007e173c088813f817a15cc4bf82d527c9044600c803b070e0234025946b125e018414240fb827e3c52074c5cf0b3a13f428087f0811b173c01d88cb0eb24a0424487530daa39a45148686807f1d642ce803f0daa39a40ca8d98807f012ca35859d0b9e24bc01f808d0b2639a420f81950c4a1314ab28df501461b8c197867b28fe0a346b68d8b092e3612046c7590d9e02340ca94b4811b1b743ac86cf0a661b64025946b0912173c3a8859d022200ec2f385970d02230c25f9565077a0efc0d28a1301d202f4265854f004a04ec9fc857300723dfc146837d038a240c495820702a602344fd878f04ae1fa45358e2c81d300fc025946b0b3a173c2cb91890912012ca3585010b9e278428e404b81d21c1c940892f0d42012a07ac59d1be903a607d80e90b9e1d643a9844b0daa39a40e4892f045103a607d85cf1c360064074803b01ea0e1c11c40fb83ea073401d892f0b9e03ec05682df0a0a1f641ff40fb89121b5473481910eb2535424440e98dc600ec2e787590b3a03a42cb859303921b543a884b70732413a074c5cf01d200ec3ac875309121b547348a290ac503a649785050d4632f201dc92f0b9e1d6407d803b03e23f0c0fc8cf501a900eea3585cf0eb200ec8de844b0ea60b4c07b80e880770ee43ac859d00763664244403b8e8e00ec2ad8572807716741dc946b03d603ec64c80f1035a08242c880690b9e232c07b8e1928720e04370856b00761b7c00f839e841351ac0f580fb1932173c07b82c912fe0e142b940fb83d6173ca1c83810eb2034c06080d103ee51ac28a82690a0203ea0fed07f20ee125c70641eb8b9e24bc3c081fd02fe07ac1f683b70eb20e04a1c82090aca064c0348e19243e1b943f042098b3a244c91241fd8eb2167473486cf233107ae3ac91bd04d20baa0f4d2a521810766114883883af422c82c41d18b020d620e0c019034506fe8258f468373436419c41a3950e068c54441b5921614cc9f2819329c1068e45a8a6e833f38140af8dda833b121412c419b893a3dd20bbd3990c6903962008097085e03920b5c6f311dd057630f863882972c4c598840302d63de41e485b1164e2c1471e8c3682732c3c5b883c9163d04a639886d10745044e97d84528207382c84d8fa682032f6c79f40fb88120fdc074c6d50621039664f832b2246127472c40d98dc61a6c09c870501b1038e45a89b881bf14cc29d895f1c4a1a5a06dc5171e410366199881b0d224ea2055c05908ed029e3a682e91e4102962d783bf013e242418340918dda21e4328408f890e185c327407581320ac2038c3c91c3d019e6908cfb116a2d1a02fc5a3087d012e65e803f8b9e122416f844a80770ee409d85b880431d6c3234011a18e4544325914680134324321914880033edc8558011215a00347a680091c4200f40008021007e1da2010c00d1e9a3edc07e8011215a42ac22484ef0012436c02f90b111ea35a43d94001809638847db90ab0076410c2af90b1000245f486d4001801a3d3401e8011215a42ac22484ef0012000485780e5004201c2000d0ab0076410c00890ad001222c4000857909aa2274768884b24a22632025c00d1e9a388401e8fb701fa004485690ab09de00ec82180092152513406d90b1009642bc4588579113a212c928807480970044856800926e629a43c140018076410c2ff800125c900fe41d883f232a1e34052937e807700ec01f90db24a200fc85780e9001a3d3400493311c4100ee01f803b215e17a407481bb00121fda01fc0672156513401f800d1e9a019c854804b007606ec00890ad001202442ec925100e2388201fce2100ce513403390a9007642ac004800d1e9a012c05380710f060adc00890ad09e200049ba84610c7a3edc01f815d0a020a3c179828c807f004485681d111c200fa033c0671f6e00347a6803b011e524c3da87d1001202ac05385d10bce036476884d50a3102ae01d80671f6e023c0068f4d01fa004485684f103760204004879f01230384710408f8abe42aa033c011215a00ec27881bb010200347a680091c4200f407080671ffe07440478579031648b40428001056e035428090b505960b144f290a6811f42ac710800d1e9a0044856806f0f0620ac44e40679c4200347a68011215a2c8401dc03b21b642c402fc00126bd00ee858800d1e9a0024000803b1c4200f407080710f0a1e4402f84ff0bf6146c26a808e80bf00240068f4d2162388401e80e100e21e0c3e187b1002242b485584ef00ca020406f8ed100ce3edc07e81b70296211c02f81d503b63ffc85383d124ed019e858803b01be3b440298083012e42ac00890ad09de1124004800d1e9a388401e80e100e21e0c3b8848d0df2019404080011af2076402f81b5015606e47ff90a70226292452d8365216a4b0c322803703fa1d94080810310a253ca02fc083002242b427784490ee2123403280810002))) (q (ReplayFast.packedGroup 6 0x75c48383d303ca075c51d807900fa020403d807f003225ac1ed8a1507a207742ad8a6d27aa16d44398871102a22ec3d789b31b4e281449f8373013e3cfc14b844d029e3b9a1e8c1e507a6075c51d801912d60f6c50a83d303ca075c51d83d10ab629b21e8c07d01024f54436887d274d075e00c807d07b2075c47982b70a5616cc945886f10d2479c1e841d787ee0fec040807d03ae45549ea856f0ab628ba0ebc75f10de21cc43488150f5e3d6c1b98409010214ac2d981d723ce25f4128899e8813282405989a687f702044ae887712a90fde1fb857d12ad0fde040807d271a21cc40a886f10ba1d7c37090490f5e2394a3d88ec87b30f6450d43dfa7ba1eba1ecc96111ee0f64a808a0a87b3526c85e88631356200c12890f113090f4e0f28a4d1462287c295807d010200642c180d910e620543d7804304a20f644c486ff1f1216c41e943d994a209444c483d9143d0f6e09293d887b301f42df83d39e9e23ea0f2c1e5079d0f467ad837281f70dcc03d807f01f60f4c7678ed50d0218fc76e40fb86e60f4403d807f1dd21a0407d43d380f619043218f090d023a5a1e8c08100f64c2c76b43cf94ba24fc45a8a04877b0ef4449890506c50ef614b89cf09ca488c34442578db214dc299853506d21cf412b80368733427c1cc9154873f051c5f2439982de12bc27243959f360e2e1df85a3055a47ec59942e7861a0b9a1c3c0d318bd0d762d7957d09c6026c1ae4301860203621c0c09f132223aa129cdaf04a50ad617682b4867304d4097819306720dfe94882b486d300d41b2c62b06c9021e043834c86cb0a541a6435d8112260a1a6c6871c661a2a19ccfb5006d0b9617280d885eb1d6c17a8a66866702fc94a432b88f2014c15a4311851e1a12185cd3718da0f246514301a4da010a17fc01901b10bce7bf8279266509be169826e85d30fa491742e5a4ce010a16ec67910910b2e00c838685830b0454f42c98d820b0e0d48710857b1bc415e42c1953622d453942bda36e228c751894d0e210aee1be82b98032011a15bc111155a22d453b42af8c9a0a3214fc3d31fcd09c62d493aa83fb0d340fe426d8a0e004a03ac3bf00e909a6228878a84b304641cf4257877e3042120c62b0e1d07c606881f0847300047714223837a4fa20c3c187026500feab3803e8433074c25340078d3a001a10bc6f7072907c60699224839b188c86b41c7a3921b1c8d541b38de23c8c1e6821f0365052e09f808f8222085c0e681f1011e00a4597408f8e8a06a410c8359046e08f411580971662023c99986750295023e3a28359043e06a448780970dde1c4445087fd06460c0417f8329115620a444f9163114e221c219891b123e2c4c5968a771b4e1a3c6b1812305ca071c2e1808f079d086604b8745005206a43778f250e22228442d814b08b611ac10c91a119a908660d486ef0e22227c8b188a110b62c8c59683d91ac61724593414b8dde1c4444f9163121e18747e38639047a2cc40a5868f165907c6487861d042e15b404b81f103521bbc38881d11142087c11e822b0ffa291c194811f27c218740e8823716821aa459c4217839a0c4c79d86790e064e74999862f0add07360e681778cf23d0c1be87030dc618744878d6f273a4ccc0bb89d91bc613642278e34839b07340fc81a901c6037410b8969043e2cc490c8b04842f2c1459881a9042e01c458942178d1a1a3c2b1891d191508260d4871483d7087c08f81ea83f32cbc45a8cc883e32cbc7418cc883d725a416041cd8e921d8c0f581a9038a2c140e6821f12d218ec44f916316622c4c8cd8b2c83d71d243b18b2f119e33220e6d2191661071611b88cf06b106ce1ba877a827f044460188b515dd04c60d49274822304c46048111191227a403141318222322409f833b036633cc3af86e1026233aca6f8ce48263044464483b90262315c0e28069174a07dc2d48bdd1562201c3fc8096838b30341e9813118ad04fe19d8111191201a45d28c0d0262315c65f88b70ffa203c7178ea3023e087c59580a5198d04c60888c89067606cc679875f0dc227c2088c13119d604446068c09012e0f3437b85b7138e1ae49534131822206cc679813116560ec49798cc68263315c60683c91656331c39380191749044600c8ba5181a2cac663811101ea315a088c9e907e103d61e4872681d30bbc3dc8237129103665e68baf116a2b82064cdd31f99008634d870500420362046c0d3098d016e39587291885012e3068274808731dc63088b5161500fe2d5925a80031d642e7837f000100ee6f684951bdd00062e781111c36012c2ce86ff28d600ec3ac8131027e000401f839906fa12da01fc0f502210006088859d0dc21d64398804b022216742e7803b28d600fc2b5892f01d2232c70d81311472189406a813f038a542c23980f10dc21bfc0128759073212dc5f8800106da43bc136805a800300fc025946b125e03a42e781111472167470d813101aa00ec2b588cb011a0184312813f038a0a3423986ff0eb20e6425b80c901e2081c021890300f624ac5f8833b0dc20094a058019034605bca8280d70782179c1ad865504fa0004629821f05761e5c0dd924b260643342408a9c838b1bfc70d87591bea0e6479d84b6827f167408885cf009651ac074803f125e28e470d813101aa03c40d3413183a61e8495541118032) (q (ReplayFast.packedGroup 6 0x1c8c818864320710426005800f0eae1b8403e808100fe21ac084900b204e19fc463897b1ff6405c08dc40d12310426005800f020f1d5c37080cb832e0664398400f8dfe1b84040807b00fe3b94646800f1c3621ac155867f1531003e03d808100fe3b94646817f1451002e370808100f601fc007800b026e06b40658ee5191a041c70d8eab2712086408d8f92820f042400780cb191a01ec040807f1dca04dc0838efd263e108a083c081019601ec00781071e22002c09b81ad03fe3c32083c00f00f602040658137191a37e477e800b03163abc0d681071e1904260058137001e032c0d689df00f602040698c8d03163abc7868e071dfa041e0e48f02819706b409b800b001e1b8403d80cb01a603447e28505080a05ec083818b27d6042434186df0e061c0411f837322ae09b41e840cb835a04dc005800f0dc2032c4ba817b039a1bfc1e28e1b04320a0a0e6c97500f601fc6fc8ee100fe01ec4ba818b1d4a3b9c74b81c98abe073a0bdc00f12ea06b409b83bf1d5605ec94482b082f701ec007807f1dd606b47558ee7026e002c0ff8ee0819706b409b800b001e01ec3408eab01961c0c380840106e6455c08383d103160732065c1ad026e002c3408eab0dc2032c9e7810727d604241634107835a3aac09b800b001e01f403d8ebd1d7e07fc75c40cb835a04dc3408eab001e0efc03c807d00f63e6c08385af019a507c0bd8ebd1d7e06bc75c8735023e032c0fd417b8b5e0efc0668f9b017a003c03c81c902f6088401b805707010736136823e820f06b475581370016003c37084c7050600cc116818b271208fc08381cd1389041e0838a0684db073c03d81ff1e12157c759423f80f63bfc77d8ea90abe287c51785b5143508b60d68eab026e002c007807d00f63af475f81ff1d722c4475b41ff8e6a073c52885b3147d06b6005800f00fa01ec03f81ad03aa076c6468eb50d0221ac2ed41ad801604dc00790c5231a1b8464693eb05561b7c2ee807b0102141c3118f111e060dcc9b8863f1dae3c3c1398ef282ff0df47794137801e04dc03c82971fca39544ba413780f23e0c14b897502fa430a005c05f0b46003c1df807900160f1445a817f151614cc0d68e25030600dc1bf82e105da047c09b81fb135a0f7c06c89510bf225720fdc9b707be25c20bfc0190016003c0fd817f077e01e4040807b00fe12fc48586cd12523b948088a3683f712fc646400b877e1b8400587572969002e2d1800f077e01f403d807f137a002c75a941f06d23ae20e6ca510792010a005c1cd1c86168c0c1800b001e01e40fd9257098a040414a81ff031a0bc41c541ff898a01e42d186e122ea36d43aa4101877e0acc158810105d907ee1df800f02fe3d842d1808100f6164477e8f0d039e39f4040807b1d5e157c78141cf938228bc1e489a6839b003c0bf808100f601fc0e686d90b1a16447728f0d0d0a0a4478186ab051e3c2c7cf81fb1d5e3b142af9298839b060c0bf800b0b46003c1df80791c4e07ec0d881cd27f247ec080822d075e07fc262826c839b01e4040807b06be03546b784c31d5e3b146d18163156d04069fc8331047d002e2d1800f077e01e42998101035a05fc0c181cf24ae1314261800b03f6438c151400b8a66073c92b86e10b4645d41df81ad030602fc005844705da1d541bf8904801714cc92b84c50b460efc3708135075e073414a82b300161c0445242a3877e07ec06a81b1026a0ce40e693c8839f0efc0d6818302fe14cc2d18e430516004c28381fb1f3606c409a81fe835b168c0d68225039e3602080c6e11199003e1df86e102021d5ca5a800f02021d5c00c807d010235bc4d68a3312c61ebc409935910e24e345074231a7820a5c18d83a707f20762080c09f0202281c00789f9020f01f4040807f020e26f2007c3bf001e024c04c809f13f201e403e807f2782139414b86db0636239c677900d074e313452d8ff70bd2403a080c00f013e168c0808231013e01f403f805f137a0f4c1ec900d20520a9c15182d7284a0ab21ecc50d13ad0f4e04f8369940e0f244d0423191ce147c9f9422780322542080c09f13f1003e1e98757001e04040bf8183012602640e686850d160a543cc8b3282030f4c3ab809f00fa020403f810113f226f45038107934227d473993e28203003c1e98757013206040e6814c801f08c41e98757020e026411383d907a61d5c11882a71abe027c0078a0700fa27244d68a3314460f2489a400f813e0da40c981990126026403c817d0302040441c800f2a52205c6d289c914c201f44c58a0f1fde28ca1ecc3d30eae08c41538d5f013e343a118c3d30eae01e411883658126026404f805f02fa060414b806d02020da40e68e9084630f4c1ec8099046200cc31484c5098211548b4836505461a0462583fb0e2e1c0c1fb43fb803200cc03c84550dc21b2caa0837d008d0d9606787570dc233bc005870108fa19dc989423180f20f4c1ec88930eae064c0cc809907f608c41b289170add0d96049809f06ca3e6c0bf84c30d5618221fdc18f033202641df86e1052a0a8c341803722da046436f87170e061c041fbc71912890f6638f939c87a70664370917483af52440eb43d19db23c4c3258f0483af00640eb41e59b0e251a0ebc56b237e0ecc493890d11b604941ef8914829f053ca17814f01ba29720a7c1e507a6) (ReplayFast.packedGroup 6 0x43434b803703a2064a0c7c07900fa020403f900b0d16043434b409180f213447bf898b01223df2001c2fb0d8a16ac03c84a90006063c2688817032702444c5418f810201fc84683211ead000e03d807f1d960c840014091801606a403c80310c4e18ac1328a19048e0dcc34680908313046c02887fd064a047c0c3c4a9126d04a60c086968237003c205805f001e014445588290ffa046c10f894f0dba0be436d83250cca171a08dc7fd005221b419186c7019701f4040858314650146407811b00a2032c4d18029141d032e3d780ca80a3046c028808100fa21b49c6880f001e102c09489f500be26843d7801912ad04a6040807d10da4e34519880f110a03aa028c11b101e22d400c89570f5e014208dc92712460424040807d10da4e34496880f0f5e061c48a40eb803204da007c00b01d61c4c005811b0de21bac3768373001e04a400c950f12e104a600c8946801f002c37786f11302003c08d800b0dda0dcc37587452a1e26da007c07d00fe1ebc40988710312365410f812900161bac35f800f023601f40408a61146650e42d885848253002c376812883131ebc409887100161bc435f800f004301f404085831309003e00580eb0042002c075800f22c2288a007c11b001e0eb400c86e306ee25a411e822b0c3619d40578079031e167c1d68633295a5104820875b075606241f18d70831f538c00540219b8e0dca007c00b0236063c00c800f12c6251c4a5802112e21d6c0e2890c8043072440a88bd24f20a7c1b9868d015e3c0456c400f8016063c075800f22be262a007c18f0016046c075800f0eb6071448886f101d6046c00587110cd600841b9400f8016003c1b98fdf0cd61c42007c00b23ba01f403f8a61136e003c4b4418f801603ac104414f810201ec03f8f0f0d023ba209bc7dd12c504a64b4837281d72284436880f023601f4040813701d6064c00c875b025200a40a7855b07061ebc0c741298eb600641db807912c61ebc4d683e509ea0a5caa281990251064e45080eb0016227c8b1880f00f2064c4c58a610de207244d68297035a0f04226809f13f906b639c8d630359072603e807f271d06b6346951b06e5064e075889f22c600640c9868d035a251c4b8829f0052252a0d6c0eb1142203c3d78029029d064e30e80eb1142203c0d688a1101e1ebc0c9403f934200fc4d141ad803201f403f894712e23a4c9c7894a83274e940a740eb80fa002c450886d101e020449b89110c3a03ac00c835903a2243449387af271a24540c3892c81d7228443687fd00fa020410f80eb125a4e34493892303261d6c3b0894327aa24ca0c9c5ab076a3a8c48640eb9246187478080eb05b2061ca06418f92b24e344b04137826e046a0bfc36d05b60daa09bc8a10e9204da0a7c8b5134104de407801912c61ebc3a289ac8237089c48c89c9001601f403f8029116a26640078358821300644864107901a4a12065c01912b1026e00c897080a3268401489fc801f087c6ca400b879e053c0eb800f023604dc00c80510dfe1d5c0058a3112c202cc505814111ed002e00c800b121a003c0288757001602cc49383db11b501460288019026e046c04d81070016046c09b801900a2032c04dca31130a258451f809b05f623dc8e48a1a819724444a183cd0195041e03e808114a2262447c8a1e819701f404093d524e6518204dc985079a28fa028c1070dc2003c189870300a2020403d817f0136003c08483a101960a6c08d800b07661b840408199031e1cc402d837d21ee418420690dc821301f40408109020e1b8400783130e0601467408051026e026c341853d1e55041e065800f01360a6c1898703026e002c1d986e100f2007401981810d3e3d541f985db030201e403e80811f7e1ca42d78107050603547968c8d206e03b455d8df102ca3fea083c181003a0304a44947d034d0146007809b053a0c4c38186e100f201447dd803315190146083807900a601447bf82ba820f003c2d680cb01361c0c1d981af07420df441e40cb81960df403e808100f6407c0c98ef28197003c04d829d06261c0c09b86e100f23a043418f2b021e1cb429e409b801e002c09b837d06260ecc1d4818105321c0c370808100f601fc8678edf1d0217840c790d3019606b404d8053091e3dfc0838a44835b01fc37083130e0602048678e8100f2090401b40cb80fe0204867807b1dbe0144065810714a228c42df8a1e82f704940334137801e002c0c3892282130df480f400f801e002c03e80190236245448681092a55046e0058918821324cc48c81e311b5041e5fe90d0801f003c0058942819713349e8400f801601e403e807f001e3f1406581071c363aac51c8681201e042426580ad1fee25d403e807f11ce40342f4893282130ff403c80d5067601f403f8975200a338c077835306a2223a083c0cb001e002c3ab86e1020e0424435807f00fa401c4ba867d118e25ec7fb811b20050426007800b0196041c3a5807f00fa404c343807d00fe188c1b990090c9618fc7fe8c5104e64012083cfc50dfe1b84340886b03b64c6c2c585dc8197003c37f800b0dc2032c3408eab10d6105c98d40cb801e041c145807b00fe386c51c81d307fe0df476f400f8eae002c370800f01960424005807d010201fc80582d70436020403e807f2016002c40d90010d36407c1b9807d0102))))) (q (q (q (ReplayFast.packedGroup 6 0x83630e81f903a248120ffc5af0b0211ac11e822b1bce47a20fcc1f90221032619d8147019107ee5a492051a460f1467e41f7a4ce2c320c4c23d031107ce2d782290d020cb20f8c3192305076614b83b303e20acc7c182f1046a076427280890461076614b83b303e20acc11a8f8305e202140ec41f18766020c0498099046207660c0817d03b1075e5da824483a7006456f41878ffa061a075c865100a0bec78b8147069219242b440d18b5245d2008c0eb084d0026004801081830064908405180a248aca7640778ea2141c3a7405180a21c343ad83470ae101461dc81d30eb6285c0fb807701a201443c085d305d63a54231843a80a307cc03b80d103ee285c0e9875b0bf6014406081d70ea207c487d41d78eb616a41dc8d9881a30fbc8e040778b52285c1dc875b00ee02f406885d51b3243ea03bcb3b03ee074c3ad81d703f61d4c2e9807683f7285c1f683e50c4a0eec3c080952405075e3ad81f70772075c50b86250f02174c3a582f501a907ce10488a9110250e42d883eb07721d6c4d48379061210e412a89af1269079678e832a83af0b4c21841d3800253b203bc3b900ee10e4193913a830f061c56c41cf9cde3fac0b1907c839b1e9492740098012190431f90be8393030c06385e2838b2d5469981c5039226e41f041c99a662d5411b8d33273a19e469941c59a6622d45aa41ad86fa15ac02341359bba232427c83cd05f620a4401877f081e104475191a301ce06ec09a4017802e3b240e8419999362c5c0cc8d6f1939066658b80e31935064e1d9869e82bb11a40ae418f893a12547324189866a0d620c3d267160d000e001930282d3000c7a0415580063ce20a7c003298504de00184b0826b000ca8c40b7800602da098cca7051e140416a8ff88237174c2104109aa360f8207dcb1b213a2d62076c1d303aa386a075c72311210186030908281472c9c05180e3051a0202060c0bf018227fa051c0810146339a065c0a5101a278a05dc019178d02d67998547149d028e051875700322e8c1468ccf1d5a301c5579097012d028e14682dd1985020667480811a96351c0718b6081370d6478391db03a1020600c8ac7179634b40408d1f0a4e049404d8caf1eb615bc6a480a30ffa378493682fb18ea094461940a38df212144338569028e1cbc619409b80322f2c68f81250a4e351c04d8f3b18660bec37e814721e2378440087bd10ce21840b4409b9a3e35040f1850d012301fc2884081810215ac6a08d2d158e29041c2850d03e630cc0a383b90b5a15f408185191f9d0206520856b0102024475682ba81230df42b58d2d14821c7c15d89d91a9219b452a40818ad635042868caf158e078c69686e11866051c6f48c75076616b40818d0d28f61c847e782751f4101fe09284ce80fb1324a3f4079869e04540aa40598d8e4692028c3e50ea6018474a403f8dee289a007c00f15a100862d784bf0a7614cc05a92a91aed003e55c88b51505002e4b291e08007002c00188a10412000c450800b22be003c4c580291221003e0058021001e25cc00188a10de21c4433489b70cd626b41b980af12ed003e00188a1100e002c007803f0de2529c38882470cd2014404d89a50cd60dca028c07f0016003c01f807d1b2a087c00188a10de21c4433491d905c2201ca53824708161c3413f403f8006228400587150032251c03f807d1b2a087c1ba898a8043000c450800b004249d403e807f001e002c37583910006208c35892848043000c450800b001e25cc93a88b71bba208c35891f28007006401f80030016014401083f502620b0c3778a2e804300fc02880030016003c205805f00421c4a028c80f001e01f4028805903ca252a02cc0510006203c00587af22be25ca028c003101e002c16186ef12ba1ebc4d3402190da002c35f86f1004100fe00c803f0016087c49b837500061c5201fc0030ffa002c4868ea306460b244884003803200fc001890c807f00fc0018051113e458c436800f0816002c00c805901b2017c4ae839912c101661d88297001e002c051895d12e21bbc0d683c1079a36944a3403f803200fc00180510dca203c007800b00f201f403f894b27c6361c1c98971128e0be438380eb0c3a07446b986df045e291a01fc1090007203c3d78003122a0164001831f00a2203c01f821f026e01ee2358f7e807f203c3d7831f0a7e1ff4194811f007e04da02cc003101e1ebc4d0400380a221b43fe811b00b2000c10f83290646047c36393e500fa0204048400380b2000c005805110da1ff41ac85ad0a4a032c1d9807927ca061429c8135025e38548c1803680b3000c08d800b00a201641ac893680b30c7c3fe8079043e084402c832906463a8c08f82f9126e11a4488807b014203b42d683b30f3a41e434f87a3069901ee00581a90c62020403d814f1e1e3be41cd80fb06ae18ba001c11b00160c7c02887fd00f601fc001821f1d4602ec236846b172608344c5889303523ba413c8ede817701443fe8003043e0ca408f80bb06461b1c03c85ab0aae4f9429b91e9030d013e25c8aeb0d09000e02885ab0ffa000c2368f7f0a4a013c25f818790da032a027c5ab0ffa11b4292886d1a02013c9f280ca8123160c496400380a2000c29a84bd0c52119422c400380a2046c0c4818700f2000c14e8f7c80070bec362800b00f2000c0c7809112ea) (ReplayFast.packedGroup 6 0x2cca2081b9069902d609280b480c702ec04880a501961d7403187df1959018e05d8091014a023c0318bf7154632840a386fd0ad6325c0cc84850ad2219c3fe90f100322e5a074c0bb0122032c0578b1a819702ec0488caa817702ec2be80a48193224404740bb814a34240748b3680c7029405d8741146a018a05dc0a5011e024405d8cad0cda32842428cab06fa19e488740bb812202944ec8caa8123006404880a5178e02ec06c875d0fbe02445dd80fb176e149c04781a301962df40a386fd014a2f240648485010215a49388a4281f7029404880bb0ad6036205dc0911776032c5be81a3014a179c6f480bb171223045d640cb8122029400c8bc70c3a4f9c00c809101962f1c05286792a4e0c4c18b83150dba187405287030c6a241411b8a98819700640488bc70c3a02949f3809100322f1c05286792a4e00640488bc70c3a029438186df0c6a032c381862e819702445e391b5116a2b7a05dc081079a02445dd8bbd038d028e336808e81230c7c05180bb0816032c1df8fb501220aec05240a381f6049c0f18091014604d410f8c3105f60f343ff4135812234ac09380fb03c6032c0518733081616dc20a944f17c61df46094127812234fc05dc0bb019702445ad40bbaa4e02943ae80d081230294048875d04e2024407d80bb15ee032c5a281251b762d3a065c56b0149028ea9380a501021d5c37f80fb01462d6c068935903f6050469f40a381f6020406580a50146020475d812729222d3c0648b5c824f029404087570ade11ec0598b59169e37a458440cbaa4e029405d875715ee03449ac80ca819319b4242819d019103ee53e8ab3116a2b12065c0a50eae1bfc60f8a91028230ba05dc0a501963cec05d40cb817602460488d6f014902460478b59081602942868a7d01f62cdc16e8b5901222d1205dc0a516b602ec1e28d08817702045ad80bb18e60f243938d08817728d41f840a5817604d400c80a519562f1c09381b318e62d6c0658d08836702040ec8b5a824f04d400c8bc7146a02946558251047e49d444f88ab22c62d6c0d98c7307e2049a0d9c3c903a2373a05dc1350032029411f821f017619c465581b3014502ee10f80bb047e04d49238a351862082445087fd24ce31cc1f88b5a817704d405d41b3847e1bac0d48c31178e0f3410c8ea2826b029411f80e3026a2c6a096c3b3045616b45239409102e4f8409691e8826b549c09a823f0c3a062448780e30366079c10f822b03d648145238af704121c1c4508f7b0dbd07ae0f3821f047e04d40d98081047e038c57b820911421ff419186c51e4a2d3c5ae866f011d079e11f81d3813648120d9c0e303a504d611f80e3003204d405192050136087c338924715bd04d611f80e3003204d40d98ade826b08fc1e68dbf01c6006456f8b5d057a25a445c821f1bba1ac49234127877e30c40528cab03b202041738a43026a2f1a046c61d069a503404684d8814b08fc0288081024e07ac63981e700322f1c11f822d047e49d46e692191142047c10f880f014a34220f5c1e705de049c14b94511a11079e5ad8127824e090411f4127847e150c3a4825103d608fc028808124ea22a444088a7108222843fe80dd0e92150c375840b16b22bdc5a28ea3067e43c4093808f043e202c2868f7f0b7617d422d81e709590946116823e848300642a18ade847f08fc68541098d1a1a3c08440cb8196275211fcd45116a2d7a11ec3c3068508d62a387fe8463549c3e541eb83d62bda116c671011d089e00c8bd484331fec3fe91631046334439c41d18806373490c869500921fb20a5c1db08463a8209fcea3187504a624d808e8223127404740998946023a04bc497011f006404781290221023e0a5813f19a6026404781d1056e16a48f68c59217a025a09fc1d10ad6023a094c1d10e02023c3ae87da813307440a58ba7011e1d743ef8ba4811f04a400c808f0432025c09f808f0252006404c8b9103a21c0c395875717521bd42db82b703c610545c387210fe620f210cc14b174e14b40e840998032052c0478099174d023e09481d1096a023c094413f83a2052c676856f022236242358cc48197047c065412983a2089c7ad811102522c4c45a8c84825304fc0948b31022222d4665413f827e089c0e8821916563eac10f822d045f0d543568f22844f04440a581d11ade2cb2094c1d1051a3aec04b812903a21d5c0a58c8b181633b415b856f1bd202cc62c414b829608660e88d6f0221052e595822704322cc43478b3103a2006433c8ad70296151c1aa4227962601a456b821916262cc40e882b70222052c82986790da618d404b821f1d46425c3fd8b2322c615aca259081167108660e8828d0eae3ab410c812916262bbc11381d1051a19e415b81d10eae025c2b5828d165237a40598849160d089e10c8aef043207441468679056e08b41138b22845b006456b422785f604947998f1a843307446b7828c82530abc0e8400b8d1e1bcc1e4800b233502667ad81d08127024c04c8da506262fbc9e081291fc908365cf80d883d7491c0f5833e83a3074408841f98bde07741e487e283a3083419d861d121e08640a581f9041222843fe86e3240a1c1c0e8821f06460be4333421983f2006430e821915ad088652181348433481411b81d0841b07e409f86f10e26006409f88a10ffa083410f82371361)) (q (ReplayFast.packedGroup 6 0x14c3ae8ead2386030200fc01500321d9c2b5919f003e17fc12181a6802b005437f801f010602fc08d800d240e174c2ea8001012a521411d4095803e17fc00c91c30176020c05f856b001a481c00086ff1252113c351874d007207fc13940838ad60034903801f0bfe174c2ea80010dfe006406a80951e42470c494844f0072069c13993eb05561874099403999b21e9430e810e803f00e475586ff08960fbc00f8f8929222374006841b070a1964114403b945a0a0413481f88073007c75586ff001a15ac00c875d0b5251740fa8e2b076647ac1f48228803f3aac00f86db0dfe0034047856b0eba3ab400884730b4e19f410c401f8dfe112c3ae800d0ad652440008019002a0df47568bf108e60b446c785a7045a184c1ad80f304f900560068011011d0036047856b2922000437f80190bf6112c7558283002a37ec8c391c30372007c19d803b021e04cca0b90b902760d2c1ad8039040e24ac8658797001900ee00a856b003237ec2fd8eab0a0200048c391c3003e187466c86ff089652440dc82830c0a023c315867d029e01540d284e10a3a035c1be820702a624ac26b90ca803f000400a856b003237ec8c385fb1d561bfc22594910372007c36d803b03ce177c98a403b8a0217ec225867d0c0a053c05d81a50996138428e401f821e04cc09d801f063900562fd8eab14721bfc225860d011e5244000806301e2145c00a808325aa4c1431292d7029e470c076818f1502502c3918d7b03fa00ec2518165033503c637f85fb1d561404a4886050c1a15ac000875d01e204749558e3b0362069c0c5823927d6467c12a818f06fa0a2ea058a8081e31bfc2fd8eab0a0203c4302860d023a0a2c0d8418f854a3dfa01dc28d031e15ec01d418f831e39ba146ce61092a39aa00ac1a7002a0214312428b87662252078ca1721f603c4a1842838a0203dc64c8a1284871bfc2d48243047109fe6f6857b1cc109de1df9418823700042ea811a823b17ec078811d0a3909ce0d382770ad60b420ffceab0ba621ac0ed80010dfe4f4c2b18dc909960e5c1ce92f304a9005e65180171ade2c6200bcca51946033410488a10ffa270c00c8f25172a48142d68017043e323c194846b023e1a94a0481fe84e30004031426daa4e4baa060d52701810346a9380d084cb549c9004255aa4e0a0a0dfd527037d0946a9391748483549c21e408baa4e022a11fd527086d08cea9386ca845b549c4624219aa4e136a105d5272ac907e6a93888a804b549c01241f3aa4e1f9a0f6d527262d07aea93841883cf549c2c341d3aa4e11f20e8d527209506e6a93931a8367549c8bb419daa4e231a087d527021d061ea93947a8307549c9db414faa4e210a0a0d52723fd04d6a9386008267549c36f412d9b26010a093c3bf16d5040e7ed906d02c6396a07dd3a3163903360109204811b11c4234890f0b5a4104097812d0466060c046402180420dec38685750e1a0b2c07d8021121e03340348019020611a42388631024e4104097812d0266158c150881b050904ce30e808f21b20d3459985fb2435049e01080690c623d0a081d527004247e438682cb01f60334034821f0032023c97587150766061c45040fb81c60082066c021109203ac33a804f88d6559c352804f03fe2fac25e80cd11b22f3c0f9879a81d7549cab3846b0d4a22d404782f325d60ecc074cc7903fd01a60e9802080bf16840314021a9da008402f8b1d2a4e4814010805f17f616b44e5870d011e03441df8ca30eb2040c1658aa71972051c33881ed1fa6313c33d809d1925017e00c806916fe017c0478afb03b219c45f387e5182d032ea938f35111501a638685750032032c5df81a3073e01a45c540cbaa4e1bc402f875901a21c4c44f88050002018c17d8a8116a614ac4b680eb07821cfc5b44069aa4e480402fc05f16da01a400c805f0de2023c57186710e22227c4559163044101a657d805f80420064902808f0b5a0efc07488a1113e1ff4407916310ca01a45bf8c3d185619c40fc8be700be018c9638f79133a30e2034c08f0ce2481449883bf0b5a008400c87111142227c45591631052032c9d881dd00d2103c17080fb024e2f545ee8c7c824f474c20185b10b7e1a341ca806281f72efc5ee8c6c80d31c4444f916300be018c07d8bd500d22efa07dd2471fc61dea065d20500424d6400c83c116060f349cd8bd50dba0c6418d833f077a171a034c5bf23a5008603480a500422a0402880e9114201fc5a44021956a029457d808f00d2029401080630196014407488a91102227c4029163114221b437882fb1e4e2d8c5b685b513da16d4a3094e90a464e9c1eb83d509da143c0a780b7109e487493b93d50afe14c425940cb80a203a445087fd241649b44c38063186a2f9c7c385b5075a1b1c17c8f30804302940348051017603a445087fd004249b44c38be702662cea010c05101d22284407859f014a047c9f28021077241e40b7818501962db2074d1dd2afd008605d80510041032e57d925f161902eea9391ae814b53b4048d527243d01a6a938069011e024490f8b7f0de201445ea80d9101616dc5df409180d22b8a040c20b1ad5018e0528091011e02ec0658063195214340748cad0cda03ec3ab87210e3e02043479119223a1874098933281f7032c05286790196187403180a50ade4ccc6b78f431092) (q (ReplayFast.packedGroup 6 0x32d42db82fb028e547a030d20f13a6148201dc03b0486550c051851908d60aec61c403b8486550c334833b01462f3c28c846b0a961554567815b04ae355c37f80610eae0f140d2803a84af00645e881c505f6353439985b723924fb4a6d83cd070a32d212ac0191735090e2b580a3031d08fe26a81a6847704a488c42398ae61d742b9893b0e4907ee02f81fd040507de35081fb03ee51da047c4ab011d08ce256808e845b120c047422b8926023a114c499011d0896250808e80d701ac047421d894a023a10cc49f011d085624a808e8427117c04742098a1a023a103c485011d018e2ca80628407165c03142018b32018a0ffc59b00c507f625f806283f7130c03141f78bae018a0c2c18500c5079e2d1806283ab167c03141b98b3a018a0d8c213036101f6227807c836b07ec692419b8766066a0d8c25b04290626aa3844c8043466c0104137831204dc45a800083571c8c82f41a983fa023a0d2c1410cb504b609680d883370c6c5c241938e86018a010c0af031d0006010800082130084084400f8042003a09cc0210271063e01083e083170084aae418980422b9a0bac0211a29054e0108b6a829b0084637413f804233fa09ec021183104ee0108b3e826f00845d9411d8042340a08dc021192903ee0108d1081d7008461240e380422d2a06fc02116c903760108b1e81a700845b840b780422502053c0211a3502960108d2881430084633409b80422c3a038c02115fd01a61d08e0e80a340ac898857b2251013e70c806280431c342ba9205004201a4038809b0e121b4c236804f011e16b402880190e1a02847d8867b0c1e15540a789bf26ee486c449897b06ae02da050c09b0daa4814010806900e21c2438386d3009e082445087fd00a21c341df83b3014a06440fa94e100c602846f1867b1ec60a0410f81f6814b0ecc1df920500421c2438386d3014a029c6f180d2814f481401080a700d1034e1df872b00d24814236804f0b5a014400c870d0c2619ec13d84c9016f2e4c14040a78da617ec5c684bf097212ea052c72b00d24814232804f019e0294a2e878703aa1cac03480cf014a51740278b77034d0296264831081374814038854b00d24814038870d013615d49ac85550c1e26fa04dd205004201a4038846508da013c104889f0b5a0064052809b1c2e04bc29d813300c6185405380d315c62c3405b8b5281a70ecc0c3818127ad029e0278051240a008410488a91102023c5b1850d01f62a0204dc23f04660c4c20e407180e253b2046c3bf013e28aa038c069011a013c05292050042082444f8b5300e20c4c1328b6d0136034c5b4409b80d248140108209113e219404d808e80e3013c0288b1d014a01a49028021161a01c40538b6c81a71c2413180f1027a03362998062814b013c49c40a1809e48140108209113e458c028801917322efc5ea88b31715026e96381b500c502361df814f11d5013e03492051ace013c90280eb00d34814010820911421ff400c80690e0e0234071809b121e18740c4821f0456291c09982f906462b62046d20500d216b4a7687590107094459d4069a40a023c00c94ed00d2020c071809b04560232041cd1701060144902802118c601c46494069877e2cec90294ed077e020c010808f01361874792818904560a948ce80bf01a6028428e806925960bcc4484069a40a026c115890f00d2131470e847f0bfe0872041c70d0aea0144011920500420fc41d9808f00322cec04d8083011b0234999827904d9014602880cd01ba0dec052811b16762d8c5b69205011e06a406f927b00c5046e06e80a5240a24942d58a3c81bb1cbc0664071841222ac41492850d5a01c2041c29d287d01a670c943b0b52038c30e80dd01060624599803504563f1c92c835900d23b1c43a86e91bc63c0425f89e10daa165c9738370810f14cc29a86d9010e095a083d3e500c503c62948132802b16ac209818307620c1c149801511d6053c07b8380802b119400a40d7aab20fc206ac59300c503061128062816f1bbc38540939efa06aa041c1851d3e0ecc3ea855d053632f200fc3c103262c0a000c5750236000400f406d9c2a4f02001c203026d00065b580031ab2035c0018d591a6a1bd400092ad0e7622dc45e87fd1052103c170808314be01b47c1821f012604fa041cc7b0006102c5f480d516d5000e08385748003000c6ac80010ae9000e69a80f10006047463d40038dea04ec65b801917a60e241e482fd00061cec45b88bd101e20a41c7841103ba020a001c01917a60bf409d8cb7079215e42e280030ffa203c192832325760e3c07f804904020dba001c5c50b8616c409d8cb70792179c37a801917a6296441188b70822103c39c81dd01ce0afc00180b7243a05346c9811f024a348c9f2897f112603020a6c5c500322f4c17e813b196e0f2437a857902ea17cc2978673064a0a243fd85cb0eed03c609d80f1196d04ee5b580910ae9049e01891b2823b2dac4428d14823702ec65b41078eb22dac0d98d1481e7273403140f181ae353c69a9269117a20a48e88ad081af2dac205873301ae2fa2076ce550299035e1e083cd1b4a30ea06ac7271a2903062d18127036102560838d3a810731ec3fe926d0b46047c0b7834116d5007e00c8bd2802b11b42124011a20643fc2bd901a801b023c0068011002a15ac239801f0dfe) (ReplayFast.packedGroup 6 0x1ea2069c06920c6042c29f8e4d01c23da401e8f9f01a63f3a08bc00b021f03b4885410b8032442c07680c901271e94087858880d30064726810b0552024c3d2858900d2043e000871b0c5a043a085c0010216418c0e58e4d02ae3ef40158117062e1c0c099814f0ad601a476482ba829f00043818317026615bc7a980930c5a0b42085c0191c9a05942798f690216032204bc001035219a439181ab1b52025c82e414d80420efc15a41439aa22d9c45a8d12827f15ac000413d80021464106881882770004103813a81d700842db820901d61cdc2f58b9b0d1a21f49bc886d095e454c0fe413b835641fa09cc209080d04de1be8000824f0044101411da122423c04b8e1282373d4400040dd83ee0372084c6f30dea0712043c0870ede079c0c283a50dba080207dc6790001029612180fb0452029207dc0fb1cdd017602e81431c9d03ee735857b1bdd02ee1048eda8043008405d856e81d70824a6740e982f6036206fc1c3000103767ca8518816f382c84d8556814f026410a8e6c80eb01d410e82190452397a03ac0751cce08ac738407ba28e025c73d407780ee01ec05380b7013202960528df2816f44e42bd902c814f087410c827e80f701ec10e82191cc901ee73c8099227901de12189db044a02da03ac225025244da010d50100010046010801080d703b4724806981da01a48874015802a312456640158b7e0052034c21d221500de000845b0132089404b9147049e1c840b18187060a03aa013c11100d60992010c4f7012e049a00ac5b51579003e25b807725d236c2005c6770003006400080270042057401085750b4a009c128818b0002187403a80690e66357c14a85fd0c1e003c1df8d73002a04dc03d80a7006e15540c7804f06823e7c06a80170016053206ac2070b7e073a053c001015e009a03dc0011d16009a034c0270002008411b807b00d2029a013c001004204ecab3861d004e03a2069c0fd0f51028637a873b0b6216fc060409b8fea02542d885bf02de030202ecf6b00ba539a043c0870599001e00385ab019a07f400981fd0123033406a4087819e478a038cf29127901160fe84de806b07f40fd82010db22cf2010d577004e008406f80bb003204dc04380dd013600040698045102220548db88bd24ce466c10f8034808b04e406980dd013604ec000861d261e534c144868b021207f40b8809101a60a24084813901ba04ec04d800100e20114792818e808b1874144868b0972158c31e86f31c6e05ac9808de31b86039c13582e3043e011476984d11efd024630e82890d1612bc17e82171bba3dbc1a280e711761ae444482050b8208b427d4021804e000445a806901f6029c05080910236357c1e4828900424c3c13c40218236205445e802081c707f43cd40878aee1d6400780690366038c03487590366061c04d81251b6609c2034c06904e215d2034c13b002a0efc050820b01f6054c08d814f027e021c08e85b300d2078c007406982ea187409d8d730236062c0be83c3027a01a40aec23702b905f62088827110208242f8414f803204ec09b801501420bf40a741538276006409b801501420bf42ad813f029f511400740779b6201dc3b7413582524a847b34119823213dc0948127a21a40742bd910881db03b408882291c9903b611d8e5081d7383483b809720fd035e879809721e902de81d914f0af64532052ce750af639e2049d1011c9a025c88540698e0e385c099403592d2063a013c015006a009c049818100ea0ecc05b813b02a618748f4863908de00dc70a81b1053a3e9201ac0150aea0ecc0f9813a804f005409d8035012606040be801500ea15d41d980b703e623a446c862500d20d740138152812700541d980b70aea07c409d81870ae616a40a7860f17d63d2c0494075817615d2036d4f500c5009e233846f12dd00560ec8189012200540be8181004e01a406880d7004647dc9598074804f062404880a5002a06040be80230b5200a41d982970746009c36e86db062603447f2806d077a3cd440b90c31d0902969cd8189002a0c4c0c2816f0122008c093886f117203b441984af0d1a4e3405281991bba03aa093d1b703120c3409b82f9002a024471f806d80460d941b1401587661adc0c48091004600a41d981eb051a01b47188015024e008c14b883905be4caa093c5a9025e049a00ac5a90766027c8e78015026a06bc107812f248901b60c48091004616a41d98291013e473c00c8135035e37ec8bf907300d90a460148174851b062401481ef239e05d20f5c6dd27810626014818902e901d603a883883130a5c04f85af030e51443b181eb0311046608c911285073e147c6857b1e5d09ee84d806284f3006409b42739ca6441c04b911084b7096c7b6426d812e099682f8d5d1f99096e7b381111b6d016602c88de848739fc73b8df6833f067c83d9085022238220cfc19f025208a4706419f9c0a087483f4141843a08a40cf4119a22e15ec810403b848615ac95b803b0c46090c12d82650cd200ec380856b2a86198c0a08f5b023108fe72d81112249046611f8119026508fe2328518823316b401b8119021e012c11f812684cb00ec12187012a8619a48228a4684b7090c2b5846d0a31090e000846b007602bc09d40d583aa035201dc03b04864adc19741c78b6e0f340e34257838a355c6a68bd1159e)))) (q (q (ReplayFast.packedGroup 6 0x45c020802701f655bc23981b31b1e01343068069240e015402781f7033a009c07d8041027e061c23940558456240434c404fa1ea04a4722404d833a04fc020802701f611cc0d9801901260a2a013c0550082009c026825b00d6183400685e7009e0a840544055801a0a840be404f9c8a3f244ad905a809b0064006806b0c1a045c09f819d21ca1d9c2c4807d214a28dc7bb84d8804f0104035860d0bf604fc2f3801928160734966807d021a013c01384f68083045c09f819d00320a9402681570da6076c31980412816439402a90a4808303242fd85e7054e2804728804104d9013607d82a5033a0134a0580d103662ada068c2a5009a502c07d8a80809b0a9407d80c90bf604fc0ce85e70032439415382a929ce034402a811d009a09b47248dd50abe2d4a154c19d156e06cc54042a7aaf63f2c87e91030abe2afa152c60d0191045e09f811681af035c72242579baa393c71c8e49081a157c00b41d983c606020a7c1d9029d02b60568d9f02d5011602f8044800319a415281290001029e2d985bf028501ee0c6800b2089008601080a700f50086731913f022244ca007c021001d018601080608357008412b400183560002152cda9000109560108254801b0034000426f84de000200fc021003d0276010809c835b06b400042a380421242150d1c300010a7e01086e682030084080429d8042507214dc02105d90a6601082e900010a56010830a80970084025417782ee000202dc02100b50a4e410800081cb008407242918fbe0002146c8c1000109d60108274849f093c000427f8042132a13dc3c5000109e60108b1484e300841ee426b87d20002132cf530001096632f800084970084929423d80422c7211dc0211ec508e601092de845b00849a9422b8042274a112c0211241088e010842e8433312c00042179ba60002108c0210c21083e7568000841b35bc000420b8a5a0002102c021160507ee0108aec8153008405441f780422b0a0f9c02117e507c6010897883d7264c00041dba92200020ecc021241d072e8df8000838736b400041c1aa1600020dec021291106c60109336835f1d5c000419d8eba00020ccc71d0001064638d8000831f1c0c000418d8e0200020c5c6ff00010626010899a802f008400b4181804206620bec021080105ee0108cb082eb008417b417380422a9a0b8c021154905b60108b9a82d700845ce416380422dd20b0c02117f50576391800082af1c94000415380422fe20a8c0211801052e0108cb8820b008465940ff8e3e000203cc7210001018e86390851fe6363489640579842303c45a8af2806f0004034837d004500b60108be08047008400080990032008c08790eb005a2dd400b85b70e6e149c2f5868d10fe21a4a658567067a220c3228b9b1b5a2e62016c001003243ac04c8023021e0f345bd85b70e6e17ac346887f10d2532c1038b811b5a2dfa011c037005a008c00c8f711fb2068c0b08e58806f0084016801901321ccc01b8057015a0ecc19b831b02b1015e914912a806f01a42da81e7021500b61e080190132092c01081a3080e005a011c001004200dc08f80190132179c39980691bf60df40a98401241e274c0f381850766008c0a7845d217600b40a5804e806f0004034837d0032070408f809900d2054c0f38037015a042c7ec8057031a03fa02bc001003200dc05680690132047c0a981e702163f64391824b205206f408282230f8e1ed40a886f7254e16c402780630f4a154c36c8637177d00de01080190382026408f815303ce01a48728dfb0bce1ccc1d9802312de015c0c294ef08ba077403c85f510fa21fc42d87bf02da055c08785490002008401b415780020084034911f006f1c8c01b4153936a2de408786f71069053e01093628133006404c80d88293000403487231cf502b60108dab0f9d02660108001013201a41be80ad16ea0f248e18b72813316a4000802100d21c8c0d180ad079a0df40878017028e1f3c1e081491fe6053c2d885ff1f52377c04c816510b1053e0a38ff10b7e01b61d9818500d90526000875d24523ef4309410f804206641e68b78821700041be8a49245209ea07fd06b02c63962056c0ad22460004034872301db44b40888e58815b000401080690e4616a41be875d0e66100490789d30766008c0768613236207bc05682db01fe415c8c5800902de061489a81c481ff0084000873300d20df420081a30dba0be418c82591d1e018c0048b81238a0712076c02108020ecc4e9920f0b52076c2ff86b501da066c18c8259217503b6010840113a60ecc1b040d3804200046b78a74810f390c0f383b3030a021c310406981a6042c7b48e4d007a00047268069021e1c7c0ce81491de9034e88580ed0002034c07f875d28ba03242f390630216006433c82d12ade11cc94989bf1f9e4d148498c451c99045e0008677047103fe2b780d3819200040108117221615ac29f810b1ed201a42a8810f0e3e1c6c726803d01a607740a9820715962aa4070902101fe04ac3d387ad0f621f0c3c4814f1f9e213411e8172829f0084929941d291201a400c814e82a70084929941d29123da401e853f003201a4070902101fe04ac3d387ad0f621e2444c8fcf029f072c3f58773004a437c1df82112a26424a070c1911f61034e726906301c2042c7b4803d0a7e01a4069902101fe) (q (ReplayFast.packedGroup 6 0x1149148a931fba05047ec406994f602bc55f406183c609249d1405585f622dc45c88bd0ffa2024414832529764d92000c10b0001012e1278000808f0664000404582ba0002019c0790001007e005801e804b0094114821d1b7900966e281291f01007e01985ff0c1a181c012801f03ea07bc022401f810a022400f40458c4606345ed865c804b000401981f503de18340c6813f004a01e42399207008a2f6c0c3830e808b06cc23940358452044473c4027814a009c8a78111228900ce00081bd053a04dc03c81dd0c46012c01a81b3030e16bc4bb8fb10342011449484af0066039405390ec806b000403c80250ade16b40414033800200640a180d9026e063411292550cba4c4c3468247068a2be2017c00100f206ca012c2930001008606c82252496010a00dc16f085a0612008c1370001001e000815d00ea0082000c025038203ec012802b000e000400c81ac800f0044012800d010a006c01780890172031c290803304d211e40f580068067046c0124011806a00cc042808903d600440484035804a00340d780010032083c0234033804a00ae006856e804b01a4000802b033a083c59d802b0b4e01a40308001031e2fc40ce803508b6084c7d8818715fa036c06485fb00960094019827301f2015432a822d0d124c140358f9f112e069a035c45b012e05142f3826d1baa38b471c8d9d036e0b14073923080ab0004015845b0096025c2fd8061042601a40ce820f0bce035c14a805504da50f411d825680ab00ac02585fb00d20184000819d041e3e7c09384af260a069c08f91d70b7e2db2012c02b033a000410580550d4e033c12f8024806b0004034806100560674107820b006a01ac0848a81024a2da400082650cd21a3c5a98527040e151442f8863110e200c6b2864e80d701a4000802b033a083c00c8ae2806b01a40308001005606741078187150234dc11390bd18f900ce03483870056169c0ce8001041607f4071803504361b6c7cf803280c30184034c1db00550186000802b027e06741078b48805700ac0008263001601842a08c6480c30004015826300d20184035862303d90186000801901860182035c001004b063c1b380b1004901a6045800080c33c94023405f832e3ec202ac29f260100ce000818f02fd00ae015856f000203ec0c78177273a4ccc189862e8063526c0ec402b805623fc15c80008057000400c802b14c6011a015c02b000200640188033008e02e406180c5018e2894a33876d01a900ce2b780010032030404280468063000400c81c9008d00ae000801914ae011a007c00f00a9009e0528129043a450c8a5857b2069007e03b8202800f04640ff40018002001c00f8a491c163ef4874401f8002001c2b7815b179e01ac07f9358803b090428c4001800e00040ce815902b600c40678239003a096413380fb05090076003800102b200cc00e802b25f604fc00682d1003e035a000c007004e064484d81591f7a056c08a8bcf00d20324099862d000208f454081e316c5009e003815b179e01aa003c00701f6009c02f861b0c66018495b856e80c3001c07d806a80bf001c030823701f6009c035833300bd018600380fb12d23d0c852405f81a222ba02ec87d00b740cc35c93a2809b308c0928b80800f01343998007004e006402d8a9503562afc05d8ac880b701343998007004e006402d814f00ba017c2c480c880bf01a4399802d026a09c4a6d8f8f0e6a394a02ec02704e9016e00c940b0b1203240038019281616240268733004e2f3c1998061051e4fb406b87b70e6a0172026c027017e013402d80690a320a34013808d017e013402d806904ea2f3c0d7818b001e017c2aa940b157d016e1048d2e809b01ec05f81c10cd206bc0c5809d004e013402d813b053a0a6413581bd051a338c037c00f0089016e013856f00f614fc04e82071f9a016c7b380fd1c9200f40378785241a04aa02dc0270ade01ec05f804d0b56001c0e081af03160064049854d09ba06940648bcf01be017c13e805b001d01ee05f809d040e0704334807b004e15bc7e68147019604ec0f18c3481970a6472480690192155409a40bf813a01ec013814315a6078c69b820702860824034827520bd02760038acf00f6001c013809d188207140a181e3028e37a42b78fa1190200b47e880a70325027603d8007038a001c0138d4d1872078c0a382091f420a64034407b804e052c0bd820900d2146413d823c80bf009c02a405b8306032a02ac51900be06bc0fe80dc800f001c01380550a3208240344055831a002c0ab872b0e52009c046805b013e01544758a210aaa525c14d945080ab063400581570e520234013805b013e28f439581c1066609d402a89bf0b9a1404989854d013a074a02dc18d0016055c395801900b60ccc13a80d100f62a84122828680b7002c02d80f702ea06c4167866080b706340058157017e3c842aa805b01ef002c00c8285050e09740eb40d181ee05d2046c0270add01560c6800b02ae1ca451e801904ea26fc02a888d043101f613a8054800f009c00581c1028601f400c80d91a1e2b240bd8c351a5e0bec1e691c5000d01f6013800b003206340ab872b0e52343c5b1809f00aa012c2718a210b12113c14d81e480ab027c51b82770119013e1048b38809b14640bc8068808330d46dd8d2e804f04fc006819d0032) (ReplayFast.packedGroup 6 0x2b741df8260801b002c19d8fbd003e001c0118bd9001a2f0a011c00b0026007c011868f03b62b92011c01f03ba008c8ef825480470cec7de81dd001a38dc00b400d828e0032009c00b0676001c06c8025003e053c1388275000a0824011912f225a004c0b5402581b2002c19d8009000e009401381e3027a41bc019818702f9009e002802701b1009600280d90012001c01281e3004f06040b58027002d009606c800b000e002408f82090bea21ec8b18025014609545ec80131bb9009600380d9041217d443d9163004a0d0c0b54025800a063406c820906761bdc01194610e721464079868d137e0c3a005c009000e0094008800a804f53440af898e8017001406c8b8302c6078c56a800b12ce01340578b7e8017001406c85b503ce08240058022804b076c0088ad48043079c036401d800a043c5dc40138d621abc030400980120064009820d176200bc0094015800a34746358de9184d004e009801900122b8a009c0190012001c5748013000a4ccc01280471bf600e2009c0050012004c00a819d0bce026400280072666187414881312769005600280d904124e8c43e885b15b63ccc2a44013800a0024003816b0026036410480370a3203ac00b4013800a0024003816b030200440b1819d002e051c03881b900020034148816c801b028c103804a8013001400681810012004405a8160801b0024009800d002a004461490bd008601040148af8802b076c006800900222bd43b5821f273a2bea006c005002600340048067002200140038c1d0dea0a8400281f317be19cc93682890ff6458c39c8d630d1a546c61140138012003e0028011001e208c03f8056801f0014008805700fe0172006c0050012001c0068011184d003600680070012003c00980111836067485e8b0104622fb2009c009000e0044616400f80fe21f4411805b02850036004800700220542005c00500fa1462004c0050012060417d8ec3002d00268e387fd10461fec8b19265000a001c0048d1d000a471c40088610f821fec402814710ae4d940b38c6b00620ecc0e580668013471c40088610ffa208c3fd9163293600cc00392651a0a34dc4678b56800f00ac002c005006602ca002c007000a0034019935901f62124005804f0011002e0038005002200cc9ac80fb109200340058af116a2051c53f400b801e001c008803326b203ec424800b15e203ec53c82fb028e078c62e83c30469003e003803326b203ec42482788013001c0028011006603ec00680090316044c7f48ff30222377a005c019000e00cc005935910922b62005c0fb000f0014003800b2a2d001e002800d008a003c28c8007000a003400785190b5a004410b8019031600cc0df81d10a9602ac23b81a5145a014c137814d042205d4016827f140205e40318148801f0014008800d031600cc00781b30a96155423681f9034a092c140826f01be05d411c80ef00dd003e0038005002200340c58033179e003a004c8490a310016008817d0042179c0028009037a0a749378013008a00542db85b50182024446a80e48027001401085e70b5a06f4937800902fa00cc00980150b6603840604015808a0122009c021000a0064004801f03ba005c0e28ac1185a31c45e191d106061bec30189e710461ffc1268123101e1fb41c640098042179c002801f040a09c413a80fb01020022002c027000a0114010817d003a15542a8803b002635ec0008a4900e60a0c0288243044605942d990868027001400e803b0aaa009c00c80450042179c0be80a90582068c0098049224e41bc7b98e5d002e2a3c5608015037600f47d6809502d200fa00ec027000a01140be80350152012401085e7002a0072024c23f226100d60028097004e00842f3817d03c6005c01a85ad003a02dc2d98102806b02a40228021035201240f180348093009c11180210bce011c002801d0b6616b405b80a9003201140e782a3208a01242a68d7b0222085473240498b5a155c078812f063900d60f88188803b00cc0608091020e065400e4027800a00842f3881e800b009c01085e7245201140be80070aaa00b405480490ede03340ea8e43006600d402f82010682001201ac1a7246a24a40bc40278b5a01140108035044602a40038555005a0004524815b0b66069c0138341017a0012016c02d004a094a01ac045004205f40cf80490bd244c401a9124809303b4891402d833e36bc0a08d7a801307ec10480088043008409f8224804304fc01080171a6230a48ad801901b2010c016806900aa1ce434681c31a5d00b66988c29002e07148cd805515790086010813f008605f400c814301b20114009802d023e041c3b780a7224244c410a9124805b364c936816f0ff6458c05040138aa2152c01d9127002644c4053855f00023f72009c4ff27da0f2c0094021827e012400c802d00420362024c13f05fe04fc0248021a4aa010c0be804502861bd4035809b00ea075401040758dea14ac05389d1226244ac39d82290d8622e2010c143063e0114021817d018200040b78021025a1584a698811102a202445e87390e7613e434781bb02aa529c549815f0d623f72035c15302e247144b680c107ce201a024c5b124aa0124082815311be051c0b84049808649542d8831f02fa14fc0a186f501361cec45b88bd0ffa20a417283010822012407383c711be))) (q (ReplayFast.packedGroup 4 0x1c6138d1d028e047c69380a3001d002e00281251a3a309c0c080e9002a47441e0800a801f00144048825030216a415081f302fa10447ee81dd1f3e0d045a6400d800a00240008125000e000c6138d1d05f6060442b896d18d60f04150800b800a03a40f181e9000a021c0104003800a002c0008009024a06040908123001a003c0af816503be078400b82fb00aa377437b936523a6238c110869509f220244228825081e1ac4359808f0466004c03285590886000c3644017800a076c5794013800a076c5a1400f800a002400081250302002c0068e37082220944048013003e0674148800f16923d7467e4013800a04940c0804d244e0712007c005033a0024000812505222d243028250801b001409c80e8801700140008009024a060400381f3079a0a8400281250302003c074400180020024003800d002203641e0811f015a0074009800b17860f3400b400b81b2149c005816b0b6e082484c400b81b2078c00581e9037a49bc010401387662e0c0b181e300360e9c14b8ad4801b00040038011054202b2005c1e3038e37a40f480f3171d000600980070002076c57440018016008c0a38013001a0cec0038009023e01642df81b9000203cc0be8fa302ca375a011c013001a002c004811f0b52008c0e28bbf015e2b72011c33b0146) (q (ReplayFast.packedGroup 2 0x68c004801114e2151c1174009841a000a002c0030002034a001c00102e6001400480030b5e006400081a3000e002c1df809f23d62b4c07a82c1052e066c46c810080170004540400980020aa2001cab70003006400880050002002409280070006003440488250016067400782910369003e0028009024a) (ReplayFast.packedGroup 0 0x1140008007000600141068a84800b001400180010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38168 : (runProg 6 (evenMask 217) (s38168,get4 s38168 0) p38168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h99 h100 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,Z7326,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4535 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1601,Z5442,Z1601,Z1601⟩,⟨Z2488,(R Z6784 u68 68),Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,Z7474,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1770,Z5580,Z1770,Z1770⟩,⟨(R u117 Z2761 117),(R Z6883 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4030 u76 76),(R Z7743 u28 28),(R u1 Z395 1)⟩,⟨(R u57 Z1245 57),(R Z5221 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2013 71),(R (R Z5718 u38 38) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z7011,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4335 u107 107),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1433,Z5322,Z1433,Z1433⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6602 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,(R Z7156 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3614,(R Z7357 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4598 u50 50) u107 107),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1640,(R Z5467 u50 50),Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z3859,(R Z7568 u28 28),Z296⟩,⟨Z1103,(R Z4825 u76 76),Z1103,Z1103⟩,⟨Z1831,(R Z5617 u107 107),Z1831,Z1831⟩,⟨(R u117 Z2865 117),Z6900,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z443,(R (R Z4210 u22 22) u38 38),Z7773,Z443⟩,⟨Z1296,(R Z5246 u22 22),Z1296,Z1296⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5768 u50 50),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u108 Z3116 108),Z7045,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4379 u38 38),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1487,(R (R Z5354 u100 100) u107 107),Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R (R Z6724 u68 68) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z7192 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7406,(R u1 Z39 1)⟩,⟨Z909,Z4648,Z909,Z909⟩,⟨Z1659,Z5502,Z1659,Z1659⟩,⟨Z2620,(R Z6836 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),(R Z3907 u22 22),(R Z7615 u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z4875 u76 76) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1909 117),(R (R (R Z5654 u38 38) u100 100) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2941 57),(R Z6936 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z497,(R Z4248 u22 22),Z7815,Z497⟩,⟨Z1358,(R (R Z5267 u22 22) u38 38),Z1358,Z1358⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5822,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3246,Z7080,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z720 7),(R Z4435 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z5385 u107 107),Z1553,Z1553⟩,⟨Z2415,(R Z6743 u68 68),Z2415,Z2415⟩,⟨Z3437,(R Z7231 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R Z7447 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R Z4691 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1734 u38 38),(R Z5535 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2662 u99 99),(R Z6857 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3990 u76 76),(R Z7694 u28 28),(R u7 Z339 7)⟩,⟨Z1182,(R Z5201 u22 22),Z1182,Z1182⟩,⟨(R Z1975 u118 118),(R (R Z5679 u100 100) u107 107),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6973,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,Z4283,Z548,Z548⟩,⟨Z1384,(R Z5291 u22 22),Z1384,Z1384⟩,⟨Z2208,(R Z5978 u68 68),Z2208,Z2208⟩,⟨(R u126 Z3306 126),Z7126,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z775,(R Z4486 u100 100),Z775,Z775⟩,⟨Z1581,(R Z5422 u107 107),Z1581,Z1581⟩,⟨Z2451,(R Z6761 u68 68),Z2451,Z2451⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7336 u99 99),(R u1 Z11 1)⟩,⟨(R u1 Z827 1),(R Z4555 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1605,(R (R Z5448 u50 50) u100 100),Z1605,Z1605⟩,⟨Z2495,(R Z6788 u68 68),Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R Z4793 u50 50) u76 76),Z1023,Z1023⟩,⟨Z1782,(R (R Z5592 u50 50) u100 100),Z1782,Z1782⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6887,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4044 u76 76),(R (R Z7748 u28 28) u99 99),(R u1 Z402 1)⟩,⟨(R u57 Z1254 57),(R Z5227 u22 22),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,(R (R Z5726 u38 38) u50 50),Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z7021 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,Z4343,Z644,Z644⟩,⟨Z1447,Z5332,Z1447,Z1447⟩,⟨Z2330,(R Z6642 u99 99),Z2330,Z2330⟩,⟨Z3355,Z7165,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7365,(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R Z4603 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1644,(R Z5474 u107 107),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6815 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R Z7589 u28 28),(R u7 Z306 7)⟩,⟨Z1110,(R Z4833 u76 76),Z1110,Z1110⟩,⟨(R Z1842 u44 44),Z5625,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6908,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4216 u22 22),Z7785,(R Z461 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5251 u22 22) u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z5788,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),Z7051,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z700 78),Z4390,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1498 u125 125),(R Z5362 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6729 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3413,Z7197,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7418,(R u1 Z43 1)⟩,⟨Z928,Z4655,Z928,Z928⟩,⟨(R u1 Z1672 1),Z5511,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z327 71),Z3923,Z7626,(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z4883 u50 50) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,(R (R Z5661 u38 38) u100 100),Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6943,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z509,Z4258,(R Z7826 u99 99),Z509⟩,⟨(R Z1365 u28 28),(R (R Z5271 u22 22) u50 50),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5831,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3256,Z7090,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z733 71),(R Z4447 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1557,Z5392,Z1557,Z1557⟩,⟨Z2426,(R Z6748 u68 68),Z2426,Z2426⟩,⟨Z3446,(R Z7248 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R Z7452 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z4704,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1746,(R Z5541 u38 38),Z1746,Z1746⟩,⟨Z2666,(R Z6862 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4002 u76 76) u100 100),Z7709,(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R Z5207 u22 22),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1984 7),(R Z5686 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4306,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1389,(R (R Z5298 u22 22) u50 50),Z1389,Z1389⟩,⟨(R Z2213 u44 44),(R Z6010 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4492 u50 50) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1585,Z5426,Z1585,Z1585⟩,⟨Z2463,(R Z6767 u68 68),Z2463,Z2463⟩,⟨Z3517,(R Z7273 u99 99),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z7341,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4570,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5455 u38 38) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R Z6795 u68 68),Z2500,Z2500⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3830,(R (R Z7524 u28 28) u99 99),(R (R Z270 u22 22) u38 38)⟩,⟨(R u117 Z1053 117),(R Z4805 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1791,(R Z5600 u38 38),Z1791,Z1791⟩,⟨(R u56 Z2831 56),(R Z6891 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4195 u22 22),(R (R Z7753 u28 28) u99 99),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5234 u22 22),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u56 Z2049 56),(R Z5736 u38 38),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7026,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4362,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5340 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2339,(R Z6715 u68 68),Z2339,Z2339⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7377 u99 99),(R u65 Z31 65)⟩,⟨Z899,Z4623,Z899,Z899⟩,⟨Z1651,(R Z5482 u50 50),Z1651,Z1651⟩,⟨Z2602,(R (R Z6822 u68 68) u99 99),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z4843 u50 50) u76 76) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1893 u38 38),(R Z5632 u50 50),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 Z2885 56),Z6912,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z476,(R Z4226 u22 22),Z7794,Z476⟩,⟨Z1328,(R (R Z5257 u22 22) u100 100),Z1328,Z1328⟩,⟨(R u57 Z2100 57),(R Z5801 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7068,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z704 78),Z4414,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u126 Z1535 126),(R (R Z5367 u38 38) u50 50),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R Z6734 u68 68),Z2401,Z2401⟩,⟨Z3422,(R Z7208 u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R Z7434 u28 28),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z4671,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),Z5516,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R Z6846 u28 28) u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z331 71),Z3947,(R Z7647 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z4892 u50 50) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,(R (R Z5666 u50 50) u100 100),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z6961 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,Z4263,Z7848,Z519⟩,⟨Z1372,(R (R Z5278 u22 22) u107 107),Z1372,Z1372⟩,⟨(R u108 Z2173 108),(R Z5842 u50 50),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3260 u125 125),Z7102,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4462,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,(R Z5403 u50 50),Z1564,Z1564⟩,⟨Z2431,(R Z6752 u68 68),Z2431,Z2431⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z163,Z3739,(R Z7461 u99 99),Z163⟩,⟨(R u84 Z1003 84),(R (R Z4769 u22 22) u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1758,(R Z5558 u107 107),Z1758,Z1758⟩,⟨(R u56 Z2683 56),(R (R Z6867 u68 68) u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4014 u76 76) u107 107),Z7724,(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R (R Z5211 u22 22) u38 38),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),(R (R Z5693 u50 50) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R (R Z6994 u28 28) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,Z4311,Z615,Z615⟩,⟨Z1393,(R Z5312 u22 22),Z1393,Z1393⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z6142 u99 99),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3324,Z7140,Z3324,Z3324⟩⟩,⟨⟨Z794,(R Z4510 u100 100),Z794,Z794⟩,⟨Z1590,(R Z5432 u38 38),Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6773 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3524,Z7284,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R Z7353 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4590 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1634,(R Z5462 u38 38),Z1634,Z1634⟩,⟨(R u57 Z2522 57),(R Z6803 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u78 Z290 78),Z3840,Z7541,(R u78 Z290 78)⟩,⟨(R u117 Z1062 117),(R Z4813 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1824,Z5609,Z1824,Z1824⟩,⟨(R Z2851 u53 53),Z6895,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4203 u22 22),(R Z7761 u28 28),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5238 u22 22) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5745 u38 38),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3104,Z7039,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z687 78),Z4371,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1476,(R Z5346 u50 50),Z1476,Z1476⟩,⟨(R Z2346 u125 125),(R Z6719 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,Z7185,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7386,Z35⟩,⟨(R u84 Z904 84),Z4642,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1655,(R Z5494 u50 50),Z1655,Z1655⟩,⟨(R Z2611 u118 118),(R (R Z6829 u28 28) u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z3883,Z7607,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z4857 u38 38) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1900 117),(R Z5642 u50 50),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6923,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z486,(R (R Z4232 u22 22) u50 50),Z7803,Z486⟩,⟨Z1340,(R (R Z5261 u22 22) u38 38),Z1340,Z1340⟩,⟨(R u121 Z2126 121),(R Z5809 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7074,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4422 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5381,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2408,(R Z6739 u68 68),Z2408,Z2408⟩,⟨Z3428,Z7219,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7441,(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R Z4685 u50 50),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1706 u99 99),(R Z5527 u100 100),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2652,(R Z6851 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3982 u22 22) u76 76),(R Z7689 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5197 u22 22) u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,(R (R Z5673 u100 100) u107 107),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6968,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4275,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1377,(R Z5285 u22 22),Z1377,Z1377⟩,⟨Z2200,(R Z5862 u50 50),Z2200,Z2200⟩,⟨(R u126 Z3293 126),(R Z7118 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4474 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1577,Z5411,Z1577,Z1577⟩,⟨Z2443,(R Z6756 u68 68),Z2443,Z2443⟩,⟨Z3491,Z7260,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3757,(R Z7468 u99 99),Z194⟩,⟨(R u84 Z1011 84),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1762 u100 100),Z5571,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2707 84),(R Z6875 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4022 u76 76),(R Z7738 u28 28),(R Z386 u68 68)⟩,⟨Z1235,(R Z5215 u22 22),Z1235,Z1235⟩,⟨(R u7 Z1997 7),(R Z5701 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6999 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z4320,Z625,Z625⟩,⟨(R u84 Z1425 84),Z5317,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3328,Z7149,Z3328,Z3328⟩⟩,⟨⟨Z804,(R Z4527 u38 38),Z804,Z804⟩,⟨Z1595,Z5436,Z1595,Z1595⟩,⟨Z2482,(R Z6779 u68 68),Z2482,Z2482⟩,⟨Z3550,(R Z7300 u99 99),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z7332,(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R Z4546 u38 38),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1602,(R (R Z5443 u38 38) u100 100),Z1602,Z1602⟩,⟨Z2489,(R Z6785 u68 68),Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z7480,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R (R Z4782 u22 22) u76 76),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1771,Z5586,Z1771,Z1771⟩,⟨(R u117 Z2764 117),Z6884,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4031 u76 76),(R Z7745 u28 28),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z5222 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),(R (R Z5723 u38 38) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z7016 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4338,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1435 84),Z5326,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6618,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7359 u28 28),(R u65 Z24 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4599 u50 50) u107 107),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1641,Z5468,Z1641,Z1641⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6810 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R Z7578 u28 28),(R u7 Z302 7)⟩,⟨Z1105,(R Z4830 u76 76),Z1105,Z1105⟩,⟨Z1834,(R (R Z5619 u50 50) u107 107),Z1834,Z1834⟩,⟨(R u117 Z2866 117),Z6902,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z454,(R (R Z4211 u22 22) u38 38),(R Z7777 u99 99),Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5248 u22 22) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5777 u50 50),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u108 Z3117 108),(R Z7046 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u78 Z693 78),Z4383,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1495 u125 125),(R Z5355 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6725 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3388,Z7193,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R Z7413 u28 28),(R u1 Z40 1)⟩,⟨Z910,(R Z4650 u50 50),Z910,Z910⟩,⟨(R u1 Z1663 1),Z5508,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6837 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z3911,(R Z7616 u99 99),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z4876 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1911 117),(R (R Z5655 u38 38) u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2945 57),(R Z6939 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R Z4251 u22 22),(R Z7821 u99 99),Z499⟩,⟨Z1361,(R (R Z5268 u22 22) u107 107),Z1361,Z1361⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5823 u50 50),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3247,Z7084,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z722 7),(R Z4436 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,(R Z5389 u107 107),Z1554,Z1554⟩,⟨Z2418,(R Z6745 u68 68),Z2418,Z2418⟩,⟨Z3441,Z7240,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R Z7448 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z4692 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5536 u38 38) u50 50),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2663 u99 99),(R Z6858 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3994 u76 76),(R Z7698 u99 99),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),(R (R Z5202 u22 22) u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z1976 u118 118),(R Z5680 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6975 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z551,(R Z4291 u50 50),Z551,Z551⟩,⟨Z1385,(R (R Z5292 u22 22) u50 50),Z1385,Z1385⟩,⟨Z2209,(R Z5986 u68 68),Z2209,Z2209⟩,⟨(R Z3315 u120 120),(R Z7128 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z777,(R (R Z4489 u50 50) u100 100),Z777,Z777⟩,⟨Z1582,Z5423,Z1582,Z1582⟩,⟨(R Z2452 u107 107),(R Z6762 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3503,Z7269,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7337,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4559,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R Z5449 u100 100),Z1606,Z1606⟩,⟨(R u108 Z2497 108),(R Z6790 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z247,Z3822,(R Z7494 u99 99),Z247⟩,⟨(R Z1044 u22 22),(R Z4799 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1787,(R Z5593 u100 100),Z1787,Z1787⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6888,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4046 u76 76),(R (R Z7749 u28 28) u99 99),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5228 u22 22),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u56 Z2036 56),(R Z5730 u38 38),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3069 u107 107),Z7022,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z651,(R Z4347 u50 50),Z651,Z651⟩,⟨Z1461,(R Z5334 u50 50),Z1461,Z1461⟩,⟨Z2332,(R Z6646 u99 99),Z2332,Z2332⟩,⟨Z3357,Z7166,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7368,(R u65 Z28 65)⟩,⟨(R u84 Z894 84),(R Z4614 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1646,(R (R Z5475 u50 50) u107 107),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6816 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3864,(R (R Z7590 u28 28) u99 99),(R u7 Z308 7)⟩,⟨Z1116,(R Z4837 u76 76),Z1116,Z1116⟩,⟨(R Z1843 u44 44),(R Z5626 u50 50),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6909,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4218 u22 22) u107 107),Z7788,(R Z462 u14 14)⟩,⟨Z1316,(R (R (R Z5252 u22 22) u50 50) u100 100),Z1316,Z1316⟩,⟨(R u57 Z2095 57),(R (R Z5790 u50 50) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),(R Z7061 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z701 78),Z4391,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1499 u125 125),(R (R Z5364 u38 38) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2391 126),(R Z6731 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,Z7199,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7420,(R u1 Z44 1)⟩,⟨Z932,Z4666,Z932,Z932⟩,⟨(R u1 Z1674 1),(R Z5512 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R (R Z6842 u28 28) u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R Z3927 u100 100),(R Z7644 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z4884 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1952,(R (R Z5662 u38 38) u100 100),Z1952,Z1952⟩,⟨(R u121 Z2949 121),Z6947,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z514,Z4259,(R Z7830 u99 99),Z514⟩,⟨Z1368,(R Z5275 u22 22),Z1368,Z1368⟩,⟨(R u108 Z2164 108),Z5837,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3257,Z7096,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z736 71),(R Z4448 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z5396,Z1558,Z1558⟩,⟨Z2427,(R Z6749 u68 68),Z2427,Z2427⟩,⟨Z3449,(R Z7249 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z156,Z3722,Z7456,Z156⟩,⟨(R u84 Z998 84),Z4707,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1755,Z5550,Z1755,Z1755⟩,⟨(R u56 Z2671 56),(R (R Z6863 u68 68) u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4006 u38 38) u76 76),(R Z7713 u99 99),(R u7 Z344 7)⟩,⟨Z1210,(R Z5208 u22 22),Z1210,Z1210⟩,⟨(R u7 Z1986 7),(R (R Z5687 u50 50) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z6981,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4307,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1390,(R (R Z5301 u22 22) u50 50),Z1390,Z1390⟩,⟨(R u108 Z2280 108),(R Z6018 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3320,(R Z7134 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z782 u14 14),(R Z4494 u100 100),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1586,Z5429,Z1586,Z1586⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6769 u28 28) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7275 u99 99),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,Z7342,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4571,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5456 u38 38),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2504,(R (R Z6796 u28 28) u68 68),Z2504,Z2504⟩⟩,⟨⟨(R u78 Z287 78),Z3833,(R Z7526 u28 28),(R u78 Z287 78)⟩,⟨Z1054,(R Z4806 u76 76),Z1054,Z1054⟩,⟨Z1819,(R (R Z5602 u38 38) u50 50),Z1819,Z1819⟩,⟨(R u56 Z2832 56),Z6892,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4196 u22 22),(R Z7754 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5235 u22 22) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u38 38),(R Z5737 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7035,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4364,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5341 u38 38),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R Z6716 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7180,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7378 u99 99),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z4627 u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1652,Z5487,Z1652,Z1652⟩,⟨(R Z2607 u118 118),(R Z6824 u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z315 7),Z3880,(R Z7595 u28 28),(R u7 Z315 7)⟩,⟨(R Z1127 u118 118),(R (R Z4851 u38 38) u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5637,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 Z2888 56),Z6916,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4227 u22 22),(R Z7798 u99 99),(R u78 Z483 78)⟩,⟨Z1336,(R (R Z5258 u22 22) u38 38),Z1336,Z1336⟩,⟨(R u121 Z2115 121),(R (R Z5802 u50 50) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z7069,Z3211,Z3211⟩⟩,⟨⟨Z705,Z4415,Z705,Z705⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5371 u38 38),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2402,(R Z6735 u68 68),Z2402,Z2402⟩,⟨Z3424,Z7210,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,Z7436,(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z4674 u50 50),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,(R (R Z6847 u28 28) u68 68),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z332 71),Z3955,(R Z7649 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z4893 u50 50) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1959,(R Z5667 u100 100),Z1959,Z1959⟩,⟨(R u121 Z2955 121),Z6962,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z531,(R Z4266 u100 100),Z531,Z531⟩,⟨Z1373,(R (R (R Z5279 u22 22) u50 50) u107 107),Z1373,Z1373⟩,⟨(R u108 Z2175 108),Z5845,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3261 u125 125),Z7105,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4468,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,(R Z5406 u50 50),Z1566,Z1566⟩,⟨Z2435,(R Z6753 u68 68),Z2435,Z2435⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3741,Z7463,(R Z164 u20 20)⟩,⟨(R u84 Z1005 84),(R (R Z4770 u22 22) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1759 u100 100),(R Z5560 u50 50),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2694,(R (R Z6868 u68 68) u99 99),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4015 u76 76) u107 107),(R Z7733 u28 28),(R u71 Z368 71)⟩,⟨Z1222,(R Z5212 u22 22),Z1222,Z1222⟩,⟨(R u7 Z1993 7),(R (R Z5696 u50 50) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z6995 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4315,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1421,Z5313,Z1421,Z1421⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6202,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4518 u38 38) u107 107),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1591,Z5433,Z1591,Z1591⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6774 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3545,Z7285,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R Z7354 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4591 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1635,(R Z5463 u38 38),Z1635,Z1635⟩,⟨(R u121 Z2535 121),(R Z6804 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z291 78),Z3841,(R Z7547 u99 99),(R u78 Z291 78)⟩,⟨(R u117 Z1064 117),(R (R Z4815 u38 38) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1825,(R Z5611 u50 50),Z1825,Z1825⟩,⟨(R u117 Z2862 117),Z6896,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4205 u22 22) u100 100),(R Z7767 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5239 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u100 100),(R Z5752 u38 38),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u108 Z3105 108),Z7040,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u78 Z689 78),Z4372,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1481,Z5347,Z1481,Z1481⟩,⟨(R Z2347 u125 125),(R Z6720 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7188,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7390,(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z4643,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1656,(R Z5497 u50 50),Z1656,Z1656⟩,⟨(R Z2612 u118 118),(R Z6831 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z3885,Z7609,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z4868 u76 76) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,Z5645,Z1902,Z1902⟩,⟨(R u56 Z2897 56),Z6926,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4235 u22 22),Z7806,(R Z490 u76 76)⟩,⟨Z1341,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R Z5810 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7075 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4423 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),(R Z5382 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2411,(R Z6740 u68 68),Z2411,Z2411⟩,⟨Z3430,(R Z7220 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3708,(R Z7444 u28 28),(R Z87 u68 68)⟩,⟨(R u84 Z945 84),(R Z4686 u50 50),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1712,(R Z5531 u100 100),Z1712,Z1712⟩,⟨Z2657,(R Z6853 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3983 u22 22) u76 76),(R (R Z7690 u28 28) u99 99),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5198 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u118 118),(R (R (R Z5674 u50 50) u100 100) u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),Z6969,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4278 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1378,(R (R Z5286 u22 22) u50 50),Z1378,Z1378⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,⟨(R u126 Z3294 126),(R Z7121 u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4478 u100 100) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1578,(R Z5419 u100 100),Z1578,Z1578⟩,⟨(R Z2448 u107 107),(R (R Z6757 u68 68) u99 99),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3758,(R Z7469 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1014 84),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1764 u100 100),(R Z5575 u50 50),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6876 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z387,(R Z4023 u76 76),(R Z7739 u28 28),Z387⟩,⟨(R u57 Z1239 57),(R (R Z5216 u22 22) u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1998,(R Z5710 u38 38),Z1998,Z1998⟩,⟨(R u57 Z3033 57),(R Z7002 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4322 u100 100),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1427,(R Z5318 u107 107),Z1427,Z1427⟩,⟨Z2310,(R Z6422 u99 99),Z2310,Z2310⟩,⟨Z3333,(R Z7152 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4530 u38 38) u50 50),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1597,(R Z5437 u50 50),Z1597,Z1597⟩,⟨(R u108 Z2485 108),(R Z6780 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,Z7301,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z7333 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4547 u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1603,(R (R Z5445 u100 100) u107 107),Z1603,Z1603⟩,⟨(R u108 Z2491 108),(R (R Z6786 u68 68) u99 99),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3764,Z7481,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R Z4783 u22 22) u76 76),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1773,(R (R Z5587 u38 38) u100 100),Z1773,Z1773⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6885,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4042 u76 76),(R Z7746 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z5223 u22 22) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2019 71),(R (R Z5724 u38 38) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),(R Z7019 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4339,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1438 84),Z5327,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2321 u61 61),Z6622,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7360 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z4600 u50 50) u107 107),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1642,Z5471,Z1642,Z1642⟩,⟨(R u121 Z2547 121),(R (R Z6811 u68 68) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R Z7581 u99 99),(R u7 Z304 7)⟩,⟨Z1107,(R Z4831 u76 76),Z1107,Z1107⟩,⟨Z1837,(R Z5623 u107 107),Z1837,Z1837⟩,⟨Z2869,Z6905,Z2869,Z2869⟩⟩,⟨⟨Z456,(R (R Z4212 u22 22) u38 38),(R Z7779 u99 99),Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5249 u22 22) u100 100) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R Z5778 u50 50),Z2083,Z2083⟩,⟨Z3119,Z7048,Z3119,Z3119⟩⟩,⟨⟨(R u78 Z695 78),(R Z4386 u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1496 u125 125),(R (R Z5357 u50 50) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2386 126),(R Z6726 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7194,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,Z7415,(R u1 Z41 1)⟩,⟨Z915,(R Z4651 u50 50),Z915,Z915⟩,⟨(R u1 Z1666 1),(R Z5509 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R (R Z6839 u28 28) u68 68),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z325 71),Z3915,Z7624,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z4877 u50 50) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1914 117),(R (R Z5656 u38 38) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2946 57),Z6940,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z500,Z4254,(R Z7824 u99 99),Z500⟩,⟨(R Z1363 u28 28),(R Z5269 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5826 u50 50),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3254,(R Z7085 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),Z4443,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,Z5390,Z1555,Z1555⟩,⟨Z2420,(R Z6746 u68 68),Z2420,Z2420⟩,⟨Z3443,(R Z7241 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,(R Z7450 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4702,Z958,Z958⟩,⟨Z1743,(R Z5537 u38 38),Z1743,Z1743⟩,⟨(R Z2664 u99 99),(R Z6860 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3995 u76 76),(R Z7705 u99 99),(R u7 Z341 7)⟩,⟨(R u56 Z1202 56),(R Z5203 u22 22),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1977,(R (R Z5681 u50 50) u100 100),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6976,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,Z4294,Z557,Z557⟩,⟨Z1386,(R Z5296 u22 22),Z1386,Z1386⟩,⟨(R Z2210 u44 44),(R (R Z5990 u28 28) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,(R Z7129 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z778,(R (R Z4490 u50 50) u100 100),Z778,Z778⟩,⟨Z1583,Z5424,Z1583,Z1583⟩,⟨(R Z2453 u107 107),(R Z6763 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3505,Z7270,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7338,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4562,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,(R Z5453 u100 100),Z1614,Z1614⟩,⟨(R u108 Z2498 108),(R Z6791 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3823,Z7506,(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4800 u76 76),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1788,(R Z5597 u100 100),Z1788,Z1788⟩,⟨Z2825,Z6889,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),(R Z4191 u22 22),(R (R Z7751 u28 28) u99 99),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R Z5229 u22 22) u50 50),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u56 Z2047 56),(R Z5731 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3071,Z7024,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z679 78),Z4350,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5335,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,(R Z6713 u68 68),Z2334,Z2334⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7372,(R u65 Z29 65)⟩,⟨Z895,(R Z4618 u107 107),Z895,Z895⟩,⟨Z1649,(R Z5480 u107 107),Z1649,Z1649⟩,⟨Z2589,(R (R Z6819 u28 28) u68 68),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z309 7),Z3866,(R Z7591 u28 28),(R u7 Z309 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z4838 u38 38) u76 76) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1844 u44 44),Z5627,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6910 u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4223 u22 22),Z7789,(R u78 Z472 78)⟩,⟨Z1317,(R (R Z5253 u22 22) u100 100),Z1317,Z1317⟩,⟨(R u57 Z2097 57),(R Z5795 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),Z7062,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4399 u50 50),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 Z1530 126),(R Z5365 u38 38),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6732 u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3417,Z7200,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R Z7424 u28 28),(R u1 Z45 1)⟩,⟨Z935,Z4667,Z935,Z935⟩,⟨(R u1 Z1675 1),Z5514,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2633,(R (R Z6843 u28 28) u68 68),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z329 71),(R Z3931 u38 38),(R (R Z7645 u28 28) u99 99),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z4888 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,(R (R Z5663 u100 100) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2951 121),(R Z6949 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z515,Z4260,Z7835,Z515⟩,⟨Z1369,(R Z5276 u22 22),Z1369,Z1369⟩,⟨(R u108 Z2166 108),(R Z5838 u50 50),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3258 u125 125),(R Z7097 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4450,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1560,(R Z5397 u50 50),Z1560,Z1560⟩,⟨Z2429,(R Z6750 u68 68),Z2429,Z2429⟩,⟨Z3469,(R (R Z7250 u28 28) u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7458,Z159⟩,⟨(R u84 Z1000 84),Z4731,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1756,(R (R Z5553 u50 50) u107 107),Z1756,Z1756⟩,⟨(R u56 Z2672 56),(R (R Z6864 u68 68) u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4007 u38 38) u76 76),(R Z7715 u99 99),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R Z5209 u22 22),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1987 7),(R Z5688 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z6982 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4308,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1391,(R (R Z5302 u22 22) u50 50),Z1391,Z1391⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6022 u68 68),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3321,(R Z7135 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z783,(R Z4495 u100 100),Z783,Z783⟩,⟨Z1588,Z5430,Z1588,Z1588⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6771 u68 68),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3521,(R Z7276 u99 99),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R Z7346 u99 99),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4583,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5457 u38 38),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z6799 u68 68) u99 99),Z2507,Z2507⟩⟩,⟨⟨(R u78 Z288 78),Z3835,(R Z7528 u28 28),(R u78 Z288 78)⟩,⟨(R u117 Z1056 117),(R (R Z4807 u50 50) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1821,(R Z5606 u38 38),Z1821,Z1821⟩,⟨(R u56 Z2834 56),Z6893,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4199 u22 22),(R Z7757 u28 28),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5236 u22 22) u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R (R Z5741 u38 38) u50 50),Z2058,Z2058⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7036,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4368,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1473 u61 61),(R Z5343 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2344 u125 125),(R Z6717 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,(R Z7181 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7381 u99 99),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R Z4628 u50 50),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1653,(R Z5488 u50 50),Z1653,Z1653⟩,⟨(R Z2608 u118 118),(R Z6826 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R Z7596 u28 28),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),(R (R Z4852 u38 38) u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5638 u50 50),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6920,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4228 u22 22),(R Z7800 u99 99),(R u78 Z484 78)⟩,⟨Z1337,(R (R (R Z5259 u22 22) u38 38) u107 107),Z1337,Z1337⟩,⟨(R u121 Z2117 121),(R (R Z5805 u50 50) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7071,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),Z4416,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),(R Z5372 u38 38),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2404,(R Z6737 u68 68),Z2404,Z2404⟩,⟨Z3425,Z7212,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R Z7437 u99 99),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R Z4675 u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1703 65),(R (R Z5523 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z6848 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z333 71),Z3967,(R Z7650 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5193 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,(R Z5671 u100 100),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z6964 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4267 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1375,(R (R Z5280 u22 22) u107 107),Z1375,Z1375⟩,⟨(R u108 Z2177 108),(R Z5855 u50 50),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3263 u125 125),(R Z7111 u99 99),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4470 u38 38) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1571,(R Z5407 u50 50),Z1571,Z1571⟩,⟨Z2437,(R (R Z6754 u28 28) u68 68),Z2437,Z2437⟩,⟨Z3488,(R Z7256 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3754,Z7465,(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z4771 u22 22) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1760 u100 100),Z5565,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u84 Z2696 84),(R Z6869 u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4018 u76 76),(R (R Z7734 u28 28) u99 99),(R u71 Z369 71)⟩,⟨(R u84 Z1225 84),(R (R Z5213 u22 22) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),(R (R Z5697 u50 50) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z6996 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4316,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1422 84),Z5314,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z6206 u99 99),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3326,(R Z7145 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z799 78),(R Z4523 u38 38),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1592,(R Z5434 u107 107),Z1592,Z1592⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6776 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z7290,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R (R Z7355 u28 28) u99 99),(R u65 Z21 65)⟩,⟨Z859,(R Z4594 u107 107),Z859,Z859⟩,⟨Z1637,(R Z5464 u107 107),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6806 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z292,Z3854,(R Z7549 u99 99),Z292⟩,⟨(R u117 Z1067 117),(R (R Z4817 u76 76) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨(R u117 Z2863 117),Z6898,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z436,(R (R Z4206 u22 22) u100 100),(R Z7768 u28 28),Z436⟩,⟨Z1282,(R (R Z5241 u22 22) u50 50),Z1282,Z1282⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5760 u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u108 Z3107 108),Z7042,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4374 u100 100),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1484,Z5351,Z1484,Z1484⟩,⟨(R u126 Z2377 126),(R (R Z6721 u28 28) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7401 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z4644,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1657,(R Z5498 u50 50),Z1657,Z1657⟩,⟨Z2613,(R (R Z6832 u68 68) u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3886,(R Z7612 u99 99),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z4869 u76 76) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1903 117),Z5646,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2939 57),Z6929,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4246 u22 22),Z7809,Z493⟩,⟨Z1353,(R (R Z5263 u22 22) u38 38),Z1353,Z1353⟩,⟨(R Z2131 u107 107),(R Z5816 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7077,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4427 u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5383 u107 107),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2412,(R (R Z6741 u68 68) u99 99),Z2412,Z2412⟩,⟨Z3433,Z7222,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7445 u28 28),Z88⟩,⟨(R u84 Z947 84),(R Z4687 u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1714,(R (R Z5533 u38 38) u107 107),Z1714,Z1714⟩,⟨(R Z2660 u99 99),(R Z6854 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3984 u22 22) u76 76),(R Z7691 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5199 u22 22) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1973 u118 118),(R (R Z5675 u100 100) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),Z6970,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4279 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R Z5287 u22 22),Z1379,Z1379⟩,⟨Z2206,(R Z5958 u68 68),Z2206,Z2206⟩,⟨(R u126 Z3302 126),Z7122,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z758,(R (R Z4480 u100 100) u107 107),Z758,Z758⟩,⟨Z1579,(R Z5420 u38 38),Z1579,Z1579⟩,⟨(R Z2449 u107 107),(R Z6758 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3498,Z7263,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3759,(R Z7471 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z4776 u22 22) u76 76),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1767,(R Z5576 u50 50),Z1767,Z1767⟩,⟨(R u117 Z2757 117),(R Z6877 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4026 u50 50) u76 76),(R (R Z7741 u28 28) u99 99),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5217 u22 22),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2007 71),(R (R Z5711 u38 38) u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z7003,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4323 u100 100),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1429 84),Z5319,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6542 u28 28) u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,(R Z7153 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z811,(R (R Z4531 u38 38) u50 50),Z811,Z811⟩,⟨Z1598,Z5438,Z1598,Z1598⟩,⟨(R u108 Z2486 108),(R Z6782 u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,Z7320,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z7334,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R Z4551 u38 38),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1604,(R Z5446 u100 100),Z1604,Z1604⟩,⟨(R u108 Z2493 108),(R Z6787 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3784,Z7486,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R (R Z4788 u38 38) u76 76),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1779,(R (R Z5589 u100 100) u107 107),Z1779,Z1779⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6886,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4043 u76 76),(R Z7747 u28 28),(R u1 Z401 1)⟩,⟨(R u57 Z1253 57),(R (R Z5224 u22 22) u38 38),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2023 71),(R Z5725 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3057 121),(R Z7020 u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z641,Z4342,Z641,Z641⟩,⟨(R Z1443 u76 76),(R Z5328 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2323,(R Z6634 u99 99),Z2323,Z2323⟩,⟨Z3353,Z7164,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,Z7364,(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z4602 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1643,Z5472,Z1643,Z1643⟩,⟨(R u121 Z2548 121),(R Z6813 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R Z7588 u28 28),(R u7 Z305 7)⟩,⟨Z1108,(R (R Z4832 u50 50) u76 76),Z1108,Z1108⟩,⟨(R Z1839 u44 44),(R Z5624 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2876 u120 120),(R Z6907 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z460,(R Z4215 u22 22),(R Z7780 u99 99),Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5250 u22 22) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2086 57),Z5782,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),Z7050,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4387 u107 107),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1497 u125 125),(R Z5358 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2388 126),(R Z6728 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,(R Z7195 u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z7416 u99 99),(R u1 Z42 1)⟩,⟨Z917,Z4654,Z917,Z917⟩,⟨(R u1 Z1668 1),(R Z5510 u38 38),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2626,(R (R Z6840 u28 28) u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z326 71),Z3919,Z7625,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z4882 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1919,(R (R (R Z5657 u38 38) u50 50) u100 100),Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z6941,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z503,Z4255,(R Z7825 u99 99),Z503⟩,⟨(R Z1364 u28 28),(R Z5270 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5827 u50 50),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3255,(R Z7088 u99 99),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z725 7),(R Z4446 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1556,(R Z5391 u50 50),Z1556,Z1556⟩,⟨Z2423,(R Z6747 u68 68),Z2423,Z2423⟩,⟨Z3445,Z7243,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R Z7451 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4703,Z969,Z969⟩,⟨Z1744,(R Z5540 u38 38),Z1744,Z1744⟩,⟨(R Z2665 u99 99),(R Z6861 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3998 u76 76),Z7707,(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5206 u22 22),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u7 Z1981 7),(R Z5685 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6979,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4295,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1388,(R Z5297 u22 22),Z1388,Z1388⟩,⟨(R Z2212 u44 44),(R (R Z6002 u68 68) u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,(R (R Z7130 u28 28) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4491 u50 50) u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1584,(R Z5425 u50 50),Z1584,Z1584⟩,⟨Z2454,(R Z6764 u68 68),Z2454,Z2454⟩,⟨Z3506,(R Z7272 u99 99),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7340,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4567 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5454 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2499 108),(R Z6793 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3824,(R Z7523 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1049 u53 53),(R (R Z4804 u76 76) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1790,(R (R Z5599 u38 38) u107 107),Z1790,Z1790⟩,⟨(R u56 Z2830 56),Z6890,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4192 u22 22),(R (R Z7752 u28 28) u99 99),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5233 u22 22),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2048,(R (R Z5732 u38 38) u50 50),Z2048,Z2048⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7025,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4351,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5339,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,(R Z6714 u68 68),Z2336,Z2336⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7375,(R u65 Z30 65)⟩,⟨Z897,(R Z4619 u107 107),Z897,Z897⟩,⟨Z1650,Z5481,Z1650,Z1650⟩,⟨Z2596,(R Z6821 u68 68),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z310 7),Z3868,(R Z7592 u28 28),(R u7 Z310 7)⟩,⟨(R Z1125 u118 118),(R (R Z4841 u76 76) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1871,Z5631,Z1871,Z1871⟩,⟨(R u56 Z2884 56),Z6911,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4224 u22 22),Z7790,(R u78 Z473 78)⟩,⟨Z1326,(R (R Z5256 u22 22) u100 100),Z1326,Z1326⟩,⟨(R u57 Z2099 57),(R (R Z5796 u50 50) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),Z7066,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4403,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u126 Z1533 126),(R Z5366 u38 38),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6733 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3418,Z7201,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7427 u99 99),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4670,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5515 u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R Z6845 u28 28) u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z330 71),(R Z3939 u107 107),(R Z7646 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z4889 u50 50) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1955,(R Z5664 u100 100),Z1955,Z1955⟩,⟨(R u121 Z2952 121),Z6959,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z518,Z4262,Z7846,Z518⟩,⟨Z1370,(R (R Z5277 u22 22) u107 107),Z1370,Z1370⟩,⟨Z2171,(R Z5841 u50 50),Z2171,Z2171⟩,⟨(R Z3259 u125 125),(R Z7100 u99 99),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),Z4451,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1562,Z5402,Z1562,Z1562⟩,⟨Z2430,(R Z6751 u68 68),Z2430,Z2430⟩,⟨Z3470,(R Z7252 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3737,Z7459,(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z4768 u22 22) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,(R Z5557 u107 107),Z1757,Z1757⟩,⟨Z2674,(R (R Z6866 u68 68) u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),(R Z4010 u76 76),(R Z7716 u99 99),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),(R (R Z5210 u22 22) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1990 7),(R Z5692 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z6993 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4310,Z599,Z599⟩,⟨Z1392,(R Z5305 u22 22),Z1392,Z1392⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6030,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3322,(R Z7138 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z788 78),(R Z4506 u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1589,(R Z5431 u100 100),Z1589,Z1589⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6772 u68 68) u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3522,Z7278,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3608,Z7347,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4584,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1633,(R (R Z5458 u38 38) u50 50),Z1633,Z1633⟩,⟨(R u57 Z2521 57),(R Z6801 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z289,Z3837,(R Z7532 u99 99),Z289⟩,⟨(R u117 Z1058 117),(R Z4812 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1822,(R Z5608 u107 107),Z1822,Z1822⟩,⟨Z2843,(R Z6894 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z428 65),(R Z4200 u22 22),(R Z7760 u28 28),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5237 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,(R (R Z5742 u38 38) u50 50),Z2071,Z2071⟩,⟨Z3102,Z7038,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z686 78),Z4370,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1475,Z5344,Z1475,Z1475⟩,⟨(R Z2345 u125 125),(R Z6718 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,Z7183,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7385,(R u65 Z34 65)⟩,⟨(R u84 Z903 84),Z4631,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1654,Z5493,Z1654,Z1654⟩,⟨Z2610,(R Z6827 u68 68),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z317 7),Z3882,(R Z7598 u99 99),(R u7 Z317 7)⟩,⟨Z1129,(R (R (R Z4853 u38 38) u50 50) u76 76),Z1129,Z1129⟩,⟨(R Z1897 u53 53),(R Z5641 u50 50),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6922 u28 28),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4231 u22 22) u50 50),(R Z7801 u99 99),(R u78 Z485 78)⟩,⟨Z1339,(R (R Z5260 u22 22) u38 38),Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R (R Z5806 u50 50) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7072 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4419,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),Z5374,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,(R (R Z6738 u28 28) u68 68),Z2407,Z2407⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7439,(R u65 Z70 65)⟩,⟨Z943,(R Z4676 u50 50),Z943,Z943⟩,⟨(R u65 Z1704 65),(R (R Z5526 u50 50) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z6849 u68 68) u99 99),Z2646,Z2646⟩⟩,⟨⟨Z334,Z3971,(R Z7688 u28 28),Z334⟩,⟨(R u71 Z1169 71),(R (R Z5196 u22 22) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1965,(R (R Z5672 u100 100) u107 107),Z1965,Z1965⟩,⟨(R u121 Z2957 121),Z6965,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4271 u38 38),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1376,(R (R Z5284 u22 22) u107 107),Z1376,Z1376⟩,⟨Z2187,(R Z5856 u50 50),Z2187,Z2187⟩,⟨(R u126 Z3291 126),Z7112,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4471 u38 38) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1572,Z5410,Z1572,Z1572⟩,⟨Z2441,(R Z6755 u68 68),Z2441,Z2441⟩,⟨Z3489,(R Z7258 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3756,Z7466,(R Z166 u20 20)⟩,⟨(R u84 Z1009 84),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1761 u100 100),(R Z5566 u50 50),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2701 84),(R Z6872 u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4019 u76 76),(R Z7735 u28 28),(R u71 Z370 71)⟩,⟨(R Z1232 u120 120),(R Z5214 u22 22),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1996 7),(R Z5700 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6998 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4318,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1424,(R Z5316 u38 38),Z1424,Z1424⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6322 u99 99),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3327,Z7147,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z800 78),(R Z4526 u38 38),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1594,Z5435,Z1594,Z1594⟩,⟨(R u108 Z2481 108),(R Z6777 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7356 u28 28),(R u65 Z22 65)⟩,⟨Z864,(R Z4595 u107 107),Z864,Z864⟩,⟨Z1638,Z5465,Z1638,Z1638⟩,⟨(R u121 Z2541 121),(R Z6807 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3858,Z7558,(R u78 Z293 78)⟩,⟨Z1070,(R (R Z4820 u50 50) u76 76),Z1070,Z1070⟩,⟨Z1830,Z5616,Z1830,Z1830⟩,⟨(R u117 Z2864 117),Z6899,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z440,(R (R Z4207 u22 22) u100 100),Z7771,Z440⟩,⟨Z1288,(R Z5245 u22 22),Z1288,Z1288⟩,⟨(R Z2080 u120 120),Z5767,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u108 Z3114 108),(R Z7043 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4375 u100 100),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1485,(R (R Z5352 u38 38) u100 100),Z1485,Z1485⟩,⟨(R u126 Z2380 126),(R Z6723 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,Z7191,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7404 u99 99),(R u1 Z38 1)⟩,⟨Z907,Z4647,Z907,Z907⟩,⟨Z1658,Z5501,Z1658,Z1658⟩,⟨Z2619,(R Z6834 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),(R Z3895 u76 76),(R Z7613 u99 99),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1905 117),Z5652,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2940 57),Z6931,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z496,(R Z4247 u22 22),Z7810,Z496⟩,⟨Z1355,(R (R Z5266 u22 22) u38 38),Z1355,Z1355⟩,⟨Z2136,(R Z5817 u50 50),Z2136,Z2136⟩,⟨Z3245,Z7079,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z719 7),(R Z4434 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5384 u50 50) u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2413,(R Z6742 u68 68),Z2413,Z2413⟩,⟨Z3434,Z7224,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R (R Z7446 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R Z4688 u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1727,(R Z5534 u38 38),Z1727,Z1727⟩,⟨Z2661,(R (R Z6856 u68 68) u99 99),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z338 7),(R Z3986 u76 76),(R Z7692 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5200 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u118 118),(R (R Z5678 u100 100) u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6972 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z547,Z4282,Z547,Z547⟩,⟨Z1381,(R Z5290 u22 22),Z1381,Z1381⟩,⟨Z2207,(R Z5962 u68 68),Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z7123,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z764,(R Z4482 u100 100),Z764,Z764⟩,⟨Z1580,Z5421,Z1580,Z1580⟩,⟨(R Z2450 u107 107),(R Z6759 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3500,(R Z7265 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3760,(R Z7472 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1018 84),(R (R Z4777 u22 22) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1768,Z5579,Z1768,Z1768⟩,⟨(R u117 Z2758 117),(R Z6881 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4028 u50 50) u76 76),(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5220 u22 22),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),(R Z5715 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),Z7006,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4334 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1431 84),(R Z5321 u50 50),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,(R Z7155 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4534 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1600,Z5441,Z1600,Z1600⟩,⟨(R u108 Z2487 108),(R (R Z6783 u28 28) u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,(R Z7322 u28 28),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38168 ok38168)
