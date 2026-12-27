import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40167 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85765531074571) (lf 7969885235038023893014) (lf 155653)) (node (lf 88859811120685952352403462) (lf 918828888426643500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 954875277631717452) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 1130534360165761072) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 900822189384204346) (lf 7010510435711887654948) (lf 1155211)) (node (lf 1062946280693907596) (lf 954862085505450036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071978770998051014) (lf 117656200675414) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 7231817306008113594376) (lf 2023543) (lf 2023543))) (node (node (lf 12147990675) (lf 117657073336406) (lf 7969876236634862157862) (lf 12147990675)) (node (lf 93696104703966975552176150) (lf 116556688949302) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882133) (lf 136347898544234) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 855758701360300040) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682637) (lf 837755298638151708) (lf 999900279326097464) (lf 121506840682637)) (node (lf 55530505183301) (lf 1080966172667232314) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 137999044902938) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 7969786150348663422988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 1026915279751708683) (lf 8191102050933888303130) (lf 1335431)) (node (lf 3825606693) (lf 94564443177004) (lf 3825606693) (lf 3825606693)) (node (lf 58829979607107) (lf 1117004865827766348) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 1130512371275055172) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7526974222789667537028) (lf 1116994971498381370) (lf 7453277329477995986980) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 98963160825908) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 126450683084890) (lf 6107619411) (lf 6107619411)) (node (lf 8121032793) (lf 6493992579054663139336) (lf 8121032793) (lf 8121032793))) (node (node (lf 86871553228934) (lf 131948912312331) (lf 999890383721447462) (lf 86871553228934)) (node (lf 1414164371814629418) (lf 126450683084854) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901705) (lf 1130522262853320712) (lf 8120901705) (lf 8120901705)) (node (lf 3522845) (lf 909801896888844296) (lf 3522845) (lf 3522845))) (node (node (lf 12819112095) (lf 85769021292572) (lf 909835983359918150) (lf 12819112095)) (node (lf 125908377247941) (lf 1116994970223198266) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1130494776941264932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 8191048005539336503318) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 98965375369268) (lf 8191093047033168429088) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 94566456573996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12248998395249496195084) (lf 9150548947436481200212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175186156) (lf 138003608223824) (lf 16175186156) (lf 16175186156))) (node (node (lf 1433759) (lf 109960223506504) (lf 8191246171619522560036) (lf 1433759)) (node (lf 11879686289) (lf 1080962875072053300) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 131949851967578) (lf 14832804037) (lf 14832804037)) (node (lf 8523735135) (lf 747672310303211528) (lf 8523735135) (lf 8523735135))) (node (node (lf 1261056277933637640) (lf 126452293746699) (lf 8191183127821809025072) (lf 1261056277933637640)) (node (lf 69823216672815) (lf 1117024657037197366) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832803997) (lf 137998105182220) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7453160222693544607756) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 810742494550982700) (lf 122052770775120) (lf 2885984291)) (node (lf 113812943986883) (lf 954873080621727816) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720617126) (lf 1130500274633703462) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424613) (lf 6494001593950499291158) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 112159514787894) (lf 8781478929385495396384) (lf 1368199)) (node (lf 1351106279510458404) (lf 900818887963639860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 116556689129556) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 5682272789415183171592) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 116555346771979) (lf 8191147093527231856678) (lf 10805715085)) (node (lf 1387139475112869924) (lf 109958276907062) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804250415303) (lf 136347898544224) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 792708306576998408) (lf 3260675) (lf 3260675))) (node (node (lf 711654513434574986) (lf 774704903854850076) (lf 7969876246530466807864) (lf 711654513434574986)) (node (lf 12349472928) (lf 8855355991966666555450) (lf 12349472928) (lf 12349472928)) (node (lf 122609909481630) (lf 1130522263792844822) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244351) (lf 7969732107153134878732) (lf 3244351) (lf 3244351))) (node (node (lf 55528894341157) (lf 94566456148012) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 109959619280968) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 1130512369530224682) (lf 8121032805) (lf 8121032805)) (node (lf 3424627) (lf 7231952421693516349462) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 85767946993675) (lf 8191264178321450680342) (lf 548875)) (node (lf 126455515504774) (lf 954857685445673004) (lf 126455515504774) (lf 126455515504774)) (node (lf 119310502125705) (lf 963882476886474828) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574827) (lf 138001057972280) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 963872580610506763) (lf 747687703466000420) (lf 1155085)) (node (lf 3288719403) (lf 8486466143189543338036) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 1026938371241181270) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 693629116385280008) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474309) (lf 7114276875) (lf 7969885243834116915238) (lf 14295474309)) (node (lf 66524279136309) (lf 1035945568885194806) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1130488177992351752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 7453367386077380771848) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 8855337961075482624028) (lf 972881980096708670) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 1035930175722487866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1130496975696117792) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7453313345080875483148) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 94566456066059) (lf 828746999200677914) (lf 1597579)) (node (lf 7046897701) (lf 1026915279752134700) (lf 7046897701) (lf 7046897701)) (node (lf 99740291233317385788735498) (lf 9150621000632472748108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 1130534361507938372) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81605370723245044590002182) (lf 954873077803057163) (lf 7010591500505180471332) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8486529193584326639668) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 8456503386) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 7453223270889304653832) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963857191810515078) (lf 136348770959456) (lf 792726998274670634) (lf 963857191810515078)) (node (lf 105015911276699) (lf 8456503350) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762026697) (lf 1130534357481406472) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 999873890375827464) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 9150611967044938924060) (lf 108858631127110) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1116994970625966138) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 1130504672546062372) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 6789122477532624715798) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155205) (lf 1026919680415924276) (lf 747685504442744864) (lf 1155205)) (node (lf 102816082665643) (lf 963869282075590708) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 1080980466318393428) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175169712) (lf 138003608305758) (lf 16175169712) (lf 16175169712))) (node (node (lf 1187857) (lf 1026932871938015243) (lf 90166933454884) (lf 1187857)) (node (lf 1080961229026328720) (lf 963872580610506806) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 1080989262411497568) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884494345342271550) (lf 8781397851398063046664) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 32437539397651) (lf 136348770959466) (lf 8191327243009885143088) (lf 32437539397651)) (node (lf 96114251522628260181950494) (lf 7822320309438543102010) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 1130488178931875862) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 6051225687487578062860) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 810742496966901804) (lf 1071978764487688286) (lf 12013838499)) (node (lf 127008023060679) (lf 8855401035659521736776) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 1130511269750145062) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359079) (lf 7969741119849947774998) (lf 3359079) (lf 3359079)))) (node (node (node (lf 598025) (lf 9328869430) (lf 882793494874718240) (lf 598025)) (node (lf 97318390292645) (lf 900818889976905780) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 117654187360342) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 6493929528659879837704) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 117656804606038) (lf 7231952430489609371686) (lf 11879587985)) (node (lf 169328549208100) (lf 112156226453558) (lf 169328549208100) (lf 169328549208100)) (node (lf 122609976631447) (lf 1117018059967381604) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 8781442887394336833544) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 774704906270769180) (lf 891813886658396216) (lf 1286173)) (node (lf 5033746499) (lf 8855392020763685584954) (lf 5033746499) (lf 5033746499)) (node (lf 6510338129) (lf 1130491477735243802) (lf 6510338129) (lf 6510338129)) (node (lf 3178821) (lf 6494001588452941152268) (lf 3178821) (lf 3178821))) (node (node (lf 99517413499013) (lf 837764095133827116) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1026930674659786824) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 1130525563669954602) (lf 7584161865) (lf 7584161865)) (node (lf 3252619) (lf 828744801788035094) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742500255236140) (lf 972859989864153110) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 954857687458938924) (lf 2617548809) (lf 2617548809)) (node (lf 110514207752328) (lf 112156629221452) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076833839) (lf 1130511271360757822) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 102263910252602) (lf 8781397866791225835556) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 98962489688116) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1035945570495938646) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 6789122469836043321352) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558702723204) (lf 8456454151) (lf 909818391173873702) (lf 116558702723204)) (node (lf 466997) (lf 117656200593462) (lf 466997) (lf 466997)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522841) (lf 882780300735184904) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 954848891365916700) (lf 891820485338775620) (lf 2080595991)) (node (lf 117111747289283) (lf 102263037886522) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 1130511269347491872) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260753) (lf 7453340366678639755276) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 900818890580885556) (lf 7305793443383040573466) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 1116987273641721900) (lf 7046832137) (lf 7046832137)) (node (lf 112163810721930) (lf 9150666036628746534988) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856913489) (lf 138001997692998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433745) (lf 109960491647048) (lf 7305793448880598712356) (lf 1433745)) (node (lf 8781505959783715651750) (lf 1026919679543509044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 186922882998354) (lf 125352782102618) (lf 186922882998354) (lf 186922882998354)) (node (lf 1121531563521802424) (lf 738665112659066888) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825393673) (lf 1035953267949748324) (lf 8191183124523274141738) (lf 3825393673)) (node (lf 1126004372998078618) (lf 125352782102582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136354006221000) (lf 1130493675819008012) (lf 136354006221000) (lf 136354006221000)) (node (lf 3195179) (lf 999873891047030792) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627843104918) (lf 9150620974244193681436) (lf 8781650087062056714310) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 8486421118188385828936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 1130514568150859812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 6125057705276382412822) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1613957) (lf 1080962875944468532) (lf 7453250305681208459296) (lf 1613957)) (node (lf 837765199746654346) (lf 1116991671687888948) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 116555346870356) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 6124949611188743929864) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1080976068271767563) (lf 1071946878650482724) (lf 5435957261)) (node (lf 3959873587) (lf 1035930175722176566) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1080990361923141728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991345) (lf 7305676339897124077576) (lf 991345) (lf 991345))) (node (node (lf 50031738707987) (lf 131950456062064) (lf 7231979461982978293816) (lf 50031738707987)) (node (lf 12819308721) (lf 8486403096093294919738) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 1130496975025029142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 693631315408535564) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 900814488306368556) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 1080973869248626760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584161895) (lf 1130522264866586662) (lf 7584161895) (lf 7584161895)) (node (lf 3441003) (lf 6494019608349008805910) (lf 3441003) (lf 3441003)))) (node (node (node (lf 109960357789828) (lf 126452897726518) (lf 1071944679627030560) (lf 109960357789828)) (node (lf 130303739125925) (lf 918833286473154612) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 1080981565830021206) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7453160220494521352200) (lf 1859795) (lf 1859795))) (node (node (lf 1269907) (lf 117657073090646) (lf 7969822193439333613606) (lf 1269907)) (node (lf 1098979476296319140) (lf 1080976068271767606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 1117018060370149476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 7453313342881852227592) (lf 3195149) (lf 3195149))) (node (node (lf 156132798865420) (lf 8412526031313100505116) (lf 8781541992974418231352) (lf 156132798865420)) (node (lf 15235326147) (lf 963872581281824826) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1130500273828397082) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 7231889365801174908940) (lf 3211591) (lf 3211591))) (node (node (lf 810742502000967812) (lf 9150422824656682041388) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 1035937873914544200) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 1130507971886301232) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 855766399552307222) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 94564040146951) (lf 6493992588950267789338) (lf 1335429)) (node (lf 7046832167) (lf 963864885371519020) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 1026932871938179148) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 1130522266477199422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293082253) (lf 1035930178205564986) (lf 765702103586127908) (lf 95118293082253)) (node (lf 7449468967) (lf 1116991671688183860) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461164236816) (lf 9150666042126304673878) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130775) (lf 8191075019440519381000) (lf 16712130775) (lf 16712130775))) (node (node (lf 116560313417860) (lf 126452897726560) (lf 91266445082662) (lf 116560313417860)) (node (lf 16711622837) (lf 7114276918) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 1130511267736879112) (lf 8120901717) (lf 8120901717)) (node (lf 3293467) (lf 7969885227341442498568) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 963856090620674076) (lf 999906875724660804) (lf 6375596055)) (node (lf 125907840344261) (lf 8855473085556978401338) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 1130522264463933472) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 8781559983183671934988) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 963869285364187188) (lf 6125057710773940551712) (lf 4630585349)) (node (lf 10920940896786848186376) (lf 1035922479409578028) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 44535388921869) (lf 963886874932985940) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 1130525565817438282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695883) (lf 1035937874786959432) (lf 8191237164420267802660) (lf 1695883)) (node (lf 11216124826914795126800) (lf 1035926878798266420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564368595) (lf 126452293746778) (lf 14564368595) (lf 14564368595)) (node (lf 2056413) (lf 6789149491433807593480) (lf 2056413) (lf 2056413))) (node (node (lf 5972959241) (lf 126453166194790) (lf 8191264189316566958122) (lf 5972959241)) (node (lf 1564735) (lf 126452293746742) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 1130507969470382092) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440941) (lf 6124994649384040972300) (lf 3440941) (lf 3440941))) (node (node (lf 10805829789) (lf 85770363551772) (lf 999910174930747466) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 7896161336625625464904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 1130525563267301412) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 102258474139659) (lf 8781442900588476366880) (lf 319495)) (node (lf 26941055131685) (lf 837768493180338228) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 1026937271729553492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023669) (lf 7453115184498247565320) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 116554273030155) (lf 6789194543922755797030) (lf 3288604689)) (node (lf 12550824099) (lf 102263037575222) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 136347495776352) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 765686710423339016) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 136347898544139) (lf 8781505964177399201848) (lf 85232590957989897410068490)) (node (lf 12752191664) (lf 918836584605384762) (lf 12752191664) (lf 12752191664)) (node (lf 14967029966) (lf 1130511268676403222) (lf 14967029966) (lf 14967029966)) (node (lf 3440955) (lf 6789140486433576091660) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 1026915279751790636) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1035937872303882312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1130500274902138922) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 792716003158392854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 131950724382774) (lf 1071944679627227168) (lf 106507)) (node (lf 130304007577741) (lf 7896161325630509187124) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1035945568885276758) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 675614717875765256) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 1080981565829988363) (lf 7969849215037097885734) (lf 12013723795)) (node (lf 34638307581975) (lf 116554675683382) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1080990362862747750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 828737105206640648) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 1035913683047727132) (lf 999900278654894136) (lf 10537361549)) (node (lf 14161633475) (lf 102261024571450) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 1130512368456482842) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 7969759128750899150860) (lf 3342663) (lf 3342663))) (node (node (lf 8412526040113556504708) (lf 8486403088396713525292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 9150666034429723279432) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177933) (lf 138000521101360) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 882787995705966614) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 900805696709787676) (lf 8191246163922941165590) (lf 286725)) (node (lf 95668720124038) (lf 8412634126500250615852) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333745161) (lf 8855392030659290234956) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994217999302828) (lf 1130507972423172152) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1269899) (lf 918836587893719098) (lf 7231871364596804927524) (lf 1269899)) (node (lf 1062944631225090188) (lf 963869282344288308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 8486529212276024311894) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523817079) (lf 7305604282303086018568) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295474323) (lf 6443188235) (lf 8191237165519779430438) (lf 14295474323)) (node (lf 1515577) (lf 117653784674358) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1117024657439916144) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 855758702970912776) (lf 3293455) (lf 3293455))) (node (node (lf 14832345229) (lf 837755299711893532) (lf 8781650079365475319864) (lf 14832345229)) (node (lf 55531042054213) (lf 1116994970223067194) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1130534358689366042) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 792710507210866700) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597575) (lf 94565113888779) (lf 7453250302382673575962) (lf 1597575)) (node (lf 3288637449) (lf 94565114265644) (lf 3288637449) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 112158642536524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 1130514570298343492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046280383705464964) (lf 102263910547514) (lf 7969786163542802956324) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1080962874132398132) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 7114326106) (lf 14430150867) (lf 14430150867)) (node (lf 8121032761) (lf 6789140484234552836104) (lf 8121032761) (lf 8121032761))) (node (node (lf 963857191810515078) (lf 131950724382816) (lf 8781650069469870669862) (lf 963857191810515078)) (node (lf 1414164371814629402) (lf 7114326070) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 119311441764553) (lf 1130525561388253192) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178785) (lf 7969903241739952013320) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 1080949679992864796) (lf 8781560015069509140550) (lf 14966595743)) (node (lf 125907840311429) (lf 102263037968442) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 1130496975964553252) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408215) (lf 693636812966674454) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122437) (lf 98962489376779) (lf 738678306798600224) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 1080958477025542188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 963886876946251860) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507124990128) (lf 16845176912) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695903) (lf 954875276826345483) (lf 8191264186018032074788) (lf 1695903)) (node (lf 16174686381) (lf 1116991672091082804) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 136347898544218) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735103) (lf 7969741112153366380552) (lf 8523735103) (lf 8523735103))) (node (node (lf 1261056277933719560) (lf 126453166358630) (lf 828759095439196208) (lf 1261056277933719560)) (node (lf 11732412989545260630046) (lf 131949851967542) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 1130525561656688652) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 675616915288408076) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 6862999537914772619308) (lf 130849266532432) (lf 2886000675)) (node (lf 118210990497987) (lf 963880277460566088) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 1103483074916057126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 6789149499130388987926) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 116553870131211) (lf 855771897110446112) (lf 1630343)) (node (lf 1351106279510458380) (lf 8486403092794760036404) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 9150666041026793046100) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 5903633718300100444168) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1080980466318344203) (lf 792724800862027814) (lf 11879456909)) (node (lf 169328549208114) (lf 1080973869248479286) (lf 169328549208114) (lf 169328549208114)) (node (lf 119311441649815) (lf 8855473108646722584676) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 7969786148149640167432) (lf 3285391) (lf 3285391))) (node (node (lf 837756402579759242) (lf 774704904257503260) (lf 8191237175415384080440) (lf 837756402579759242)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 1130525562327777302) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277119) (lf 8191093036038052151308) (lf 3277119) (lf 3277119))) (node (node (lf 99517413499043) (lf 7379535393577343860780) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 8486529204579442917448) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 1130514568553513002) (lf 7047258185) (lf 7047258185)) (node (lf 3473779) (lf 7305739397988488773654) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 1035913685531148316) (lf 999881586957221910) (lf 286739)) (node (lf 1035923583015338118) (lf 8412670155297269645356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 8486466156383682871372) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574823) (lf 1130525564609478712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 24740152582149) (lf 963872584167505978) (lf 7969741127546529169444) (lf 24740152582149)) (node (lf 3288719399) (lf 8855401024664405458996) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1035945569153761366) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 6051252706886319079432) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295670941) (lf 131948912263179) (lf 8191246172719034187814) (lf 14295670941)) (node (lf 466999) (lf 117654858416182) (lf 466999) (lf 466999)) (node (lf 5973401673) (lf 1130491476527284232) (lf 5973401673) (lf 5973401673)) (node (lf 3293463) (lf 882780299124572168) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 9150485866255372320796) (lf 891820483728162884) (lf 2214846487)) (node (lf 112713432342723) (lf 102261695709242) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139264581) (lf 1130500274231050272) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178833) (lf 828739302619283468) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 94567329153068) (lf 8191183115727181119514) (lf 1335443)) (node (lf 7046733833) (lf 1035922479141093420) (lf 7046733833) (lf 7046733833)) (node (lf 927853687049044106) (lf 1035940072937799756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 1130514570432561222) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 963880280480464968) (lf 828752498369429540) (lf 1187979)) (node (lf 12819226791) (lf 1026919678201331764) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1035953265466703962) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 738665111048454152) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214780937) (lf 9060728928) (lf 7969786166841337839658) (lf 2214780937)) (node (lf 105015911211163) (lf 125351439925302) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374647496) (lf 1130485979237498892) (lf 119311374647496) (lf 119311374647496)) (node (lf 3309863) (lf 74773770665992) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1026906485403975708) (lf 1071965570347958342) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 7896125307828606435400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1130507971080994852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 7969714098252183502870) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 98963160465419) (lf 7969741125347505913888) (lf 11074117765)) (node (lf 102815948431523) (lf 98962489393204) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 116556688998484) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1130534363252768862) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1035940073541779532) (lf 8191327236412815376420) (lf 1140957193)) (node (lf 1466419) (lf 102260621656118) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1117018059967332448) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040505) (lf 6494019600652427411464) (lf 1040505) (lf 1040505))) (node (node (lf 50029725442067) (lf 9060728938) (lf 972874283515314224) (lf 50029725442067)) (node (lf 12819325103) (lf 7896107285733515526202) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 1130491477466808342) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 6272586616372495335436) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 810742497369554988) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 9150548940839411433544) (lf 127007486173379) (lf 127007486173379)) (node (lf 7047274597) (lf 1130512369261789222) (lf 7047274597) (lf 7047274597)) (node (lf 3424615) (lf 8191102048734865047574) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79174032212100) (lf 9060483126) (lf 7969885240535582031904) (lf 79174032212100)) (node (lf 97318390292621) (lf 7822338320538517733428) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1026938369496268886) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 6789077433839769534472) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 117653784674315) (lf 7305739406784581795878) (lf 1204243)) (node (lf 12416622771) (lf 112156629106742) (lf 12416622771) (lf 12416622771)) (node (lf 122609976533143) (lf 125352782151780) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 7010591485112017682440) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 810733698457960476) (lf 7969885253729721565240) (lf 18143888236557)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 1130493676758532122) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 6789149493632830849036) (lf 3195205) (lf 3195205))) (node (node (lf 125906229502117) (lf 8412553061706957799468) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 1035937872572366920) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 138000118644778) (lf 8121032777) (lf 8121032777)) (node (lf 3375481) (lf 8781478923887937257494) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 837764092583575559) (lf 999881587628425238) (lf 1106053)) (node (lf 7046750245) (lf 963864884297777196) (lf 7046750245) (lf 7046750245)) (node (lf 972888033719779464) (lf 1026932871938129996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438324303) (lf 1130512370872401982) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 102261024309255) (lf 7010528450110397169700) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1035926877187555380) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 1080981565830152278) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 7305631303900850290696) (lf 7986798647) (lf 7986798647))) (node (node (lf 116560313417874) (lf 9060728922) (lf 8781559997477323096102) (lf 116560313417874)) (node (lf 8120639541) (lf 6443188278) (lf 8120639541) (lf 8120639541)) (node (lf 6510288981) (lf 1130500272620437512) (lf 6510288981) (lf 6510288981)) (node (lf 3195163) (lf 8781532959386884407304) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 963856088204754972) (lf 909834882237677636) (lf 4228112411)) (node (lf 125907840311491) (lf 9150611983537613340730) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1130512368859136032) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 8781532961585907662860) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 918833285130780683) (lf 882790194729222170) (lf 1089541)) (node (lf 7046897673) (lf 94566456492076) (lf 7046897673) (lf 7046897673)) (node (lf 113263322349706) (lf 1080976069211586636) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856913457) (lf 1130534361642156102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695889) (lf 109960223260744) (lf 7453367401470543560740) (lf 1695889)) (node (lf 1450033) (lf 1035926877456089140) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 126450951569498) (lf 186922681647172) (lf 186922681647172)) (node (lf 136905573990584) (lf 8781388844198808289288) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5972877321) (lf 125351439925259) (lf 828755796904312874) (lf 5972877321)) (node (lf 1126004372998013082) (lf 126450951569462) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136354006204616) (lf 1130494775330652172) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260715) (lf 8781650052977196253192) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 1035913684658733084) (lf 999910174259544138) (lf 1318945)) (node (lf 1630279) (lf 918844282260521032) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 134701180911652) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 6272631657866327261206) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 792721500716531744) (lf 13221798021)) (node (lf 837764100167843978) (lf 98964502659124) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097464516) (lf 1080980466318442580) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 6272523563778688778248) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 6789167522324991524902) (lf 2214731785)) (node (lf 12550840499) (lf 102261695397942) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 1117019159478976608) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991329) (lf 7453250292487068925960) (lf 991329) (lf 991329))) (node (node (lf 85231410240267290920763402) (lf 131949851967499) (lf 7969849224932702535736) (lf 85231410240267290920763402)) (node (lf 12819308705) (lf 8855337977568157040698) (lf 12819308705) (lf 12819308705)) (node (lf 105785658228184424664121374) (lf 1130500273559961622) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424567) (lf 7969714092754625363980) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 963864884029079596) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 1117002666804461640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 1130525563401519142) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457387) (lf 6789167513528898502678) (lf 3457387) (lf 3457387)))) (node (node (node (lf 109960827576454) (lf 126453166161974) (lf 8191327234213792120864) (lf 109960827576454)) (node (lf 130303739125901) (lf 918833287144243252) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1117010363385856086) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 675614716265152520) (lf 1859763) (lf 1859763))) (node (node (lf 1466515) (lf 1035945571099918422) (lf 8191183122324250886182) (lf 1466515)) (node (lf 34638441930791) (lf 1117004865827602486) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 1117019159479009382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 828737103596027912) (lf 3244301) (lf 3244301))) (node (node (lf 10805813403) (lf 810733703289798684) (lf 909828285167910968) (lf 10805813403)) (node (lf 13624729795) (lf 8855401027962940342330) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 1130504671874973722) (lf 6510223393) (lf 6510223393)) (node (lf 3227975) (lf 7305676342096147333132) (lf 3227975) (lf 3227975))) (node (node (lf 1026919682631049378) (lf 7527172396562072010796) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 1080973869248757832) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545428901930) (lf 1130511270421233712) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506553) (lf 8781505945485701529622) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 94567328858156) (lf 7969732114849716273178) (lf 1597573)) (node (lf 3825524745) (lf 8855401020266358947884) (lf 3825524745) (lf 3825524745)) (node (lf 50032947060803) (lf 1035940071327137868) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 1130525565012131902) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 102263641948218) (lf 6789194542823244169252) (lf 112711552868493)) (node (lf 7449600047) (lf 98964502954036) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1080981566769725526) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 720650714149552136) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 126450683084811) (lf 1071947978161913894) (lf 1237015)) (node (lf 16644513972) (lf 136347495645238) (lf 16644513972) (lf 16644513972)) (node (lf 66526963769417) (lf 1130512367248523272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 8191246156226359771144) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 85769021243420) (lf 107759119499332) (lf 6375858207)) (node (lf 125908377215173) (lf 9150620990736868098106) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260036) (lf 1130525562998865952) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 972854492306014220) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 963869282075574283) (lf 6493992592248802672672) (lf 2483134469)) (node (lf 1400875) (lf 8855473077860397006892) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8412679184486756958292) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 138002266128458) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302663) (lf 109958276907019) (lf 882795693897973796) (lf 1302663)) (node (lf 11879702701) (lf 1116991671688314932) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 131948912394330) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 7010510420318724866056) (lf 2007277) (lf 2007277))) (node (node (lf 5973155873) (lf 1080990363466727526) (lf 909820590197129258) (lf 5973155873)) (node (lf 34638576148527) (lf 131948912394294) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224209946) (lf 1130511268005314572) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457325) (lf 6272568601973985820684) (lf 3457325) (lf 3457325))) (node (node (lf 10805813393) (lf 9150666010240467468316) (lf 1071967769371410506) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 954873078608461896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 137999715991588) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 8191093041535610290198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 102263909990454) (lf 7969822190140798730272) (lf 581639)) (node (lf 26941055131661) (lf 837768493851426868) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 8855473099850629562452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 630578719991365640) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 116557293027412) (lf 7305703377987562766374) (lf 5436088337)) (node (lf 12550824083) (lf 918844280247222326) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 8456585312) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 6789194527430081380360) (lf 3219847) (lf 3219847))) (node (node (lf 102815008792731) (lf 136348771008632) (lf 7305793459875714990136) (lf 102815008792731)) (node (lf 12752191648) (lf 918836585008037946) (lf 12752191648) (lf 12752191648)) (node (lf 122609909481630) (lf 1130512368188047382) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473723) (lf 7305649320498383061004) (lf 3473723) (lf 3473723))) (node (node (lf 3557138469) (lf 94565113970732) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 109958277103688) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1130504672948715562) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309935) (lf 7969786155846221561878) (lf 3309935) (lf 3309935)))) (node (node (node (lf 221195) (lf 9060728886) (lf 6272640672762163413028) (lf 221195)) (node (lf 130303739076749) (lf 954862083492184116) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 117654858498134) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 5903651732698609958920) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1117010364392734806) (lf 8191210143922015158310) (lf 14161207443)) (node (lf 65425170161687) (lf 1026937269984591926) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777753) (lf 1117019159881777254) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 8781478916191355863048) (lf 3162383) (lf 3162383))) (node (node (lf 14832345243) (lf 1116978477548355612) (lf 101162049732664) (lf 14832345243)) (node (lf 15235375299) (lf 1026922976333479994) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 8191120057635816423436) (lf 3195211) (lf 3195211))) (node (node (lf 1026919682631049348) (lf 9150485875051465343020) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 1080973870188331080) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177901) (lf 1130522265537675312) (lf 16175177901) (lf 16175177901)) (node (lf 3416479) (lf 8191237156723686408214) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 954848888546885643) (lf 891795196571336726) (lf 548869)) (node (lf 1035923583015338118) (lf 9150503889449974857772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 954875279644983372) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 1130512370469748792) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 954865381221548043) (lf 7305658340891777351716) (lf 1400971)) (node (lf 1062946280693858444) (lf 963869282746941492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412361) (lf 8855464093750886432854) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 693629114774667272) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670931) (lf 9328918618) (lf 7453376409769309945894) (lf 14295670931)) (node (lf 3825655861) (lf 117654187327542) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769431) (lf 1130480481410842632) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 8781505937789120135176) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084556) (lf 9150422815860589019164) (lf 1071957873766760504) (lf 990879889489084556)) (node (lf 55531042086981) (lf 102263037837370) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1130493677161185312) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 7010591487311040937996) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204363) (lf 1080958476085461003) (lf 7010591495007622332442) (lf 1204363)) (node (lf 7046832165) (lf 1116987273641672748) (lf 7046832165) (lf 7046832165)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 138001863278660) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7527046286980976582794) (lf 918844284475113544) (lf 792723701350400036) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1116991671688233012) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 131948912312410) (lf 14295916739) (lf 14295916739)) (node (lf 66527500640313) (lf 7010501413119470108680) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117657878806662) (lf 136348502524000) (lf 1071947978162110502) (lf 117657878806662)) (node (lf 1414162721943142426) (lf 131948912312374) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043093) (lf 134699302060040) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277089) (lf 909801898499457032) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 1116978477548699676) (lf 972886377069412422) (lf 10671579287)) (node (lf 125908377182341) (lf 9150666026733141884986) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 1130500274499485732) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 6051252714582900473878) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 98965375418420) (lf 6494001599448057430048) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 1116987274044571692) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 116554675732564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990128) (lf 138004682096720) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695919) (lf 112156226453515) (lf 909817291662245924) (lf 1695919)) (node (lf 132503030833297) (lf 900822184887795766) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1035953265466703968) (lf 1761367) (lf 1761367)) (node (lf 8523604031) (lf 8191102041038283653128) (lf 8523604031) (lf 8523604031))) (node (node (lf 1269787) (lf 131948912394251) (lf 8191246178216592326704) (lf 1269787)) (node (lf 11732696719070832476190) (lf 136347898544182) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 121510263619740) (lf 137998105378828) (lf 121510263619740) (lf 121510263619740)) (node (lf 3391797) (lf 8191029985643268849676) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 7379508371979579588652) (lf 999917871512141912) (lf 11208532131)) (node (lf 127007083520195) (lf 963880277863219272) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 1130504672680280102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506533) (lf 7305658333195195957270) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 117656804573238) (lf 7305793446681575456800) (lf 1122313)) (node (lf 1351104630041640972) (lf 900818888634728500) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 1080980467258097748) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 6051207670890045292552) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 116557293273172) (lf 8781442903887011250214) (lf 10805715081)) (node (lf 1387139475112869924) (lf 1117002666804314166) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804250415255) (lf 9150621013826612281444) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 8191147077034557440008) (lf 3318163) (lf 3318163))) (node (node (lf 837755303000948874) (lf 8412490002516081475612) (lf 882806689014251576) (lf 837755303000948874)) (node (lf 4765294659) (lf 918836587021303866) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 137998776467478) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 738667311682322444) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 7527109346167288709164) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 8855464086054305038408) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642313) (lf 138000118448170) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506547) (lf 7969822184643240591382) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 1116978478823964700) (lf 82470352060438) (lf 548883)) (node (lf 3288653861) (lf 8855392013067104190508) (lf 3288653861) (lf 3288653861)) (node (lf 118760746303684) (lf 9150548943038434689100) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856897071) (lf 138001058168888) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217805837) (lf 102263641817146) (lf 8191102056431446442020) (lf 42334217805837)) (node (lf 4228259887) (lf 9150548929844295155764) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 8855473100950141190230) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800663) (lf 6125039683181291503624) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295670917) (lf 131950724382810) (lf 891803992664358950) (lf 14295670917)) (node (lf 8120639543) (lf 1080981565829988406) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 1130493675550572552) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 7969876220142187741192) (lf 3408153) (lf 3408153))) (node (node (lf 4228128799) (lf 900805695837372444) (lf 7969885260326791331908) (lf 4228128799)) (node (lf 117111478853827) (lf 1080966172667281466) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 1130504672277626912) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 8191183108030599725068) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 98959670804491) (lf 828747000811290650) (lf 1597587)) (node (lf 3825606665) (lf 94565114314796) (lf 3825606665) (lf 3825606665)) (node (lf 927853687049044106) (lf 1117004865827848268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 138001997496390) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 109960223211592) (lf 7969849213937586257956) (lf 1187975)) (node (lf 16040452263) (lf 8855464075059188760628) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1080989262411497562) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 7969732104954111623176) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3825475607) (lf 8456503307) (lf 792726999885283370) (lf 3825475607)) (node (lf 102816351084699) (lf 1080989262411497526) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006221012) (lf 1130488178260787212) (lf 136354006221012) (lf 136354006221012)) (node (lf 3408169) (lf 8191327221019652587528) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 1035913683316555804) (lf 972886378143219782) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 918844281186779208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 1130511269615927332) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 8191075027137100775446) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 98965375500340) (lf 8191102054232423186464) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1026919677798301748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 1026937269984690260) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 138004682096744) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 112157300195339) (lf 972867686445547556) (lf 2214731789)) (node (lf 3691421747) (lf 102261024309302) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 125352782102624) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040497) (lf 7010528434717234380808) (lf 1040497) (lf 1040497))) (node (node (lf 50031738724379) (lf 9329164394) (lf 8781623053369664536624) (lf 50031738724379)) (node (lf 12819325087) (lf 900822186095870010) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701911) (lf 1130493676490096662) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 7453178237092054122508) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 9150395803058917769260) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 963880279876485192) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 1130514568285077542) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457383) (lf 747680008495218710) (lf 3457383) (lf 3457383)))) (node (node (node (lf 900799099506311300) (lf 6442893323) (lf 909815092638990368) (lf 900799099506311300)) (node (lf 130304007577771) (lf 7896125296833490157620) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 1035945568885227606) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 7231799291609604079624) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 117656804655190) (lf 7453313359374526644262) (lf 1812127763)) (node (lf 12148170917) (lf 1035940071326974006) (lf 12148170917) (lf 12148170917)) (node (lf 135804653068439) (lf 9150666049822886068324) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 7231952413996934955016) (lf 3383707) (lf 3383707))) (node (node (lf 156132798865434) (lf 810733700873879580) (lf 8191246182614638837816) (lf 156132798865434)) (node (lf 13624713411) (lf 954865384040333370) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 1130494776270176282) (lf 6510338081) (lf 6510338081)) (node (lf 3227973) (lf 7453232280287582666764) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565637) (lf 837764095804915756) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 8855473093253559795784) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 7969849206241004863510) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 900814492802809900) (lf 1071939182069088278) (lf 1138821)) (node (lf 3825606695) (lf 963864884700430380) (lf 3825606695) (lf 3825606695)) (node (lf 118760746303624) (lf 1080976068271882316) (lf 118760746303624) (lf 118760746303624)) (node (lf 69826438324271) (lf 1130514569895690302) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000834017453136398098442) (lf 102263910301754) (lf 7453250307880231714852) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 98963160776756) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 1117010363385987158) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986667575) (lf 720650712538939400) (lf 7986667575) (lf 7986667575))) (node (node (lf 116560313335940) (lf 9329164378) (lf 972868784883367974) (lf 116560313335940)) (node (lf 8120639541) (lf 125351037190198) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 1130504670667014152) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 7453376393276635529224) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 8486466129995403804700) (lf 909834883848290372) (lf 6375596059)) (node (lf 125908377182403) (lf 1026922978078392378) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 1130514567882424352) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375445) (lf 8191264172823892541452) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 918833289358835764) (lf 882790196339834906) (lf 872488965)) (node (lf 10920940896786848202788) (lf 9150611975841031946284) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1679437) (lf 1117004866230616140) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 138002265931850) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302667) (lf 1026930675263766600) (lf 882795692287361060) (lf 1302667)) (node (lf 3288719405) (lf 8855473082258443518004) (lf 3288719405) (lf 3288719405)) (node (lf 186922882998340) (lf 1080990361923141722) (lf 186922882998340) (lf 186922882998340)) (node (lf 2056379) (lf 6272640657369000624136) (lf 2056379) (lf 2056379))) (node (node (lf 5973155863) (lf 1080989262411497483) (lf 8781532978078582079530) (lf 5973155863)) (node (lf 1126002723126591642) (lf 1080990361923141686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909840411) (lf 1130496974353940492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 1071931485487693832) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 1080949679992946716) (lf 111057654382666) (lf 6509830173)) (node (lf 56630687899719) (lf 9150503904843137646664) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 137999715794980) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162463) (lf 6493992586751244533782) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 98965107228724) (lf 7969786161343779700768) (lf 73735)) (node (lf 837765199679471754) (lf 7379535397975390371892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990904631520952460) (lf 1117009263874277460) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 6493884492663606050824) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 112158642372619) (lf 8191120071929467584550) (lf 3288473609)) (node (lf 12148170915) (lf 1080966172666970166) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 126452293746784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 925793) (lf 765686708812726280) (lf 925793) (lf 925793))) (node (node (lf 85232590831888008332066826) (lf 131950724497520) (lf 8191210153817619808312) (lf 85232590831888008332066826)) (node (lf 12819243169) (lf 9150485882748046737466) (lf 12819243169) (lf 12819243169)) (node (lf 105785658228184424395685918) (lf 1130504671606538262) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359035) (lf 6125057699778824273932) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 94564040228908) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 109959619231816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121032807) (lf 137999850209318) (lf 8121032807) (lf 8121032807)) (node (lf 3506539) (lf 8191120063133374562326) (lf 3506539) (lf 3506539)))) (node (node (node (lf 109960827576452) (lf 9060565046) (lf 972865487422292000) (lf 109960827576452)) (node (lf 97318390243469) (lf 8855355988668131672116) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 117656200626262) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7969669054559328321544) (lf 1728691) (lf 1728691))) (node (node (lf 1728659) (lf 1035945571368353878) (lf 828753597881057318) (lf 1728659)) (node (lf 34638441930775) (lf 112158642372662) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 126452293779558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260685) (lf 7969822176946659196936) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 918820090991263772) (lf 8191264197013148352568) (lf 88521223397517)) (node (lf 14161600707) (lf 9150548933142830039098) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 1130507970409906202) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7453250294686092181516) (lf 3260743) (lf 3260743))) (node (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1117002666804592712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 1130512369932877872) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539321) (lf 7305793441184017317910) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138823) (lf 94564442800139) (lf 6789149501329412243482) (lf 1138823)) (node (lf 7046897703) (lf 9150548925446248644652) (lf 7046897703) (lf 7046897703)) (node (lf 58829979623499) (lf 112157300359244) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332567638062) (lf 138001460822078) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 112711552966797) (lf 102263910383674) (lf 7010555471708161441828) (lf 112711552966797)) (node (lf 11879702699) (lf 1026919677798645812) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1117010363788755030) (lf 5839167571) (lf 5839167571)) (node (lf 136356019618006) (lf 6125057697579801018376) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 5838921751) (lf 7114326027) (lf 8191327237512327004198) (lf 5838921751)) (node (lf 1531963) (lf 8456454198) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1130514566271811592) (lf 6510288969) (lf 6510288969)) (node (lf 3440925) (lf 891787499989942280) (lf 3440925) (lf 3440925))) (node (node (lf 10805829787) (lf 85770363420700) (lf 972885278631592004) (lf 10805829787)) (node (lf 117111478853765) (lf 1035930177333149754) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260004) (lf 137999447556128) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 6051225692985136201750) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 963869285632622644) (lf 7305649331493499338784) (lf 4630618117)) (node (lf 58827831877675) (lf 1035922480751755308) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 963886875604074580) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583965233) (lf 1130534361910591562) (lf 7583965233) (lf 7583965233))) (node (node (lf 1433735) (lf 109960491778120) (lf 8781532974780047196196) (lf 1433735)) (node (lf 132503030849709) (lf 98964503085108) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836821) (lf 136347495776346) (lf 14832836821) (lf 14832836821)) (node (lf 1941725) (lf 7305658325498614562824) (lf 1941725) (lf 1941725))) (node (node (lf 5973155849) (lf 1117019160754192486) (lf 999892582744703018) (lf 5973155849)) (node (lf 69823216705591) (lf 136347495776310) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558295504352788506) (lf 1130512367516958732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506477) (lf 6493929530858903093260) (lf 3506477) (lf 3506477))) (node (node (lf 88521290514576) (lf 1080949680932519964) (lf 118754235842640) (lf 88521290514576)) (node (lf 98531217821735768226848774) (lf 954873079279550536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 1130534359360454692) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375461) (lf 738672809240461334) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122439) (lf 109960223064118) (lf 8191183119025716002848) (lf 1122439)) (node (lf 24741897609229) (lf 7527172400960118521908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 1035944470984310868) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007267) (lf 7969624018563054534664) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 1026937269984591883) (lf 792724799251415078) (lf 5436219409)) (node (lf 837768498751226002) (lf 109957605818422) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 1117024657037197408) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227907) (lf 7305703361494888349704) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 6641602571436743295004) (lf 7453367412465659838520) (lf 102814874558611)) (node (lf 12752126112) (lf 8486421110491804434490) (lf 12752126112) (lf 12752126112)) (node (lf 14967029918) (lf 1130514567211335702) (lf 14967029918) (lf 14967029918)) (node (lf 3506491) (lf 7453223273088327909388) (lf 3506491) (lf 3506491))) (node (node (lf 6778363941) (lf 1080958476085542956) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 1080973869248675912) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161893) (lf 1130507971483648042) (lf 7584161893) (lf 7584161893)) (node (lf 3482023) (lf 8191147084731138834454) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 8456159243) (lf 6494001601647080685604) (lf 352267)) (node (lf 792728653582860428) (lf 8412670159695316156468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 1080981565830070358) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 6493947543058389352456) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 117656804900950) (lf 855775195645329446) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1035944469373550646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 1117024657037197418) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 7305766411889671651336) (lf 3211535) (lf 3211535))) (node (node (lf 10805813389) (lf 85770363125788) (lf 972878681561825336) (lf 10805813389)) (node (lf 1613893) (lf 1035930175722438714) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 137999044706330) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 765688909446594572) (lf 3244363) (lf 3244363))) (node (node (lf 1368103) (lf 900814491930394668) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1117002667207360584) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 1130525564072607792) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 882787997316579350) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548871) (lf 963856087935844363) (lf 909809593470238742) (lf 548871)) (node (lf 126455045701766) (lf 918828890439909420) (lf 126455045701766) (lf 126455045701766)) (node (lf 110514274869385) (lf 963882476483821644) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929895) (lf 1130514569493037112) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 954865384912748602) (lf 7453232293481722200100) (lf 1663115)) (node (lf 1433647) (lf 8412679166894570913844) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 9150611998930776129622) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 7969687068957837836296) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147990661) (lf 7114276871) (lf 891803991053746214) (lf 12147990661)) (node (lf 3825655861) (lf 1026938369496236086) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 1130485978969063432) (lf 6510288983) (lf 6510288983)) (node (lf 3227927) (lf 7305793433487435923464) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 900805693824106524) (lf 7305793463174249873470) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 1026922976333529146) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 1130494776672829472) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 7231952416195958210572) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 7231952423892539605018) (lf 1335435)) (node (lf 3825508361) (lf 94566456442924) (lf 3825508361) (lf 3825508361)) (node (lf 99740291233317385855918090) (lf 1026932873683042380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235950) (lf 1130525565414785092) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046286980775231620) (lf 954873081225707592) (lf 8781442902787499622436) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 98964503003188) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 136347495694426) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543862660726840) (lf 7305649318299359805448) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117658348609670) (lf 136347495694347) (lf 7453277332776530870314) (lf 117658348609670)) (node (lf 105015911276715) (lf 136347495694390) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043081) (lf 137997836943368) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227943) (lf 972852292208951304) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 85770363469852) (lf 999907975236288582) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 1080966173606936634) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 1103483074781839396) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490135) (lf 6125039690877872898070) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 1026919677798285323) (lf 6789149504627947126816) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 900818886352879668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 1026937269984641108) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175186096) (lf 1130525566756962392) (lf 16175186096) (lf 16175186096))) (node (node (lf 7600842271574581133446) (lf 112159514902604) (lf 999889283538616356) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 918836583665713206) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 125351439925344) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 747672311913824264) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 32437673631771) (lf 136347495776267) (lf 972874282441506864) (lf 32437673631771)) (node (lf 11732696719070564040734) (lf 7527172404258653405242) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 675616916899020812) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 7896017206044386557996) (lf 1071975465952804952) (lf 11476967587)) (node (lf 118211393167559) (lf 963880278534307912) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539301) (lf 747680006884605974) (lf 3539301) (lf 3539301)))) (node (node (node (lf 139273) (lf 6040240139) (lf 882793493264105504) (lf 139273)) (node (lf 1351106279510409228) (lf 8855337974269622157364) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449747535) (lf 1117009264277127252) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 6124994647185017716744) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 116556688949259) (lf 7010591501604692099110) (lf 11879456905)) (node (lf 169328347856932) (lf 109959619084342) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976631495) (lf 1035953267077333092) (lf 122609976631495) (lf 122609976631495)) (node (lf 3350935) (lf 792708308187611144) (lf 3350935) (lf 3350935))) (node (node (lf 837756402512576650) (lf 9150359765465805717532) (lf 8781532985775163473976) (lf 837756402512576650)) (node (lf 5033730115) (lf 954865382027067450) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1130534358420930582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 8781388846397831544844) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 837764094731173932) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 9150611991234194735176) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121098345) (lf 1130522265135022122) (lf 8121098345) (lf 8121098345)) (node (lf 3539315) (lf 8191183113528157863958) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548899) (lf 810742494416699403) (lf 8191327228716233981974) (lf 548899)) (node (lf 3825524773) (lf 9150539918246993887276) (lf 3825524773) (lf 3825524773)) (node (lf 972888033719779464) (lf 963882478899740748) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438324327) (lf 1130534360702631992) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 80999653353768227677749252) (lf 102260621656075) (lf 747687705076613156) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 963869284760207412) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 9150621006130030886998) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 6493974564656153624584) (lf 8523800631) (lf 8523800631))) (node (node (lf 98966516678788) (lf 136348770959450) (lf 8191264187117543702566) (lf 98966516678788)) (node (lf 8120639543) (lf 1117010363385823286) (lf 8120639543) (lf 8120639543)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490073) (lf 8191237149027105013768) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 954848888949997596) (lf 8191246189211708604484) (lf 6375612447)) (node (lf 125907571876035) (lf 1116994970223116346) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339076) (lf 1130507970812559392) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244369) (lf 828739304229896204) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 837768496066019380) (lf 8191210137324945391642) (lf 1597603)) (node (lf 7046897713) (lf 1080958476085887020) (lf 7046897713) (lf 7046897713)) (node (lf 113263389532298) (lf 112158642618444) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974385) (lf 1130525565549002822) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 109957203165195) (lf 855774096133701668) (lf 1302673)) (node (lf 16040583343) (lf 9150611980239078457396) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 1117018059967332442) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 8191093033839028895752) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972959255) (lf 9329164384) (lf 7305739408983605051434) (lf 5972959255)) (node (lf 1126004372998078634) (lf 1117018059967332406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117012018962530504) (lf 1130491476795719692) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3457321) (lf 972852293282758664) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 8855473069064303984668) (lf 999907975907491910) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 918844281589432392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 1130512369127571492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 720658410730946582) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 1080962874132037643) (lf 747685506053357600) (lf 1351813)) (node (lf 783720904639398026) (lf 98963160481844) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1035944469373648980) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 6051162634893771505672) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1080976069815566412) (lf 999889284209819684) (lf 3288473613)) (node (lf 3959857203) (lf 1026922976333217846) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 126450951569504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040481) (lf 7231889363602151653384) (lf 1040481) (lf 1040481))) (node (node (lf 50031738740763) (lf 1117024658043895920) (lf 1071953475720249392) (lf 50031738740763)) (node (lf 105015844126878) (lf 900822186498523194) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909938767) (lf 1130494776001740822) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 8191048000041778364428) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 810742499382820908) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 109957605965896) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 137999850012710) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359083) (lf 8781397859094644441110) (lf 3359083) (lf 3359083)))) (node (node (node (lf 900799099506311300) (lf 9328918582) (lf 87967910199328) (lf 900799099506311300)) (node (lf 95119232770189) (lf 918833286070501428) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 117654858448982) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 7305586267904576503816) (lf 2056371) (lf 2056371))) (node (node (lf 1237139) (lf 117654187327499) (lf 828753596270444582) (lf 1237139)) (node (lf 12416622757) (lf 112157300195382) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571270) (lf 1080989263351119972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178765) (lf 7305739390291907379208) (lf 3178765) (lf 3178765))) (node (node (lf 156132597514252) (lf 810733701276532764) (lf 891813888269008952) (lf 156132597514252)) (node (lf 14161584323) (lf 963872580879171642) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 1130496975293464602) (lf 6510288977) (lf 6510288977)) (node (lf 3162439) (lf 747674510937079820) (lf 3162439) (lf 3162439))) (node (node (lf 125906229436549) (lf 8855274919476792344620) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 9150620998433449492552) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098570) (lf 1130504673351368752) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 8191210135125922136086) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 918828887084204043) (lf 6272631660065350516762) (lf 1204357)) (node (lf 3288653833) (lf 8486466138791496826924) (lf 3288653833) (lf 3288653833)) (node (lf 118760746287240) (lf 112158642487372) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438291535) (lf 138001460625470) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 86321394720901) (lf 1035930177937129530) (lf 7969759141945038684196) (lf 86321394720901)) (node (lf 4228243495) (lf 1080962874132348980) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 117656200757334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 7969714090555602108424) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087519223940) (lf 125351037239307) (lf 999890383050244134) (lf 954862087519223940)) (node (lf 991289) (lf 126450683035702) (lf 991289) (lf 991289)) (node (lf 5973385289) (lf 1130507969201946632) (lf 5973385289) (lf 5973385289)) (node (lf 3277083) (lf 891787498379329544) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 9150548916650155622428) (lf 972885277557784644) (lf 4228112407)) (node (lf 117111747322053) (lf 1035930175990972474) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497681093) (lf 137999447359520) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391829) (lf 909804097522712588) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 954862082686615563) (lf 84669375315994) (lf 2483101701)) (node (lf 10920940896786177097736) (lf 1026915281496997932) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535388921925) (lf 963886874530332756) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210993) (lf 1130522267282505802) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433739) (lf 1035937874518523976) (lf 7969876235535350530084) (lf 1433739)) (node (lf 7583703085) (lf 9150620987438333214772) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 1117019159478976602) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056429) (lf 6494001586253917896712) (lf 2056429) (lf 2056429))) (node (node (lf 3825475593) (lf 125352782102539) (lf 909820588586516522) (lf 3825475593)) (node (lf 9224227823600260169882) (lf 1117019159478976566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224275530) (lf 1130500272888872972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375405) (lf 6051207673089068548108) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 1116978477548781596) (lf 972888577166475338) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 918844283602698312) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 1103503965503078436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 7305649325995941199894) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 102258474139655) (lf 792721502327144480) (lf 188423)) (node (lf 1417261) (lf 7896044232040197341236) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 116556689047636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1666396739890462770) (lf 7231754255613330292744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 963886874261880843) (lf 765703203097755686) (lf 5435957257)) (node (lf 12148170899) (lf 1116994970222805046) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 131948912394336) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 7969759126551875895304) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 136348502573176) (lf 855785091249979448) (lf 85232590957989897477251082)) (node (lf 12416589985) (lf 900822188511789114) (lf 12416589985) (lf 12416589985)) (node (lf 105785658223678075989245982) (lf 1130507970141470742) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391803) (lf 6272631652368769122316) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 94564442882092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 1026930672914923592) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7047274569) (lf 1130534359494672422) (lf 7047274569) (lf 7047274569)) (node (lf 3539307) (lf 7305703369191469744150) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1138699) (lf 9329000502) (lf 999887085186564128) (lf 1138699)) (node (lf 130304007577765) (lf 918833288486420532) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1026938369496318038) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 8191029983444245594120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 117654858416139) (lf 8781478932684030279718) (lf 10403111059)) (node (lf 31339772698647) (lf 116554273030198) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 9150666050922397696102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293453) (lf 8191183105831576469512) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682651) (lf 85768349859868) (lf 972878680488017976) (lf 121506840682651)) (node (lf 15235342531) (lf 963872583295090746) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 1130511268944838682) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 765688907835981836) (lf 3293511) (lf 3293511))) (node (node (lf 1026919682161262724) (lf 900814489917128748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745221) (lf 109959619362888) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177957) (lf 1130514568956166192) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 7453367393773962166294) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 94567328907308) (lf 7453232287984164061210) (lf 1204359)) (node (lf 7046750217) (lf 963864886713696300) (lf 7046750217) (lf 7046750217)) (node (lf 58829979639883) (lf 1080976068271931468) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 1130534361105285182) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6346382602072256233604) (lf 1080966172666970123) (lf 7305703376888051138596) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1035926877187604532) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 125351037239386) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 6272631650169745866760) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 131950455947360) (lf 972868785957175334) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 125351037239350) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 137997836746760) (lf 8120967257) (lf 8120967257)) (node (lf 3490077) (lf 8781541966586139164680) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 1026906483659112476) (lf 999906876395864132) (lf 10805829783)) (node (lf 125907571875973) (lf 1080966172667363386) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 1130534359092019232) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 7010456384819777716246) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 98962086723595) (lf 7969732118148251156512) (lf 4630814725)) (node (lf 58827831894059) (lf 1080958476085968940) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104516) (lf 8855401042256591503444) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192107185) (lf 138003205521488) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695879) (lf 1080973869248479243) (lf 7969885242734605287460) (lf 1695879)) (node (lf 16174686383) (lf 9150666023434607001652) (lf 16174686383) (lf 16174686383)) (node (lf 14564368581) (lf 8456585306) (lf 14564368581) (lf 14564368581)) (node (lf 137455329968348) (lf 7453232278088559411208) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1261056277933719574) (lf 126452897923174) (lf 7010591507102250238000) (lf 1261056277933719574)) (node (lf 69823216705583) (lf 8456585270) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 1130514566540247052) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 7231799293808627335180) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 1116978477951549468) (lf 1071975465952673872) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 9150539933640156676168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 1130496976098770982) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391845) (lf 6272640665065582018582) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 109955995058187) (lf 828750299346173984) (lf 1237127)) (node (lf 26941055082509) (lf 7822320306140008218676) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1080980466318524500) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 630578721601978376) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 1035944471588290644) (lf 7969786164642314584102) (lf 9731940489)) (node (lf 1482805) (lf 1035937872303685686) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 131949851967584) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 7453277314084833198088) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 7379472334386467536924) (lf 882806687403638840) (lf 6862900449933387776138)) (node (lf 104465954111648) (lf 918836585679126586) (lf 104465954111648) (lf 104465954111648)) (node (lf 14966964382) (lf 137998776270870) (lf 14966964382) (lf 14966964382)) (node (lf 3522875) (lf 738667310071709708) (lf 3522875) (lf 3522875))) (node (node (lf 6778429477) (lf 1116987273641377836) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964805) (lf 1117002666804510792) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 1130511270018580522) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 7010591492808599076886) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 9329164342) (lf 6789149506826970382372) (lf 614411)) (node (lf 1062946280693907620) (lf 8486457135990288580660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 1117010363385905238) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 6789095448238279049224) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 117656200593419) (lf 7305793449980110340134) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1080980466318344246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 131949851967594) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 7453340364479616499720) (lf 3244303) (lf 3244303))) (node (node (lf 14832378013) (lf 7527109337371195686940) (lf 8781623057767711047736) (lf 14832378013)) (node (lf 46734412161093) (lf 102261695660090) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 1130525562596212762) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 7453277316283856453644) (lf 3260747) (lf 3260747))) (node (node (lf 6912663591) (lf 918828888023990316) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852041) (lf 954875277229064268) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 138000521297968) (lf 15906676909) (lf 15906676909)) (node (lf 3539327) (lf 8781532967083465801750) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p40167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6f7c2ab257108861108d13044e37ba110c2230442345296ec6b70556206413f86b5069e4b6e015929b005e030c0d781ab0866354c6a68d491aba358c12c85ed0a6a288a966d2cd1aa14b5e0708360a59b36246ec8d6f1bd2378c06c828f00f603b4003c4730a6a001a40cc6b525b507ee35b86b503f64b34040881910360aac96b827f25b7073412a52d98b4a0efa96bc81910360d4470780611b7a4b349468227255a34a240dc8191b7a4b349468dd7042234a402091ee90334b3494681fb04ea012c700881b01764b5c6eb821710314b5e40d92d5818202ec94152d382ea4b0240dd2cd03f609d470092d31a52206c6cf8353045a383a969d2cd00964aee02e92d290374aec05e881b25aa34a240dd2bb017a206a96ad2cd00964b4e946806aa5774b34025928d257647bc69452cd83f61adc966808525a54b360fd86b7259a4b4e14181fb25960d546cf83511c1e04dc69492d1809e4882967c7f90e254b360fd92cb05421ad41348255039a375c6de81fb25960d441078e0ea5971adc35a8281050a02141538a12a5930a14509c1c704a907ee9588ded03f6284c1aa8e0104b6351c07092b11bda284c1aa8e0103f6096c6a3808104b236f4025817d013d4b1e21a921b089638cc7148e4506ca0f7496286e31c954b16231805b032a02a437d86ff0dae1b7c3c58773092215241dc52c38e261dfe3fc86fc8dc711dc2af400782aa1c4c38b86db0dc61bf43bf80a9000e108a93fc7170fb21dfa509ca131b3e4a4470781371a52010c93f806aa53f02a494f8722a5831ad495fc08302c54a6694c816b0102351a95ec6b525670d3c15083609427284c02e80bd1a520d4c95d8d9e94270d4c50983511c01284e9588ded03f609646de825b1a8e284c6cf92b31a524aee95c81ab256d4ae635a834ea56f04ac6b352b380964abe06f806aa537069c93a4a1383f64ac46f680b101820a84700825904b636f46a3804b06a6367c40c881b82564aac6b3481980d634a20fdc6b503f64a441a780b1103107ee0fd92af2565206615582a11bae380410b820d1a5236f4022806a83f7206c40c81fb256237b43368663015e06bc0d581a70342392c6b38d8301da4a6c71e921b1c6613e42668a12a56b1ff43ef52b38cda198c0d781ab034e392c6b38d830a6a38f490d8e3309f2133450f52b18d6a4a76042929ca407021c90152af8cda198c0d781ab034e392c6c185510a9614d471e921b09f22852956c04100d54aae0778120a5531ad4953c2a1069d4a8635a92a0a53b0a9c12841fb8d6a061c94e834e83e707cc00c81faa54b102c94052a381064a8294ec187016e031494e86b5033206546b38d83254303dc0b3529f8fee1bea94ec55f1c954a6e6c18d9f25324a5403d86b50a6a288c4f3823f02aa1c4c36d86fd0152036c722529982d205ac6a392978092027a94ac46f08d64a4e719921b1c794a4635a80bb017a0d3a947d2831b794a3635a928b815e4a26058834ea50f0184942c2ab25070714101528180ba01c293fc0e706c149f6031836b24dd49ee00d802f03e149de35c866d0cb649da93cc0e500d549de1cd84c2a4eb1ad4939c08302cd49c623d855ea4df19b433183d307aa11ec279526d8cd6198c2dd526b8cfa0e5c29f84c2a4b7496c3aa52698cfa149435741d1839e074433b5267823a07fc7e447f38cf214a435546eb8dd61fca932c14d02d9498e3f687458ff61d12930c691076a133a92fc0c50ac1497690480308e9f1ff43a7525b8ffa1d0a92cc49f0961495e08e82fe8fc31f8432b471d8e3a1e663f78798a4ab19e4356470f8dd61c3a3d4c0690a1639d2376c6ed0f5214da929c04f03e9494633c86970d5a0d44323475d8f621eec3ae524f8f2a49363fe87a8a497053419252498cf21aaa374c7a50a6e1ba43d652478cae1eb43f787e0a48b1e543d0c7fd0f41490e35a833106660b6412752418e3a1d1e3f78746a47f0b1c15f80c6a47b00ac0168586a4770754154824ea4731a542839237823a134291ac66b0cba476a919c2a7049948c6152824ea45f14fc2fe83a108a548b633d859b0d7a130a915c49d095d48a600b802d0751489e0e481c7066948961988335244702140e382a7049d488602e80e700d5487e0de81a106b1487617680f3021d10ae1b9842aa437021c23a83730865486690c8f2707ce3c6290cd2111e560fac78b5217821e00ac0fb43358d6a0cd290ac4eb0ab5484e05980c3037948461fe83e51e39483e03183d30d360f42036c05d01ca01b2906c2d305e1482e05c80bf006148260e481cb0ced481e031847507a148160438d23240711dc21952018d3215628ffc2ef021d47f603186ab0d2e1a641ec51fb8c82192415191f988fe031a8fbc6650ce213ca358c6970d6147d62308494a3e7067c0de51f181ca47be02e806aa3db039402e91eb881601b23dac7f70f6947a607781108d6719e435951e78d6a2e8a8f2c05d01ce01ba8f1c49123c31dbc27bc7f70f1510ae0438475085513c627b866709e1477e68e85351a4515760d181bc8ab3157406185588cbf12a425586750cbe0bc48eec1ef03ce00c28edc5430d7d47661548250a3af1fb43dfc7fb0f7d475620e853c81ff03fc0b045058a0a314c2808c7c8a0b14142888c3ea3a712942538030a3a30734152820aa39f15248e6c4a10a6d472e244848d1841) (ReplayFast.packedGroup 6 0x1d4c3ff82fd03fa07fc54a8ab30d9218142dd4a95952a152c550539585a2196c33586b7272e3404186939f157a0c8c3aa87fd0e864e529cfc94b129a4e6403bd39b1aea0d4c94680771ad24e7609589611a114e6e35a80f126c2059493a938d02e6041c0578d8f00d604ac68b539785a20c2c19187550ffa1d0c9cb93999c064d846b953978cb619ac35b8319157a4e5617081d903be1674675539396322cfc9c8c54b16454e3e38180a8a71b35d45218d56a7170d54965407780ee4d846a447978ff61e5a9c4c2cf05c54e1e0738960a70b10cc70a53838c722e7a4edc6b513da290419e89daa7031b4467f537f859e0b829bece1508da387a9bdc0830d6a094c128802b018249d29bcc0830d6a0d6c0ce937781e2059a9bac6d319b54dce970836094870694521537181061ad4078817902c94b8607092e0a6df35bc2f68d7aa5df0acc977800726de08541178dd4a6df0acc97780070dbe371410c8e0ca6db35b410a8d72a6d7477c68452ef8d6a0abc977834ea6cf192431352ef8dbe0acc977535f85120a2c6df535b88fe157a99dc12b1a211b7e99d82b300e24d9c157835326d236b495892e50d6a4a441a780c3035e18a4317935b1a9e36fc36f8dd300ae0a2415c933d88de11ac99e535b8566080c00c81c526b64d7c69382231b754da635a81ab069d4d9e1598071055e1ad49b2c1a7069d4d8e06f930ea6c303c494d535f844a08c46878d0d038a4d429aec0af016a4a5a99dd34f26760abc159804326b7017435b806b01664d663248628a6af189c316862f08be0ae29a9d3411b114d4617781f0a6870abc95c533b8dae4d3c95d8187266f03c493a52bb80ba061c95d801706a604846d65331859e4cda994c0c5069d36b69948d490312352a51cc1871b1206240c58d6f1486354236bc2b301b1185e02c87010e5202a430b820081b307ec0388059051e4cec06c935126a628e403f80a90df61b5c377933100660104022804725964ac4992820d1a6236b421d8092a64b4d0c9928d34a6634aec9a84a39a6a201c451c921b266128e602e8071000e07ec35c86b70cd6198c2e1864514724cc40438433085e006c1b692af08b94cc610c8e3a9473017435c86b7016602e4035801b0082011402392cb08ba10c4999933114714d4e22f846708da11cc23893531c5e4d560d7855ea6a7486c71a535180e24d3e10b82191a4d4d360958d5ca69704ac6ad53499bc6486c6f053418256354299dc07103f64d041a9933aa68f03540678d04a6634cc46d85345841a085c686534384be096c6d1534186a6017402c828f268201ac06f92cb1a5e365c95880790dca096c6c45341808a08346c2533fa55a34ba99dc2171a154ce668e921b1a3501c603892f780be01de0d592aa80e3001c03b86df1a9e01c40c5933880ef1ad403b807b00fa35b46df81a725ed1b7e06480d51a1e017499d4071800e353c02b81fb267e0a3c05486ff0dbe1dcc038933986a6361a038c057267e04ac0978d0f1ba2017402180710812102c8f78dcb1b9202bc0598dd506ca4ce42d383bea67f11b4238933d9b9a486c6e552ed80ae02a4976811ea67703540678d0f255a34ca99cc4c5099a158c6e9533785c2496c19153358ffa1d52999c5a90b5a38c2998c25704b24ac46f1532f81860d3a996d21b1c594cae06c80d51a154ca60c581911ad14c9e2af8e0aa64b09646985323967e2cec3058b32a64337342d68e2a8de31fe4378531f9ada35ec2d6921b1af14ad632b92b50f794c763608cbea637182c3038cbea633012c04f531788f6485251fc609197128e651c8a3d0c1228fa98ac18902d602a404893138df61fdc3775311809a028a987c0810082027a986c6b5173a18245cb49af8d6a32d45cc814d135d4c2e23684711c554c263bc86e781521b9c38253078dbe4c1637f80a8a60702a41dd86ff26031fa43b952ff80b2016c6e552fd847a2e6297dc369099a0efa97cc5ad07754bde93a82a725eb00ac12a52f388da11c4978cdf7243637d2950c5ed06d214d42144a4381064a8251fca3b147e183c52152dba43638ba3a0c6b525b51b9606e84670dc90ae615c80a88db71d042338d1e800f07ec00386db25e14b6e0d0834e944713142ac4961808601aa036c04300d91b6e96592b10556018435c86b506a64a341a78203016a030c0c381af034e006401781bf038a061421992db0db6362c6b88d371b4a37646fe8df702d614d412e89608db7015c9798a230db6096412d8d309447015c5118db0a5e71ae40c28d351b4635bc6c48de31bd2097c0b5853512c14b6e0d580b525624b6c6a84007855601849418006a5e337bc977c1a106c14bb638387e90dfd1d0614792e31a3e1b96054863905731c0c15c86e50e814bae0358d08a5d316e410252e78bda3572972c07b00fa35ba971c0dd01aa347a970c08102fa4a5a96fc04125bb01840354007800e4b36155927f80c2080a003c6b70556020440c827f03f60064015802f253637bc05780c3030e06bc0d080a3013e10cc21a8169000e06ac966400780564a6c0df80190d6e0aac40c827f00c201f414a92dd00ae001c5118d711bfa37dc07684730a6a17b4213927f02a91c5e3ec87169447088c12c86db00d6347236dc29500fa11b42f68a2304861cc436d86fd015203646b485351b35001e6d28d6b1b0a36e46d880ed01b2)) (q (ReplayFast.packedGroup 6 0x95401781c7086636846e68535163a0bd46e28357044637029ebc217043e37fa8ffc04f23fd4f4e12b935ca79b0c7c1a153c3806a4f0a9e5c5a50c594f0e0b5808ea77b37b494f8dbca74b18b470053a3833a4e8c9d293c3274a06740d48a430186030495e93cb279a4ef4239846508de4a549e8c62d0b6e38b29e6c6630cda01f403f8d891bc64d2490d84cd09f237942b588eea77b4f349d2819d257a4ef29e6d3a5033a069c0c380b500aa1ad49e88131025636346c793d3052600d407880a902ca1bec0b487f70dde023c12b825d279a36129eac293051237c29e9d3711a5d4f460ce93cf81a6035c6cb53cd838a4d460279350a79706a49d2819d276d4f2606180c108d211b47178e4b278f16dc31653c58bda38e29e1c12b1b0d4f0614d8deca77f377417a8ddaa5b34af496a8da28417030c06080bb016a385490d84331c2600bc1b184cd25b2082a9dec12b1b114a3e06080bb251d4eee0958d9ea74b290c6b293a50462354a9dcc3e307754ea62d28204a74f15ac24b53a594864e8c6a780bb064635341158d64a747051403b819d0352069c52181870186030405a80550d6a4e8c9d48d4b1aae358c0698297274a4ee49d39371015234ac37d86ff006a1fdc3f486ef0e4e08446a6929f1aa2070c078820102ca16940b4862d011e359c11e86c715b14ee60d3819d06b94ede0958d9aa76b11cc94a53b39b2a486c6c953a9843e4ea29d8d29f1bd54ebe6c4929f1b094eb60698d9ca75306740958d9ca7474e8c9d453ab843e38729d4c19d034e0d7452181a91ac64e940d38d57052e06746a580d3030e030c06080b500aa1ad49d380a90df61fdc37793711a5600d4078816502d2024421a842f1aba10e46af53a780fa01e46a893911a554e96235846f1aba486c6ad53a3833a069c17c93a18256363a9cfc6b505424d923bfc01101521dfc36c4da58e06090439ac7b90e69284e35a8da51bb20214509539d854618b29ccd3991b054a7e0e3929ea737017c0d684df02454e6618f8deca72f10cc6fb476d8fd21db29cac1c705014e4e3b28778a723020435a826b04a1498e931937ea71b4c4c0545379809609bc0e381f0a6db1bf405452c3863e02a4961815289ef02a424b84f70df54c9e1518640a5d7376418f8df0a57b02143fd52bb871e477294fc6b5010a09a41294875913621d2942c31f02a54a0e18f8240a4f31b4c5f052218942152429c51e78a9233326ccc0610645358603e82409657188435b864096171adc35a82850506206614e82548ff71ad440c47578ff61d5a570c05d152b010c93c4a5b80ba4e1a527c79313b71d9437c46f78e6a1ee437b494b8102038c13a93188dcf1b9c3c94819839a0a9412a47559ac61b1c6b3472f9a9a084c6b246df853e080a2a7c74902c71f74397407780ee058c3aa86b50dbe020c521937101e2059493a816902e60304061818703521bac2a78819025601a46cd93930eaa198c336833d023a0be464b8bf71b0e13e41e4820890330ce41ae86b71a0a252c17c8d0f064620646868d11050609744ed494ba726348a2a7c6630cda34ac6a58d631a0e01e4066805500d2153c4a584f9149e0cf43638ae11ace0f243164a4f99b615ac6af494b96160cf464b454f8a9e2cfc2a88b188a9f0cec19e8cbf0a92153c94f81b69137226c6a581391a0d226e099812f1a1521d66b08d99025634823aac94b067a21d236fc07706721b7c6a487551a120174021806b01ce03941ae4755826204ac6b98d6906ae35c41188d808dd702bc05d89608dbf058c03b805f01de04840cf81ad1ad235fc6be856b19b60cf459146c98dd61e72191c29f2505058e35a91e70d9e2e2a06cc2231ad501de06c80771aea1ad45bf91e701e249d40d48e1b0a962e2a03bc0d90d6a01dc52d8ad30616226c44e86b726c235cc1a88d7102c635ac0ed820d0dbe35b413f82ab1031058e9b083511ae24a34942804f1ada085c97540778d6a0364569865b0cde01dc1788163257635d20b1c6b5113622749cd40778d6a036444d889d00ed03660b183230d924d841a8875505560abc06c80708eab2c6459f86b5069e06bc9c88d7e8d930c8c0b188750cb619bc3648a4f05e24e640279361250a4db46b68d710436488468446c98646058c35a83111ae6069c9c9834f018a4c9a191cd7526f2058c1918a4f05de2a52191c30302c6196c33586b7059e0c8c3aa87fd0e860b840ec81df0b3a2caa0b1c6c902c64aec1858e02a5771ad495d835503420d3c155936126da35c295dd29106c24af415081a7035635cc6a482f7250635b20b1c6b502c60d449c6834f05560abc038936101b335c410b8d09257603629c6c16325224a341a981a7035635a49ce8d4882c74e54364938d1aea058c6f883571b1e4cdc05d80af0256258468b416381061adc35a82b306ba06740b3816325a600ac00f8017037607c403582811a2e095410b82a51b8d4e5617786c880e301c46e046c98cb619bc36482f1152a4d841a88d6b1ae208946c04a958d6a35d46d5808301e2059493a8107017602bc0358d1704563872364c30b0d911ffe3678aa08f571fec3d546c9a72a1a3c168865b0cd61adc36586c906461d543ac87fd0fde1d0c3a982e105fa077c109820d0ffe167467447ff8cb6198c3568e1d06a237fa364d3950d1e0b44335866306461d643af87ef0ece) (q (ReplayFast.packedGroup 6 0x1c141dd80a906c60da414993978866378a27bc56b09ed4b6696c8e1d034206ac6ce812b1ac94b6606c92d9272e363c0cf8d5702620d5c701539781b20d440d081ab1b1b36340988d4aa70b4f9c70d81a11b354b6696c8547035e4bce09593e8a5b3036496c8e1b06a204dc70552d987de030c06086290c5e18b42d2805525e606ac09592d8a5e7030c05a8e170ad6125c3c787e90ee60eec1b1836927094b660d980d9274606c46ffc3511b1704dc6aa40d981b237fc6f881a10356362c0958d529bff036406180c10d6e37fc97993591c0137fe1a192bd01b237649d18d71063e030c06086b51bfe37d490d8df7278e380496ac5ed0d862e8a947c293063e003400781590842091a6ffd3a306864af497280d91bb20a4c0c3805501521bfc3f48773018602d46ff83ef251e0eec1b18369272d4a3e06180c10b4a169c9d24203886600bc1014b77899a1b1c5bb40d98186030435b935927ea4e8c1a192bd25ca0154003929501b24f9c6c78d751c3e377470d819f1aae4ecc10540d98686001c9fa928f0c2e03641ae461788da185a06cc1a306864a3c06c86c725aa088c6dc40d9a7460d0c95e92e5000e4a540c3805501521c043ec8763068a036411192d881b34e8c1a1831f25aa0362947c34304464a3a9dcc0c3016a015471c921b086638bc1b1836d2771185e30b847308e2068c96d53f3a43638e2105c18727e602a437f87e90ee6082a9ffc4cd25d94ff61a192bd1bba4e8c97280c3016a015401b81c10022090c1b185ed27094fd60d983430186030499e8629000e0d72985d30b1c6611a471e53e99c3606b46ab53ad8df602a299dc0651bd206b499d8d50a67b1adc3245295a7aa0a346ee43438686067c9fa8d8701a64e8c6b6807b27d2061c02a93ad1ba64cf405486fb0fee1e2c06180c1252a18a43178dd51b9e4fee2b58401092d4fd69fa93ad27c14fe60da8552a7eb4fd494a8343033e4e8c10b8211043e36746c08dff01860304316866b0cc61ad42df8dbb1c86486c94f856b1c7637ac29a93f7863e2de29fac34303564eaa9f9c46b08de385490d8e12a7d30d0c0d593e9052e4eaa9f4c3430356371c149828d1b7e370494f8dd50456368294ac34303564a5497cd2f905320a6c6e352f99bae0a5c70f5295a7d20d0c0cf81ab275a030405a86b525f2375c6cf8e1f1c964a546f68255038e08446de5295a746360c03d818700aa4a5405486fd0ff21cc438980c3015e02d418f81c30482095c94c815302ae003429a8e3d243610bc2198e33086a0db471483e3258a391297cd3e9068606ac9d693a325f2374c70d8d7f27e637a418f93f508da11c496dd2db1c714fd69f98de903864e8c6bf807b030e030c05a805501521bf437f87f90fd21cc43b982470bda38e490d84331c5e0d8c1b685ad27734ee471353f3818202d435a825527df071c1088db8a5f30d0c0cf81ab06ba11cc9f493a3030e030c05a805525f201dc6b693ef25ca35bc9b780a90bda486c21986ff263e35e41b1836d0fd235dc3b993b8a7df4e8c9e1d29f042235aa97cc47327d20d0c0cf81ab030e030405d80b500aa1ad403d80a90dfe1c043f487d90ee61edc97c93ef2786363c6ca8d890d8e14d412a85570056131409253c388e64fa40c3805500f602a437f87e90ee64be49f787010fb21edc37d87f70dde0d0c0d580c1016a1ad49fa86c727e614d46f182512722095c9e18d3ea7eb01ec06080b50d6a3774128939104ae4f0c69c53f38686067c0c385530ad637949d180c10d724e440c281b513394fc66ee8de30d8e14d465c53ef8186030405a80550d6a1064219802f06c60db412a8ddf1b7e4fb49a452f9a7d24be29f6c5ad27714be605a80c3068606ac0cf8473030e015403d80a90e021f643b193ef08660d8c90d86ff0fd21dcc9f68d871b2e364c1f492f8a7db0d0c05a80c3035611cc0c3805500f602a438087d90ec64fbc217843524361bec3fb878b27da385c709856b07d212429f7c18727da4ecc70a53ed8d8e0c7c1a253198d6a4c646c753eb8bda2dfa9f4c343033e4f3a98ccd95063e17b429a8b7e86870d0c98c53d981ae357a9d9c535263b17b498e53ad868606b498ccd4f043e35923a0cd670cd6198c35a8247172e1cc42e187f924361bf46ae846d01510d0e095931906861d0230bc46d08e24eca1a1d3a3043e360410f8211042e0be414b81870186030402a86b500f64f646c593ad275e070c18f8ad906861d843b187e90fb21c9c30b82012796367a9ecc211042e086c17c81a327c203049ec831f14260d5c9edcddb253e36a29ecc6b527b22b2a3a0d3192756030409593190e824f6a9f3c1a3035e363a9f2c5a91c394f8e70d87411b354f8610f8e48a7bf070c18f93dd84ae09029edc21f1b394f6635a8ad90a962b3298cc12b1b0e068c6e9933d01821d046e393a31ada01ec0c380c3016a015435a93d91bae18a431793191b7e094412b82c31b82035414682b8a63303040958d870e82371c14980c327b2375c314862f0346374c99e81b9263237041ab81311b894c669d18d6d00f6061c05780b500aa035415c825704b6096469993191b414f660958d870346374c060811b0e82371c33193a31ada1ad433686c727b236fc18f8ad9170a14d46e6811d243613e45bb53d98256361c0d18dd301821d046e386c7274635b406180b50d6a) (ReplayFast.packedGroup 6 0x19b40d981a103464e146ee8e1f1a76355c27c84cd1c2a17b429a8c6e8293052408d8b7706760c8c9d18343257a4b940c38055256e37fc05492a10766198c33684f9036218540fd4dff82362ddc06c93a306864af497281870dfa1fe4389815501da355c6ff8d4aa56f046c5bb833b06464e8c1a192bd25ca061c02a834101523634950c1af1c4b377414a8e1e9b1b0d0c95e93a3036235660fd829526a50d065bb83410a8e06bc97993e68683046c06c93a303620d446c6812b02360cec1a180c3018202ec05a8d630a6a3574219834106da356208dcb7706760c8c9d18343257a4b940c38055023606ac9f48ddd1c3e0a5405486fd0ff21dec69d92a11c2934ee9d18343257a4b9419d818700aa2ddc1918e1f1bba0a5405480c3018202ec05a820b88660d041b68e1082932ddc19183b327460d0c95e92e500aa198c336814d029234ec0d9819f0342068c9c28d5709f2377470f84cd052a31bc2f6820a8c2b0a546a88de9099a31bc30a8c749a7734ec0d580d906a2362e6c6812b1b1534ee0b48b7706760c8c06c93a306864af4972818700aa377470f8d8f052a05ac0548d390dfa252c9ae87f91b56095c36c873127f92dde19d832307664e8c1a192bd25ca061c06080bb00aa1dd405486fd0dfe1c043fc87e90fb21c4c39887730f6e4c6469d819f03461d5471292b702a62ddc00580ed0482095c97492e11a9a097469552b78346067c1a192bd2746030c05a805527320c7c95b8de51aa237a46f183e9099a10cc1b183b88eab4b9435a93b3170a05640768754a7674e6418f8d511bd21b1c26685569c4b4e8c1a192bd25ca0cec0c3805506461dd40549319029a389271fc0c3015e02d435c86b7013e029400d804d0866114a712c0bb01820d0c1d9832327464af4972833b030e01543ba80a9263234ec0cf81a3280219b433184f927660f6c1f683e91c7e389425f852aa7674e8c1a192bd25ca0cec0c3805506461dd405487010fb21d8c37f87e90ee6030405d82090b4a0d141de855127652dde3368663076613e435a8ded1aa22ddc6f4531986760c8c1a193a30186030405d80b5277210cc1a0836d1aed34ee9d18343257a4b9419d818700aa0c8c3ba80a90e021f643db8d3b1bda37946c49319267637a4363856b0aa534ee69d93a306864af4972833b030e0154191877501521bf43fc8713063e054c00693f507de0fa472153d3897e14ca98cd3a306864af4972833b030e0154191877501521bec3fb878b018602d46f28d8907d24cec6f485350ad6378c2488d91886a10ba69dcd9102d24e8c1a192bd25ca0cec0c3805506461dd405486fd0ff21cc438980af016a4f4c18f940302b24c64006800b1a76090412b809f27ea0fa46a053d382d24e8c1a192bd25ca0cec0c3805506461dd405486fb0fee1e2c05780b51bca36241f4816b1a6a01240508435036a12426c8c16927460d0c95e92e50676061c02a83230eea02a437e87f90e620534a0193191b22000c01b8da31a624f4c1205405886a12426c8c343257a4e8c97283230eea0cec0c3805501521bf43fc8731029a500c98c81691b2206b49d18343257a4b94a03812b1a5e3624a028d84a80f35446958d4d280b4d749eec1c127b94c660b58d891b0a070412e82409b230c8c19d93a306864af4972818700aa1dd4054814d029605a437e87f90e621b6419c80c3017602d435c865b0d6e19b40d88d9102d603bc69d9405263247a42618391086600c422c81bf26ba004412b83690482378aa02c3430186030405d80b50d721adc0778d3b022212fc98c820308a54c6606180af016a10bc0508d3f0a6a350a69dc343257a0c8c3ba833b27464b940c380c10176014402494011a7536461a192bd06461dd419c833b27464b940c380c3018202ec05a8d9f1b12366ca0093191b220db4219540386860ecc06080bb25d319ac33181c525d14fd69d18343257a4b9419d818700aa0c8c3ba80a90dfe1fa43b980c101764fd2a00c05501521bfc3f4877307c60d949fac3bb2783169410453b986864af49d1939380ee4dbc6c153418bda10a299dc343257a4d0296cc6c70a6a267295bc187033e068c6a88de9099a1b1c29a85568eeb0a4c9e043418dfe1fa43b98363005e01541f193a907750cee191847108de392c0d181ad256e367a191c32308de118c72081a3035a365c0958d5e8647030c06086290c5e18b42d2834327464af49728187016a015496c83231bd6390c14983e901524e9437f84930fd210d43b9842f07760da471d4323a5b2030c06086290c5e18b42d293a306864af49728187016a01541f793a506464cec19d83bd077613341b18369086635740cf8d9486774b940c380c3016a1ad43b987750fd21f6437f870901520a4c6c48d6f1bca067c2498d51086a03b4266842f023e378c1a0833b0a6a2e1299dc0550186061c1a192bd27464b94060862d0b4a4b641f7939303464cec6f4539386460154061818706864af49d192e5018218b42d292d907de362499dc29301521c149c993b286470154061818706864af49d192e5018218b42d292d907de0c8c9d987730fd21bfc054829326754d060d69340a76701541de83bb098a0da42ac93b88647015405a80c3030e0d0c95e93a325ca030431685a525b20fbc9d280d90c5218bc05d93a704560c8c6da53a58f1e1e4c3f487650ee6)))) (q (q (ReplayFast.packedGroup 6 0xaa412a81c725424b9e35a92c5810a0aa412a802f08f210ca950c11b1b9937fe18f86169b1b16fc31646178a6a036435c86b70d6a0d0c0438479085e10cc21a802f06c60db422e86171b16379415482549b1701ec5a5c0d707d24b1230bc6b5050e0a34063825501c637621a1c6b51bc602143fd82a9067709546e681c7023708446d840d9a746036406b8d7d01b2035c1a180c301821ad408d81a103460cec996861727a22d2c6c58e1b1c72392c18f93ea9b172d2c30b80d901ae0cec996811b03421ad46c58b7f170a37fc3638d8ca5332dbc2a68b789bff0d0c06080c301b2035c19d93d11c89362e08d81a101b2035c5a5831f1c2d2d2e1a180d901ae1c1695e8de48c2f0cec06c80d7265a38d408d853501b2035c0d18e408c27392c2668d66867719b408d81a30cc6067c1d984f90342036406b8343257a4f646f2833b0d6a385c720831f099a2dba19dc343257a036406b8de50236068470b831f0236067c06c80c327b219b40d18663076613e406b80cb016a019435a8e411a82390c29a84cd07de38d45a5842f0407112c208411ba79e03661a193a30186030408d80d91af2486c9e393b881b3046c06c93a306864af497281870186030402a82030676067c0d081a3256e37fc05486fd0e021fe43ec87130e621dec3b18617278e185c90d87050c264a640768159063e356670d8b77a63a3852309cd670c26387a382cddd1aa237a46f686c7068e0d5c9df46179ab63784709861381da0c7c0ac433b8406046c9d18343257a4b940c380c30182015435a833b035e06b495b86170e0a2ddc90d93191ab21c4c3fc86fd0c2602a26acc15502ae03b418f8d568e0b185c19d81ad035e080c08d86b51ab21c146c5921b0c274b9c9be831f170a2dfc30993ba9b1738cc985846726591c166ac86170182030c1a1811b067606bc95b81ad040603649d192bd25ca061c057805501521bf43fc87130e621dec3828d8b24364a640768159063e4e8294ccd571aba4a3c9a04d8b9c260c7c9744d59a6320cea30bc0c101860d0c19d93c716ed0cee08d8343257a030c060833b0c2e4adc0d58d588c2f0cec1a180d9023637fc10193a3257a4b940c380550152185c1a881ab1b15185e38087d90f6e1bf43fc877b0e621c4c97281870c2e055c0aa800d25320c7c7098e1f24364d0470a52998e021f643db8ddd1b1237a46f686c70aa615ac6f24617830e02bc05a81690c2e1c1494c8e131b1e486c0b58e151a7217b40248427086a028294cc6b5063e4ba45c28b7f24361b1c9e247059b3e387c94c831f04ae056400582408c2f37746c48de91bda1b1c9fc433b8686046c6ff93a3257a4b940c380c30182015419d92a10f2606ac3b292b70c2b1c14054420382364e8c1a192bd25ca061c06180c1017602d402a86150342068c19192b7029237fc05487010fb21d8c30b820324364a1418f92d5068238e296ac31f0d6a4b52979cd630a6a3572942ce4b0a6a4a4a101ce2f0a6a080c7154617a7460d0c95e92e50182030c08d861503424adc0c38055034637fc05486fb0fee1e2c05a8629278e18bc7188e2f1c5a100429a84931b2238aa30ac11b0686030c0608615035e06b495b928516ee486c9e392e70256185a973cd6708da35725bbc1ad16ed4ade95b8293052a384c9e38e1ea56f4af46ee8de1278e1dd2942d2b70c2a06b40d7811b27460d0c95e92e5030e030c060805501521bf43fc87130e624a1490d93c726324bcc0a9800b01da091c9738d66a5e7185498c81af0a8e0c7c9798d8ea6330d0c95e933b1b114a166ad8de11c2603b494252b78c2a06b495b92a12632185e30b8d9ea633046c98c846708da4cb49a65319a526118472246dd8fd21b7295bc615035a06bc1a192bd25424adc712c7751c494ade30a81ad254205340b4811b01b24e8c1a192bd25ca061c05780b500aa02a437e87f90e261cc43bd92b725d2486c98c8d9f27ce365494785ed084a091421a808d04ae02946975319829a05a40d680d927460d0c95e92e502d604ac695894b280d4ba60b48d9302d634f44a5935d27ba36ba95bc343257a4d4a30ac615256e4edc6b152b78c2a14d45bb921b269a36525bbc11b16ed4a861a1811b018603049e38b77a696364a30ac343023637fc95e814927464b940c3805503560c8c18f829301522ddc37d86fd0fee1fe43c587130e620cec0a9800b048e18547178e4b24364f1230ad3a306864af4972818700aa02a438087d90ec6046c30a4dff8186030469d93b51c5e4f249f94d3ba78e38bc2328e2c96ef05a41a192bd023605240d5832305260c7c9d192e5030e015405486fb0dfa1c043fb87f90fb21e2c398876306762ddc7178e4b1b36486c0b58e391a8617b49ae825704892dde1918293063e185629a929306831b1c1a2433b82360d0c06180c10c524f1c3178e2f1b2638c49fd8e2c8647384c70d921b0a6a38520a4d3490a6a37a208dd3a306864af4972818700aa0c8c19d811b1b0635bc98c82950151046e5bb832306864af435a861502920d045bf811b035e377470f8d3b1b1b17b470a411b8c2a052435a834116fe2e1408d832307664e8c3358663036207ec30785b916f90d0608d8b77068206bc9f3812b1aad0d0630a811b06760c8c9d18343257a4b940c380550682363405443418682185608d8b7706460ecc1a192bd0cc6) (q (ReplayFast.packedGroup 6 0x486c71993b5258e362c7224dff9bfe10ca6c5c05507d2362a963c6b5173a07fc1a44d8b810e15442a583b909220d8c21a8430935f036435a92c7135e4af46ee82ab069d26be9638d8b135e0a9c14e93b79b8e085c6f849af9b1609149638e1f0c2e021c35a93b704aa071c4d792f9051e0a646e08da106a2089c6e249af810e1ad412a802f086210d40e3825104ae198c90d866b0b864ed40ca807b00aa1adc05486fb0fee1bbc3c593c52772112c9c8809d0c8a4eec2a589ad135e12549eecdcf0b5a38b24d6c6090c164c340a689ac9c3f07ec70f4d8ba58e37749ee82451bda36fc14c81490c2e021c062842f086610d41b18d8aa7bb036495c52c78c2e021c96380c5050e10bc219843506c64f8495e93dca7c3185c04392c7018a10cc01786b527c20a7412982450cc6185c90d866b0b86021c219836d085e4fa436393bb8d721adc35a845d0c8a02749dd814d17462e743038ba6a7d3375c9f3c2171c014f8630b8087258e03142198363085e10d414393dd8292362e6c58de4a58f09149db93cf258d4f6695e877506894f3e95e8de5276a01ec0ca80550eea02a438187b90fb637b436393bf0b4a4f260308208a77f18d430f53b781aa032c06b8de51bf24e446a052c7848a0ce497c86630c2e486c33585c3010e4ed40ca807b00aa1adc35a80a90df61fdc37792c70d8e4edc128825504ae00bc0e38431086a4efc0a68ba3173a181c5d3864527224ee49e2c03501254efe21a825700aa02a437d87f70dde198c33585c30d6e02549dc9391013a19149ddc9bd1372181c4d953b99a66084469853b78d8e09149da807b032a0ce497c805501521c0c3dc87db029236fc2d6861f0c6a3792963c08700f6036435a8ded04a2095412b802f038e10c46de8435258e00dc0498d46a76702a438087d90ec60d126f9ce3d0cd6198c35a93b68c2f091429a93b5032a01ec02a8e3501ae185c14380a90e021f643b193b31bc637cc70a82ab0542381a9dbc5c326422e729d9c0b70ff60a7470346178a6a38d406b82451c7a4ed40ca807b00aa0cec6f1829501521c043ec87630c2d4ea671a86b51b2a47862b58b908c2f036435a86171c4f0d3c70a433b8d6a0cea6f9c5351c7a185e18f8195052a0d02122c617048a021c90d8479085e10cc717843506c60db471383e31c8237cc23180d70c5218b431785a50926478499d42458c2e09146f9c2a3055a2d2e6fe82171ba5091630b8e4101b21ad41228df31bd24ea40c98b4aa753185c71c80d90d6a4d345a5531188c201541b49310a69b18b42d2846101ae01ec02a829301521bf437f87f90fd21c4c3988773251e4cec71793c727c2374a99dc05526230fa41dd4df38c2e1ad40428df2848b185c71c8e4101b21ad41228b4b869e386a122c61708fa38bc1f48369016602e423080d7169601ec02a8193260e37a414980a90df61bf437f87f70ff21fa43c587310ee60eec2d286270c5e124c21a841d086e10e41228e271a86095c98853078d6a37ce3fd934c9b930154237930700aa1dcc1dd83e31b92085c6f946178c2e0ab41518287018a02dc29a8e07243610bc219843506c64cea9d1c78b09254cee99d8dcf270b085c6fc533b9b164c666e592d7842e37d2703cdf7042e373230bc0d90d721adc96b86290c2e021c2178e070865185e96b86291696185c29a80d90d6a385471a933d06aa4c646ca856b11294c66948923ea5af185c29a84792631185e06c86b90d6e185c0438479085e10cc3148e0780460db499d80c68c2f185c14993850a6a06545a5807b00aa4bcc71a80ed01ae119405486fb0dfa1bfc3fb87f90fd21e2c38987310ee61c9c0a98e070c5218b431785a5272e38ac9e38dcd05f2070c1004e079c6a119406b80b9017e02cc23e8e2b07d24d2c96b82408c2f14d47038617010e11e40118432a70b017c5a580d90d721adc30b8293270a021c23c842f0866031c314836d26774cec22e53858a6a065403d80551c6a035c23280a90df61bfc3fb87e90f161dcc9c286290c5a18bc2d293971c564f1c9d0cdcd043e38ea9cbc46501ae01541f484970a920ef29c2c07b0a6a38d406b819500aa119405486ff0fd21dcc37e87f90e621c4c37d87f70f16017c06c80b9016611f471583e92696090496b815301d600349bec3b926a71314091534b80aa06fc00781c307764ea46e652d782d21ae435b825725ae027c052804d08a54b5e71a84650d721adc35a84591a7e02345b2854b09214a5e0b480b3017205ac94b8d3e8c2f14d470392e70c2e4d22703c6b51bc60cee04287fb06752d2e96b8b4b1ac64d4c70d812b1b360d4c0988e0a9bff008c0634b4b9bfe01ec703808708f210bc219843506c64d2c14382af1c2e2d2c191534b8d6e381c0438479085e1ae4219836d08ba008c9a5535d84b24bba703cdff0a6a4b5c9798e15025636541a981311c0d37fe29a86b5063e37fc010801d004602f405f8255272d4b5e06c86b525ae4d4c9748e1aa6a71ad418f8de9010a1fec154934d84aa4fbc6e952d780be37fc9a692d706454d3629a805f1bfe4c640438479085e10cc21a8363269a0a1c1578d8b1c2d4d3635b85352632021c23c842f0d7210cc1b6845d00be4d2e06c8629018e4cee0718648a633036435a8e1525d30abc1a752d7855e4da2950c0e325ad37fe29a86b5063e37fc0a480850ff6) (ReplayFast.packedGroup 6 0x4d2c2af4341832601ec1a053a1843e390a9a5c47b08fe38ca94bc24501b2157c36c829300f6064c02a80a90dfa1fe439893b925aa4e8403086ff0fd21dcc18f80c51c6a0fa49a5824104ae0314030807b0326015405486ff0fd21dcc37e87f90e264e4403d800d02a605a494b92131b294e869dc86d925aa4e829dcc24501b24ee49ad8e3c9b1b0a8c6c653b98db20a4c03d819300aa02a437f87e90ee61bf43fc87310e2609149478e0701b2157c98cc47f1c89381e02a8e068db3091436c80d90dc51b6612280d90ec61b64938930a8db34c6414d8193048a01ec06c805501521bfc3f487730db24af46f192d71bc24c5c23d8d510ac6136c9d9c1331bcd4b5e95e805506d24b5a9c2c0d90abd4b5e6f28e0787d234c651183b88db34c6414d8193048a38240a586d9048a34c46e8c0d91b964c5c23d8d4f0ac6136c0998dd09bf737ec0998d529a63036493892d68db30a6c0c983499c0e01ec06c83491b821b64062855e8db3021435a8255038e088c6d0434980aa02a437f87e90ee616b498893848297021403d80550152091406c86b5053a4a7c6c5825104aa095c0df814b24e238ac37e87f90db21bec3fb86ef00f601546d78d3d006e0d220a5c07b00aa02a437e87f90db21bec3fb86ef1a6200dc1088dcd1a660da40a54d318dfa1fe436c86fb0fee1bbc03d80551b6234c41b480350297052c0474e09853601ec0c9805501521bfc3f4877301b2378c6df932d1bc24c5c23d8e091aa14cb62d693111bc94c6612287631bda02143fd8dd7135e4f9a704c56301da0be426292ec935f37b404287fb1bae08449de476381b24d6a30bc6171c561184716461788d2118c71a441b851a0a5c6e0434181da0be49764245848a0d0420d8617048e386c4d78e08848f4c6403d8193063e091c3b18dfc912f1adc35a86390c8a2e9c3078b9e8ec708c47244247a4364cb47258e2f08e20a5402a80a90df61fdc37f87e90ee61c9c44b80610e021f643b186fd0ff21cc43c5829f1c82091c9c8d3c12675091e14a808706c6003c2188247086a4f643048492912f392c14a8e2f08e2036402a866b0cc61ad46e985c3038616b41008897077a0be426281271ac5185e1a0841b1bd2021c3fd8dd32722185a996d21b265a38ba9c8c087053a4c1a996c3e91c81106e1a0841b2633035c72052c78b4e2e5a954cdd31c9619ac33186b51c5e170c8f0c5ad172d362e14e9390883709141a08e390836386c6c58e099ba6001c1a883551c1604dc6cd4d8b868226be30b872381b24aa220dc2450682392c20d92bd25aa37a220dc2450682392c236807b0326015414d80a90dfa1fe43988dd3083637a42f6831f0386091a20dc3411ba60914725846d00f6064c02a829b0152106c30bc2171bf9106e04286fd0ff21b6437d87f70dde0d0403d80550d6a0a749c8825104aa350c12b81bf006a0d269e2808f0836052e0a580108683091430b89af06920d0439180d301ae385c9ee80068e4726bc122861706920d0470f8295276a065403d805501521bec37f87030fee1fa43dc878b0ee61f6c39180071be20c8c70b861d9b1618e41a2861c8e4709149da807b032a26bc30b83411c3e0a5402a80a90dfe1fa43b986fb0fee1e2c3918dc924361ad49f78ba323c20d16043805507d22e743038344973b0fa4043805517391c8e03d8195052a05343918dc99c2e0d449ee81371c111c8e02a80a90df61fdc391921b2772015405486fb0fee1e2c37f87e90ee6021c1f48635068b125c2498549086a0ee41b184308683065403d831f00ce0a4c9da805501521c043ec876306820d125ced33b077a0d8c2a4940508610d169da829300aa02a438087d90ec61bfc3f487730df61fdc3c5921b1c6639146c58344869326bc30b824527660d245ce80d501ae385c1508df8973b091430b89af27660d2470f8087018a10cc1b68363050e486c9da819500f6015405486ff0fd21dcc5ce82a1263237242d693e11b812e761228e1f00aa0c8c6e393ed1c210d2604380c508660db41b182870cc6486c33585c3276a065403d80550d6a0c7c1a480a901ae4cb472286c7173a16b46e74349850e198c33585c3032a1ad438087d90ec64b1c3638349173a07fc9dfcdcb0b4e3752963c7010fb21d8c37f87e90ee6198c33585c3276a01546eb8e331c524b1c1f1855107714ece9d993bf27e7034c06a80d71c2e37e49eec3551b2d4efe4d782452766185c90d93bf26324f749da807b032a387c14a805501521bfc3f487730df61fdc3c593f30b5a18d49cb53f39b82371c9f0c071045a37129dfc245276a01ec0ca89af2766387c14a805501521bfc3f487730df61fdc3c586630c2e486c33585c30d6a4f749f793bf173a2e8c30393e123c3384c1aa91e11b254f861f485ad274e371c1aa8d86a77f01ec0ca829500aa02a40a693bf27c14fbe90d8d8b1c0b384c1aa83511b2604dc70253bf8df61fdc39193bf2773384c9dc83550ad6364a9f0cdc706aa0d446c381371b894efe38187b90fb60a542d693bea7bb036435a834f1c2d4ee67098355036e364a9d9c2450cc6185c90d866b0b8626bc0ca807b0d6a0c7c14993b90d8e2e749d980d727b94ece36393b500aa4eca9ddc36d01c611729dcd3b901ae39129dccdd70526198c90d866b0b864ed402a80a90df61bfc38087f70fd21f643c587730ec6))) (q (ReplayFast.packedGroup 6 0x1ee43ed86ff0fd21c9c05f8363001a003c0ac831f13b613141ea85a504020cf430f848d1951276e0c9845f018a02fc05c86b50682155c6b18de91c8e095427189daa7b71bf43fc87310e26064c03d9293135e4a3c9ed53af8326117c6e993fd1bad4c1e90d87010fb21edc37e87f90ef6064c22f814b275e4f6c98393fd8d8e4f7e2b48552a60f117c06280b9029601ec98353db8dfa1fe43bd87130326117c05980b9029601ec94989af08460c7c21a84370872055c7148d4702d201340505307a60e38e49a08de88aaf1b1c2ab53af8dfa1fe438986fb0fee1e2c0c9845f1c43052c03d800d02b2055410d8211063e4f6c4d78357275e06d46548ca30c12125a1dbc14b0d6a38bc6e58e330d8e2e1418f83b69b5f064c22f80c5017201ec35a847908fa38ac6e5829701521bec37e87f70ff21bbc38987310ef61d542118005251e34f66f08d8b04a234f412b80928eab0a5c05980b900f610d421b84391c4234f46c5804d1bc24f7c0514429832601ec94783b79bc2084494f8dae8687052c03d80550cd6198c1d9846307d20d0c6c692f90b860edc70d8dc71c3e06542d680a9197232cc37d86ff0c121fdc3f4878b0ee6125c2a68d4c876f0ecc1a18d8d25f20fa4231814b00f6051406c8055032602a437e86ff0e021fe43f487d90e261dcc3db8d4d098a10a407483b7010e10cc011802d018e0a740918754876f1bfc3f487730dfa1fe43bd8663076619ac2e18463029601ec1db933b27fa4c842d68423268210e4a01cdbf1b1634ca9fec6ff0fd21dcc231814b0cc60ecc33585c3076e4cec9fdcdd726b316ac72643b786d20edc71c8e3d26371b1c65c442980aa118c1f483b31b1a1bfc3f487731a9a1bf43fc877b0e261bec3fb878b0326198c33585c302964fdc2148087085e10cc21a836309264c6c99d442987d2118c1d9814b00f64d6499d93210b5a10a46e98d870c0e4e9a9fbc14b0d6a392c6cf89af0ad64fda9acc14b00f600341b483b702aa36540da8ca09a9b0ecc1dc83bd06c60da471393211c790d0e1f484630766052c03d80550cd6198c1a18e1b1b8e06546a68e1f25f2170c2d680a9197232cc37d86ff0c121fdc3f4878b0ee6125c2a683bc9a9b118c0a5807b00aa11e470a83690ef24c442d58e1c8ef31dc43b987f90fd21dec37f8423015210e41488d391b1637721a1c463076601ec06c805503260d0c97c848101521de4262935900f6064c02a80a90e021f643db86fd0ff21c4c06280b9029605143aa9307253e13346a682111a9d1de637f87e90ee61bf43fc87130df61fdc3c58193016602e41f48463029601ec06c805507720ef41b1800d086205640aa8435063e05a424889af036a16b40de8d868687064c06280bf0172118c03d80d900aa1ad41a184c50ef202a414982971ba636fc26682551a9e276e01581228ef30d0c262847908c6036437e86ff0ff21fa438987730db24cec9ac8d64868711e40c980c501720fa4231807b00aa1ad49fc80a905260a5c1a18dbf06d2362c12883b91a66095c3bc843913b64f129fcc0550dfa1bfc3fc87e90e261dcc36c83b8a7e710e46084d659aca16ac6e984cd1a9d359672484cd1ac94d6605f80ef02451b660c9814b00f600341b48159063e0d0a0a5c6d927e6052a122c2af26b1052e12280d90296157a9fac36306d2389c71a532d8d6a06241a78d8ea61b0d5470b4e27810e10ca698c62f0d6a2e8c3058b5e82971b64122847b08fe052c7098d311bea001c702c2171b9534c636c824508f638140a5c6d9048a11fc0a58e171a6237e40038dc9842e373a698c6d902963722697c6cf092d2e665af8ba30c162e7a5b2c6ff0fd21dcc44bc3e900aa225a0a5c6d9048a11dc06280d90d6a389c5b286d9048a11fc70f814b08f61adc35a85ed17462e645cb860b0c822e7a5ccc66b0cc616e25b2c24508ee031436c80d90d6a389c22f807b0db2091423f8e1f02960a5402a814f01521bfc3f4877307d2225e1b48d308297091423f86d90296225c95e80071bb9225e122847f0d6e052c32286d91c3e11dc23d845f0cd6198c2e18b5d0692053c5af85ad112e37025afc6b5261a2e621a4c34905330a3c14c8dc096bb376451cc2171b7d052e06286d901b21ad40a592bd069e37720a5c6d9048a11fc70f847708f6117c06280b900f6015433586630b864fd45af8b5d0296362c6ee8dbf06aa0a649968a392611052e36c8d3902960d540c48d2e96bb1ae435b8089087211645ae4b5f8d6a378c9908251261a0b0c5cc4b5d8d6a2d7c5b2860f16b94fd636c824508be01ec0a7814d27ea381c0a58d8b1bba0d541a88d89026e376a0a5c6d9048a11fc70f847708be34d40a58d32a7eb1b64122847f1c3e11dc22f8de31b9a052e14c814a9c0f00d41b4843901221bcc3f487731c0d4fbe17c93ed8bda2b4a9f3c47b1c591b6612280d90db2157a9f0c061053e031a36cc24508ee1b629eecd411b1637929eccded1b16351a6c6c66b0cc6363236cc6d901ae032c06a8245263238d46fc8d411b164b546f246d9848a036437186d8a52f0ab49ac46d9848a036494b86d8a78f0ab49e353bd8cd6198c151862d24e216fa9dcc0d9252f117c2af46d98db2091406c929727724b54715931708f635742b184db026638da9dcd297277138c614f93d1278e18a43178497080238c29dcc24501b2) (q (ReplayFast.packedGroup 6 0x3854043820a9ab304a4007829f257a01840a5814501b21ad46ac80e9018e224448a86c72731356638087d90f6e151c00792bd02961ad49fb86c7170a154c18f856b1b112d361f48129001e0a7c95e8061029601ec06c80550d721adc314862f169a35646c780e9018e02040438d3908b23854463c439118d356611f84f6969b003c14f81290c5a1694314862f257a01840a5807b01b2015435a8b4d01d2031c0438891122a1b6419f80a8969b0fa41d9814b00f6015403286b51ab238846c480a9063e1b641c5c891169a10bc219838b082135662b593a7120a4e92094c00f053e036435a834f025131be1b493408efb1ad494c8b84876f0b0c051412982520edc0c98de708f6384a1dbc129001e4af46ed814b076e37747098e1f243611ec6ac43b7801e4af46ed8e2500f6015405487010fb21edc094814b0d6e1ad49ed93fd076e0c7c5bf8b850c1219045c043b79bd211ec6f041299bb6003c0a5807b01b201541f48c6f032606446f38e1f1aae11dc70a8369076e1df43f48773025131be00792bd1bb638940a5807b00aa02a463786fd0ff21dec96b8e1b1c3e11dc70a8369076d4b5e00792bd1bb6389403d805501521bfc3f487730dfa1fe43898c6f053e01840a58e29063e056400693909c534af46f484770dfe1fa43b992bd25ae378a637c3e91bb6003c0a5807b01b2015405486ff0fd21dcc7148e1f0252151c1d986630cda13e46ab84cd18de0ef43078c749c5301ec02a80a90dfa1fe438983b30a8e12041f480b9001e0a7c030814b0d6a4b6418f8b8528022d340ab81590d8e38a40b480eb06da10c4028839702214b66007829f279d04a614f80610dbe082401585a5025213141de4ddb801e4af40a586b508fe11f46f38ddb1c13384c6f089131c5d379e0c981951c35376e03d80551c1202a46f38ddb05264b626edc00f257a379c6ed423f8ad608fa704cde707d211e423f800f053e4af437d86d90fee16943c586270c5e125c7048e0b04663922704c47907d2376c70492d99c3a08cc7014e0982961ad49fc831f0a9a2e126edcddb046637aa6f3c47908fe003c95e807b00aa38246f380a906ae38866c782931b11382600792bd029601ec02a8de7015208fc2b58e1b052637a211fc6b516f232a4651823f067e37726f3c00f053e01849e086d98dfe1fa43b986fd0ff21c4c988933b0db23852007c0d90d6a4a9c0074ddf88be118c2af833a9b5f361c6e9856b1952328c3078ca09a7b0b0c128400f801e34f26a6c16b25b13516031866b0cc60d8c2dd83d89a7b4e846e74913863e1b145c2411b8b56390a007c00f2772046c6e3800f01b2157c0a5807b08f611fc23b8e131c3e38542d6836926220edc44bc7710eab1fe43bd411b801e036408d845f08c6119c23093bd2525046e00780d90236157a214c085053a031a213c087085d0d0e02a83e91a99046e0c9800f00f6015423d847f08ee4be405486ff0fd21dcc08d8dcb112e373208dc07b0326015405486fd0ff21dec39886fb0fee1bbc23b847b018a02e40a586b502360fa49a58e2b0eaa109c21185ed000a34f208dc07b0326015405486fd0ff21dec39887130cc611fc335847b0b8611dc05f814b023638ac3aa84290845046e03d819300aa02a437f87e90ee61bf43fc87130296036435a811b063e05645be80eb001a03b42d683b926a6359a08dc07b0326015405486ff0fd21dcc4d78e090b5a4a7c988811a801f0d0c19d800f2756371a19dc46508c24b6a007c193001e0d0c0a5807b01b2015435a8d4525f202a438087d90f6e244c031833b1ba6375c3638b85122a154c18f856b1b7e361c14e89db81d2031a19dc07b03260154054806924361bf43fc877b029601ec35a8daf06760c7c5c2821b13b64d04a0349dba7ee0d5c707433ba436018c38087d90f6e1bf43fc877b0326052c03d80d9135e276c363855317aa15946ef829d06760b14211848b1981377e9a48de70846101421b8dde9b5f1bf43fc87130df61fdc3c581931c41244e33586630d6a38bc71985c30d8e32e45c28cbf1226181c18f8cc11bc20a741624d458326052c03d80d900aa1ad46c682a30c5218b4031921b0c5e0b146d78d451ba637546df840105260c7c0548b85169a1bec1e487f716de1e2c2a684969a8b064c0a5807b01b2015435a829701521bf43fc877b1c1a100471d8deb084610e418f8d451122038c0634e0d80aa02a437d87f70f16087c10d8e491c1a4e9c1ab8d9c9b5f064c03d8055001a36bc6e98dd5080236fc983829301510b1635a808504a20b140635307829601ec06c86fb0dfa1fdc3fc878b0e264e9c0aa8d8702d236ee07481bc9b5f064c03d8055052e02a437e821f04221fe471d8dbb0e261cc494793b0801f0d0c0a5807b00aa02e4062845f001e386c7098195243611f470a92f91c3e02a437d86fd0fee1fe4377877b076e00146d7931d1bb936be35a8d8b04a234e412b843901250ede9a084231bba10e46c58d38801f117c1a1814b00f6015435a81931b5e4be405486fd0e021fe43ec877b0f6e0edc90d93af260e4f6c0079405063e4d045c294078d8e38e2a02c6b90d6e276c3638553090e108c60b93491b1611624edce391bd2108c6c584391a85003e1a18055029636bc22f807b03264be405493db076e036437e87f90e261c043ec87b7275e4c1c1ff83db0e06) (ReplayFast.packedGroup 6 0x340a581450ff611ec5bb93fd048d1fee35a8e331bc218e418f8b808c27154c14c814b001a0d0c00786b70c8a184c23d82171bae1b646e942479bda4e6412346d98c721b1c66046138cd6198c71985c316c9154e00786b706861914006814b1be237d47008a13243602143fd8df70db2206c6fe86c70c26154a40dc0d90ac613ac26d8dfa8aa7064c03d8055053602a438187b90fb61c043ec87b70dfa1fe43bd83430296155c36384c50aa6187c2458d4508451b6600780850ff6370411d80c513b5184e65f860719810d0e06c86b525d20034007814b0d6a0d0c95e812908fe11f47044343801a0d0c06c86130db2064c0c88de71c2648546ab46d9801a0d0c14c800f0d6e192403d8055001a0d0c14680a90dfa1fe43988713111a00341a186130c520aa451c461388fa38121a1c00f1bea11f49e38147a7ae3702006c00f029619ac33186b7076600343228147000e206c2e18b65069237042d68a3f1965051e0a380d90db200341a192bd1c4a052c00786b70c8a284c0a383e900f6015405486fb0dfa1fdc3fc878b0ef6184c70f8ddd0c7231bc48684931b223852309c00d06864af4712807b00aa02a437e87f90e621c4c0a5800f0d6e1914509814701b2184c446c31f1695184e6f6863919821b1c2af8de88687003c35b800d0c8a051c1d9814b00f60154335866325f2170c1a180a90326387c5b28df086870ecc331866b0b861adc32280d90dfe1fa43b98343098a158c4468b650c26017c5af4b658c720d225afc4c501b2049c309488d8766198c33585c31be237047008dfd048b1b1c2d68cb8801b051c00786b7048a003c0a3812901b2003436cc55f1bcd04a635b9296801b0fa4007807b00aa04a49ea80a90dfa1fe43898731001a091c18f8299842e371a123c00f0d6e19245a5400d80f6015400793d501521bfc3f487730dfa1fe4389823b0296036435a92eb111a0564075800d01da0ee49a98d528253003c094824708360a2c6e342478252051c03d8055015228e497382a927961b62094c00f1be2376497382a90ec604a46fe4147801e052c35b8147257a091c003864514260a640c98de71c3e377423b863916bb38542f68cba8533052c0078147257a091c00386b70c8a284c71283e900f6015405486fb0dfa1bfc3fb87f90fd21e2c38987310ee60a645a5831f1c3e18e46978cc09697052c03d86b502b22e0400582b70481284e35a92eb1c022dfc5c289138c122e0214cc6b70c8a37746ec8ded0c72330465d86c70c1e37a498884771bc5091e06280d90d6a11fc48980c501b21ad41a78479018a003c03d80550d6e0a649ea8246853311e40a392bd018a003c03d80550d6e37746ec828d048f02a436c85a526cd051e1d9800f029619ac33186b7028e19142e182990326387c1a48639048e37c21a4ccc11976183c65a4299818a036435a834f001e051c14c8349047601ec02a80a90766198c33585c30d6e19140a58a131696085c6e98dc71bae11dc18f8b6526422d7a5a5c3b30cc619ac2e186b51b824bac70085ad16f9284e007814b1426085c6e389af1bad284e6f889af1c010a6697c829910350d2600780c501721ad40a38b5d04aa00bc1d9807b00aa02a437d87f70f16284c5a5848106922d3610b8dd696970fa42188435092618e49f44a139b82276e1088a12828f031406c86b508fe051c489c34f1bcd051e06280d90d6a0d3c0a3424781b2031495c414788fe003c5a58479018a003c9db812987d2003c03d8055083602a437d86d90fee16943c586270c5e15a424b400f81b2003c14f812908be377c12393d1276a051a123cddf08be11bc0a3c55f1c8104a6007829f01b204a40a38193261a4cb20a3c00f053e036435a834f028e04a4007829f257a052c10593d11c2e376c6f286b51225082e9f3820b1bca091c70b8b77135f1ad418f86c71709091e722820b88fa38b20a3c00f053e036435a834f0252003c14f92bd00f601540a382471c4a02a470b8b4d00f6015400792bd053e04a40a382471c4a02a40a586b50416244e18f8b850d8e3912123c0550c5a37942d28e1727ea390c14983ef2605051e094800f257a01ec02a8147071638940548e170dfa1fe43bd81290716003c95e814b00f638a41238477263231bc71a438b88fe39020a3c129001e4af40a5814684171c043ec87b7001e4af40a5865b0cc626bc36385530ada1b4c6c48cc306ae1ab20a3c6b51c2e244c6f24129801e0a7c030814b00f6036435a81290416064c0c8932d06aa03a46f38d57018e158c2758081010e22447098d391c2a051c703420b8416003c06c829f2571082e094800f01b2082c1c589db1bb6386c9388e129bb74af40a580d90abe2dda6accde109d6136c9d98d5096ef1ad47178de91c96486c18f93eb1c71276e9e393851c5d0e2e03d80550252003c14f820b256e02a437d87f70f164af40a5838b1ab2377470f8e1324362dda1c5c129001e0a7c95e80610296036435a93c71c62384c6f0856b063e364c44889da841704a400792bd00f6036402a820b071638940548b4d0abe386a5a6c6fd0ff21dec00792bd01b2157c123c14b00f6392c6f4824718de38e21c5c3e90766003c14f92bd270a386c0a580650d6a37a49a6831f071638e2105c129001e0a7c95e8061029601ec02a8b4d1c4a02a437e87f90ef635646ee8e1f18de))))) (q (q (q (ReplayFast.packedGroup 6 0x35b400382171ae1003e01b80d90d6a02e49bb800e80cf4f5494a8dd8801f001c23f807101a611f422f80b3018a02e402a8d711af635f46bc828d00fe019c0078435086e10e42d28d771a5a0134051825726ad00de00380d90d6a00dc3fd8d74806f03ac06c86b90d6e00dc08d92bd266e0564043842f08664eec9f0411b806e001c06c86b502360edc043921b086635e40168166876f03ac06c9337000e35b49e18158823700dc06c855f0cc603ac33583b30b864be401b800701b20154038811b0832021c219802d06c60db493a8d771b0635fc98f83e308e21b1c1dd89410ee61fa437f80d30151046e06c83b7266e046a1dbc0eb000e01c497c80d9266e035c1d9930b000e360c6b68d7b0b5a003a0acc0072725046e0038d7c806f001c01b80b901b21ad440d4037817203ac00380d90d6a046c0ac8071076e4af43ba8036876f001c08d815900e203ac97c83b682b3031405c800700ee03649a5927108ee05642f68e2a876f02e406c86b5006f4ddc06b845f018a02e4003807700aa1ad46bc8d8324364dbc6bd929f1b16094403f8d6b1a5a095c054803708724c4c049411b81d60a6408d434582ce00ac36f42998d6a02e414c42478bda35420abcded0b5a36fa08dc0d708be001c03b80551b060a6c08d92bd25ca4dbc23b80711afe02a436386fb0dfe1c043fb87e90fb21e2c3b987b7068a4f7a08dc0071b060ecc03b866b0cc6170c6b685ad02ae4dbc23b8d7f02364c6a0abc0072785046e0038d831ada16b41d986630cd6170c14d80d708be015403884811afe1b1c4a080a90df61bfc3fb87e90f161dcc5ce40eb911a001c06c86b502ae03ac08d8007067e0edc15182470c510ede15180eb0c5203646c68063247d0cfe35c86b7010602040438d2d08b2231c6bd424780c2036491f40eb8236034c00380d90cc61ad433680b908be11e423f847d00e20edc1238d7d071638d4521816700fe357c27c80eb099a31d45b7833f0c250ede003847d01721d8a123c00708fe01c423e847908be02e408d80d30546036433186b50cda0edc1238d7b1c7201f41498a4302ce357427c80eb099a31d45b78613867a4bb21dbc0b901b21ad49bb8613257a001c23f807108be02cc05c80d3054635bc1498067001e10d421b84390b4a35dc6968627009a0eda309c00708fe01c423c845f0172034c15180d90d6a24346e682471af638e414b807d0c252436003847f00e2117c05c82a301b21ad44868a4302ce00ac12a89130526276e14b8dbe92270da403f83e901a6015400780a90dfe1fa43b98d6507712436003847f00e2117c0698d6d052e003c2d58d808237046c446c0070e0b0d0c6ba411b800e036435a811b02af1fec6be411b81a61c1400380d90d6a055c08d93c71af21fee04193768237001c08d80831ada087c6c0411b81a61c146c6921b00c6055c15186290c5e046c149807d000e036402a93bd018e01c419d80e901521bec3fb878b0ff6373471d84011c191fee31780d3000e01dc20e91f509261004724856b1b39055e15180d30e0a18a4317862d0b4a046c149807d000e015423183e9270a01c405481570df61bfc3fb87e90f161dcc9cb84931afe38e421a8083085d034e00380d901a6032c06b8d971a824b4c6be4705800e11fc038847d08f2117c05c811b05260a8c06c86b50ff61c1440dd3771af91fee003876381b21ad49bb8d788e0b001c06c86b502ae4ddc6bd46139486059c6ae80eb0aa70be49ff411b82364af40038d6f06871ad4041829981b24dda08dc3430546001c06c811b1b1a18a403183b30c5e0b149a48de51b7e37ac03f8461052e100493880711c19046e1a182a3000e02e423c847f08fa0a640ac824700e20a5c08d43438196035c9ee411b80fe117c151800700aa02a437f87e90ee6055c6be838b0236290c97d8d5e82b3001c06c86b51af205646f04299800e036435a8d6d02b236fa123c00701b21ad46bd8de302b34bd40b34157800e01dc20e806680e3065c0cd8d63148635fa033c07f07d2015400780a90b4a1bec31387f70c5e4e8a007c05500fe4c24988400d9b8e387c33586630b86384c2d68cb2800f019c038800f001a001c22f8df9025237220a5c25b13cd01c600393b5001a4ee47204007801e091c0a58157000e01c20abc14b01b24d0a0a5c00d1c2e05640ab800d001e052c18f86b5170a2dfc35b8645122639120acc299257a00346f24157801a0d0c03d8055048e003c14c92bd252a02a437e87f90e621c4c3828e17001a003c0a5807b0d6a0c7c448815902ae002c0b4824104ae096c12c8d411b6a04a402780b3013d0d0e0c98e168533091c0068dc8848f00340078df8801b0034231846708c20cec3b19292828f0c7c17c8aca801b003c1a1800d000e051c038c22d042e01c46e24147801e0d0c0068007028d003600786b706861914006814b01b21ad42a9861305324af440d82470c721b645c08b77063e35642b1424786860a6495e8e2500f601540a5800d001e1adc32285531036064c05486fd0ff21cc43898145048d0a662a982990686154c00786b70c8a00340a587fb0db2085c6e88dd28ff70d0c5a685528c27154c00786b706861914006814b0c264af4712881b03261fea40dce1f1c26377431c921b16b91fee03d805501521c043ec87b70dfa1fe43988713257a003c35b83430c8a) (q (ReplayFast.packedGroup 6 0xedc16280d981b237a2007c03b26290036006800709023422006c00d000e120468b400d80f6003c35a800d010a0a7412882571b164a7c0c984810db9091e35b86410d7211642b186e1067e091c17c83491b9e18c46ea433f867e4c8c307860716851b866eb82f91c8a4f64942843915d11b76003811f1a39120600680850d6a0a74162c2c504a9047e0038d2908da343c02c811e867f2c5c599841d15d90b16073833e848b198c33585c3000e343c6948d1b26d60914691400f8d6a0034042829d04aa001c16280b3001e0cfc684400f801a0b1423e80b30d6a021414e8255000e003c19f8d16858b1ad4042829d04aa00841628628801f01ec007800d010a0a7435a825104ae362c94f92ff0c2e12046c680b30d6a021414e833f04a91b6636e86f28ac71adc35c84590d6a4bcc6af8d2b08722d6460b833d15d11206003811f1a390cfe010820b803201aa08fc0071a1e347c6868d05052e00ec21c80d101174e34049400d8cd6198c35a808b001e4e4c0c981911bce38546e38ddd1c3e355c98b85ed0b86384c00685ad029e2e5a007c11f1aea065c038800f1a91047e0c981911bce355c007d317001d022e06992e500ce0cfc9c987230e82022c70a8dc71c3e355c2f6811f05ee380c1ab820b0abe0c8e1d983230db1082e23d820a823f03b40e1805907662c64191847b0ac6131408f87090fb21ca49f282008117034c35a831f011637346ae8e3d00b2070c07682f915b22b4c363860f1c72080423d85630e5613143dc870b023d022e06983b3063e1d8c073808b0ef20be496a8d668843091c5bb89af06ae1202123c53525e60be46e9408b863e1ad442b885b15962b4c20f8535048e17b421080ed1bae392c9a581c30ac613141a0811f0e121c1c3ec87e90dc21ccc38a80110482054c019808b04ae05a404f8d468e83001c3a0877594b6345a3a0c663067e19ac2e187232726019c35a831f0e8237346ae8e3d26420be456847418e460cfc9c9806701a64b9418f87410eea198c33585c31036353c430c2f506ae371240dc6b505f2356c6b3824723c11d0618f87750e821de696a8dd68e834bfc0e182f91ab6352c6af8d67048e16b406d87408eeb198c33585c30d6a2b4c56885ed1bae4d647194763800e1ad46878d0727de34a2391c33f2726019c6ee8dbf1aa237b417c8157076649c42a9470588a6101c03745539bd205241c5c6c71639055e6f6866b0cc637842e181570d862ce219fc067000e1ae435b82a3071601dc6ba8d7b1a1235b46a48d7d00ba039c17c855308fa031c0408723067d154e6b68d4905f2198c336800f1af213e46bf84cd0d8a2c421c5c0670e0a0e2c03183b308fa49c415186b90d6e051c07380c7010211642a98e150646385c4638d388aa71ad418f885b1122227444192f3083a0be46e6438b8cc6034c972866d25fe3634007845f09f2051c1c58e151b8e384c70d8d571c2e0da4266853516060bdc70181ff077e1de41ab8158871719b4331800f09f2363435a831f07161d8c97985531b9a38ac71c82f9099a2b223b1c6b515962dbc1ab811d1a9e0bcc6aa45538cda198c27c86b90d6e1ad497985351ba638bc17c8ad3159210742658ac71c8e1164229804123d90e2e336866309f2117c97f876325e60e2c0768dcd1c5638e414c85528ec71ad4565877d1ba60be46b1438b88be1ad429a92f31ba6366c1c580ed05f2036c56680a90dfa1fe438981b502a5051e00386b51a1e341c68b936b028d1c1615180070d721adc6888ddd1bc636fc6a8805d01ce0be4382847d018e020443b88690e47116420e88608e0b3544331866d001e378427c8de9099a14d458146d99c36363c70b856b194518760b58d46885f10bc72543b7863e1ad41db85ed17461b1c95443b78cc619ac2e18e331c9614d41db442f885e3912309c5ed173112066eb82f31c1d082e24083b30416385471c8e3d063e1b1c9d4420b8416386c219d2d51c95082e29a820b085e363c70f856b0bda328a217c6b5063e26bc5bc856b1b3d0ede35a831f135e4fec5be4343800e19ac33186b51a1e345c68e8d29063e17b45bf936b262e170c8f08d1a853338d406d8d9482b3385c06d8d8e8253001c68580db1a3d03ae3188b3481b337b433586631bc2170c0ab93f080eb011c03a40d580824aba069c0d305260a446e340d393b63772033c05f2555003e23f8d8c800f001c00780d91bdd003e1a180d30e46001e003800f0e0900de22f8469278e384a007c037000e036400780eb00c24af4033812901aa1b8c03840d5a436021c20c800701b2015433186b70d6a19b40ac929325e235e49a480d51486059c03e802d086610c422f8477086a02a4716864525b613e437d86390db21b1c3fb8c9b0f16152424a4159810e036435a829926ee001c06c80551ae235249728d8301aa11c405486fb0dfe1c0c3fb87e90f721e2c3b987db02b2389c1b1836d1aee0f8c1dc84c5099a158c6bf4299800e036402a8a431ae24b946c180d508e202a437d86ff0e061fdc3f487b90f161dcc3ed81591c4e00b41b1836d1aee0f8c9be4159800e360c2388d7101aa1adc23b8d7d0c8a35fc30e86d8825311e409440eb806e003c04380d90d6a034c0b3802d053210ca007c00f01d64af41a18158848f091c6b3411b9bee37642f68e00801f00dc007812901d700dc1a180d3800e) (ReplayFast.packedGroup 6 0x34c0d8414b810a001c35a8d1301ca034c0a5801900822c2c129414b800e47bc68940d982960034008800f0d6e02bc0cf81b901b20e2c069827f261d052e007801102960b14123838a858b0044007800d083e0b141a1441f800e10820a5c00d0022107c003814b08430b14688441f800e0b1468941b19bae08346de40eb810a1adc35a92c904a1003e35b800d001e021415486b504a209540e382850042006407592af0d6a0aa40428255038e051e00393451a1d03ae00392af1a25003e00780c3018218a4006933c81b3003406c80eb028d036635b8281000e34446ec8dbf1bd2354429a82f901b22752007c00d0836064c03d8007001e34746e68de300b2070c18f835d048e378c6fb80071a3a1ae435b86b5050234fc12d80cf04821cc43fc86fd015238d422c846313ca38ac241843d13c6101c711414b863e003420d819300f61adc35a8281029606c412d80cf13ce204c4f68535083e374c05481c31b49052e00386b526d6052c682400f801a003c008935b05890ede20e89e4858b03ac123c04123e1047e020805d255d03ae35c86b70d6a0a0422c80eb063e06c408f8df91c82096c29a89e683631adc14086b51a6e350c29a80d913cd047e35a843913ca2d6412d85351bf903ae35b82811bb234d46f48de50a6a10e44ff80d9a64a034e02291f0802300341ae400f8836064c03d80071a1e347c6888d1300b20374230831f038602a437e87f90e62090412b825b1a0a4b8418f935b0db100360068d811ada001c684821325a235aa006c00d1c3a371c0038d1704264b446d5400d801a030405a866b0cc6003c0088dcd1c7a034c6ae82f9023e16ec71d85a901b203ac71a411f9c7a19ac33186b5063e2b64569860f0b762b42069c00f002238f40038d1d001a030405a86b5033e06b471c86c701a60c7c1628de281a74ea471c40118d6a003406080b501a60954017802b0032094412b86b90362068c6c5929f0cc6003c008807b030e030c05d865b0cd619b408f85bb07a6102420384c30d72061408840d3801a06c4069800f00221b740d1866b0cc61adc35a85630c8216ec370831f0c2619ac33185bb0d6e190435c86b51bae359c72682f915a20edc56a84530b9e101c56241b181a6003c00883b3001a06c4210823b1b16091a1c5c0071a1e341c694936b1a460be41c54247876619ac33185bb048d1086219831f084210ba219cded1b7e354417c855286771ad419d831f08662ddc4d789810c3a367a219c6b50a6a4a146cd8d430bda05ac4c1442f8d6a2b4c56585ed25090cee6f68d351b1235346f44157800e1ae4694936b1a46342c4d78d111b1606146a68d0481a700340d6819f001e00441d980c1016a1ad406982c50de610cc29a89af085d034e0038d2926d6348c68f8d0b0d8e15ac654400f802201ec00681870186030405a862d0c521694317800f1b9a38ec02c829701a6357417c815701b31ad469e8de281a738d41d98187018602ec0cf81ad1b2a0a6471c833b01521bec3fb878b274e0f6c1f983fd1c4638dc1b584e307a1003e00680c3018218a405a86b51a7a003c006801100f6061c05780bb016a001c35c86b701a603640d185630dc20c7c3818d4f1a1e373c6c3805701da010423080db01521bf43fc871302a605a438280a08e07068c05780bb000e1c0c17c92ad1a0d1c0e0e180590182030c31685a5030e1ae435b86b5076e2b4c565820108a6107c395804d0f721c0c0548129080e4792370c0af0176001c9568d108ac71ae435b86b508b206142b1831f076e1c1c17c8dcf1b0e1b8469947078d6a352c6af86e11a55158e6f28d891b7e34d46a8843902d60be44ba40d9801e00441d9800d036203640a4c0c3018218a40dc82c31c7d036635c86b70ac6116406c831f076e0be443040d99bca36fc69a814908720be4574400f801a030405780bb016a1ad40cf81ad01b24a7c6c58255003201ac03d80071a1e34146918d1f1a1604a46868059052e11ac21c800e81b300340d6819f00220ecc06c86f3063e1b6405780bb25591bce35a8de51b1205246f4856b162632a419e8b7881b306b435c819f0186030431683b3015e02ec35b8459030a036418f86d90de614d43be83c900e51bce35a8d431b363904370c16b087225fa36cc0070d6a4dac6918d1f1a1612062b58b78876f1ad45698acb083a2b1a0abc1c304021c9c3f48761279903666f28d891a6a05246f4856b27e500460068011000e1bac68b40118cc600340618d8d0cd6170c06080b50d6a00446e68e3d26421bcc0618d8d1c7a4c84331866b0b861ae40cf81ad1c721b1c6f98cb9063e05346f189b31b160612008c00d01863634331866b0b864bfc03d80c1016a1ae435a848101b2068c1db815704764a7c6c5825104aa061412b81bf0dc21c1c6e58d4f1b0e500c6d0836901da05ac01d80cd00221b64047470785f21cba370c6e1277e4ccc370c6b515a22c5c0a6897882af198c33585c30d6a055c3708dcb1b7e375418f85ed258d0ede331866b0b861ae435a8dd71ace38cc17c8e4d0b562b4458b9399029a362c0c2897881b300340618d8d015e030405d80b50d6a0edc12280d904160952379cd5d05f22b445998b39063e18246f18d3d16691b8617c881b063e35420abc6b502ae0c7c9f646dd800e344418f8762890300340618d8d018202d435a81ad048a))) (q (ReplayFast.packedGroup 6 0x61c0d586eb000e341c68a8d0f05ee003a105c5351ba6382c1078db884130824105814d137226b44da420b8d6a2e62104ccbf0692182c65941678eca1e020a5c3490c12107a035c0071a1601dc35c81851a0a05ac4cd400f800e343c68882910bda003c69440338d721adc22c400d801a052c1ae803300c2003404186b500d606741a2406b80660184003806b270e345a035c03300c200340a280770dbe00640159275015e01ac01992bd001a001c68e8d1102ce17b469441b1805a0eba0b3c0071a16063403f829f257a018404186b5036208242d2862d040a030c015816682af1ad440c4033801a00cc0a5c19d02e64b02019c033000e1dd20a4c453014500ce0068a5b006502a602e8960806f015c02c8d4e8067051403b8a430106001c35a8d0f1a3a342c6838059052e01fc0c682f9001e34a423685ed1a224dec94f8d8b053a095412b8d0d1a0a00ac066803b011649d420e81a9163a1b1c691400f80fe016400386b50546347c094846101521bfc3f48727001e08040df81c304aa3442007c2a3000e1694316847d1a4e16ac68d400d801a4af40078d7b272606c46bc805b08d200dc1ae8d711aea001c68480e5257a35bc14992e500c2034c0358d6b002e00cc020804704b2055c6968d771a92033c21d8197011500de0078d7b001a4af49c981b11af20da423482ad1aea35bc14980071a124b946be8d8107ce052401b8d688293016c0c680db01521bec37f87f70fd21e2c3b983bb0b4a189c316862f08fe4e9c6bf400f8292003400780071a2e03940a54149801e0524072814b0019055e030819f024105260ab831f0292003c00692bd0482003411f8019041509060038d131a3a1adc6948645048d082e95e820b01c202040038d1300c21adc35a82ad047e0714686827f04b2027c4f381b923f24daa11fc2ad24fd082e0038d131a3a1ae435b86b50502341412d89ed13ce11641db4157801a018495e800f000e2a546884149801e00340a48157006e001c68e92d51a510526007800d000e052401b8d1c829300340078157029200de030803700321b7a0acc19f018d052618f8159063e020400380e90cb6198c35a83570292345435693e108fe4dac18b8b8282b3001c68f80e90d721adc35a8d0508b210e44418b5926d6068c23f93e082af003400792bd000e34440218007257a344401bc0e925b9003e007835c802307140fa400f806e003400780070022345a01bc037000e3474006800f002100de006800f006e004635b8641002100de95e80071a524b54688400f801e003414f8061000e11fc0d886290c5a18bc2d281571a2e38546c780371c2e05647098e1d01ce016c1b483e707761dbc3fb878b092e124c2b884371c32082c7084157801a0a7c007847f0c5a16940d892bd25ca064c0ab8de31c6a0a647158e3b0526016c23183e701521bfc3f4877314460ef2105c04723d5055e00681b1257a4b9414f800f08fe18b42d2819302ae08260038d110252347c68d8d270526118402d836907ce4c0a007c00d257a4b9403080071bce003c68b8e151bba363c70d80e708d614d41048e1f1c4a17b448383231c2631bc3bd87f90dfa02a406692ad1a71082670d846b000e345c0738d8f257a01840d88e1702b2384c11f805b06d202a437e87f90ef6108c21b8e11008e01aa007c00d001e001c68e815781ce052e0308960801f0034007815701ce0a7c95e80610d7219ac331814b030a0cec1d985b9041608120a5c0e725bd003e00692bd001e4af4158824503620824120814a85630a4c7108de91bca14d411f4245853e117c2348d3a8483039c03082411b2e03349568d408483039c03080db01a24cfa104c6b500b637847178e2d1b260c7c2b58892836311f49e3414ba5a2379c95e92e50cb619ac35b86b501521bf43fc8731002218bc2ce814b1c8237946da85350481052e335865b0d6e167405486ff0fd21dcc37e87f90e621c4c37d87f70f164af40a581b1053e4af40308de91c924a3c10485a50b6e38bc1f383ba83631ad429a81b104830c7c0e0824103ba2dea0d8cd891bd615ac9d385e3193d052e35a8da31b72361418f85350901004696880e7053e4af403086b705924ab4141400f800e344418f86d8801b0044007800d1ada35c40038d0901a608346b5411b810a4762007c00d001e00446e38df1000e345c069820d1b550366154862c81ab0174022806e801f0034008800f1b9a37dc00382451a39003e006800f002203640c9807b0362046c0a582b100ba035406980e500ba021435b86b508410ac604280070d6a343c02c86db04ae094c0e393448237106c0d886b70c8a1ad408d824701a609fc1588dbf1b42373c18f82590c7227ba158c24701a601740c9807b01aa016499286e5041a36d2123c0070d6a344468f831f0bda4e0a08dc2b10d6e19140d180070cd6198c35a8d1302364bac02e80e5113a2e7c0638d3108f6170a0d8c0071a5206c470040d98022003400380d91a3a37346fb824581a608346d840d9801a0044007800701b20b141228d0f1ba6017429a86c7122203541a14245858a01641a18247048a0e2c0cf806325550d0e236814b010a106c0c9807b0d6e1ad407580bd016203041a180d308430a141058252883f181c65c4343800e4dac691934701521c043ec87b70aae1314093838a858b052c0038d290363) (q (ReplayFast.packedGroup 6 0x2fea659c05f196532d62bc85929967018c2784c6f806a10e40484ba38a6a108a1a3c25b068d1bde0278114868f023c37b8d60840316dc10241c38e2e1bd404840338526070c17c820100660d1a5cfc4e3173b069407b8122928311d44a0427984f22e6607180a2972f0d6c0bf86be82eb09fc14080d3030205d43c482b1068a0c7c14c499b8672266a5c2d0f105ea3f225bfc5770b212df624e84fd09612dee38087bc82331efc2c841138232005c0894b798ce2166a4a0c37307a5246e4a086cf12352dde331924896df1cc43e84b658bee19221d8c58103ca16721d3c3a700360ec25afc04d08960db41d44b5da49219942ce4b598e520b825a6c6730b412d2e169833496331e5c3df858f0ca212ba1b7c6710b3a166c029836f07512c2e381873695db0e842d04ad3a4b64e22564c6090be52b1e1cd922c952b16040184a3f8a9614ea51cc07b00fe25fc24f8a138f5a1e6425849ff8de61e324f7c5810afe00c24f6c72704c9279e161835c93cb1c1c3d749e3858619124edc2cf0649275615489b3838e093a4d6c07f00f226b24d7c07f00fa26024d6c48b0885266e0d9835a93071c944bf49818af217d24bfc49f0a7925e6153832b26c925d604080e1018d258600b81f092270dac20283d092230134050490d85de013c0fb4195921a06440ca490d921a3e7c0cc902e921b065c0c9819b1f4106560ca81931fdd241e02981f503e600bc08583ae918f0694090489381e2057e0ce817302bd2236068803d087a024a434c02d01e603d403588618b6616d433b48578b0e19da40dc35701d24b840be804904f209d405087dd103314fc33e86be9027150435f437586ee0dd433b47fd80fa0a4c96147f98efa04523fbc7410fdf1eb429b47e988ca1cba3f3c02502411f96015810e8fc706b409047e1802a47ba0acc05f02b11f7e1a680c68fbb044408c80f305e11f6e29184a324d51f662b884908fa70d941dc47cf80a60ea23e6c707087d1f2e23d83d0848700d406582428f9310f404847c386d60ea23e0c02f07551eee33c86be8f73489c0f847b786d601aa3d8c47d06d60f4a3d3c6df0e850eee1b283ba8f4b1e2c248479d873217f491a859a8e471c8c3724243811e1bdc121479383021afa1b8c37106de19da3c4c27b0d7d1e1e0ca872e8f031d3c3a1477d8a8206123bdc04523dd022e03c808a8ef301f4941477588ca4e9a1a0c29706811dce031926e8edf19e48fe476b8a86487a3b3c04f242d1d9635a92248ec7118c99d476180f24f123afc00726d51d4e1ff92108e9b001c8ef415380f6054a049c0790125090e03e824282ab01ec0aa43bb80b60eea047c079011d109603f84248773016c1dc43bf80b60efa1dec05b0779080602c8200884701fc211409180f2024204ac0790129052e33c814a8e831fbc3f0473f8fde1f2a39dc7ef0f491cce3f787528e631fbc3e0472f8fee4eb2395c7670ebd1ca63b3874c8e4f1d9c39f47218ece1c82388c7670e211c963dd87b08e471eec3d3471f8f761e7238ac7bb0f111c4e3dd871e8e171f743e947098fba1f32383c7dd0f0d1c163ee87c28dbf1ff436f47038ffa1f3a380c7fd0f911bfe3b287928dfb1ee43ed46fb8fb21c92379c7f90ed5195e3f386568dcb1f9432b46e18fc6195a36fc7df0cad1b7603086de8db71a5c3f946d98d3249a2358c08524751abe04292308d5b021491946ab8cf21ac230ec04f2439029e04080a681470204051459d8cf61672216c087085910c60438430840f0184103420580c2081212ac08504a90936042824c849f02141274251810a0942129c08504a50cc635a833087a7018c1e9412180be0482093c05f024d01ce02e807281430204050409f8102027a052c0810149049602f81248247017c091459b8cf6166a2d1c67b0b45167e33d859e8b4319ec2d044c38cfa130a037c05d00dd0bc633f82f08c2719e435743378d6a0cda199c6b506650cbe35a832e81ff020c07f4161810605820afc08302bd0596041816487ab018c1ea43d780c60f5a1e8c06307a1003e20c800e82af02140ab4071832601c22b1c0072671155e34b92488aa719fc906448386e6481a240c04523c911b603091d08867001c694442f800e348a210c0071a41107e0038d1e8837001c68e43d9800e346a1dbc0071a310e2e0038d148693001c6894345800e34421a1c0071a1d0cfe0038d0c8677001c6854323800e341a162c0071a090ac60038d088533001c68b4247800e349a122c19f00cd0906132820b8e9208263ee873a83f7180413f414b8a4e1a6435541498c02114a035c06307b100ce39387e90ec1003e006939f001a0d5415086b90d6a0d3c061800f1b164ac40c282c30c5207ec9368033041201da019c00d05421ad41a780c3001e4ac4161862924da07ec0a5800d05421ad41a780c3001e4ac4161862903f6362c94f81af03560d44019926d067e082c6b68d4905ee35ca007c00f00d60904006835105421ad41a781ab1632091402081af25224a341aa806f029207ec9368cb303fe36bc6e74245800e341c68a82f71a1d09060078077001a0a8435a834f035606bc1a8833925e614d49f1812d1c1501ae007800d05421ad41a781af06aa1bac003936b00d50526020800d05421ad41a780c3016a4a3435c86b71b1a18a420382c30291003e006835506a20a8435a834f016a) (ReplayFast.packedGroup 6 0x8341088ee29bdb221c5bf4deb9f723ab4095903e9bd337349244dab9f9204ac82544dd89ba37346d54de782663ec26f1cde311da14744554de38a0e142c4594dd380c6017c25184f49b9b02fc05d86990ac1137626e80611b9a374c6f18de5a23a087c8e24de380c2017c6f18fcb09ba37342ab8507123321ac0ff89189bc7373426e81331ba7018c02f805d1e5a39dc2658f1a9b9b017c26e806309e2373a6d5c4dd249104d673181351d2113766e68dd3017e02ec2b084dd1b5649526e9cdcd1ba61aa46d5c3191b553786095905c9bbf04c409b8fac9ba745e402f805d1ba5377602f805d1dee39dc0968e989bab16ac4384dcd8a52377405d80bf0a4e15846b38dd51b99377600f80131bb1376e030805f00ba007c0098ec51f9604c48798dd9863204526ebcdd72242442c2d391229baf375c8d785a92361375e2d585ad2391375603180612382469c2d591169ba7402c0988f289ba321ac367887a9b9f23f436788ec9b9b24fc36789189b971d141714db985f2418a6d5c06300c2017400980211b5607dc0f88da11b723c5c7958ec10b56086445b8ee10bd20b0c49d4db980c2017c034885d116e07fc88c8fc7046204ac86e83571b71372610c8ea09b8f3a3410c8e8e9b83087c11890449b7f4e243a5871f1a8d36f669c93889b73018402e8e952092087c8374db589a249142574daf8026008416181f09b57018402e8dab1b5e36c6844821f1d5536be030805d042608ac7604dab80c201747959119042243226d2c2170422426a5a6c5ff03d62d341784da384223caa6d0c06300c2367e2be85be9b3b1a4439192609b3712745be92452471365e00c927e9b2b19c433a81d69b1b0d941ef83b88ef3150426147358082363238cc04725491c5e90583d28deb11f41e94347a0ae085c8274153816602c4316400b86da10b2001c1d124fd000618f825b0006054c000800b068d000e38c87170e6a1bd43bc8003011d0d1e14483469b270d4c1974d9186f619da6c7c0f300320b540874d8d81be01ba3fac70b0f5d162e3a187290dbe1fd42c586a6920b02344824d8b8d6a1afa6c4c0432501361e294926a9b0b0e0c25a879b0f3e1c1439485930ca60b92327c5790b1d1936326864f1a7936061c085df0b1d35fe35e8d7d830a35de02480a29aeb15f42cd4d738b9215dc2c7843f0e2a1f126b8c54b0a6d3586303857b0bdd3476300809d05012d661c7839f006124160b8871d096506c600b81b09203013405348a3a2ce3bec1f19170912b07fc87a48918af2222e2c8888796b21f1a43fc081010a17fc0f5828290b721fc42d8d1d1141216e43f81751ac2221c92a885b0fce02e405b80b50d321a5c900888b11320d3c4518905113a18b4307891505ea460a443c1751ac221fc42d87e7017202dc05a88870c261a5c44c834f11462274316860f1201221e43f8175110e352c445488789f621fc44a885b0fce02e405a80ab0052005426286951122351444385290ab622041e8806f200639dc25f83e31ff522462a488909a8b12746a24d6b8a923592480cff31fd60bcc7e7487f902234bc0ba8d4b10fd23c60ee859490ff21fc47886cf120135a62938d1e90ff241443f4d639ac63d0c21b8f3e9ac710e421d8ff890ff21fc26281751ac21f9c05c80b7016a0d3c2b08d629acf1a5c92a4d63810a020c6b18915063e04747ea4915a2aa3fbc17b90fa920b359c482854d1229359e2a48551125d359608e8fe71f5a04dc73b4d63a0563e8417b90209ac302dc6aec02724fd355616483609a971a6492a4d378dca34d638f84ae90a317dc35f484d8a861162424c591108b1c143a44841859a0b8a30fc61f0dfa4e3a3f0c0ab0fc120d61a7835c82eb05d44088d2e905f0774415c5790b21207e1a7800c90231b4c365892e82eb1f9c05b80ab010e020400a8085004e19e418c91ef24fe352c3fc835706a6003443f881f105e05d40f8881110560774424884d047a211435f8543106a210420e8f7504be449a422c845010a17f42fb883510a2122c15b91289057021469b417586a60d5c0428d3502e9207e04383190ff20d4c0068357015600548f786791aaa150435f8d5d1a6a207c367882a9a6b00540138d350bfe07da6aec015004e095c0f88d610d9e228c0428d5c9ac3021444a8d5d83b634de69b8d5d063e42047528217213935768498fb305f241ea6adc5dd0b2135663028d578af208f42f84d55804a005408a4d53883a14da6a8c51324b121fe43786cf10fd353e2928d4d8d3249226a5c025002a0c640874d498d2a495a6a3c49d0a0612c26a2c4d11a8749142584d418af208f420e85f49a7f127c2898d3d896234ee1718d398e521e7a3fcc081004a005404187f89a6f020404280831e92405c12d90189a6b0204042808304fa0a0c1ab8d338d7a0612698c4a123a91f9e05a87e69a5f24a4367895a9a5b1c2c3ad4d2b83ba2dfa694c48106c1349e33f86be9a47152c29c4d218d9212c268fc6990c25347636988949a330a7c68c4d1b809a028a0e9c1d303aa19da68cc1c50409345e03f846b0e5d3456118821521e9344e02480e304d6028a688c0e91a1f068c0634d0da2c20fd48bb4d0b88fa0f5a684c29d049d093614e8269045b071c1264215842a3b9c10d90e2842b08bc10a822d1d8d341e2ef85d917d934162e685d30b8e2f9265dc6d10d96)))) (q (q (ReplayFast.packedGroup 6 0x180442588cc908f01e403e81e104ca1ce439b87470e0626bc42386530aee0b8448d86d10606359c4a3484780fa01e40f08265108e1ce2427c823109726bc2bc87d1108f1cc4421c1df1ab5203e40788428c7b18f4221480f901e1b5442748338a46130a407c84b0bee211c4d787d50e2a01fc03c85f9106611142fd880f00fa1f5c3938e4b0b1a0992725c5fb101e17dc423884b135e1f44398882e9c93130c723c667249134ae2e58d2a9c8b0a7c9e44e438b96077411b8b7f0f7e1cb2720c02b002e07da71fc1c5040d38f633985be9c770b4c1984e3988fe4d5271ac04f022d350e24e8e350a02350a71bc385196938d6280849d09a517962ed85cf0bca3392719c3e91c0138c65f58bf10c0e2fda5f5c60b0c122faa717c5e70ba22fba364c6c92431382e19a82690ec91d4e3648f2b0ea63cba364ce0b0d9138b62f485e717cd37ce5f88381185534162e285db0bb22fba4ffcbe71a0a2f8a4b8c04323d125960e381f488471614018436786ce10dc211495d866a0d3a357c1cd0d5d15ce6f982170ae5189e313895d03be2592313c1db03ba25c2312c625018a189a379c3f1087a00f4068846306ca27fc6c6877126021bcc3c783870a2612424ffc3f1087a00f406885030a0e0e1c4ff84909c57140c283850d18a938a624f84ae9c4b0d443244e239d8e3b9c1068eb09c43111c35f4e1f83e2168270ec07900fe3db270dc3e3233538268c191750bda44c2700ce0107ea0fec8d445738422427a056c0ad0ae6018c02e8e1b1c123c1a70dc6e71e220f747954e099e2e0fcc78e4dd580c6018434d85be8dcf0f9c6ea45739c120fec1fa86e70ae5386612f80929c131b9c05680631c0338048c54dfd8bee35d24a7c12b1ff91b9e1f783e907c6466c056c0ad07b6008c00986e7097e0ea2373ce09015a0f6c011801f002612fc6fe83ad022a0bbc2ce866b129d125637384949c231e7c39482e89c1302b425f805d071602b41ed80230026253c1d440ad815a3864704806300ba151c659805f1e2e3c6473785651c21386670580630d91385e1f491769c2b0ffc8b44e0980c601747058e089bbf377c8c684032321377e1fc8dde9c270f8c1f783ed2339384626488ec9c1b21142ca4e0b87da0fbc1f491bc9c134864797806300ba48641f28f2a9bc7378c78c494f897e37f44a74e07a6ba0d126fec4bf1bf93816007841a9c073c8421d8e5a9c0310048c84dfd8046004c1d685fd075137e633d8df78bfa476a6f1cf0d07c23cba6efc3fb235902b605684dd1bbb2494438c6cb12551b2636483ff080246b2364d1a5080646a2247c6c90d4d02b624780ad10e201740318f169bb70ba40ff874902c608da6eac3e11e1521c624788709b5f15f42ce4d258ce2199427a494f803e004c08a8111119f19fc8ed4871815a0174438851d1e4d21c602e80ad07b613749e98f0b07c23caa2e0c6cf12ad123e05683db00c6123c2b9840307f6469426e806327a6462a2b9c0632351123e05683e307de466c1f683ef015a0f6c26e93d3237912163a282e88683170433285bc815b0f6c26e806300ba34940568eef07fe21c49e9916a815b02b42b9840107fe34941ed84dd00c614c48d640ad8ae60fd41ff8d25090a121c247848d07b61374031805f098a02b46fb93d31fea04ac83240ad9b5e137405d80ad00c6018402f8023002606f40b9817f06a6233c6ea867d0d7e253c1d58ff521fe461c1a09030919f19ec35f85fd0bee233a4a7c5f9129d37560318023002614cc1d6918c8ae714740318d2500ba3c640308ebd00be39bc242848f07b6137405d80ad0a6213142b98e93037a0d4c77e834102e63a0a6e6c601013a1172692c48d09ba253c1f483e707ca0f6c26e805d1e5e14cc02e83e707ca0fa479783dd1e2212ec1ed8dcd1a4a36bc35f4dcd8046004c2fc85f7075536d61b484229b5f02fc05d805d0abe10ba4a7c6d3129d36860ff8fc291e701a42eb83b51e39237e3a382e0919717dc2cd48b78aee163a45ac2c306c121c61f483f522b513766f1806300ba007c00984dd0a4e14a4208837d1bb2378c27d805f24aa1a0434b8dcd1bba376c45a88710b56404c098918090e321c446f88f3093a04746da48b580be017477b8e771e620bdc6ea44dd9bc6137445a88b71bbe36bc1f4805d07ce0f7478886a90046004c4658da11bd312fc1d648cb80ba36bc1f3806107d23b1c00f80131232121c24688cb03fe0ed4432893b8a4a0452465c05f00ba39e40308ec7127621c446585f905f219241a88f029b5f1aa4031806100ba004c01080691d7a3c742f485d7042608647538edd03ee36bc6d0893a9bbf137402e92551b9a37741f483e71e613776031805f00ba45b478d8131200522de6f184dd017602b4031805f0632495434c8dcd0a56042c0de8ddd1bbe0fa48b648b59bc6018c030805f10ba37e445a831924aa1a5c6e688b71f96400c2d59012916b378c42e8de900be37e405f80bb00c222d42ad8fca9bf717fc35f48b59062017c02e8013004207fc45b86971b4222d40fb81df1f7a087c7324de9803e004c6f44df9803e004c08e88ab1bd31a642928de59bb249526f1cde91bf2378c0308de49bf3378c02e8de91e5937de031805f07d24004095906a9bc7018c02e92490d3210546f14df589963ec26f9d0850446436a6e9c6991ba537c63d382e09bdf) (q (ReplayFast.packedGroup 6 0x33e248bcf5d122d3db63668cda9ebb1b3c36a8cfe9eaf2b047a6caa31e931b345534ac18d9e1b5456045f38f361e54385924d0be63d0e36085369e7f1bdc08a828500320a7412a4efd805600b412a80c51c4d396e06080c31cb53b9e016801b022902fe00d81f68047008c05f4ee1895200c2769ced313c53b7e0a2897e9da711e4713836d102d02fe05f8e269d531a642774ea5a58a190274ac4b31d271c7c3e24e9183aa09540628e2706f60db42cd498393061f520eac1d5038e167272dc255005e389a726c3991ae9392e3f687450f2e0b8c32a84b09c3b473c9278b7c9c3311e43144e138afa360a6efc7f51ae135ee2a88d7a9ba732fc6308b3f192e37362a48d9a9b8349fc1a04da58d32149c2774d838d2e16e26bdc3b5236135e6304860f17d935de304860f19a11ea608e87a89ae7152c2a68c369ae3127c6b84d6f8ad612526b6c03105b61d4e25586768d931b243a94d5b893e25fc92784ae9a87154463c4d15a3de1042686cd0d1de9341e2a88d648cb3196435f4bf3858619225f5c4790c892b2636786d31751238e14e88e293db071c2d049af97d62fca4a9c72905c5251e3948840928b0e8c0f685a0926f24dc36686cb19f924de9c08d00926b0b34499c7410fa1238647086cd0da22b0a490cb910d962e3a48ecccd0d9a332248bccdb0d9a335a485c2c10509242670884b491f31b3c54048f78d3214aa471c2a90c85238656086cb157d2326287851109fa2f2a463cc550d96315a45fc6cb134d22ee3658aa680030a34000489f80ca34523fec1930ff921a63438d42868f37041a3484f870235ca019c1970065211e23e8868807700ec70c482984363692373c3ef0dcd20967098dde9047171c68347c981a21f22410c1a30ac1207e2fc86488eeb036c3ba481d839e081a1b3c46106cd1b8e0d486e2902f150c6e6480f8b8a2dfa100c2ad04011d8607b88c68e7b032c3b04737800e481238ac07b00fe35ec90d8d7900fa35bc95e8d6d25ce360c3358663119118de35a8165005a4afc0618e27034e00322dec6b5017a02ec01180bf1c4e207a214c2d3065d09ce2928dd284c7012405040978bf617e404b80b30146006c21840978bf2109a010c263101e01ec03f807900fa008431b809704e63e547ba8f4d085216f4412884f0eb6234444f832b1f221b144a945bd80f201f403f8f75102e17fc13889351eba26bc3ea8715088a16347cb4429812e09cc03c807f0bf617dc407842903e63d72214c5f70bf61cf2139c097101e098c40b84350d7a01ec03f807900fa1cdc1398825109e1ebc214890b243610c429e897f1ee60db41bc84a111c63ddc7b884c311f20f7429188be8853109c062824f005e10c2139c273012e01e403e880f04c61cdc2fb81f30e7a3d5a139c80f04c61cdc04b827305520a7432342738d5e17dc40b843500f2093c01781c703aa10b423c84750e7a3d6c7b38f550b5a16f448d4097901e098c0108821108e208c07080e3016218dc1398817086a01fc03c807d0bee20a404b8429227244dc828856b103a27b448b442981621abc12781c7085120a603f807d014e0064025824f0e7a4252411c637126e09ce40b86bd0d761adc03f807900fa17fc2fd878904e624d484a89af0faa1c54222858d227520864078263102e10d441080b3084d208640b84350e6e35da39ec1df03b6208239bc637102e17ec490807f00f217ec2ff8935135e1f5438a84430ad220a231bc8170d7a01fc03c807d128a208c2fb893303c2099439b873d249a1c54222837d070a0e0447088bb123a23dc26184a30c6d23de29486d3128d234603d807d13b50086131880f00f601fc03c807d0a8e00844a288230bee24cc0f082650e6e493429d89088043203c13185471052211c2fb88d1004207cc03f807d00f23dd440b8435212a23dc13c913b008208ac76948f780fa01fc84a80791eea205c2a38829086a449c47b80df04463b4a47bc07900fa01fc7ba807b204605e4052402191a2203c1318547105201fc03c86af004202c41278019038e10a40718f971c3a084c7ae442980fe01e45648817086a01ec03f80df014e05e447b4021901e098c2a388290d5e234442385f7126e00840f98d5a804301ec03c807f1e9a06a43578e1d0c7e0a747cb8f99049e16a401081d5123610a423d85bc9ab701e403f8ac99eba38741068f7e935b11fc15480c6926f205c21a8d7691ef407c46ac8d51d52085c85048d5841a084476f48d1901e205c21a88cd88ee109a464c5ad0b86246a427c07900fa08240ed8264909711ec26d8912908f24843678952905301ec03f85ff0bf624d44d787d50e4a14ec4854823928a17ec411463780fe23dc8e7890884c7203c13186d5123918d60f0826484c7205c131807f00fa18d44d78ac90c6d18f60e2927e8c6f20a42ff89368c6b205c3ea8715135a098c31a87d50e2a26b43e88731122e15e442146358bfe2072131c07f00f201f431a85f30fae1f5439387150c7a098a31ac07900fa18d431b82628c6b01fc03c873d0e2a18d4221481780fe01f442385ff0bee17f446688d1102e212c56488d4909701e403e87d70e4e0adc1314847908e23242fc89350daa245a423c07900fa211c425884f0bf2251441289ed935e07844f687d6909f212c03c807d102e07844668265161626ba425c5fb0c022342423c847109e) (ReplayFast.packedGroup 6 0x387a4dcc0c106960aa419783330cc236cc0b049a18c920b1c36e899d0cd216fa4cec0c7126b093c3bbc34d065d1c9604b88c68c9f193c69a87c48ad317ec32044ab8cd2495208bc7070e1638dc8c38444812f045c2fd85f9084e0314218802f003617dc0fc836d06f611e4059921b08321c946c18097095615a48fc90850d9e0e145168ccf040a078484190bd0b5a42c237ec6fd0eed15a668a896c895734544b14097822e17e4218837b084e11e490d87251b0617ec062802f049e006c2fb81f906da02cc04b8419095615a436789351a2a1b840f0899d070a42f436090b8933b306c5d7860f070642f249ac6cf193e331424f857b0d16427449a8b1e8ad32a4c3de86cf204640c48179177070a38dc89a825d1f2512ae2fc843106f6109c23c921b1b061a7c2fd80c5005e006c2fb81f906da0de40598419133a12ac68a8205147a07846d28385216242e485a90bd210615a42d68cd4933b345455c47259ff6045c2fd85f90bee26747ea86cb0d9e412482e90dd194e2c9c2bc838503c2127c166868f0e49170e93f85c2933b10c4017801b03f20db47ea8447133a338461a8a45070a078485c8569216926762bc86d3146632a46118b2903c2127c1c282cd0d121c9695a8cb4888f47b46784117888e1c9433c8117137226744d049b98cf226e44cecdb3241925b65558aa114e62acc4278a6492c733ac66d8c2f19ea213c5fb47d58b0227b2392cffb088f111c33c8117083248346d98ea5242a42242bc896d0c8218142f787d10faa1d1c3cc8725133a1b3c4b181e120c625da4d3c30505c126764d3899d1bbe473c0a589989bbf269c4ce898d093e143c1c184ae9b6f32a460b8bd5109e32e24b6c96f12e625b46ef900a9b671ad48ed4a3d946627f451e884f140d2c2e2a18ea4952749343818a9295732a9c5588a771572213c5344447822e2c2c33d84471c3e10c46c585431fdd2c2e08b84471fde48342a18b0a96df2ff43678bde96171ad435f920d1faa10645b786050c8a07cc58590dd209207846db92191b652c2e15f86b50d7e021c20c86cb0da633346548a3303c20c4c5858da70f7a0d449268edf24852dbe90e90dd16de412290ec6cb0da633345b78a32a43315a43608ce09fab22ec7ea444785862fac22384269e871e1421f4b19870a2c62223cea5088e3472370c6cf1442275c514849f059a1a3c2bc86e10e821c2c3d68f430bdd045e0b4864108f2389c016801b022d12ae20c8ccd19622cc470e849f059a322425584fb060a34f290bc9e1023a287a90ace1f2142389a908c6990ced48368508426952742745498d71153d481e09084f8a40b08ec4c051fd8a2e36128fcc6cf198d47d669d84b4a3db1b4c66649478606251c3cf506b8f8e1ca48355003a0061f125b7c57903c217bc5b78b0a952b168c2ce83a31529229e05688a6a3d70b3417051e5908a0ba28f0d3270c91477e9ce8648a3b319cc3b24fef917e3fba585c579196a0df422e86410c92022430282b30bde2c2c13351d19a76351a8d8c79f0e22050a8d7c11d0f3e1c4409f518784ba26028bbcaa70c1e2a7a4e9c1e113a545863e8913b8e8e0b9a89cc74705c244de1819254a263012c053500ba01617ba894c8871c6d449e166830905c143fe3a390629b230de46c850fb860a242286eca450d9e28c286dc1d91b5d369661a8c27184641ac0f087490e961c1438f8cb516fa0e0c6078da5176d41ee17187490e0a41ea850c4790c81387e017801b1c3d42762bd860f0bdd22ee36988baa13731843678c50a12b30143678c00a12728443678a0893431b3c4d0508993561b3c4cf48bf8da622fa842cc1d0d9e30ba840c72905cd41ee0ef8e36a0d7281c57a906583c2418e16682e6a0bb30843678c34a0a311e4063504999e21b3c66547ff8ffe2af2818c9cf0d9e272a817ca770d9e29c2811cab10d9e2a72810c1e11c6d238e471824e9c3f0dec1b68e1ea03f012c050501985fa1e044205017908a0b9a809c7c50f8e1ca438f82e70caa12ca805c6050c81400e38f84b4918f231c800c6cf0da6319a7fdcff31a021b3c66c4ff38da61b2c66d4fef937e1b3c4d24fd595861b3c552484f890e213a7e7c487087d3e861c2922a9f3f1a6c2dc4f3f881a011c20a4ea5888e3a92769c1450a753a9635a82c304fe0a045f5844d0f12389c330802d066a3a4619781a702c12b3e9c482e3059a2b3a4edc08723a6130c1b689a3820600c24c1c60f1af51f5e2a68c6a8ebb1f44398864e888f111c04e875d1dfa3cfa3aec5430d6a1afc33c8ed31f21111e7528f97088e3a9411d84191eae245c74887d6864b1d7419247d7930624744c087d70e56268c3668b911952276c4d349a3971a268c65289db829a276a4c1c6cf0daa26f46608ba719de05344c189809d4b3a94223c44717e63e5a7cccf990d9a1b2c6314f9998ca1b446334f979f2e1b343678c529f2f319436a8c56888f092c12486b504762fcc7ab84471f2317cc7bfcf710d9a1b2c66e4f718be6337c3688ce08be71b3c36a86d31a05111e48b8e19243610643dd84471ee23dfc3668ca5093e17cc25884fb095631f427f840d17b93dfe20c921b1c32245c7b88d619ac21f443a38b291eef0c144204d6199be35846e08cd489571a6490d84ef09e212a42558e271ee7030c0904f718d9e1b546608d510f361c2c2fa857b1b82))) (q (ReplayFast.packedGroup 6 0x3fd43b2859c9a47127c691508998460dfc5f04e1f8b0215fc70f5083a43613ba835c5130a2e2f7a818cc570a362f02805c51f18ad3fd633985810b853f3e0ed8a089f27329c24f8c549f1b12cc62a4f6788ee1582754c081010e1162418c0ad106123260ea8ea88a1346f483a856b238913fe27f88c90a3e38ac62044ff8a123d9c27f4d9b8a9a366a754cea91c3d142661c8c550a122eea7b3c5010a2a2f127afc083004e170a27fcbdf09fe31fa752c6830d121a1459c4a5d8916123452e40238216008c2a08ea50d6a35847ab4edf9dbe2a6c2a48a8e9dbf15342a58a829d4b008c752810b11c13aa605e824e9d4b150433d85f71b1539361988333010a2672724c083010a0cca70fc99d006236de0ae85c29b4b14342908bc48ab702cc2ad499d85b20b6c0184955818a02cc1644951a436109c7b984f8926710748044923860e2c8a48fc57b1265222e343868916091ac619786b10ced214633d88508047150433d86b50046222c48f88511ee1247e011888b0a8219ec35a86cd0d9e1b2c35f85f719b9222e2ac854115720e941ca85590946151c90084dd02060dec018920b016a157a1bdc67b0d6a0b642c086768047008c2a0867b0d6a33d435f85f7122e0dec7b889230736247c36a895512a233046198bfb111610742438c9b0a9246ca48fc39b123d248e7b885411572248c48f86d5198230cc64d8bfb083a15246d2491f984632a420e891e924714a4724491f99be308c5f084891b6d0dee33d86b50a821afc2fb8cf50d9a1b3c3658ca5123e248c66e8c1f083a2c94347899d0736222c5ee8c7d0aa212848dc91b30a6e0f9c1fe837a933b2c94491891f0a822ae463e8551023a40240938125018202bc061802b05b626726efcc3517fa10747e74dc18a0e325a6dbc5e923692f46245848717a1369624391b29af745d48b1843b1f1935de0dd835c9ac317dc3dd44b78cce12dc9244cf983b60b82445c3a507360e5433d86b50946222c0818cf90d3200c416c867699f316042be87169577166c8ec85a29573128c29284c293b716fc2dd86e388fa0f42011c087004611dc371855f018206bc92140238046486c20c82df0a82025c55d8cf5084e10c40628479005e006c4ed84fb1ac217cc36786d5111637042948cc11686326c67c8ab917f535866b086cd0d96329466e888b1b8214a463e8d7719a235ec5ee4d9d8bfa393267ac67b0bfa36ca55dc097122d29ae91c82e10f471d143d14a3d8f5a1cec91c496d83e63eea4b1c36d0861222e2518da486f7133c1bcc73b0f59025e445842708f215a42238379111610c41b6837b084e11e490d80970832268451e8abb1b0625b4294840c86f3222c21384790ad2222c218836d06f60de400d802f084e11e4059921b088e025c20c89a103f228f45358ffb1b063454367896294d7328c66c8a2d198e336c6d28d831a2a078463d8ccf17b615441da90c0947b111c7f9416d836a05b24c1c5fb1b15213e4228b7e888f025c53f842708f2111c39fc6bd0c81111e04b844714fe10c401684270186486c1bc8da506f6048c23c8d8314ca0db400d802f0cfa10646c584c30bf613ec29481f913061cfc2bc884f0d9e33d451e87ad0fa217bc84e86c11942473463c4a3d859a1d1c18282e2909f36dc51e81e11b3a29ac4278c2b1be6121c85a4a6b95ce2f342a4811d1f75213e2bc884f14d536766118cd519022f8459483b5070204747fa4983a04636743678982998b1524588498397ae31dc6628983193d36766588c8919ce2fa45988ccd15731524250857b059a36723ebc54b0fad1cfe55c86cf0e7d29ae2e48a6a8e7f298454f873f150936962928ea899eb2c84582873f15b92aae14f8642888f3f54445842708f215a44458431003600bc2138479088e008c90d80970832268467a854113b6412482e90dd03c234d45558da50d9e33ec5a2884f059a2ff489d85230f5a473c64e4da5964e1c9416691609a6b329c3678cc299eb222c218801b134200bc0fc84270166028c23c8447209241747f790dd011a07847b18f6724323d7a617c02d0036043a60dc0491617038c04f4ab38aa2152c63f4447888e3f52555c6470dba0d02549c0690285222e53f80968b870cd419882a7049d111e04b8a7f086200bc21384790ad2006c4f180230b8615044ed84fb0d961b4c2238c23195228cc59481e1059a0c2434482e113720e042c58be10942148c64045c394fe278c21384790ad210c401780c5049e0dec01680c32436058419a82cb0cd2170c36586d3088e33545198b290af2171c0f0888a94ff19f42fc853f1b15222e184888a87d70ff41fb83eb231529ce2a88c768e7f1a342bc860f213a0ed42e487d10e7e16ba535d06b0b21297e02883aa93db1a6c33b49b9a3ca32d2392cce1213a334a04bc0970e4a426a4d0c5f71c3d1c9639289ed0bf2008c90d8087137219048f084791c4e00bc1bd89a0937317e432084790c5a389c01689b88e4b27b42fc87250cf22c2c6c549ed8e4a025c90d8419084e10c406280b308f200bc00d837b06da360c1028a651a2a15a40fc89ed14d61b3c627909d0fa21cc452f4a6b98b230145088b01178231741c081e103fe420a52fcc4d1a5628224f6ca7d14fe27b42e48a5e94cb17dc32049ed950229f45358a7f14be42741c0875c8fab1f5412749e38bee109c218847913c6) (q (ReplayFast.packedGroup 6 0x387c90f4d3b83be273a267cd3b0f5a1cc439d9089094215242675089981e38dc6214d6b992e35ac59f4d65a112152491087ad0f322df46b28b00a113310c64d8d510f361c144078d6719213f3e2a18dd49ebf0e0c6024ab98a822ae2721c5130889377616692b498e3152c2a68c709bab17e43dd4d5b8af217c267ac30b148d28f60ff8e4292b71d1438649538af61a4c303892f83fe16c2495c11d0d2a12842a4922106f30de426848df8fea17ba3eac5c916fd1f36292855686f7143c1c1830706f5111620e83851c52356c3cd81450e16481419a437b83c224220bbc4a10a9228f491040bd8c924b4420840238d6a008c67a8177017a11147fd82d31ebe041c1bd814502ba3dfc6ee87cd0f72231c3ea86cb184237545ef47d5984637545f047b999521b2c69a437ba1363e4205ec17719ea008c05e87b90faa3e5c6288c0115f2311462b8a7b06f610741668c4f213a3f3c3e8830511bd1f563ea8145017a05dc67a867b217a24aa472c8e5182124ae48b91e51256127c3d6879912a51ee63ea817700461ee23eac02319ea05dc05e906d12b63e5c8f2849f1eae0c4449786bd0faa0b2c171874b0e3e254e25884b30a2e42243668bdc925f05dc836895b1eae008c05e8f9723ca127c18892190b8619d4165866905b624bc17184af0e9606e438f8121096213ec279927109e924be33482cb241a14ac25886130f3e0c0c4a940bd82ee33d4011867b029602f40a287b9125e42f62fb817b1b152aee20e8aba9feb2a9c5258a85157704742a89008925f3d5c48b8f9712561eb43cc892f1a8e0c1c582492ba3ca24ac85e86cd183d24be3a3879905c6351c1668b048f73051467a86b506321acc92a817b09f61a5c6b089171f2e479424f84b10f361e54385924d12561b3449740bd9fea41b405e86bd157616741cf87b8817b41b490c85c3017a12aa90cc0190056045205ecff50b860b6c25783530666021412780bd16b24d442cf51e5995247363668ca4a0db0b4c18c91e491cb2c4c5488bcf060e145c4724dcd859a127c69e48e596262a445e7853b859a0dfc8fa44af830a012408a417799ea008c33d86cf095e11144728f972126312c6028c61150217dc6c589e312b610740a2817716020b3418281db05c21d0c9268d3b0a76052c2b68bc106f641b42eb8c5c91cb12bc67a84450d9e008c6e6923312b60dec8e6869924aa492418184fb11ca48c49279219167d493e69f82cd15ea48ee8b08ae6a4631b3c8178abd22c229a2472ca2717aa2a6c4728c16a39b051436791cd0d9e48c28e6cbd515362c7465f8c1718ea32e428791cca4671b543678c3319823d748b08bfa9b9b19ec0a58dcd0bee362c0bd895aa46348c43d68d3b1ba548c624f86cf0f321cec90f92251a8e2c42912c2cd060e34fa90fca8f14a63b7c91c4dcd8daa1b3c64d8cc11b9a2d0a90ec2ad000548661668d3ea42b166c02981f091cb0dfc0ed89088d631ad435844af8d9e008c2578f97118e23943e691e0895f1b5436986cf19ea485482e8d031a6a255c3e684aea42b0b4c36a86cf19ea008c35a831923c20bc40a5876502f635846198c9b19823d7470ec41d1c392ee628e85071771483628b8503178947e628e8bbea13717dc84d40fb81f6049270fc379239d1f361698f5f020e387c2fb87cd119616740ae92ba9bab10741bf90bd1ab61ebc28a84ff0e16375439251e58eca0bc26eac57d0cf61a6c6ea867709520ea48ee859ea3c30c6447bd25511ee1aca8ecc7ad0f3238a21bdc5f70d2e37f41bd8dae934f0b340ed89a6a39b0b3424e86950af60dfc69b51758942152491c4d3ba442303c85e8c429a470e7c2cf495b9fea17dc55d91750b3924be6528c1f19a2107484e492b984642f4654491f88ee10b23eac33506620a9c3ea44459faa1114464cd350f071b2c2b7c6d31951111667a8783088a15ba3e6c5f721362aec16c82db16b115be01188c71ff6417424f841d123e1b3c2f9895712b617dc5a282cd12560df41cf838f1192267419a81451a46356c3d7856f0f9924ae2fb8dfd239a1a4c67d491f9ff6417420e8023118e127c494892519c21b3466e85f7164e0b34347891f239a36bc1cf838f03b223244ce8335028a430418288df0f59111636986cb004633d43c188c71ff63dc4495892f1466308c24f85f7083a2ca41668689061247341be839f071e34ec222899d119214042ba857b065e32042ce8cd5250e377e34d8ddea39b2aec2cd81450aea491c8ea51b3838e34228c3c57d0b3d45de1e48f9ea1b717dc6d750b18bee168a6efc3c90b7d1e0e7ea8cf521621e0c3698d3521b612be24f86cf0da63fec5fe850f06fe377c89a84aea1b71b4c82e4783a16233d401190db164e3e4c6538cd9059a45da222c6df0e821d0c3c187d105c2111412e85f4a2ef308420e8bdf06fe338434786cd19ba17dc8bb84ff123e37f46d7869b06f7014c1b7837b03e1247e669891f0e4945de2fb841d095e356c3cd81450e161c946fe8daf22eb014c3dc50db8d96436c6544d3b9a7638a286dc49f0d963fec5948be121123dc416686890612145471485f70f2a1e7c36f87290af60b8486d8cd4a2c3127c20e850f06fe121c257843f226b1c1c3cd50c198423e4c65391d519b1348e691897f186a107468050bd893e47523eac7d5049e42e600c802f075142c601188c6a137) (ReplayFast.packedGroup 6 0x1ebc39881168b170b4c7c98cd9066a08ec2fa87d10f323e32267c75d1ab5111616683090dbe34dc2c587eb05c21634353443f859a0c246f8437b8bf236ca1bcc69506f105ee1bd8d4f06f6008c90f817b0d6a408c21f8b1f123a313416683051f9e052c5eb84cf093e34f221fc02306f6487c0bd90230d9e2cc421f8c5886f705ec01186b506f6042c85e8559088a331c58f8c77199a247464f8fcf012e04742a889331831111635a86cf0daa32245988ceb196233bc08e85491f9e025c804841d184d0dee0bd80230d6a0dec6638c77199a2474626849d1f9e306464f841d0aa214dc3d687991a8d0dee0bd80230d6a1b3c36a8c8918b233bc7e7837b184d10fe9128cb086f733ac70e8cb082f705ec6a7817b02160dec01190bd0ab210fc5168c7b15422c8c6518cdb03c204742a8896c887f05ec2ac90bd021615041bd80230d6a15e421f8fcf012e1e144f284450caa128450a8c811812078420e913b0fa217bc3609274888b111457589d716522c1420e81e10aa249d2222c57903be11123c2c57914422c4c54881e1059a0c1c22282e109361d243829239196910fe7ab91e50f0a078421f84a1088a1e9e59486cd164911161668307088a37c221fc43f19011e1651986cd145d11163478695190105ee1bd817b243e1e142228a2d18a230745508b231246328c0f0849f070a0b3417086e19a7212ca222c02302f6487c3c2837b088a052c1d384cf24e21e9c24f86e10fde2baa370c41d216607843708a328fdf0b345d783071a791e9e6008a0915f2078418382cd110e49b2267c8e5188911162228f971eae127c26786cd183e28bc592838503c20c1c4dc47858d6a150c6ea89170d6a150c6ea817b243e0dec2bc84451f2e3d5c24f84cf0d9a28bc59281e10ddb1a3c327c2cd0f4e0b9a267ccdf0c9e052c5f04445a3fa28820bdc37b02f611146288c7b15422c8c166892323a111161bd84cf02f611143f7878515d6275c5258b0515f210741c281e10aa212843768cb48f0b0dec267817b0fde11142ac8785012e1a3c2bc90bd13ca0b34520849f0dbe1ef43ca8d47142a40846044a4198022aec61c49e594e210747fa47ef8af228846348c4516262a449378695093a3772222cc8119b632a45538c57094211123c2cf4d122e3e5c8f28579093e11143668c1f18fa2c9420e87ee888b15e46408a331652308c34a81e1059a4ad471b417b899e0dec33c802305a60c6483690bd05e205140b9817b06b60d846c586030c7e1acc92a890724a213ec34086e5088a314463d8b231946127c4f244459ffe1e14575844515f11e163c2849f088a30244f2c55106f11e1661c855109420de608e83788dcb496c66d44cf86f61ad42a18dd5122e3e5c2bc91e5093e1e147ab84cf0f3e1c7c39486e50d9a28bc8328b248dcb32045948695059a1b923c2c37b0d6a150c6ea91e50ab20b4c18c906d217a0bc40b981d906c2495c96886cd18fa341c59244cf9f2e491c6a3843f8d9a31f21bdc37b1a9e0dec08585410d9e008c35a90bd099e3f3c55e8c171b8210fc5208b3f192e078416683070a921284535443f8d9e10fc57a8b1115ce10744f2443f8af21b3c1668f43087e0c1c7ae443f859a15e4367841d090e0e0484d843f21fe1e127aec2cd140e493c6074f438d9e2edc9488bcc9b831fcc29486670d66130c0f9830306fa374c4dc8b3f1b82325c08e8fb89ba7078469d4c17982e31d458e8cbf144e1a5416683070af2078417087490e861c1436f8cb509360df41c084c30a522f5255ecabd21122a6a267c6d50d9e3d5c7ae8c9b168633042bc86950a921284166872286f71b3c35a84cf0d32487c6e98fcf029647841bd8f43244a2bd491d8b3e9e871b3c580909318c230145e082cd03c21074243838122723d0a1bdcb1d144e312c1bd8bd4a3c31b3c54092311535374e36a86cf1eae31945a19225198134566bb80c6899f1ad42678d151f9e1b3c8f08dd325262bd45888e1d16014a4e36791e10af2422416692250d9e310c6029291883a426a8f0ca9b18ea2c746b5cc4b1acb0b3418391d09a2b1b543678f571eba326c6328b43059a15e434a849d0dbe1e545be44cf8d9e008c35a82d3063241b485e82f1028a07640b9810706c215649688d651f9e0b1c48391e124aa1acc68a868109f60ecc94884cf1ad54a4663a8c17197e312c6a3928f9d2638da6b2c6d50d9e35946604d3d8a2e34f2859c49f070a107465a87bd249a14dc2a38097216549b671b926ca1670e1420e81f321654a164228cb48fdf15443f74539870a4a121bcc3790a714a161c18baea5073a4c65a527583e6430a4f2c4870702473c4f2843ea1371a54250909a8ddb1bb43de47a385c61e8c26852718af229c453d8aa7149629841c2849f0d1e145c69b82cb088949be5489021182149b665a8381177547f60a58a9116262f3c62281e1060e47f2934c3c90681193e2ed83830a2e193a3f7d2330fdd48e61be92390a52130a7ffcc69162630446228ca1023a0e143078ffea4b732a4611844518ad495e6408cdf18ae351c3cd8705101e359c66a4db7805636da927c4a10d2a07846f8524798ae351c640523998220e045e74dff810e37fa87fca1f1622078487f5233859a1a543a0521f8d32481618c9254a17b2e74092802b05b6170a84dd247239d1c8e3919238a1132a3c53b84a1083a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac2d0804d15da2af433d85f70a821afc39a841b00fe003433585a1072a0cfc6d7862f06a20d249958e0704ae09fc7218e2f08da38749b483431a3636b401b87730516185c15c407d8cf617dc35285410d7e1cd45cc83031bba4a8403e83550c9101f69bc834500fa012c317833b116a0d840f880a3005e071470e84350686381415880590522389c39b8189083e04a422f8d6e9bbb05f41ad4b998d4a1cd45cc4d1b8676198c33682b1031212fc97b85310dae37f46db8e3908fa13e25ccc5411c511a962fb8ddd06062e643528543030222d41b080e31a36168a55dc6cb0da62aea76dc67b0d7e19ac2ce4b999bba0c0c02586a50a86060455ec8b517320d82352c67b0bee1afc6ee87350a66108455e86a5048d37762fb8ddd16be150c858804d1da70ea42bf859c9c870b0c13f8e3786ba389615382548a2314443658abc96bf17dc6d787350cf61afc33585a116be003497b8e249c0f4a747034e258cc619b49e9842109fe49f427a4ddd80961cd42fb8ddd1c4a150c1d4802f17e607c2712cb5f0bee19ec35f838b1c4a00326eecdfd0e6a17dc714854317e63772717c2af0ad137762fb8ddc9c5317dc33d86bf06360e2a70ec02f005649cc94d80c31be3389c0064abb97c22aec0348f229bbb012c0518dc181c62fb22adc0af0ab536de157862c9b4b11ec1e94d079a0e29126c0cbeb084d35ce08091dc90530dac60b422f845e3a8c414907e9a7b147c6d2423583b608d269bc1db26fd341e680823d175131561f384011ddd30f62ce867305e1307e2ce857f0b0230760808030982f0b5416b803097db054c3224a9981860f4a272c4e509b219da491c923157908be54c822e978f18b43234bbd977a43841188ec4977b086410f8ee497730ab41024b0f8a9a31ca53acd7314e92af683591f918a92aee66d8aa1984610746544a998446083475c4a8d9df2450c10b90f48a232a342889030909b02744264a8d97fa319c2878ce08a2314542888be094eb30e42a88c4494d7144c5dc422fa1b220a476d4215842a08cc117821d1d6d299e07980f50ced0de63418378937326e486c821f1db529467178bed0baa2fe2520c2cf059a2b32516c33d122927960ff8cd2937308641188eb892db29d42438a6692a312345e88bac8fbf0d2c3ef49338a2e2f5248bc47b082923c648b88f09253318c2818c989247146429089f4922f145c2818bc691e330f42858bbc91171b345e647f5936610a23f1ce0d05c11d1e5e58ae5176a1ba634a84a1083a154437486048e4b13d43f184ee8bb3171c2ec8ab48e470dac1ea46ed88f237fa2e4c5c919ed18162a886048dcb1fb4353464f823a3f92302c4a1246d16363668a68888b4a0c714443f83ba1d721bcc68d0d1e2c3a18ac31906b50c4e2508378861f0e0c2f188f08597127c2508c4082f7143463b41178fea4752011c11700460b2c0bd8ccb0d963332184c313061e293216dc4f9079214ca165c6d3022e05ec0119048822f05ec7fd82db022e15042bc8445062a0b2c33a817b0b1a1b2c7bf8a33165229fc0f08309184617bc1be838109862f84291843e8bdf4a1417042db822e15e4222831505a60b2c0bd8a31125224945528b2703c244ec3e88ce11efe1a3c53f864f1842329c250841d18fe17bc392860505b5045e2c68117088a0c5433082cb02f61b2c4638f7114662ca41bd81e1061244a4611458d862a0b4c0bd8fd4888b163422246c183c2405c65a45f3919a25422c6c6d30b190b6e16d82d90ce619a40848031079a16e22c6c58d022e0c54169817b0e8d16362bc8315059605ec2f989df143a289434a858c8be705ec18a82cb05a615e408b86c103c244ec3d686cf1a6a17cc64e91cf14fe107482e46c194a22a3434a8a990b1b15242508722862b0c54222c17b1ff50c5622285410dca16340bd85790d821b2c37684a31efe28cc18a8a7f03c2308c59482cd05c21d243828cb51b020df44198be08ddb1b04365858d14661b940f086c10af216340bd843f91161b2c64087b91652128421f46c18af21114372858d02f628c465381e119c23dfc53f8c21083a1b0418886ec8d831eb43e885f50bde08ec3608ed30669239634d86770847160c21148878bf20e5c229444582f63fec08b817b088a1fbe28c88c6888b15e408b86e50b1a05ec36588c70f72127c594868908891b963f786cb0dca16340858aa68dcb1fbc2c6817b18ae2a9c7bf867f06f6146437247ef8b1a05ec08b810b1549195e02983ab005e07d22c6c6d30b1a05ec08b86570e8f1b3c25185410cfa2d145618d01148a0b34183857903c20b843a485f30e0a0dec2c98c3506fa0e04261852317f91bb63a382e88caf1b3c376817b0b1a36dc32b81450fde051464e92210f5a221c0bb8b3c910f12842bc923316891fbe52881771519195e3b28331066a156464e8ac31a0229145a2834d0d5e1524250857903c20b3434a8123211a195c7dd872905ee0b82376c6cf02f6330a2c6c10b0da6045e0bd8023209205ec2c68a31022e2a940f08cd90af233847c986ed164d16360bd86cf168a05ec69a81171faa48942c6458b8792103208bc17b0b1a19fc7fd90dd0af21fbc7bf837b18420e143dc841d0b16051408b90c08fdf0b4c0bd8ffb0cfe163436785f319860dec7218c348f0b12a42c189ec8ebb0e148018e368b1b05ec46341178f5a) (q (ReplayFast.packedGroup 6 0x4392731c1910312398a0dbc56b036d32ce35e828093d71504659404180823b924e1c9eb03be270a882cdf106da003287fc0510985438619e82d1064143062508d52a17b17f42d14833894620ca154c2a904a908be10a822ea167426c88891a10b5a46ea84dd09b220a169c889509b8b5616a48d14a4d803601ba2f3c5e7213527660ed81dd155d27064e08a4d03b627624e0c1df03ba27022f3c5d50bc2179c671509ba13633b42e88ce4a137172c2ee8cf6a127178c6764d5d9aba031a7b7c2171edd422615786289fb70bbc3b3413b9fb604ec097812d1de904ee7ed8e6b027639d27edc139026e04ac7f24ee39dc604e40958fda9dc73b8c7344853a11204e44294ee3825e3b8a844cead025e3992841c961021d41b601483aaa0d7299c087506581da0552818cf1b0a6a3c52810c0c10591405e31b82b0a0130c643594fff852e1cba0d6c1ad024d07e60298031072a07e24ccd217011a2bd408e8c0e923f04744cc42a5805e00b416e8370839b0734152927e8fb303bc3758120822b010c08a437388ea0dcc03546fd87ca1f6230dc36d123d0efe2d383bf0dfa186a7fac5fb04fd3f1607781249f3f0ab49e44f938356049a7c6c461092507e602981f89bcb160c1e685be9bc346c425a4dcf8cea19a42794d8d8a7e1172659d1d30985255e90190829233014c39b48fb8b5a16a48b748e98662198419980851b66180492142498492008a46dc1d1040d22ce035802f040d21ee23184cb1b19215623483690771214e0958fb88b830be48a9401fa71234e45be401390d61b4c6e785c110d6007c009811510f6153447d88550a5232cc18880ac8b83170442988b32492255a429c6cf10d520e67f38de11ded170643586d3123221ac2e08853107213742a688548b83170400f80130229170648c886b00c6018402f85c1015a236c26e869710ca32cc29488e90a9a3e3449f81ff1bca3f22474c8fd0a9623a27c6c06300c2153426684c9127e07fc8844cb3915623062a688c08b8324644358cb30b8138761cd88ca99670c1443248fb92ae153447d487b90d6170626e85c090cb21942a6887a924b0bd41798fca92331a64476c8b311b7170443548b38da621aa438c527196521ae4358871124a387405688b3029623b426e806300c2017c08e88db0db61fcc48c8f8d1bcb131c7e248db90e2249470e80ad1166052c476886b023a007c00988db0a0637947c6ce1d10e22494030805f0d2e24647e186a91f913876185886a95db17dc1cd8d74910f14fc44349458c022512067c5fd15d900ee067803a876317fc1d844578d6a387222ac4570d7a11527c0c2c10576031a7bfc0512452044238ec49f09621c749324f79854634427b8d1df0c81242e14282830576095204cc09912153d7606080c30c51378e040808708b520964128de29e9b0f3c3108f9e9e870ab43214ee581be028a769c57f072a166a000c0cf0001396e76985a29c9b0d540064e37893e12ca717c4a724e538a6218800c9bff061407886f69bbb014408a4b0f95662c3c6534dad8186109c0064d718b0202ea6b7c03102ba393268dd0cd1e5e084488f42bd85060a1415e825497d747646b84261847a09823a3c04f03e10b161a4874705891d4e34d875297a745448b186c722cd054e0a986468e6f021c39b4b99835e0cc24d0c9a122563e0412e90a29343268412c825f1ef126867b0825b212d1f261a4800d1c0e0cfa38ac29d04a11bb635f9337030913be11e832083cb011c94040bb8bee167203ec07d0bee18bc33d80bb0a82362c35f84ef04ae0b0c0c092cb050207b40f2800d257a09549738efd2502106490d8e5b17d64bfc143843324e60d2414c85630abe11c438a934700e20ae2277c67b0bee150435f84ef037606e403982c50dda0d243a3800d17d6389c08589a08e8f4ac4977825b06891bb62fb82bf06aa003437686408d4b00f43e444ef8cf61afc3358d8b0b7a1d1c2d040bb80fa17dc33d86a50176362c35f84ef03d60b0c9658281001a3bf437b44ef8e8e06e429984ef01a610841a482c51246096c55ec3451577071c12944ef8cc619b424082c7057e0d540068421243637fc27f847709dd1d1e0c28e1d26c24d441ad43a984aa0aa42b440bb82fe02ea110c3111549072633981c9242902ee352807d0bee2af405d82c303ca38dc14040bb8a222af45cc86a503de4a04177835b06c20afc2a185330bee216c1a780bb018606bc0d58d73084e15fc55d82210752166c1b586c917ea1d1c5e94c678d9e0c2c5934bfd834e49ca5ccc6a516bf258437b43a98bee0dbc320862d1bfa1a6c02983a906d613e24b0c02b12c12af6352802303d60c6c45a477380a6166a352c07d0bee19ec0c086a51b161afc33585a10b7a06ec299807308420b1419f892304be09741a48345057e09422dec5bd030a020c70e80f126c20144006873786da00c2110cc6704423382352c5f70a8616742d1857f0c2f01441d4428b83fe313a0c0c2c3050901f603e810b030201f439a828b02fa07ac02585f70cf6185c35f833b0a661084177813b0715185e2a180a3016202bc07188348517060c5af41818bee19ec0c18d8a80fb17dc33d807d1b16060418d88b5004508866808bfd186a4584661407d8cf617dc35285410d7e19ac03e8aed13c6003439a833f05160d4c1aa8220851719ec2fb85410d7e) (ReplayFast.packedGroup 6 0x40e2066c03d019a05ac0e181549ca317ec7284eaf8056005c0fa4db193de167a5f9c53f1ba9284e3698f3d0d4d25364a6912521a2084479a494d94263b2411590908ff32fcc3fc894d1d5e15ac6d84eafa11a087c75747f98ff208ac1098ec50ad63b025f9cbf32086433c2b590c897e72fcc6d18211209e15ac8904da39d3615ac7984bf39b464462280c5fb17e5046608c872c891f1a542f0850111be0c342474f4b870a163a691c57d1a453cf63418ca89e3f455c899831f205938ae0ef88909a1f0f246cf4c419c56310428c851f187127fe0438061055a414223bc08708ee343a12cc9ff1f063d9412c8f7c988338ac63f8e2b0a26310274cc549193531b6636854d194139de6528c71198120e641c8e771f5a04c474c4e77826e04b473b4f19a42615826fdc67b1bf53c5616183588277393c1fa8f18826b04ec09a4f138bfe1682782c6650cce2b1a77fc23d21c106a60d48f669da34b443244ecf8bc23332766c6b510252136300884c9d9711940cd872e9a0b112c4b149ff93fe44b412e90a493ff097c12d90988fd3036c3f4482393fe208c6828bf88aab15ac2aa4e6f853a39ba141c1cd1b320a0a75bc04723dd017623c82a300b93a8e02292808777118c1ee83ba9a2f063c68b4ea18662095227bc18f09ed3a7e233829b26091f4e1ee87d29d3b074c12a4e7d8d7a1922738c4cd077939be13482c88b6f16dc72fc47d00d50566074815889ef119427b4e55835e158202ec05d01ce031a559c6cb1565394e06e863b092d39462fc8d7e9c9f393c78683e9232d393e1ee83e31e4d38f62b885652081388e02781109c03138426b8676826b04d474b905b02623eaa09ac135026604f47d44de3a1ba1b2c6ecc6d31465372605791ee9b8f371c12e82591e79371e79b825b1f6936e6250876e840311f410085b7005e01aa6aec4371aba17b43c687550849357621b8f8c991f17846474229845242ac87a82111df108a6114821f04263a8a114d07f04563ae2113c227211e08cc74e4227844e08a476349258606249448a4a8d951a357472a82191ca1357610f82311ed12a367c18f6f1cbd085610a89b915190d1e1a38dc71d3534be0e481f29427084c10f8eb292bb1fe44a6d039043e3a2a4a1cfaf1b72413a3fcc22b04263a3229bc49f142614da148ce2312861fe414849439c46089411582131d6d24f6095900c92770fa41ee8f1080eb039c03a493987e64692498c0e700e523d625189ec91bf127428084b0917317f445c489d847a20460438081010a020c0468f751e9610740a6889c8efb0204041877c803b204400e440d80d6103245cc53f0742378a44ccb4b10b5007600e8d2e8edf107446f8536803b007405c8029004a0054013876f0e2e052c035476f817200a400e889907a2009400a8d670ede0c6449d4899804a00546b386db1bb121ce34b9136901718048ed43bf8cd219cc2dc412387de380200ec1231a5e216c00e80b5017202ac05b8d5d002a02140138083169639244ae866924aa0d441df81f10ff3087c118822b20f90efe5a58081002a0214013827d077e07da105cd37041609823f0c5ab1e3d048e74f81230fc20214041885b1c920cd41a888730cd2495449e41238fc2048c42d43bf810202142ff828082472d2c74f8e83024602e405b80b501020214041895d1b6e21cc3348ed1127a0efc92a83530ff208644058e551cfa05ac74748779ca621dc72782591ca921de12d825d1d4121ce05b80b90c5a009c1028e6f0b560efa2edc6691c79048e3f081228523372474e41239d3e048c05a8025002a009c43b83bf0b5624f443985db127222645a59249024207dc148811d0426399244cc0b7016a0d3c44c45db816e02e431643bf816e02e431680b7004e08140438ebf010a3ad476485a712710a462d58931010e00a400a808511ea052c29288b9075a0f842ed8ecf1e123c4c148846906d217b41df48778cd202dc0138205016a0214041895d066e226443b8939129a22742d5833d1d7522663f380b7004e081405c80850c5a39c47658eb50b5621cc4a1833d11313ad675a85ed1d913b2e76685ed1e0939c605b8027040a021c77f8e711d7e426c17c88729d3f02dc05a808501063a0c74f866912b93a7e74180b7016a02140418e9f0ce6257274fc0b7004e49fc2df4e839c92216a5a5c08501062d2a729ce531d3e097c765412382463a0c34b92550d2e02dc0428027010649fc2df8673066a05d2091cf1502453a0e05c80b50abe020c74180872062243a78ac0b9016e009c31682051cdf3c7c2d48ebc824724f449880b5004a178c45c814b024623d4737811d10e53b460428ed1010e3c5478f85ed1292384c49c4a958bfa2a528ecc02f005a0b728eac5fd0b3546ee2fd87baa3470a0c8d0c0e30141459e968836081ab039406a4aa9834206f22ecc5d9155217345565161953a07744e54a2983be076c5144d159f0234528a9c6791f21190e8f188548c47188c321492f8d2624ba8a8cf9f1c8a190a89dd0f51fd20be48ab512b833a36ea11ac54f046944a63808742902719f4409511383be0c141668890839f0aac943927f039e0bc23e0c0190f81442602480a6a1cb0aac00150e385aa0bc27bcc5ff0b392e6629f83a1098511fe23f8f78835306a45cc4e239c46438c10b82112149438e847822321c53b9614a82910512))) (q (ReplayFast.packedGroup 6 0x1b923bfc6010f7505464228d2a829f053c0a8877e91db467c8ca85352069230667b9256915b0e446f448ab92a205f4087811301ea49aa453c32b257d21c60098107183921ae7b78e5690cb34e48f541379cf204dc7d7412d826204b474d438786ca0e1a42ec1eb0bfe30f2418c5f910311e8e8658f2d0422447226ec5f91a4d09ce28c90028027004c1858dd080c302341334013802623b202fc11d059a1e8a009c2730026017c6b488f680bf004c030805f1ace137443586cf10ca24fc47e80ad823a3682009c273063202b443584dd0026151c43888a710ba20c491288ac84e726840568273115621ac46084dc934309cc29486b30632004a0aac1551dc604e40978853041a399a43bc2111f81022643b89a1026602224aec95d20863a6c108904ea47b17fc4094fab823a3eaa90ec09d0c020a127f8c5fb1a4d0bd617a82f31f99386e7f890fc99cb088c761458f8aee17142c74be797ce33942f18bee97cf175c2e58be691eb23d47958e1b235138ce86b821b1db10efe33986690cde19d42df921d077d2d86153923c96a714045f248f59c6623d478e448d891a2d1c2458b52891b121c2468b60974b1b545d251ed85a20b3c5255161873247528a6d15103fe3b1a8a2c1ff0bae3b1a849d2490cca167a563c6650cce14a45635077a0be081a3c0c7810601417e2c081c50b39401e82f8fe902563be27b4c6cb23d93d4e51491609c5b18c431d914c999b3b7c6668a9097cb3d4c2f08e2d0bd62f927a9cf5321262fe27a9c5dd1c593d0683b8571238139ee3658a3292730f8449c4a4fa33a46b41ee91bc8f4b15ac3d2447188e20ef2341c6870d05024e23084390922293c0494e6381a2036c7a945058da21412264c4cb099245126b1c6cb0da230ca4c2cd631ed23d0421e9006892f119c31c84969223113c4884929836a2612282c505125139867318e7b03163982825c1332095345e23c842c935b02144d6478780f61e1a3d2c46101b6345c3d2526595ba2c841da8b04999b2a9c2a88a8494e729cc66652638a9615245e6525da4c61a9a692cd2523ed46fe8df906f0aca14227f8c2f71fe146fe2b385089a77077469d5147a37e18cc8a3525b835634060cf835a99ef131469e850717bd225e67b8d0088d311a444b88548a9f153c11c5003870a400c7a552579a7a2f2c28e8c7ea4a300b4713524f8cd219cc2dd44a7894e043a923cb990ce2033a838cd3924b11c760da85130e392a4e28e8a92a0db00548364d259b4a349282cc43908c2022a6decdbd24b117365c685cd1711414e82c90530c6641c282cc63b0c624162715c2cf1c550a4e14b829321a5490e25a8d3920a148f633486610cde19d474e523b8da61b4463e52398daa30c2341c6890d062c4291bc6cf193948ce3678bce9ce32c3c6614db59c92490a2d8c68b0b6124ee2378e7091eb0f9c49d489f8cfa23d22dec6b50b7900060c980008cbb085c44f446988d236d22f2c65d0bc91f4e23187d280bb021c02e42c5a5960b127fac2c31fe9379634d8de4830317ec0c0495182fa25428c5c1a525454226331866b0c4a16fc23e921b21120032721c5fb1c850af62fd82bc8c0b1a343024dd385be374a44fc2b3113d1f2635a87c89c0f1ad47034bc397862f542a68bce9c9f0384488461f809e4972225c04d06da112c1d5419b83361b1c30f413b8276393c1f683e507be3c2a09dc13b23160fe41f88f16a317462c1ff8f06827704ec8c645e58cca19cc33585e4a46304240818422a4430aac9e452158a4a3eca906c5fb102547f68fe8022a407361c33387f2a3fb18046d951f985660d728f2c2c716c947860e382a8844f17ec16182270301477e2a08832a3b71a5c7098d9f1b5e0ab431e47b7882e1edc20a4f1983463c628d2c2d11a9144de1d08dfca21b175c0ff910c827704ec8d251338b22211482849bd998205344de4cf7a26633dc3078cfca26718243058cf29a0333ec68186071a0116c62bd860f0b6144b60ed81dd155944861cc88caa13714646214a6b94d648345dd850b187137a629f84c284bf12fc12f4dc780a237a2044c0891b8e3cea71ac9611c6942662be89eca12347641ba508f89ea03bc392508d93ee1b3c4fe507d83fe04741804823823a208a82dd3c905560cba4a9c5d112a5414616782e6a063077c427c5cb109e0ba2816c31909560bc27fbd0471f8604ac75c4fd186320bc433486129f67128c2618051075600b41b587249f5b1cb411b4f8d88c6124a7c1d23f06b9089e0f981f70bf64e52107c227041d3df634f8f908c7f18fc35f4f7589be06b22c3cc2f0b0e48f400c810e9bdb0b3c3f14829873242f22e3c5c71bd9018e03188289edf3c2c21c8f089ed3358c7fb425f80a23b9c1d640898112371c7d9825f1fa13d9e1ba83d09e7b006401581109dc3041c08084229d1f0bbc37b4d2d81c20292676ce2708a907562fb81d499c710ac2074ba388d62e8a2f8c0f51dc10c862f88d2d0641036606c8db7065d2f464f781eb1e25256e078816092a303841314823860e04fc4ad88408bcb0dd41ea45df8da6308a2e9c67f182e37c433b45c992a22f4460a4229961e3382113c229043a089a0e1c8230bca070c2ef85d319c5070e2f281c319d9083e11482270436083c75841c38b1217942e4415582aa070c74782112089070e111820d1d19055681d8e8b042e) (q (ReplayFast.packedGroup 6 0x193e18c8d691ace335c3278fc50c4a3f948bf8c8b0c162cfc08e8c9699172ccc08e8c8a99af0c646b485291eda335c59d8c9318be366c67f52eda2e243dc2d591849f530fbc8034cfd97ee1b3c5ed427184e20cd24dac9b51a3d2fd65fa85e919f9347e67e86d519b126d618c8f6d19ae26d40da88f70db233fc7e28b3b1926153408e8fa91e323f9a327c3191a3e3f1459d864f19254bae8bd8ef307f6457a941c4b90ced3db636a8f6c935f26bc5fb4d3986c20d6c95382a12505333e18c8d669233487468e8817109a071c042805306da246469c8efc95974dfc5654cab8ca212ca5bfcb7f199d305e2bd860f125d2d360ff8caa90ff07ac43f8b4d05e20e3c1cf8c1684970b6412592e9866a1ddc4ad52e7a3aa268454a4bd187362f42972c1df23d54b7e2be889ea5bb0f342998724a5b719a496cc5331f154b5e79e82d30aa6170c0f78faea5ab0b4483e52898212040c4f74ea18cd23e2c1e18c16983f21fc2ff8c1e866f3a8419b4c1f820e307a692c49b1bd12f9e06788b925112f46082810d17a114f62be8d24892f14f45f340dd81ba125a2aac4650aa91bf606d86fc836f036c0db4a95a3aa2a5290acf692091229e0d388a68b7b1ae42de51d58afe47525b0c32716c135760bf84bd022511862308d5c9adb1ad46b651f78d3248523f4c18f0fd115560c785548dfb118c37e41b7831e06da5e8c87f17a134466888ece85b70b6c8fb43af80a20eba969c69b0792128c291872498cb319457f52cb87921a6c8b3c4a3211d451e06991669c5b38b48a3417b8a3e05ea632cc5f18ca283477f8b68a59306bc9534d01824e3e4c68052c783de348a962cc9b094233025bcc5fd16f14b0e34f85d51f214b061668ad4a5770e6c8584f878d6a3e1a6a1c6750cd2000c92746618fae29ca124ce3b0852056c12480c6877f19841df481f90520e64890881f129615fc67646878d0a1a1a636cc6d0a96350a95cc67305aa0b5c95bcb591195354e24f8d52a56b486c20846238c46477293ac55305a63e0a025c04b24e94ac69098db68bab188c2ea5279805a006c0884261843209827c5c67505ae1c92767c2f1020e305a6b9c1af035613c2423cd9906811a8605880af016606ec1a78d728c471a847678f8b15da436c6fe839f0bee079c3118d0f0c82079c2fb8f8b23ca49e434f91ef1882479433f852d0842211c79f419b88e6066a711c2f11d5e388a484c0c1049e0d3421446a38ca2164a350cf8b1d9e2bb46fe90db06fa076434f86a3061a1a847ea8909118d1a8e36586a30d422c044848a529a1f1a6c6874f59811a3d62343c6870d122c22957c6d3199d49c6938827ea55b0384140524b85a208f49254ba78c0220624dec9bd174d3e061ca8c5585aa4152373c67d1f01048e09186e71e0e0fcc78b43ef98aa3bcc1f79168a55732c42a48c889f1717ac7c547f581820d343fa46239b32188c93f52a98d964a963698b28a5471b3c56e52a1884616ea94fc621079e0d028eac39323a910368f780b308194a6653381109b3f15f46cf836b13b54a5e1d091d4a52b15fc252922ca5272d642cf4c538a32147c6294e119c22351a948c6f71bba167a81ac59f0b4619c481a52898afe160482a528581824a0e05782c8a4fb02cc3db5279803a2d644f7859a977349cc79f45d58d961b4c2ea8cd4955708145dc8aaaa4eb027c4a58152a4e7397c3205271a03e0a02937c0c31ee1072633981c8a4db3a8c0f285a296f30e845bc8b98a14333b48508454839307242ce52578a923352692c57f1a4948fe28081f08edf15ec3b740419202010420b5231a6b61902912c02f003607d2673c5e119cd47ee3698cd4a3bb17843658ce694e729cc64f4ce78baa339a29ec5e10bd614f28e9c9ab146e023461351a58da63d4a767c6cb0da63b3a35dc6bb0c91467e5ce8e3a9e7f105479f91eea0ab043482a509b8a1a426a8cac50d0a3e320282ac105006127b62f889eca06b1af42615003895223927d7c0f102212dbe7c58b6e9f4b068494481bc9f171b2c93c4f899786152c2a88bc497c702742a18184919f17e44674bd78d9e2f5a192c2d1047a0c9208bc14d0942045a2e3c2cd0b8d14f62ea8be2864b1074250814d064a14f27c3d20d00453e0e4ad8764822f045c6a04823836a141c411492b829a24aa7c0c4a311c9260611e89809edf067c0934e8b90a63966234903f02663e92234c8531d150c1e29a846880bf128434a830700bd26164c2886b0262380e7b78e03087210dc7c34e03a2ba10f47c4486b90d6380c21b843d1cb13dbe7c591730876457a771cf2f02624042770cbfd06b93a6e77190548387070c8be4a999532019a72bd1d91ecd26b607180a48027004c4d6461f8026187a6e8c013246136c60098db097a3004c5e84477802611da2f8c0130be1108e009842291cb004c4724da180263b822e9c0130ba535ce0098f829233004c48c4d15802634524f7c01313dd35b60098d6c83f3004c0fc49eb802627aa6b7c0131f0111fe009847e9a73004c6b74c1f8026307a39bc0130e6d34460098d728fbf004c3ef49a38026268a60bc013182d2676009899c952b004c54a4b5980262d6267bc0131a2125d60098974983b004c91f4b19802647ea4d0c01323b9197e009865e818f004c0634031802600c249fc01323a523f63008d26908b1d3c8d246e59632) (ReplayFast.packedGroup 6 0x6f40558583127e0bb426186770d2e14c222dc0d50a62093c34b83591376484c0d0897505024e2c3048e2488b3078c0f580d5058609a413b82bb0582252c6b3853108b609dc0f481eb098211641d58a2d86d623c222dc0d51ace14c45f2894b08b649fc7e28135130a0d542ae8429145a2b6e63185619a7a158222dc53f08b522f645e8bb6827b3c3472e843d1e4d04c609890f102663f0a098c13d02623f2212ecfb11f7e097479c4a2d95b62edc5a38bab1459364e6c985a90b5645c26c9d0eb0b4e43da5d6d17b22ca10f47c747e18fc23af42d38ec897572edc5d68551175530f68b58e171de9229687583e921dd14be4528d0a87533e4c8cf42f382462dba127c31906c103566c482f31e7a035429783a905a6154c6c985011376093a1d4c2f31e7a14bc4c5829101aa0bcc79e852f0752262c1ab8eb50bee30f24c5c9bb24fd0ea61d48ff48a5f0bcc79e80d519ca14bc16985530a0237bc148452f81aa0bcc79e8ce5205a13fc2978e4304a638544c58e989d6b0bcc8168eb501a9262e18182f3205a14bc27f80d50bee436c2d187231f8a1b244c585d519bf41d466f8f2e9d6b3cf412984ff0a5e3a6668d8b6e9c671b8c3204e2da33a465c2008f0c9a37346c2f185d5172633a451a823d00d23b5a70acfc5026937be15f8351049e0cba672c6dd259a0d725facbf51bde3ab410b90a297eb437c672908a97af014493c83ac970b01441d649259fea3c545b082f09163432c8a482231e590bce75180d5116214ac80482f306ae191c93c89158dc623c63648b6e85e722c448a852b2012035417985f71c460b540fa8b6f003623c436442f39f8a22c448a852b201213fc06a86490c820d544928d9905e62e143648ae50baa383a5c2c6e31a160dac6fe49259c460b540fa8b6f00361b8c36449158a020352478d21307a122f63658bb491630bbc7e2852b0269229624186e30b6a38141ba489d89063812440c12b1f851f862d487e08b8317047614815809e482433b861f0afe07d2401c8bd114a220440a8803113a22c22e0d10107ea445217bcbd717d10bce47882f30b823f92179c2f705e63fb2478cb8521f104de49289151fce0be487940d59b120352096c12d026d035606a852b11e238547e88f3d17ea3cbc8668d1b04461b748a54e1581aa23c4295900917ea0bbc7074bf5a5862fd2707cfc51dc645f26bcc98515dd355622e84269a73366494383589a530dac3644c639e5e318c8ce4cdf82564042631c3f523792d5616985c300a23eba06acf7d01a926ee05880c1037903564dd830318c6035417886730fba14bc27f8fc500a2010c2cf8cde93f7493c2ed83cb0c51035663189bb060614bc27f8fc501aa21740f792d71b122aec09a8ee3022200b427f852f24260f4411986c91dae27ec11e8b5481ab26ec18180d518c626ec7e284ff0a5e337e5f28ee299af09a48d94c99a4260f4409d4c8ba04206f2638c37524163d9a631c9bb060623da2f6c5ed1792087447a45ed8466086c71991250bda444206ac0d51a512b8e3668ae297873e245e1926317c12fee51d8bdd8d9a1b545f04bd39c623a6247aceb51d7d048e09188f497970d847d2835897933c9476c85ed1e692efe5a581749617180c58584549313472489e85ed2371222e20f83b707ba0f622c2d2eb0b0a10041f98eec8b0b3be41fa91648ac314742858c7e87db0fb477983e51ddd0fb61f68e1487df38b48e3914b0c7246f20d7c319191606ba1a5c0c50b0906be18c83ef035e184c34b862522fe38c44c441af8632359c18c8625131238c44458319035e0c541ac92131e3203a41eb9183037a45c40cf84cd1fd506be18c8e0f1f8a06bc7f58553069a0d2c25e87bb0ac2484c2c2827706c115862b08bbe93132f745fd8989179206d46bc8cd6835f0c647e28feb035e0c549098f19177d06be0d789b5177f460c1eb84cd22e128ee7b68bdc8b0b02cc9098d5487df0c6435983190b0a359c1f749dd8daa32024decd990dba363c17846098cfe27721f7c3190c120c541ac921301d20f5c03983ef1df245ec1f4916e8c13189418c8fc5137a1ad41698553069a3a8c25e84bf0f763e0c13b83610c12484c1eb49bd86323f144da83d71f4a0d8469c82c100e63ea22c2c9bd0b0a228a4dec319062a0d649098f1901d206f40398f5d033a38ec3fa902b1dee45e44de83e907ea45b44898bd28b0b0c646b3858493bb2d2c169858325051fd66388cde8b0b0c642c292550cc619a417892871d4612f43dd82770429161618c858505a6154c3b287f512b5228e63e86cf1935161694e8fc5136a0f5c45145838b06161482a48a393ba04747e98fe3076a228a4eecad5166a27741da823d225d228e97e8a3a8c13228c5df86070c12324408e8b38977f3fa47f083e11fc526ee83083191376262e5358bcb13162efc5ef8ae5036a46bc6a349bb863226ec5358f9918c60c6436a8e771a8e01a43cf87110281318e36a8c7e937729ac5fc8cdd137632646318069036a46c46a350619f2214ac3594e999af22fea73bc11d164d30c62438c3099bf31f466f85511ced31c66388e991ced3db63678bfa9cab127464d49b5818a4cba0d7c1af26523952327c64f1369347e178804f23d109c62a982d312b609c493a4cff87360bbc8c3464f8c9e347a66bc54d20c23c648c1464f8632193c645c4fb0d65)))) (q (q (ReplayFast.packedGroup 6 0xe8e0d783a307f20fc479543a39e220ffc8cd4393977e0c64066852f09fe2f9c2998f3d0bfa42f41c983a3006203bc29e859c8d5719c4332857f0a7a2a6484746038186019a100c5330a22080227fc31909fe14cc30144ff85d62efc0668105021a13fc1a989bb24261aaa27fc52f021a041406684a305d62efc18c867f06ba1ab45f2824709fd1ab61ae8831067e4a341a482c5013e07ec0e6820d06851586795893d20dd14be5df8319019a0bac29783531376484c2b08533021a0414355c29124fe4f240178df10dcd108e34d8de50846174a2b0c3190ac2180e2888f3d0c122fd22b0c52f242626ec1a982eb177e033433f84a3020a04342b089ef0c46441447286028c47130c35e85a08ac3043408280cd05d62efc2b08603a7920a422b0c69b0dce1ae47d9452f85d62efc18c80cd0cfe0d742b0852f0a651706834894f1e2115862b08f3d0c120c642888bf48ac30d741758bbf019a19fc297c4a3020a04342978263251a13fa297c10d020a0334251835d05d62efc33f82c509ff2394910829081ab154c1a740cd9b12004406a90090199122e08583a6819b03347c8445b820e0bbc6d8420196de06be71681af07e60fd479741af9e4e0fec8de413d97f22ed42458bde819b004406a90090199046e2a08543074d0336008811b0216004403e80cd09fe0e9c21084dc8237033400885410a8601f41d340cd819a004406ac10b0a55033606680112012035408584ff16de161469c85c1043a318a06ac2ef019b0044804810b09fe033403e84211fe2349c5b7810709fe209424185f900460354323827918c6188c2f1860281ab046c1008d1a819b00442a0852b00220334804807c819b140480480cd0d7a489409e40cd8022150453586b90d7a19fc7e880cd05e2154c28086750cd20b545b78b970d5a439468d40cd80223f442a08a6b0d7a116c33f82eb0c92190409d82010a5d00466c480d5002203343558bbf063214c42b08421035e1cfe51690548c13262c67240cd80220bbc00883190ac2004418c853101991186230806907da21ac5e48aee819b004406a860905d60434355867f020a049418c8421098620c47f884a5014e10c422d8667084220946318f67018611ec9098e2d01fe0fec066460981aa00445df86ab10060c6433f86bd0d7214c4304845b104a38cc39f84a505d6218222dc5590a622f0c22d90cb04563cb2401c8a5100506be41881af0f8122962fb85810b41200e2fb85a10afe4152355c01106323e4232bcf2d0462087c8a486dd2239193e18c8b6e8c073094034886a8bdb40341fa8ffc88c342bc87e82111e050fb673c82f91d8d00466c4801086cb0fb461e4271914a3ae20e1c5ed0385093e4c288bc83d30c5c1858ae483870c2c6bc40b78d6e166a008c0d500220bc42a982d510b6415405b84bf06d63f4447840b780220bc406a80b705aa19d413884c30d7a192436e820e816f035400882f105aa070c2a9885b20aa19bc05b8f8109820e440e5c6031a4d02e651289df13e228c450e892b12cd02de00882f10ce619d406a80b71fa2130c2b086bd0b422dbc5f28c62816f09c4008c0b701aa02e42988561084220c40e180110cae06be2608850802302dc06a80b90a62070c0f4810d1bfa00440fa92250396276c33384c30d7a04f648a8640819b3a1c73a8f231cba3c34796813d1cc23a5c29a80ed019902e635980b71ace070c06a867f24aa198c3328e3f17e6043425f84bd014e232c91289650172093c1ac92b10c8d02e66b383d5024649543318bf30c5e18fc1ea920108622f0c0d780b91c1235ec5d941af9d8a21ac78d8f330b5a2ec205cc21b2216440c88b910f224643541b280d708c102de05c80d5035e02dc0e181e90e46193c0f38b79072a41543648b4b1005193e24b89ae83d318240f392950c9d06be35980b981aa19fc0f481e7017212ec2cc83951b16216c82a40b9816e070c298834b07ae02e40d7464f913241520f4c0d50a62070c0d780b7097e04340fa802f07aa02e6091830b15c62b9a05bc0d503d21aac2b081c3016e193c0f383950742415405c8b4b07a21b24401464f8d562f9470745618ac2230205bc1e90386035433f810d020a0bb432781e70afa166c91686b70cce129449f8c71241602dc31485b8924b37a445c893e8c9f035408686ab17ca07d422d802f193238520f4cd670a61070e0e181e904e23f4442e860916de116639186c883d303540e1810d05e207a435e85ff0c022eac33a84c320da018c1df41af8d3e03540d7864e84e340b429841e985e20b54334866f0cea154c33f890b03d209fc5b08e9d13760d7a0f4c2f105aa020482a892505761b744fd41c383d2078c0f580d504e2070c043905506da182422c82771c7e0852138c2c30bf622d478a81a117da06f20e1c1e903d6070c13890090c12125c39189af8d92230431291c7108f2f4c4d7427181aa14c422c824f06b206841388fa48c13402424b860888b314c422c866324a9070e06a81eb03d209dc68c8e0508b2402424b86090e461b2446081c31e5e086c88f460995b6116e4608bc30ab2471222cc531097a1eea0f4c45903d20b0c42341e981aa078c0f4808720aa0db449f8d3d0a62116c12786b706b2068435e86089a7b37a4213921306c1211e15d84831c32211a22cc4591a7208525d5cccf0a6118260f481e30cfe) (q (ReplayFast.packedGroup 6 0x327408e8b4487e3342c32043eb895248421f2c5770b5e2dec2c842f3816202cc315429f85e60a7a1efc3f107d60f7c8cd83e523210fc65278939232e0f9c8c643df87e20f7c8d44449a34609fa211c827047a228209ed1cb02790f3633986751f02188a1d6d1e719610b1616287f4872741741c8c6cb0bbd0d3e3678cd286974bdc4da935509f104b60969006862b0d3471d42c5858a0bcc2e287d725550bce6368cb90a923242162c29f0b8a29ca14fcc6d19a908a658782291ce2152464e424f8a1a147c60441f58d9646520e1d28b06b9062e2fb85a080c73624031410780e602bc07380e5019b02c441a40a59d9e078c438406380c6029406681070316352c03e418b814a03346a5889900c602940838d11005a033432f92e70036018c052810b019a1444299818b0746093a0c5c02d0d364b72083c063014a041c08580cd1a9614cc5b783ad035d062629c8bba826b1ae435b800d220a3552031c0a500c619bc178804f0d6a03345e58d991c0a04d436c81c324a2044209ac0a500c619bc17886b51796252c06686b90cc61adc33680d5031a074c29984bf08b90356006841b058a36640074063814a03346a580d51f2217e432480631f220b0c06a85f9026a306c4a0873f08a9018e7c880a50586226409a80cd0d3607d406a8c1b00c60bb40c44063819a0f341e7889905e2018c6764189862a388a09ac1f501aa0294066829f026a0d841ac81890bf238e43224135814a07d414f889905e60bb406682c70a6604d42ae835b1ae630740c592a6862b0bb433f865f102a19dc07785330a790bce06692db05e10a7e0fa8899053e029429985110d92093a14fc0cd03ea029417982f1009e3cf414f42f3819a1a6c96c429f8d3617c4299908e83eb035405280cd0a7e13740fa8899053e250418a80cd053e250429f84dd021a041497382f307a61c5c0f1834a85e714fc1c882f2862b14fc44c82f117ce043403182f388a611543008b0b26e50a7e1e6858318aa227a0fac0d51132041497380a501aa14fc26e81f505e638fc18a829f0d910c565f28cbb03d22fbc44a8ae485e7033405282f116de19a47c5829f897e048a0fac53f019a128c33f869b053e482417983bf113e04342c181f50c023aa2179c2ed25bd0a7e1df82f081ab02940668d4b01a90a0e30184f281ab03547c8424f94a207a48be41cb879a0efa06ac0d5014a352c06641c3936a484c18a4189848a14cc27841358a66347c27840d581aa15144288b6f074e0a7a06ac189057e029409a80c324260d6c95380d505a6062e061895b1c15018e0288062826b062405282c3057e0b1c44c80c724b626f406689ad0cfe0434082813506b6067467b8e3b084e070c128818b04a2128c33f8dcf09e62394907862d06d6093c034886b0a5e148418b8d0c838713c40e582f2826b062405282c3057e0b1c44c80c724b626f44d6867f06aa1f7c213929d026a062e0e584bd0c7e2dbc0e18584831302941ac8361034226ec1a780a506b20d840d086490bf649d205bc18903160ac45218322814b0a0c0528319016e042c288842085070a0c0528df9014a0c645b783930216041c9e983ad9a520eb21c9c10b053f14cc0d74283819a0c645df80a5050601f414f867f0202042c08382eb27a6185c2889003074618944238a51238d0b6e29e859a853f02941418bbf0202116a141c0a50916029418c85ed016f042c29940a5863203341c98351014a19b4331800d031a074c14180b7074214ca05bc66b016d0a0e006921b16de222c1b68dc684030edc1f0824683a7486c392802d12ad06362f9802d0861029618c80cd0cfe02940e9829f031a48bc2fe853305de1aaa0c6c18d03a60c649e9418d8cfe0e4c05281d3053e0d441ab83190402095c30082c111fa2d4c40c89110a220a0c8de907523123cbc7cd911f236e398c0c68055006a0a5c82c420185de0e4c05281d3177e0804066429f88923882100c2eb00a22f5c082883107221b9c4aa8e4507a61b2442386251299074e052831903a6180440c820083a703341c983510bda02945df831905d6306c17984550cfe138426b84e309b6250423a8e01053e108c16d40a5814a1ab40e5c4bf1efd029617780a50d5a2efc18c859f0b0215fc82a8532814b1ab405284bf074d02961778393014a0b04131831907260d440528b5316de048c0e586ad019a0aec33f84d709c2000c5df81231282138433f82eb06ea1bd4299812309c219fc1ba84e309ae074c82a41cb87260294356831916de03340918351177e0f3c18c82bb0cfe135c27080031049029635683190a661ab405284bd03950a7e14f8002814b193c09186ad0726033427084d709c60afc33f8003114a250418c84970a66041415f867f0006048c16380a506a22efc17584bd021a0dd431f803103a7074c23048a587260d445df8319019a4a7c412c5330847041408684228f6304ac7e646ad85de1ab239fc36b0f620f4c32089548d5b1cfc3568393177e033435585970bee17fc1758f7f25be0e54722862520aa075c14e82c901660f4c3648803908e2532355c59d1b5e1aaa39fc0cd0d5a0bbc2cf91870d551ab65df83190bda0e9c3e0873e8bdb0c640d78b6e8a5f30a45798c2d03fe23d227fcdeb042236aa1c9c2ef0725100e29a8f2487471b243e181af874606bc20183f707fa3c2a1ffc5ed1cf1) (ReplayFast.packedGroup 6 0x414299812506f21b2c6ec86d31652320408e81dd1f7911260bb8f69087f1b2c3698aa71652444c66d44138d3e1b2c1bc88c70a32177c36986e50d122ca2139c38507022f02066c3850b2902e605c81770d96033408591091ed237648fd81dd0da64aa445f861704e6308a066cf690d3e1b4c9548fd519aa374c2e340b982ee477434f87ef0d9605dc752869f242a1a9c3f687bf019a02e461543cda4420d721e2c2af06b90e3e8ec8d9086f305dc7b4409381a2024a056c04901590c9633585a085af1a7c16ac5011f2105de7be85010022278c0bb92c31fe61b4c73d86cb03b62a848624273811a07fc7aa425d86fa42c212ac64d1c961a9a129c5ff1b5d093e370884084230c6c1b0417b89761afa0bbc0111175046634d8d6c8023004460f8f7d0022018c0c091e51052098a056c44904c602c412a40118022008c05690db1ef902b605690b11ef902b6008889900c60e7c08089ef01760044085868700222264031838f1a220c0c752837d02164b0c35387ed0eae1e5c25a86d118c900463658010814f34241a8832e80231a7c44c8011014e046403190b105a63cf42e18faf1a463a942a9830325861b447cc8b43015a39540bb41199e7a2d52053c06325763df2008c8990d3e0044414806280230c5c05386cb0da6004461192c3242a045e36581170d12231c28c86e4822f2c0413985190c961b92066c6e50d4e475c19240118022029c36586d318464aa403185330d96339c29186d3242a3fbc5198cd50c2e02340ee857703fe422c7aa8119046e34b409c9038814f4aa40318011014e02b406682f0815b02b403192c31e7a081c7c891e5015242c41488b5906ae0d440778210819b4ae47c840ad80c619fc34d857d1b5e4b1c35b9298814f018c251839b020a148c2998623079a19942f84011814e0334056801105ae0b5409286cf20ba3fbc90a90dd0c1214bc04681dd1e6e26b49b18290819b02b400882d504a644247e2824e815b004405380ad062e0b5c09286cb242a1a0c84d85e1019a44242d740cd8d4e1fb43cb86e51a8e303a05ccd2b140d02b6056801100c60b5482a83c5077d02b600882d505ae049410382eb062e1b4c36592a919aa02b464040a7802219cc16b82d52526018a008c0110172045c00b80a701de018c12e81b102f603341bc425d81de005c053802b04a6093c7c890db040e1b3c12e424f937e30d452284531a0e023479d41178172004400b80a701de018c1788303022e06c412780cd8dd647c40548a5b01990c9662e873f18b1045e18186832586045c86d81770d961b449624117a5860c0c341850521620df462086a70fda1e5c25a88c681730414008c0b9022e0c9488481250222010c028801102f6018c1bcc41307663104463904906f2303450e843f19290de63678379093a12c43ca87a11cee134a008cd2300210c9608b80b922120494088804300a2018c17892c70606093e20983b30d961a0c84d85af064a2bd41278b30864b0c942f0848f0dca303a192c325191116be4c88c0518862c0462c8a11011a04742f08f46864b0474434424f8bc21b920bdc9bf186a2914229817b0e29045e0928165049e16bc34e86cf022e0c9238ac08d1e6d1a765d489bf1986114c0bd814d1f3916be0928165049e442496186d30d962e4434e85af03ba3ef47b28715133225f22d7d217144e16bc4b447159f7a3d944cc891e8d3b32c48e989ab029a3d42127c0b900c633fc178417b99e2077452241778d963e6484d8d210d4d02e634e82f106063e4405c817b02ee045c2839236817302e434192c3049d1a7634e85f100c63cf4296811116b21c5a2f8c67f021a27bc031839b0b421adc33b8617127e36541288715253a17c239fcd2b14210846301894304220fb61f68f02842308443d847178086105a373c5731d7a083476e46d9984a32bc20e8ce889c30b4c27046ada412215a355ce4506b91a1e3688c528cbf0c5c353464f840e38fc87146459f26049c0cf89e68b072e945c7453985e2078c82a424f8d4e1fb43f587ab0e9e093c29c451f943a023460645058d0e0c5c28292c30d4e1fb43cb923b11be3e62286c1e70be509765188b2719a614bc12e424f849e1b4c5158a1513ae4b544f4424fa5861a9c3f687bf03ba34ac41592ae82ef05dc6578b93029a26a205cc0b9064a07742c1417b849e05ec0ee851f0a1a285229cc6d30a711036021840c8c2f3914155d3c9055617c2301d0431f7a04ac758425d83fe09722f9c9ef256d17c64dd835c8bdb48e461045d583fe08f486b45af829a3e8a08bc1171461093e2ea817b0da616bc41587bd0e06093c2868a1516e2350463445af8a1a31ea2c1c58301720c9408b85af0bda1ef44158d2b191e2e6c4d88b37125632da2f6c74f0bda2c6c65b8b8318e60b44349907c8bdb1c0c3d085ed1a822bcc8ba8c0c8bdb2b5c8ba8b748b5f2e8464a8b3d136e24ac65e411798fe2e3c6538cd9134a045c61045838d0e175435387ed0da61efc3d5853910562dfa29ccc1918ee331c64f8b87133e05346984533820a4b4a297ce7718fd148699a924a8a23245c3db4325984a33a45c989a9165e32bc51a8325190d13c62c98cb50aee33ca0bbcccb195e321c0bb8b2e882714b420944e18b86125c4ad44a98bf20e5c6c64497818224d2245c3851d2a3d2a230c38d20a9116e062820488a7))) (q (ReplayFast.packedGroup 6 0xff424ac72f0f161b1c24843fd80aa1f6475c4327a1de0c9c87883fd21e90c9e1ed90ef0166370c6e285df21ea10041f98eb921d2039c06f80e506d6244c42590d91ed6411c1e984e309ae43cc31d856b031e3f0c02b8495051a0a3c14490e721ee434c43083270cd51256877846500f2032424a86c7886a10e421590ec8cd70a3494590e68bbf0f6c877827121d60f740f290e88b8f05a40b5895b203916e64ea90d2884b049c7e143099eea3fda153c65d21b10a060338ff6847f417c11f41ed8b8e0c22075c319087e495206ac6c7219d01d690e91e11a3901be335894501e218dc35a85ff23aa3de494b859b03b207ac1be839900de252c682873516ca0d2420f82470c7628ec1f383fd07b21084425875f18922e049218a9680df03540378075016203ac14040d58cd6198c12380d50832486c7138563083e11e41f386410b72211c21940b7816e0cea078c1ed0a8617fc0788eda83db021c42640f1a3aa07b415380f117c50a9e2a1867b0bfe06e406982a71a3a0b0c15d86bf06ae35bc2ef86630cd6091c2198e4d24aa11d42dc8424854f02748ea85430cf617fc13487e5018a0a9c6f88df68fcb19ec07586be8d3b3ddc0da869c8e6f164c38f8caa8dbb179c8c244af86162c421c8ce41009e0e4425781f687230e440f9468b8d261a2c5a245738ae62fd2319c50b24c1185e25f8ddc87ff04741ed8617105e1c8c1ea802d024a0ffa30bcfc52009184630b8aae8b7700643f242f5a2760bd470d4425a586225a100c611084907a65a085c71659055e0dd80c680ef01dc4ec81df139901de4ec8a34801f055c03b801b026a00b401781e91c0a003c39b82010ac507a600d813502ae0d249a7834282af01dc00d8135005a00bc966800d24361cdc4454077803604d40178077147619ac331824702ae422421985bb1c61055e36e927f06920ab4319843280ef006c09a866300ee0e2c92a81e880ef245400d81350d6a00bc48b834300ee22744884077803604d40178915122e0d0c3358663267a0d440ab8e05001e0a641a2921b0ac60c7c2df85ab058601dc11e89f8922f1adc36e8f4324fd2276335866303fa08646f285bf113a0d2248ac01b026a091a488cac503fe2d4209ac6b50e6a01bc059928b026923f635b926d048d072e01481cb13d923d6031831119e91b062bc81e105ce1b043a1837d1a4a1b7a3fbc4a10aa21fda3c0c2cd03fe1e044d348f18afa1a5c4ed863d018a0ab41e88e1291cb35d442591da846b174415b81ff046a269a190c33d064123064608bcc91bf0adc45f48c18d9e2f1245fc1db041508ce26384cd2021087610e82331d7522f677590e7043e455a45ad2a9168922b64bb808d13ad22ae031831a914b17dc7b8435f81ce0d7a08ac18501e2045200bc6e70a4e01cc94080af002e0482450ca0b03b629f2128c02304a119867788ef70a6a39fa1d6c3ad0cc2322244fd27308211bd637a8640912b0e6403e48779cae0f4234dc953225221021f5c3c90d36423a1ddc43d23c60eea176ca670dee268417683ea86530ca416e483187ba3e321d6c66107591b9e0928127002e3722264d14909923f742638fd68ae720c42b98877041a1b9c2658e6690ef3a9c2658e648ae715cc11182171be921c68659149041a4472418c83109963ed443b8e6882ab05545fa4869a3420a4222cc459035d09ce5f48273176d215e0e68e4504f920d624b81610b8520c6373909e905f0f5c1ea80b3149920960bb881f874242f240cc7230b0920562ac8625108e2f0c8c14423884625223f8c5e7048d1fbe829906f20f218e482b47eb8bae46b23efc8b51f211f561cd92890b351c5e38b82208d131a241ad41ed876200c40f68a9484430c5c11047b9a55a49c238bc6cf0da61c5a3d8c6d518ed1eae4b089ee8eaf17dc1cc88290f3a02f41e3881e8e7f0884367871786222b0a38ad24524b117962f287230b3512be22b84ae8dcb1b3c55845f18be20cfa370c91d0d9e1b5467746d1883a430a34ed24102e11a266dd83588d0f077c0ee89c48d07077c0ee89c88cbf1b344ee4659971a1b345c8464d8f7e1f52325d28f0965185e55f85c5156d14661398f5e827b04f466e8c3117f10d3e1a78cfa894f38f48634081810a0204140437b8182030c3164117894e49aa05cc3172586171c08b810b01721b2c28c40b98b8e045c7be837b017207643659375255220ac34487050fe2197a1bdc67f0a860dec26e885b0d4202a412345198a32402a304d2b306b517c670383488bc305f422a45df9c322132290c5f9246910fe3318658817f00bc05f43918f1237fa08bd2c3022d0b5e34492a4822f0b5c34f843f0d96045c7f986d31f2222fc9548a33072220bc3dc8b910a421ef21c8c4e114fe3cf208bc5890722178418b869f1f2214042e380630a2a44c475786cb022e177c2f892d3024917c634f86d325523fbc2ef8a33011a4b4c7a3811d1901177e34f8e3f0da64aa47f78a3319aa02340ff82ef1ed5045e34f81168b8f4b0c21f45af859e4b02056c0ad1215151e2a88db889670e142594515862e02e21f5c67907d514161d0892489ef0c1497244a5894a22b2269cac70fe5053e03d814e83370a6c0cd40db81b613da247c049115511262a391be882706140788bfc84ab145412a40b98d3e3e4428080b886f325e469940b9a58602e4209844900c6) (q (ReplayFast.packedGroup 6 0x1560049047007a3ae402a80d100f20d54873808504ae223437880871b76061c9b6829304d2083a043c009208e095c44686ef21ce00f46e18dc5010e0a4c1368b96810f439c0688079010d0216004904706aa439c01e8eb900aa10f40688079000a02140b486a50dde1be437f84930c5e0b24143808781221cba042c009208e00f421e80d1000a021437f8009208e370c1aa90e71d72015403c8dc51b7644ac0c3819f250a18540988293053643dc31f820f15760c546ae4085892618bc6454083a1ce020c04280871c9240748698455063e220a049c3fd0077010c01d403d88ce119487b847f21e50026002800901523ae201dc00523dd002603281b31fee496c03281b3050100160578009000a3dac06f8280800b00148798009208e43bc2b58465064e032401d84910f221bec0db8009208e02bc2e3403ba1de10f487490ef016610d421c800b21d9002607280e9042900162ad800901ca411c00290eb09b613ac878812f1f85001600290e901be3dac01e90ef087a13143e987710de20252004c00521d243bc75c800921d6024c26f90f10de600ec7b54093898a001487490ef1d72002487587d30ee21bc405980af01623fdc4ba8f6b087a0372004c4db09d604c2002c00921e21c64002830901e6014425f81bb0221002600484fb01263ae409c813101370914823409389f6001433486750156011c04984f506d626749454093800a19a433a80f909d61c92004c0b3016202ac004904701ca33dc1fe40918326065c80e87611f8500260d9800906be3ae201dc0df01c23ae48238009812616ca002c03b21e2001475c80091ed6038409c90468013001475c803b21e2002487780af012243a409886f3262e43aa048c0ab016600240588091208e33dc0028eb9007602bc6e18dc50262049c07784ed09d20dc430f822e8123001475c803b0b65001605780df01ca3dac82385c701be3dac877800521d210f401d90f101ca411c2b880e721b20c9c06486a50df21bfc06c8498800b001487580e721b2002419390ef0166370c6e2836b080e36941e884e721ea218431d80f6800b037c7b5803b21e20024877809121d2001421a84390c3643b2002d0ef08c60394823803b21e20c9c05786fd0f1e1e3498086f1012a00141dc84c50996109204ac0df1ed6039404d90468123039482380df1ed60c9c87780c9087a00f437e878f0f1a4c043b686f110f60e1c0488fc3095a05a44b8403ba1de032401d90eb012a3dac06d80e701ca436482380e321d210f401e90f50c7620c43c686f1013503de3238a3a81c71c6406dc009016602c40558eb901b6411c67b82a681bb02ac05980b119ee436487780c90e7a0adc418878f2602208426287d281b706cc184409b819202bc2e38090812b002406f80e10611024e26f88808077002426d855b0013002487990ef0ad6411c0728eb901d20a9a004d0ef21e60c9c0ac90eb00123dac01d904701ca03a475c90d9006a0254876822d056a024a04ac0e51d7203a486c809b21de119419380c9012a12443c6822f0de21cf412b825b0b71025687780b3086a10f400590e8807701e402d90ef064e00ec06d80dd1d72039c06c90d88077026c8778465064e037475c80e721b20a3414490e721a6063c3c7878d26021d54378803b21da0da421c88551746133480e8fc30656462a01dd0ef019202c4071803b20fe071c4d982a904ae0cac0b5809481c710d421e8d1706da43a206ec065036602bc140409b80b643bc2328327019243dc04d90d901d2411c06e90ed06d210e424887a50f1e1e3407187550401037687b809b21b2039c074904700b60c9c87780af01ba03dc3ba878f0f16038c3da86190aaa3fdc262812681ef43bc2328327019202cc30683bb21d2038c3c78491086a002a071c327015e4c04238893b098a109206ed04721ee01e4877832701b618c487a409b80f2016c8778465064e0324057828f01ba1e2c3978787033240747e180f7024100260ac90eb21e6002487990ed00fe038482380e321b2016c87783270136434c14480db01b318ec87a409b81c6037c058822f04de26ca004c0e321b243bc23283270bbe038482380df00b643bc232832701921e3c3c5930101361fa43c380091fee40741dc84c51739026e07190d901be3ae487780b3051e0a2487b90d3013610b4017836305521d8c2d280d88137038c86c828921a60a3c87b80df013627541174159a1e6056424a921b21d916ce09c90f082d705ac80e4495a1de119405784950f1a1d5437885b321b203a407390471d7204e47fb90f109c6049a2d9d0ef1b863714146828f0512439c87b90d30cd63dac21c803b20fe071c36390e900a619742d98eb88d8f0d9c352853502d2229c80e45b3816602ac1b5840700620f4c90785b314cd19ae86980df1d7243d4115907f04de488a24ac32721de032424884391ed6038c2ef90d882b343bc8798465064e05647b580df01c6038486c85df1d72015482390ef08ca03243c5878702723fdc80e8b9f21e1063e19385df21dd056687790f308ca0c9c064807902b23f0c02b81990929056605980b10156063c82380e502b20ff22efce5321e90ff61538eb8845b3ae401a805521b201e48778465064e032405884390126124412b825b0f1608bc86987871d9608b480e832b21cd063e879818f00f243bc23283270192) (ReplayFast.packedGroup 6 0x2dc45c48acd03462d3a153cb89159a17dc2698d4f169e17945b883b522a2443214dcb89171a17342e285cf171e2e1c2698b4e851f02e45c7828f14b217e45668ccf06322e248a880ed824203b2147cacd01722e3c520830505362d3c2f1828e8537052c9018b7123a2026a147cacd22262e2a133c5570bee436c6fe91db03b210141b5828b1a9e099a145c8f11b5d0a265c48b710bee2d3c93683f111e50a060a58b4f00d23a8c0ec8acd04ce2e2471f914484cf2b340908d4d09f6026c2fb8d7506fa333c52c8865096902f61cc8d9d0179096e0ef864c82a329644f4815109ed08be28f8996845b2dd408e8ad6812f14a404b8d34829305244ef40978a523e442918529045a14fc2548267012e2a9408f82290ab210bc26e40978a4614a41168267110e336411782df18fe106467085590d1a1fdc04b825a84cf221c20c85230a521b3c1338c9d04e3387c8ba42678d9e14a45a2422d8a5208b47fd4251811a1a72116c5230a5213ec1168c2118fe0944593425b859e2e3a128c6e919c108be29485750af23874665422d8a4614a43678c9d0a521524367905d21821eb439d9175168908ae082810d0a1a4aea100c73500da06120decf6f1f260d720dbc0630e2d068e1da83fe8343013c841419f8ee616720cec06f1bf5066e2bf85a083270d341ae418f8cf642620c3c1c711c505ae69d8a3703b62ac203bc0772155056646a908682930774597413198ce0c2c0a441218616048418b8b2702420c0c59486cd164a14044eb92550d322c146b38b210d6621bc1888a4b00c640b4327852903b2451c027809b042a351c159879b0e0a08246958267163e14340728101115a2baa090c6cf0262048418181491662018c6b386b3205a487c59c852903b212bc5808b7d0f361c144078d2b168614044f0412182421b3c0a4c317168904860a4830310ba2264031925509a635a4816866503de079c8b081210be6232c080837d0d9e2bd425789e1160225f424e81b51209052636781318622294a090c6cf0daa2d0a088d29711724a2207cc6cd162103de3668a8a81eb0ce48fc40ed83fe0012072d2550d66199434c9121252e14aa05ecb6525a217dc46580bd06ee227a071c5d90c2103665a18b390c0e2cfa068cd751b5e476c02987c281373e5c04d8501141103263129184814f193c002409b81363e5a042c57b0c1e021204dc8c715f2029c62680c91776178c04d8a7b22263142064c09b14f619e40538c4d03ba315c12b814b18722be434a830b023a418c16687810e86313c3a787a10d2e155c17f830109f60ce419e86c503fa13545b384d10766126c1a085db0d61026e18c806324aa026c06c8af8814f17dc4638af9014e29ec667828b22a20342053c8c7014e032416f88c70bee095c5dd85d7189e155c6fe90db11ca037c029927b12c22cac6f88e27026a4a6c3af8c4481930b7c463825701921a5c06f80dd11f903264638af9134e1d240b1830503b6313c14580c9046e01a45dd40df8bee19ec34b85570afa436c06e91db24f634bc70088f0816b412c74640a7829630e42fb80a70d021a5c6278af922a20a2c06880b514f5029e0a58c3924aa0c0c06e8c4f0d22029a06ed2490bee37f406dc40523b5029e18c8a7b014e2be206cc697189e0a2c0648a7b01a30c6418580048193052c61c8695016b0c14053c11d0f01026e34b915118ae052c61c85f90bee31446008c4d0af2026c34b8c4f0c1e151c622409b8bf230046288c5715f2052c61c924909f61ba4622409583ba271a049cc3b0a2631da048d1a500ed021611e82d10641015602a80bb0b021994339867121620e7c2fb90db010a081c107829123ca0b0c053885b012227bc06183c7163203bc27c409180aa436c4524087810e024479a822321a1024611882251d65021e8a78ee90456429a042c055007700ec858839f23ca47ba041c4491e82142202ec6850d1501560a58f90807b00f40024051a232470c2d691a8808b446c2d591aa807b23ec976403b808a47bc0a591e51f2100765b284810175004e43f82c8800b001487740098226043c07a84c2800b004c08f80130012411c0be800523e6004c004904712a24b843008eb9003a00146e18dc5026200ec22686be80774b84024817d12a2052425e876b12961f7200ec0130012411c6e18dc512a2113c22886be802700248238dc31b8a00ec8748083002602d406181a1007a3ae40988051097e00741b5840512262e1490783d309ae15f42e98a670c2d00767b58009208e004c0ce901d034643cc875803d04e2020c7e184cd003a43b401d90e91d7204c425f80c3037249e4713403d807643a40028eb6803b10e4183401381063f0c02a803b21d23dac0049047002643c40988eb900da43d41ed8407003a0d54873401da1d6132c00e803d00ae034403c819700ba43cc23f90f71b263a7c980847080bb43ac06880790aca021402e90ed0872190a042d0f71b2618c40cd401380aa002482380831f86370c002803b21d21c6475c835521ce065c02b8f6b01a237140de816902e62e5c80e80ed002643cc23287fd21a60a7413682508027034403c8005109643ac23187fd21a60a74009847721ee43b414d938d18dd020e004809a80ab43d4002803b21d23adc4dc403b800a00ec1ed83f500e63ae201dcf6b087a0df400490470076024c02a83550105))))) (q (q (q (ReplayFast.packedGroup 6 0x46c79f413b8112287c3078a1882371acc924843f0296072c08d801b078247bc3db411b80d6397c061864706ae1fec72840299a9a046c09d811b00364a042d2802f00522304234872313d60e8a09dc01b25021b24460411b9b12169423488c109320f5424d85410d7a046c5ae87cf035d046e2d28469118212641ea849b023604ea24dc8511b12297c09d44998d660c241a18d891f8a0d4c44d446996ee3f3a1afc3c708d23b0c0ff89c086873624210415d9a9a05720eace411d1d05762d286b3063229245478343151605748a8835f0bee271c54383070ffd0576359831906862a2c9248a4903fe05741a983511f26075488f8fcd025e413a0eac6650b962a1c05d85f706423b4476f9201177905763598319151e492452481ff02ba295c19e90fd21f2175c2e588c1150e3c14190851314f10576359831906862a2c92486650cd229240ff883d065e0cc45ce815d092a175c2e588c1150e232c0ea8b58892b447c7e68133025e3b1c570894286871acc18c8494826b0d0c0218134892b1b345474491982e2dec415448b9ea61216367816a84d30d64134832e88b70f541eb802f08b5120659c847f8d9e2c82238c6cf19210ade15b806088cf33543668cd088cb197c45144638d9a1b3c63e40f781ee2a3a22ad2211c8a0d62228c6cf0641113e61783d0801f003c6f8444d83fe029a05ac0b51f4d1126224844d208a0894827444d8426083482b4449a07640e410c904286230b7c575844d163e112456e81df062111362698add2492353c33386650d2e2c14932922d1642142c39187ea86230e0418882df0bc6172c56e8b210892155c04d84fb0eba2c8a188c5950f8e1ca411cc31105d1033606686b3089a033411c809b089e155c590444f95d60e142ca87c70e520c0c2bb82e50caa122a11cc3030472068c7c387a684731134575831d1bda08e41c08b210db62b72226c0cd0cf247f4520823916421a5c309830311222c8a11cc1a30aee44ca066c0cd15ba0c4427d844d019a2b74034831110de14ac6c484fb0cf20b7c2c484850e1a1cb40a18239046e06cc15981fd06c21aa41238291017e390425c861e819b0c4433c82df0892149c04d8b051b7e351c0d1879b23fa1c140668aea889b14946c2809a88930c8405c8b270db60c440ef884f164111161669018804f4a2c8f74015804e00540f8443d8742491c027800888731b4c0d144358d9e068a129c57709ee077c2e588488233018c12981190515109636a809a843b17dc6fe80db04390ca620e827081cb039440f850112c247fa11ac305046903f607e832887ff38fc42b43fd9ac617b20c8c19120c9067632d86370d6e1ae422b874704ea1bb40d3804f03ee06746d643c780ca13fa1ddc2c31bdd0e8e1ed83a283df07bc286439f8a464b2a124cb4b0491072e05586a082331ad42be867b0bfe0ec40cf81cb02310c260078e28851723c48ea927b0bfe3b4c068421d8bee0c246fe828b072a034210dc8bd043a3c0c10d90fc870f4a8c57343778d9e2b9a1b8cbbb0d9e2f021b6c2690c910da64f28b2684ab095404d435f9c7e11b47fa432786a648847468ec3025e4bdc733432181ba3d242808aa2861f1a5c6ba80d101b64922184d0db23aa23c206fc14b017b02f441440dd9eae0c2454f88bb154a155c52580df01361f3436d8a8501ba298454e8f5303e601a42f1811d1d62005c7de40df8642068c8f68a4b0ffe0c2454f89cb047a22ec55280df150a127434a80dd153a15e43a0875921c22a9a06ec69721b617dc06e927b0515037e52587ff06122a7c19089cb034608f445d8aa50aae052c5308aa71dfe1d64398830f153a37f486d80df0e322af2190c309153e0c8454e88bb154a1ad406f432180460c2454f87ff0642272c0ee8aa70ffe22ec5528a910aae13ec5258a7f0136111492c83830f2a29843d0814b0c0a2a12190c9cb12de29c4046858911762a942ab84fb03ba07cc1908a610db61d7404d43218702178c7b2890121750c262d288bb154a1ffc4e58309153a17dc5538a4b22a207fc04281a300460c54530831f89a6044a18ac3db0bae01a49368ec686131ffc4e58a4b154e0c1e2e58d2b16f6305a15ec5f70faa01f2153c2cf03c24dfc3a487430e164cd46ab86c309dd0a6e18288be851f1b540d14289856e076c2a78cf885032f640a58c788347068c32c42678bba077c3f141a392420a241408a590346052c13386db16e22e2c5c3809b051e077c24e864b16b50a260d18b891242052c14082a714b10a064908ccf06322e24566864f01d9068e49082b50cb2068c1338b8883472d3c2eb85a50cb2068c15a85f705362d3c034828924da0a0475841a38cb207640318a5903460c2415a85f7053603c46b885a31cb6013415e41a3860e068a184c1db13d10c1e14d82df02250a6e0a889208347018c52c415183460ad42fb8d4f1da60a2c0a841a3971a018c0d18a590536155c5c441a3969e2e342f482b50a4a2dc403481a30afa4a5c5668b5b023a122479580172019068e5a7852503450ad615a8659051e2e1a15ac06314b22b345a78b8716b60aa61c085e303be383427b42a7959a0c140ff869314822dc408e83011b961d4214dcacd060a1a6c5c541a382a20a6c5c48acd03462dc20a8cacd17120a9c5c38d4f16e204740ff85cb055214a480481510ad219147cf8fcc8553) (q (ReplayFast.packedGroup 6 0x22600086b306320c8401484c502b206b404a86b30632000404486cf139d02263598095063207cc0148507011212147454089812a1acc1ab92e117ea0734044415da3fa05720acc6b3063219e419891fd02b205762a18d890446057493541598d66025418c802900020c842838331016a07cc2628fc506863a2c4e0815906bf155c049434380521acc18c83210a0e13141ab8ccd11610cc601486b3063200041908507012a13147e281130b764d44923811706620d5c4dd927f17e90cc62838e8b0c4e27040da8faa822f045c6c4431f80521acc18c83210a0e13141ab89bb01a647c46668d9710e102563598319012a0b962a1853f02250a0e51180288503189c4e08823145109ee0e68e4504fd04e6281850701350256300801f887e4922000c0950d660c6408981390cf201bc13d854304460c0c01491fd003e0cfc7e78001050213f47cb42818a06026a13dc6791016027490e881706ae16f2000c6b3063202540898543044604e433c91fd00520c0c5bb80010efe007a111c113022b047c5708114800319e4359831900de0004089401f83b6077c51489c3003e282a09cc029098a02d43ce8a6a80df044c37b89611c8201bc40540958d660c6404a85bb02721414027924682731acc18c80950b7600a42628fc50a7e088c6c484a51fb604e443a877f1d16076c4e087a9211904e601484c50d660d5c4dd921324fe0f442b940958a7e00a42628fc5012a088c6c4827b0d2a0b3409c850b05ee0474283832317b61dfc360908c827309ec01484c51f8a02541118d8902721ea4359831903e60bdc343800084f7025435982231b1200a418c827b027207cc4e0800084f7142c2838adc8447391c935415d823e2b843758e2f030900063598029098a3f147dc81691d5a04ac81f835306ae05f40b990ad17ea428c7b0901b039a000484b4159823a0f1c73a4139974e19b42108d871b1104ce4118d65013503e67238778819b09ec3c940b59bf21e741a140959bf219b45cc404d82ba0332014c55700510126366827280531acc1728319009200a43b3404985ca0134024828100521acc18c83031f8a02544ca8a891612302c641884103be1d2c38980b50bba32340c08469142e02a4046885302e102d63598303050202545848319151200a44ca88410e961c4c3a4870505ca320c0ef804d181616ec1038c2f01f23f142ca837d081a214c6718e5902e20d5c21d8158812b0b9414086b30606025405a9031160d02d604a86b306061a4c0ff80b515c2296c1ae8339088902d60ff86b3063200a42dd820705023f1404f82830169027e429809f1d8604bc733409585021acc18c804906060b940148fc50b76081c52481ff012a060407b409f80ca088c04f8bf506ae0f1a04fc13302723e9c1ab8fc0812b2a1c04a809f1bce422a172c6b3063200a418f80f8809b03e401486b30632013408bc1130086045a04fca491512271c51e8a86809b03e41728397082d012614080f90052047c026804908da081c71f93c91c8a0064058809e809b4924332916100823de493e901e80931acc01483190ece1acc07c8029063201341728049022d0b9601486b30632044a026c11f00520b94026886885cb047c20b80f885070d5c1484281829603e20fdc1df03b6280a0dec0591ffd0286236881d20b5027e04f81fb01410576617811307a636942518282819b459c08940298aae35340668d4d0052155c1ed8c910d9e0a0209dc1df070a0b943a4874b0e0a1cda014c5a5005203e66a680cd918211640f2882f07bd024e91086aa8053024c014815d0d660c0c924814b0cd21a0406680f914361b3450f40f9827608d407c413b961a326c0ff844506720cf45b981790661033635980290296492433285a502761b9c06683530376034c8f88eb7003204242cf8207037a1b345868c8503fe172c24a413b8d66024c0a592490b4a0c647e2827d06be0d5c1488f9f08da04ec043435f819a1acc18c92490126169413e835f00521694049895502961eda1afc3cd052109f60f989611e0a3a3a066c0930152296c1ae80232515024e049814b2492198c35986e70b4a047c1ff8029063202a45708a5b016635dc179855b04fa033440981bd1dce01ac6eb87f50ba21fbc1f7860b025e4052066c0290b4a1acc18c85ff017e01ac6eb82c5019a1fd213ec28506f209f21a3ce4902e903360ae8347160e077c36a80cc868f05743d8857703be210c3e3872920c5024e014815d0b4a052c04985ff1f8a18941a38c9b1622322464b857710862dec4a94347868e174430590151e6a04cc8e34347961a321464985cb03be1242049d2490cc6052c01485a50d66204c900809306ae39141a38b0d0fea30fc63e81ff0a2644721a3c5d101062c140ff904f1d8e04e488f41bd99362c446218c810ba207fc289911e8127492433192010f76052c01485a5037a060c1ff817f068e118c64d8c810ba20d7a014c5a5074611a401481830586169435e915101260a441b68cb286bf337c2b381391e61024e08f877b050900a62d2802908d20e8c35e814b06be024a234c0b101660b1c5e3435f8b4a47bc00d8bb88127169401483a30d7a150423486b306ae052c92491510cca057418c8499017625747e2885306be077c04944998d660c645af44698d66454418c8b5f05210e8e01492490cc616948dd80230396) (ReplayFast.packedGroup 6 0x13ec436808311de149451c809a8107000427d807b0aa20c4a029c48706fe12d489a8440809303b443e40478d9e2562021cd4f115500a60148d4f241a3e42014c0290a8200942518043097e010c33186b50402011c1a5800d102e0632023c3b7056205a41d984e309b6486c2b183230ebe064438d841f02ce0d9a021c6630d6a074c00692f7136a4d5427940298a8205e40b98043157216f401440439f22040c1618f8700a500a65d380251bf647da012c39f004a011c021839d0112043c0798049010602e41cd837d00521f6c33e858714ce021c97489830476225c04987031ab624da049c0b9069e1ef43a188b70b1e038c7bb81e8810f16ec04981d9015a17ec043409389e21f1c394843f0bf6160c82888e0804b00940448049010602e4021839b008e0e741c687db0d7a027c0498031038e0c6c04a87b90fbd027e35e8049010602e4044804700860e6c3ed8095050a393c10840958586021e44b8625010d024e01580430736011c1ce81f6804b02240238043073a00940874089805248340248f90810f0c6c38b86dc8107010c1cd8049242902069ca828480a7057c77040479132011c0f184610085011e44c8043071a41540858043073a1f6c02391a104c6254412581c2808f14cc082810b00860e6c29187db0946363c28a837d12c6011c2038d4d07fe060431288971299011e1ff85150e4a199434c81d7069e08ec0c085e70c4a225c49b90b3099e1b62021c04323be014c3b388330d7a011c04091df0086187429182ef0a72451c1e1840e80cb02e490a40538a46353402380430fb62f4418d871706c2451c2478ce316ca380c1fe40498d321fca021c043008f148c16080a9082d010e41986bd23be1f6c1cf8523050a35341318dc11f2100a629186b50fb61ae44198963001a35344da8663094649dc1f591671b6e101c2b487f0803f353c7c8400985c20c82000c5570002296c00080a90052002409c801f098a02c42ad82f327920fbc3fa91c5223a08648a4401f800211a4054400180520004004801f0086011c20a841706d60eba023c4c514d60e9c0d782f714761774024919c808700a426280470086022420a40438052131400f804700a60194021829080cb25543db4053808e492433185ff07621eec0298029098a049c06187b680a71acc18c8029001204e400f84c5022605fc2ac8cdf0cae1fd42e8829e808f4924332800900021acc18c8053008617fc023859a80a71acc00080090632424c023d2291bb9010e0048498803f002400086b30632007c2fb924916ba19940cf88cb008642e491f40438d6600a4004801f0bee2d7492484c502720c640138663022609f4428817f0586279c66f8e9b043208c41934027824a19144b0401f801200043598319003e06c46ee401f882e002400080290d660c640d7850103e6131453582f70d0e42dc13986cf0311002600480f9003e00242a09249096e19a43328697087e43fc021811f03ca3adc52d8ae1071a02ac6bb8d330126268c013832b03ad010e01484c524921a5c02384590085011e00484b70206150487f838d00121504924843f0d2e1994334801f005213143db8415018a02cc905808903ae0a4413682c91f0e046a021c6b300521314000801f2492199434b80431f8a0c643e082f7040e0a441ab8e8b12ba077c04f8a6303fe291a021c4d3017636243128459108e021a00fc0090a82010c72384c30b32007a021c00901f21acc18c80bf0002014c1d5855703ee07140e381bf0012150433c81f304ae076401484c51f8a05a418192490cc61a0421f920d0f1209dc0218a8d0a2218941be84c50862011c0328989227a3cc4772824280cb13143fa829f046633341d6826707ca0b3430580d8808f0b145de404380121504359831903e602fc00080530756155c9248663241a10fc13b81f7038a076401484c51f8a0194069877b080e156c02182c5099208648268fcb025e4472021c0010d660c64181808306420c446ed84668013002402186b32492198c7ed84c10b321eea021c0090d6649243338665245a3f6a004c0470d660c641418029098a3f1461785bb022e055408f80a914b6010c6c48ae1016202cc004855709a649fc03586bd050a0a0405a8095207a131c8204155808e40d40ac86b3005213147e282830632045c745835f044a05520acc6b3063216ec6178029098a3f141ab89bb242649fc2ab806b0ae5045e01484c50d660c641908ccd0a0e403c08e896b036a41cc18f8342808f1acc18c828300521314023811706ae05640ae84d3035a3a2c1128321199a141c3d1422583be0a0416186e0835b13147e2415d80021acc08b83510612155c0ac80470052131418c8679185e130452f86bf0b2e02ec3128459100505662ab8e44822f045c9248697055502262ab8088822f0a44023c2830052131437381e5080e011c75b855709a611a48f880b101ce4f241ae8339022e056404182c5044a13220acc6b306320c840ef891c822f11243598319050600040148303012a045c190831123d60b343a1874f1a9102d6141800100521acc18c80b5012a045c1908311023a3eec2638fb6822f159c25340b59ea606d4313409590e23ee426690be810f2534722808681134f2406288b280031acc18c86790002057408b40018d660c6417280290d660c6400083210a0e022405a843d0225))) (q (ReplayFast.packedGroup 6 0x18c03bc45114d101460f98076808b011402840df85460f12013c0270bee000447280df0186229206fc0270bee48c2013c5f7004e039418c902d113207bc075802d1a22037a091c09b1b7e068a072c0e50a0217dc0e48b65004e134c6b880bb0cca49541dd8357060600042d1840b06fa052c0c6915109f61fe406e809b148247d2072c02709a614045af402780022d9428085f70cf6018c0c481c9035e3a0c01386a901ca14940d6812309f219b433882ed0175048e5b285f7035e018c280812310a23b6c00789611ee5048e091800100c6039429285430225048e2fb80010a02018c0c481c916ca06bc07281ad23b6149401386a906de064a072cb650bee0484031926d000219ec29580e5032e12f435f40278bee2d940d7806302460e1c93682bf24aa359c9e4820f01da1a64013818117e22f642a68136835f00041a8925511ee199421f84bb0b3506b62fb86f5079e135c6f8818e832713e493780668247064c031800101ca17dc5b2926d0242065c292818d07e219ec35f84bb0245065e1c583510611064e28085f700c607240c4800116ca19ec47b852b06a2064c2be91db1e9a37c470041938bee140403181890dea2d9447b82bf00021aa41a8852b24da2994091862d06f611e400681931f9e044a0c9c36f2452481a043c7e1010d039608880e4831b08742ab4189803649ec76991d51cb5011602285a90b4e441a06fc4d301be15120c0c47118f105e61908cd91462082c0d1416d872a066a0b3c5ad22d9057e2c087468107020c92e843882bb29a419e8a5480430084765415b80423a7a0acc0210c290556010936c82730084982413380420ae2097c48d034504b66168a05047a2d8a08dca5d12d9045e1c281df024204ec32986550b263a4c25940fb9c7e09ea07cd07105cd03ce2148d2f065d039e8a3902c81c7172c1f240d981b20d62070c9c514d20c1c53140d98aa6335c21440d183b60ada066c54b0aa22c12064c6cf012902f63668094817304846c240b5a3d62b2a059cd651625027e57b898f026630da04ac56f19860046000809315362c742b78cc300222f5429385291ad631d2049cb1d0616024a008c09f012a330c2f580b314261fb43df8011196202d454d81df105632fa008c095198617ac04f80b314261fb43a28b1d0022076405a91271535004658e8095198617ac04f80b314261fb43a280111eee2a6a059c09519860c3458e4095824202cc03483db00c62a6c58e82cd012a17dc2ff8cc1144e02b62f48288812b0f6c0318a9b016602b458e82cd000235d46d7837d0516149404a8c4a816732c42f183db00c62a6c58e9113197d02b603480ad196232e458e80b3016b0f6c03140b395360c140ff85d704b6077c7d640ad815a330458e8cb907b602cc2ff8a27046a018c54d40b383fe41dc18a40ad80d232e42eb83db0bee49b48a68b1c813f14746544095926647d2049c56f1986333c04781ff1971023e18c8ccf014d022e26c80fa811301cc073914301624a0475180192156083493f8004806b02241b082c1015214046b392550d3200d404483611a02022c7228005043e39ac3128efb011e18c4779408f991a047459a408b9c8a00142d4821f0c4a3bea044cd6715c2115410a85011ace000492a86990cc62b8404482770cf21afc04588f70976161440a408ba4aa000401a8ae1011209dc33186790d7e480434c8d670a021154045887f1ab9022e00282c5043e3bda044cd6708aa083a01ac095006a03840448aa9006a025492a866310360d62044c035013e359c22a809524aa198c33c80cd041d00d60108d67013e115400280891df2025492a86991a023fa402b80010a02095c7c780350196085416082bb06aa455c7418297032e024c04581690372023c68a86ef08be06f2045cf8f0aba484c8c0862b007a46142028473175a022a049c501013e359c22a808924aa1a64049409f95c202561b082c10152495434c8d010259024e31280c9007a2064423408981120b046b3845524aa19a434c85011a0204b41aa82f5041e39bc13488931e3e2b42044cd6708aa0852043cec71e3a16b479a40098642290400440838da6037203fd1810b5645b203dc0c1069a056c0c9818511d2344c199407997a2042c03c8b4b1172209c406890f11a6108c408407984563e42029c7570179008601086cb00421b4c4964049822619f4835404783b60902010c083008e008418c8ccf0c9e246c36780488043014c0438089004201fc03d8079239e28fc47f80010a4a239a03cc0010cf201ec03f80790f5a1ebc3d9873b0e0e1c84395816d11a2024c48d809f015a02542928805110a22a48fe88c3090e110a056c07f09421524138863310bd027e000807f0159024e000807f013e024c056c5290a4e235c138886281270004454809301571494460409f800219e403f807907b6024c04a8525100a22148fe88c3090e11041c080d111b9025646b88891d9a201a049c00100fe1314138852b10b23b344004089800201fc41b8525107609c4416408780fe01ec4bf87ad0f323542029c00109f619e403c883f0242021c47585250a4e236445780210112223c43380530d3a23146d9880880a701fc03c8052810f048441f8087111e022656988d0810f20fc04388d90d6a219c41188090042204a043cd470f3e1ca47bb88668107249c481892d0002) (q (ReplayFast.packedGroup 6 0x18c41281871da61bd496181d91d4a0044004859b003a091c32482b300d203cc041851b034603743658b2914660a6c66d406980c200441a886bf00d212ec8be40698022002427d806906c901be28c800880cb1a7c0324069a5861a7c031801106360222008c69f036d003e09080c9119200040088525001e13ec059806300122c4c190853b013500460598063012a1144059800f0012032458980110552327a008cc6916260474166801101662324000852b0a823f140078009004e32942448d5f1bf6288403480ac801f01840598063002201cc00780e10a8601d42fe806f1db501d6464800109f602cc031800900ea02f454b8093189101d664f86d51959003e05a8073001e036c5ff400f80c202cc03181211192009c00885431f9e17e46c4838b048e048c595800f06a20d4c03a83910be1048e4648027016600248a885e3026a2d3458a40b580c201cc00891fd17fe02d406dc8c9004e304c059806314de000427d8093001102d6030801123fa30440598009182a172406d85e91b123caa039c0610166232400080110a4a3f1403991fd1f0e2ba46088c07023a17246c480db1ce501ce07080110166044403180b50bf201cc084809d044d02d605988c9002215046c48111001202d43bf80950282178c12340b58166018c090809502821a0c09180b51ead05063678c9e82471d2438280b30012178c41580c9194501ce059806303e6004446485411b12000429287bb00e602542ac86831ea61f5c21740e18192304206dc0b301a301a400440b39192052c04a80b30d9e036a059c0b301c2232418c8ccf08aa034458180ed03010466090808a81a3048404a855901a22c4c58b854d01cb172c8c040d188aa156408e80d101da31b2059c09508a2025405986cf162502ce46480010a52038404a80b300c20b3400880e50a9a29d4090812323fa04ec60840e58d1e232400084fb0d9e026c08e8d4481c302544648c6b000214a464f8c471b362c5206dc8c9004e473205cc06123f901d616180750ad102ae1c18008813f0e1435184b280231e0c0088d348127077c05c4011813e002400084fb012602ac292801101c20c84589809b1eee0b3409087490e9647d4384871f06fa0e0c1bf84b1193e304432880270bfa32946ba85e901b63282070c6cf0021036e305892e8157036c055801081b7027c004809315062c0c63489931eee06d4090874b0e1e2a4a055c6cf015503466808fe68157027c004800109f6024c1908b1302423ddc08e874b0e1e01a40a0409f800214a429380d1013e025405580b281a30254049845081671b3c63440ab8d9e02ca049c0ab00c623240498319000214a471186692409024e2808092815702ac049c0d101261b3c65240d18d9a024a055c783004e34d2025c5f7105236741cc91d500964282045c1ff011d01de2ff80011aea036c08c4061a2a61aec03b91530cf219fc18d867b0cfe0b0c0f9867900c101de33c867f0e2d01860488da680bf10745f5400996de002404582f680132dbc00080090a4a039403b80ab16de077c174874b0e3e000427d837124b248cc04a400996de03940ef858900020184460852b00be0024409807317861564751842e8013018c03b80ab01a22f8456e8009056a1d0c19e884480bf23045b7800109f601847668bc301a22b7402f8bce81a30ddc41186cf131902ae4398b6e80ef03445b780770117009c5fd407780c601dc17b8253070d01ce4098d89067d018667e80630d7a1adc5b78061063a01cc51d80271baa46ec17b86870af204840458a69138a291c0ae868f1dfe0b443ac875b0e621ccc104859104c20bf2045cb6f00c60bdc045869702420004167937f0bde44e43a187390eb21f443a780ab15ce0a9c4e840ab85ee15e4055823d1dfe18d42fa843b176d02ae167812116de27f44f9833d20f6352405589f48117048404582cf1c5617bc2e58df315be27e406ac1211a6e1d0c99a8efe81170384523407391ea018403180730bba064a039c8f500c20c7403186bd0d6e0bdc6fd86cd031101860398061011603465f886cf17b1022e35e86b716de172c2e8818d05ed018603986bd0d6e018451d85dd05ee37ec0cb807300c228ec2ee86cd05ee17f435b86bd1bf6018c51d8a6913fa26340ed812105d21d2436a8209175e03444fb406196de01cc03186bd0d6e009c6ea91bb05ee1a1c045802300c229a45db8ae713fa26341288be080c32dbc35e86b72376375403180611182353c089406196de009c17b80d500c227444af882313ed035603186cf01b90186951868d16de1a5c090811d059a13dc36791390e862ebc4c387390e9e018410c8300811704845b78ac514aa2d1c5ab82cd20f62d24367815080e7018c5b786bd0d6e2f7451d80271baa46ec17b81ad03e61a1c03986971ace022c036835705221abc4a882592119022e35e86b72376009c03181f3000219e406a835d1b12180c148808b21c9035635e86b701a901ce5b7800117ba28ec35e86b72376009c03181f305ee1a1c0d7882b0f7a1c040d68679036201cc06ac351126218fc857860321a23dd406a407386ba4884148815300e506c603683571d6242941488217014216c45a841af824242aa0d6cb6f004e0bdc0318a6922262b9a0cbc023051d064e715858c831b358451d418997ee29a45ab88df13f9046e08d832081cb) (ReplayFast.packedGroup 6 0xa46be40cf848a03bc02680251a9e128c26187612736019c0078131015e030c0868673019e062c7898d7d084e07846c782eb05b9043602680670182128c26184e304d200946a7818f032e07042c08205021a17f42fb8625027a0112086c04d04d202d2026c02509461af42a084c1097a04340a28623033619942c0857d0fce41540264145821a03bc26086bd009e166c3f389ee821b12f426086bd004a0b6a015c02b05b2489c0e38e90811310d40694025804a007c04480791c3a057c95d4089873e02240128d4f242a07746f140899a9e09bc08581c10106009490a88991bc60e4c7f78d2b011a1f143e387130e4e099411d8d4f0a46042c086800f02e205bc7508145029a0cd4044426f9a9e096e0e092151faa094e12d86cf04a6046a136cf210a6a3ca2135c6cf14ed09a635b832484cf457c779823122d1098e2bc921484c3015403e412d883a04b20f3c7470b3d05de0bb86cf03cd096e12988b484af0b5401141578372055a0f0c13d028f095c8b9406188f2018204cc099011a051a0dec1e1109206f2107c20f007e12d212ccf3108063a2212bd1790a6a40a208fc3d90466107a024c5d3009103c608f86cf01e1078e0f1814e84ab1b3c57a42518b962c1a125c22704022cd2121cab30166152405b416782ce460a030c061085909061ed8388847f0f6c249423787b60ee211ac3db077900261ee800884670f9c004423187c60022117c3e9001108b61fa800884571004004422987f20022113c5d7001108962f18008843f0fcc004421d87c20022108c3fb0011083e28b8008841b0fdc0044209876a0022103c50f001108062f480088277048409d41d585de07520fcc62f1f21025e04b852c83ef0484715407b837201ea0fac121046d07b601382bc835b048469b407989a601e20c4c66f031102fe05f8e41035a02f416e41eba02638dc2c9879f0ca642020f4c4870011074e36788b4802300440e940978022025a0f3c0110a5d025600880948113004404441e3802248da0bcc01102f101460088050825b00440964079802201e2098c01102610526008814883bf00441b441d7802208ba0e4c01104590706008834e827b004409e419d802208a20bbc01108a5055600882ca82a300445ba414f802231fa0a3c01115e504ce0088a0e825f004451841298022291208fc01119b9046e0088b2681e3004468140dd802230d2069c011175102de0088c9c81670044670409d80222daa04cc01113bd01c600889be80d3004450e40658022265a00ec97b00231a7c16a80650022007404181770d3e01a40858015057a3e42034c06500220074041817700d2216c7be839b1196013c11587aa80d30194008801d010605dc1cd80691efa17dc46581c9013101a60328011003a020c0bb81e709c10046365869f1f220194038857d0bee00446fe837d00d245dc11f8d0e80d34b0c18b869f03ea01a43f686d3118e1e5c9158c8080e30274032869f05aa1a7c7c8801100e21484890409d813a01940bb8e3f1efa140455d86d3034602cc3658cd481674b0c34f8e7b255217547fd409d8d3e0b5434f8f91004601942fb80710a8a037204cc9610b0220d2040c01902a101c6025801080b73744059403f86fe002201bd2cf02a9006601b86b700320a1408f80370d6e006413f92bd028e0d2200cc6b7006e026435a803f121601c400c835723de077a01fc2c3057600dc04e811f04d60d1401f835703bd00fe08f81d7067e4dc419d842f0382003c35a82b10ebe14d42138d051c3210c42b1845f083e04a41db843306c6016c2b5803f052a053c0d140718d721adc35a890b08ae061201bc03725a21ae435a80d306ba047c209403783be03c401b8299001a486c05b807100120204225888a810302dc35b8081121902de35c835704ea0614177819c80e310642b1805b04ae0d2414692e3016e109c466841f08be11e403881330c7210ca05bc6b50106347477e8e8e806f1ae435b86b504ae0d4c2098351250e4bdc05b809d04de0d2401b935f0dae4cac71c842f211218bc6c0813308d6106a078c1d90a0203c40f5811b025e00341a98351250e02dc1a490890dad04be21589630821046e35a841f023604bc1848303001e0ce41a98351266202dc1a486d701be38e470c874c83bf04841c541d78d6a2334964800c83a70484226834e83a3351c28191ae838b17e405a4097812e14c2037c00900de0dfc6198027184d070e8b1915d0a6a409a0dfc47d035d06f60f082e8836f3a0429a8f0880c301841c741b180c242420d7c06110ed06b603086ac832f0184272419380c231c20c6c0610f0906260308d4282f701843a9415d80c218fa0a9c06105490546030880a8283018446d413580c21bb2091c06114cd03ce03086b081c301844c140dd80c2362a06dc06103a1000e0308002819301841ba40bd80c2482205ac0610d7d02ce0308676815b274c583409595860b3c5d4409383da1cfa044c9290345020e0448083072e4ad44434089a4063e42041d203023e12a47c8407583be2282039c585001100767be80118022018c004801d25861a7c36982551fa901a636582d70d4d007603285010bee018c0e480690afa436c6fe92c3002a25840fc81c5003a091c96f8d9f0c8216d40308247001205ec364406980ca14040318825002a2584034804f13dd01a603285f70a02)))) (q (q (ReplayFast.packedGroup 6 0x1c90f833906b60d64074801b0016003c0168039199e2ce4598812101c900e60668cc5165100b6003921f06720d6c1ac80e90036002c0078d01199e115409b811900cd00860c08b210a9a2ce200dc00700c6000419c835b003626ec00985291e7a40b49298007024200d200dc00f0242001c00d921f0076004419c835905460a746808ccf08aa00f403381371c122cca00dc00706720d641ad80e900760314124921f00220a8c15d8287199e226403180011a021014204806b205a00b400d8363244a4b9c05185891126003c0ca8121011e380c33081c3028e016401c824101ae1da43b6802102b6460a01dc00706720d6c0dc889900c600041ac80e9018e117c06c803b08f610141e08409205a029412682c90c5e224c0be800f0242001c90f80631a020ce40ca8ccf08aa023c1498e030cc2051c02c80d702b21bfc11f403b800e004c19c835b001a0d64074806300760b247e7902d01ce241c208403b800e0ce400684ab000e0ce41ac835b05e209dc0bf87ba8027001c19c835906b603a40318027002500ae6b3800680530004003401d8cea1ddc07f8334802b0b3c02a820a8017004423b40079f22005400e8007001644dc0418a7f1ff648541128fd503ee0222005c0070a02005400e801f001602440f980291ff606741c9802b0ab21b44007402b8856111c1df81a88053140400e800b0122485402483931faa04847fd8053159200960d682cf047a1d242f780470e1610ec4c0400b802a17dc003850121b62bb400f8187003a01f46fe89010afa067c0f8864100561884005800f04861564014401585aa009400e80071f2200ec00a8961009e07b4087403b804a3e44003801f257600ec298924680773e440128007257601f400f85f702da0f540e0910903c6082400e8de31faa076c01d8f5a805300ec7fd8f7b025a3e52012c25b003b001c0318079242a020c00f82d5020a049400e82572212003c121855900a200940eb8de303ba3eec08e8028804b4854003801f1e8a3d8c0a481dd023a01a200ec007003e018c16a81050106042c01d80971fde01040078007003e0494121855902ca3d147a7814d03910046060925e800f07e40038fd501e2001c2808b5f01e2007412b850100220c0c46380250726045c90a8de303b60ba43a5871f1a8e098412e8c4124860542012c0f10a0200740038de303b617e4057854303e6009405a405581ea13ba029c0b30236013606a81a28077378c7f7808d07250096111833e802303c40038501004a38d4008402581e21404008800703e63fec011802503b204848a3838b10a2003c73e82b302f200ec099820b013900ee69f86cf012900960038fd48023001c7ea80f10a0200440ed8de2802304840788da9002200742a181c4803b001c0894011802204840788393003a17dc86d8d71001e07048558aab1ff60554121876f0b52001200ec393118e045c90a401181e204842808de3118e0e4c08b921504c244247ac8fee800f03c40038011188204840088fc50a5a05dc7f240118a02009442d804d0076140403180531c46007400840539a72018c0088da11bbd00460988d3900220012026c13100c60bc400e80a70023077c00881d2807704c4280802500c600ec02980550716216c42881ef02021512003c8c701e2001c02680b30236053c00785030e2a1812026c0b30a020c0c0318ffb004a04bc0d1811b010a0cf477f868f05a207043ac875b0e661c2c17e81fd1a1e49a46ac9214800f001c078401d87920efa003c6cf00ba018c00e8513177e0c0c2808071025222d412b800f01a6127c6a882d10f2a1e7c92693350f421c448ba80b707923fec1df84ef0672001c2b685371aa6106406e800d119d001e0a1813f000e0bec02682630dbd01761818501036a1b3c02e80250175007618180cf003a06d4367805d916a074405b401d819e14b40e0851300ba070412b80a1075200749338064819f0704280802500bb1b3c02e88b501a60b44007849f1aa21e5436f857b1ff502ee069871d001d02be44a85211195011e02381ac813f05cc0a3800e8133007c909844e8127070c11686608097012c13340678302154492b404b80963bb4117915a809700241168eee804b095c025801f0d6a00947c882df118e024c42880668127012c00f854480cf485404882390e921d2c382871f013e0e4a025c025003e3e4403382cd001e024c0259001040e04c46e6404b85be007c02592150122231c12981eb01f207041be84fb0b15024e16682df0166026c110868f093e21046e6824f0e921d0c0b186df0126012c90a85791ff5024e1be80ab1246081c1068229242a076c0fa8dfd03bd019e0e9811a80a30b4c3b2802b092e0582026c18d21b615f40bd89a0804b3f5400f82d31e7a170c484895a803f353c00f9215004a08946a78f911a9e00944558d4f003e0134049801f1a9e1404028404d804a018a024c5011bc5010e81b91c10a6a46d2014c0990039007e0128d4f0052007c03e850100c60682014c01f0052009402184bf0a7a02ea021d0b1003d00a66a7802904ae00a4077876125ee019c71d80c10b76043c1d283370ce63c4c6da4029809a033c1d083a50092010c178824501de1d84033810f015e00a2021c0250085012606783a1074a1f9c0778395009a27bc03386690cde091425180af018606ac0d280490053) (q (ReplayFast.packedGroup 6 0x400d84e309b2002c190814b00120894100800d003f009c372400d801a2ab41df818e8037001c0a5801b00da0064004800b0642000c00e80270a023f3c0f983a7090a00a200ec00b1ead006e0038699003e00240a5800b0006006c013800d0afa048c948401b800e1a6400d801d19ca495400580010642052c001825f03aa00bc26d87f8803f001c0a580d1003e01b4795401f8036158200ec00b0006486200dc0070296362200cc00b0025003611382011569002e00383190015002600380030d6e1ae40758113000e1ae435b80eb0006045400386b90012052c33192551f8a003c2ac86b701d6000c123832300323b9c00d800d26c21d7a00dc6b90d6e389c21880c308ea080c09a4019800e052c2ac842f0332015c1a98357053200341a4828d08324b8c2b1846f099a04e49808237046a0d8c2d38df108f210ca004c6b5020e002401d40138006044a004c0070d6e1ae4075866324aa00246c480388013001c1d9800f000207944258563085e106429a875f001a405c22b835100321d1c3e44003800e000425f8007000214a46c48007000214a400186a9024201ca001c003000e12f40004003800e004c000852900c6007c0198003005e120c227847b001e030c4ad80368007001c016800124aa00cc00f8529002600e4031835306ae484c4dd80990012208400d8003004203843238bc7077e16fc33880f28007073400e8002804318a41a080450042060408e900d1fb208647e3402d800e0004009802d2426030c0198529003e4afc017848308f600dc007402d800e0004019801f0a52004c01c87bb00c600b40188821185e224c007842d006d00ce00f8fc4805b001c0008529003e004c031844f001200e42fe877f03e6122c014d0c91d56084485a4013800e00042948063003e15040098fc500521aa46c4802d018606e403d8031807206bc017c009005e00cc8cd402f8082084410e8f1680130024115821f04663c1a004c0351e22002478e402d800e00042948d89003e3f14009802d006217040178033001208b478e4033a35208c4795402f800e00c401680010a52362400f8fc50ac2001c000852900c6004c01486a91b1200b43be803d0172007c2418fc50062170401c822d1e4a10dc08181090972010c01781930ab2003c01b8da301fa0fb45754031800e00b43be80010a5200a46c486a9003e3f1400980630066010411582331e0e39b401e8f87044e00c4125811d030100c60038013000214a400f8fc5005236240168033008208ac03186a90efa08cc783803d1f0e040c0848039097200bc018804307964a8406f8628805f007c01782d900b60f52021c0db19c901067858ff90256419a019c007000214a400980291b1200e4016877d0d52007c7e280630422087410f8e731e2e120c01e8227008200bc0648ce51d82156400f8f29001e00dc07e832d1e023b5417c80cd00650106003801f0a5200e41ea83d10dc603140c484b900b500f600f8483007206fc0d881af0f960f54062800f006e0624717805a8073091c1db821f083d00b6003802906a60d1c0dd80010a5236243548013003e003c2ac802d00720efc01d805b0ce216fc6c181cd13fe0cbc71780368077047c1234039800e007c0078559000214a46c48013090605cc01bc037007200ec01e821104da3a1201ed1930a6a40ca01dc22b043e06da01cc0390456087c78740399e5208448cc402d800e007c007855900520d5c00085291b12004c016848308b605cc01b822700ce2ef201bc25911da08b4021402d801e001c00085291b12004c00f85590036019c0168f870142089c3128045010e00d6116822f232100b6003802906a60004294802d0612004c6c4834706ae1aa40318103021212e40a08035247a02fc1484035806a07cc1484035a51236c405e81e6805b001c0008529002600a46c4835706a61aa40318111123207cc2a084b902fa117435b8141052100a60038013000214a400f8d67005202e46c480350c1217841b9802c806b001c00980010a5236246b3801f01860f5c016c121009500a6003854124aa042421f802903720d6c1b081a704f20612014c00700521824015c121006a008a014c00700260004294801f00da003c2ac8121000e007c294804b090605cc049809e8037006c7878f2900123c6a00dc01b045a08bc8c7401ba33208c48d34013800e12fc0004011800e1a5408e82cd0242000427d8dcb0e1a1d4409f899b05fd002e0908007205a001c6678007228e002c03180290a4e3e4c008863d000a006c1aa800f0ab2004c41c401ba28e0852005c02b00224f240054013807a00e2005c00b0009004600882a10026073c10a40118022018a005c00b22ae07f41098219043642a4968913e8023002c016801122aa03040938fdf0332015c00d8287018a02c41ad868900260d640b482491dd60a8c8ac847302fa224c7c29025019600dc0c8402d9ad2001a00dc007199e001c01d801b005a022c033403d83fe019a00dc0c1018a157c00d402d800e487c016403ba43e001a016c0c1018a157c01c801b801645540e780050542450400982171ded004e07380068017001c19c921f199e0d6c1ac80e900360dcc005800f005a00e400982a30242023c0b3848080270484003921f199e0ce41ad801b06b203a4005800f005a004c01d847f00720dcc03f808e8077) (ReplayFast.packedGroup 5 0x1aa40058060805f001c0058005004e000400486a90006054c1d7402b800e000400280090d52002c43580d1029610442ac81b10b6e1fe200dc01100260b1c0544013800e002c00880270a0207cc32480230396004c1ae802b055a006a015c00706ba00140ba85010016009c0f981570c424f2400dcae10521004e0028353055e4d946bf4011800e00a4001801d000a0c0c00680110f361e7c385872900262bfc43c811727122cb456a802300ee2cec59a800f083a42745a1401380221e7c3948f770019004601480130022006c003800d00260b3400e8d470276083c0a58c848027001c00e800315fe351c107814b1619004600380290006007400885ff001e004c07d802f029600c46a8802b03fe316a018c007000213ec0019259013500be001801d005e026c6a38c7c805f00740018d5118be0ca461f402b81a207a49368ec08023001c0148003003a008c008802b141a351c107802d8296286a008c007003a000c5b48d470022083a015c007001a269c3a5870f0e864cd400e802b0296006c6a388a2805700a400380d1001a076c00e80050606000427d8003041e050c62f81b3002900a60038003003a000427d8029180600ac92c800e8057003400e8005128e2bc2014c007004e000c00e800d000213ec28081fb0052008c01590fb20c61d2c38f8d47210a00b4607814b00dd00b600686cf009a2802015c003212900a612a8aea803b000c00e842480430034005800300e9007e0068b1f022e2baa00ec0070d9a1b540028303001a000427d8b291b9a003a009c00700060c3a002c00b000a004a00dc0031f2d0016002802b000d00460a58b72800b048400392550d3200142328003000a3e5c0068dbf001a068c00886cf15b10066003800d000213ec0018dbd01350016003800311ee001c0a592550d02001c2808d67004e0034005812108aa07cc002818101da02b412890aa800b001c00581211ace11540028501004e07cc0068003003227048558e1115fa2bec2d585a901c50066008800d80160064817800700160c84006801f003900360058321000623e4003800b001a0c8400084fb1f421e543d0801b004245d400740218016294a006c00700160c840018019001a000427d8a7914da00a40138a8f150e0e143ff805f001d006600c800b0642008456040298016003407b40218042001a00bc00b01a2089489681f31b123ac2006c0070296002c190800d03d209ac003801d002e00860048fce802f005c003800b024200041908003029613ec068801b150225cc05581b51bc1006e0058450802f001c005801d004e408a006c007001a000400d814b01a2005c795400d800e))) (q (ReplayFast.packedGroup 3 0x4e003800d003a001418181bd044a052c64d4011800e003c040800500123f3c00e800d017216bc6fc8303145e33248e88017029631f2007c0070006003400084fb005200440138501001e026c514801f022e43ec01f814b1aca31da007c00f0022191c0038013001a00a408b80110a02009c002830300160d5c0118acf0d9e1d0c0b58b95146e33ac99a80148027001c0088501004e00a401186cf000600840028303001a31645b68a11004a3182007c0110a02008c002800f0606004c00c81a280270044004801302ba060c00380050022004c018801b06ae002c013850103e600a4017802a8063001c00080050012) (q (ReplayFast.packedGroup 1 0x4400080050012003c7e780b9003a020400685af060613ec8e882e323ea1d2c367871f0962194400a80ab002600b200ac007001e00247e78df90dc1) (ReplayFast.packedGroup 0 0xb0006044c00380090006003c7e78f97000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40167 : (runProg 6 (evenMask 217) (s40167,get4 s40167 0) p40167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h84 h91 h94 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40167 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4063 u91 91),Z7274,(R u1 Z5 1)⟩,⟨Z943,(R Z5261 u112 112),Z943,Z943⟩,⟨Z1837,(R Z5710 u112 112),Z1837,Z1837⟩,⟨(R u126 Z2818 126),Z6532,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4376,Z7492,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5381 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2024 u104 104),(R (R Z5801 u112 112) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z472 74),(R Z4620 u127 127),Z7608,(R u74 Z472 74)⟩,⟨Z1365,(R (R Z5472 u91 91) u127 127),Z1365,Z1365⟩,⟨Z2245,(R (R Z5871 u117 117) u127 127),Z2245,Z2245⟩,⟨Z3386,(R Z6851 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z693,(R Z4971 u109 109),(R Z7766 u116 116),Z693⟩,⟨Z1724,(R Z5563 u109 109),Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z6288 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z6988,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4231,Z7329,(R u65 Z26 65)⟩,⟨(R u20 Z981 20),(R (R Z5285 u109 109) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1888,(R Z5736 u112 112),Z1888,Z1888⟩,⟨Z2857,Z6604,Z2857,Z2857⟩⟩,⟨⟨Z295,Z4416,Z7516,Z295⟩,⟨(R u71 Z1163 71),(R (R Z5399 u112 112) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R (R Z5818 u109 109) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3088 64),Z6795,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4663 u112 112),(R Z7630 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5489 u91 91) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),Z6016,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3458,(R Z6869 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5038 u112 112) u117 117),(R Z7821 u116 116),(R u71 Z739 71)⟩,⟨Z1755,(R Z5582 u117 117),Z1755,Z1755⟩,⟨Z2611,Z6352,Z2611,Z2611⟩,⟨Z3716,Z7185,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4284 u109 109),Z7408,(R u65 Z62 65)⟩,⟨Z1044,(R (R Z5309 u117 117) u127 127),Z1044,Z1044⟩,⟨(R Z1946 u46 46),Z5759,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6680 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4510 u127 127),Z7549,(R u71 Z330 71)⟩,⟨(R u96 Z1222 96),(R Z5416 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u74 Z2180 74),(R (R Z5836 u109 109) u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u64 Z3219 64),(R Z6813 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z4707 u127 127),Z7694,(R u12 (R Z570 u10 10) 12)⟩,⟨Z1571,(R Z5506 u91 91),Z1571,Z1571⟩,⟨(R u126 Z2393 126),(R Z6084 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z6911,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z5193 u91 91),(R (R Z7846 u104 104) u116 116),(R u1 Z817 1)⟩,⟨Z1792,(R Z5671 u127 127),Z1792,Z1792⟩,⟨(R Z2664 u116 116),Z6408,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3778,Z7216,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4328 u91 91),Z7452,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5356 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z5785 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6748,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4575 u117 117),Z7585,(R u71 Z362 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5450 u91 91) u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2223,(R (R Z5852 u112 112) u127 127),Z2223,Z2223⟩,⟨Z3323,(R Z6834 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z647 u109 109),(R Z4929 u109 109),Z7744,(R Z647 u109 109)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5539,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6220,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3609,Z6955,Z3609,Z3609⟩⟩,⟨⟨Z882,(R (R Z5221 u91 91) u127 127),Z882,Z882⟩,⟨Z1821,(R (R Z5692 u112 112) u127 127),Z1821,Z1821⟩,⟨(R u20 Z2681 20),Z6468,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3837,Z7249,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4091 u109 109),Z7280,(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5270 u112 112),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1853,(R Z5718 u112 112),Z1853,Z1853⟩,⟨Z2827,(R Z6552 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z247,Z4387,(R Z7496 u104 104),Z247⟩,⟨(R u7 Z1132 7),Z5385,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R Z5806 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R Z6777 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4635 u109 109) u117 117),Z7614,(R u74 Z484 74)⟩,⟨Z1398,(R Z5476 u91 91),Z1398,Z1398⟩,⟨Z2250,Z5968,Z2250,Z2250⟩,⟨Z3427,Z6857,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4999,(R Z7792 u116 116),(R u7 Z707 7)⟩,⟨Z1735,(R Z5567 u112 112),Z1735,Z1735⟩,⟨Z2560,Z6304,Z2560,Z2560⟩,⟨Z3677,Z6995,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4251 u127 127),(R Z7357 u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z985 20),(R Z5292 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1897,Z5745,Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),Z6628,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4475,Z7522,(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5403,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3107,Z6800,Z3107,Z3107⟩⟩,⟨⟨(R Z545 u91 91),(R Z4668 u112 112),(R Z7638 u104 104),(R Z545 u91 91)⟩,⟨Z1485,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1485,Z1485⟩,⟨Z2282,Z6028,Z2282,Z2282⟩,⟨Z3503,(R Z6875 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),Z5045,(R (R Z7825 u104 104) u116 116),(R u71 Z746 71)⟩,⟨Z1760,(R Z5586 u127 127),Z1760,Z1760⟩,⟨Z2620,Z6364,Z2620,Z2620⟩,⟨Z3733,Z7192,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4292,(R Z7418 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1051,(R Z5318 u91 91),Z1051,Z1051⟩,⟨Z1956,(R Z5765 u109 109),Z1956,Z1956⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6704 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z334,Z4531,(R (R Z7559 u104 104) u116 116),Z334⟩,⟨(R Z1231 u84 84),(R Z5422 u91 91),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2196,(R Z5840 u112 112),Z2196,Z2196⟩,⟨(R Z3237 u61 61),Z6817,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z605,(R Z4716 u117 117),Z7727,Z605⟩,⟨Z1579,Z5522,Z1579,Z1579⟩,⟨Z2402,Z6172,Z2402,Z2402⟩,⟨Z3568,Z6918,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R Z5200 u109 109),(R Z7852 u116 116),(R u65 Z845 65)⟩,⟨Z1799,Z5677,Z1799,Z1799⟩,⟨Z2669,Z6420,Z2669,Z2669⟩,⟨Z3784,Z7223,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4340 u91 91) u109 109),(R Z7466 u116 116),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1103,(R Z5362 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R (R Z5789 u109 109) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6753,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4590 u109 109),Z7589,(R u71 Z368 71)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5456 u91 91) u109 109),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2228,(R Z5858 u117 117),Z2228,Z2228⟩,⟨Z3333,Z6838,Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4936 u127 127),(R Z7749 u104 104),Z652⟩,⟨(R u1 Z1672 1),Z5548,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2462 64),Z6236,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3632,Z6960,Z3632,Z3632⟩⟩,⟨⟨Z907,(R Z5228 u112 112),Z907,Z907⟩,⟨Z1825,(R Z5697 u127 127),Z1825,Z1825⟩,⟨(R u20 Z2685 20),Z6484,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3854,(R Z7255 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4192,(R Z7288 u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R Z5276 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5725 u109 109) u112 112),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2838,Z6572,Z2838,Z2838⟩⟩,⟨⟨Z269,(R Z4392 u109 109),Z7500,Z269⟩,⟨(R u7 Z1141 7),(R (R Z5390 u109 109) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z5810 u127 127),Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z6783,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4645 u109 109) u127 127),(R Z7621 u116 116),(R (R u74 Z488 74) u76 76)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z5480 u91 91) u127 127),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3439,(R Z6861 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),(R Z5020 u127 127),(R Z7801 u116 116),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5571 u112 112) u127 127),Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),Z6320,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3692,Z7003,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,Z7370,(R u65 Z34 65)⟩,⟨(R u20 Z989 20),(R Z5296 u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5750,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2884,(R Z6648 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z321 71),(R Z4484 u109 109),Z7539,(R u71 Z321 71)⟩,⟨Z1177,(R Z5407 u127 127),Z1177,Z1177⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R Z5827 u109 109) u127 127),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R Z3121 u116 116),(R Z6804 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u12 Z554 12),Z4676,Z7649,(R u12 Z554 12)⟩,⟨(R Z1496 u94 94),(R (R Z5498 u91 91) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6048,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3519,(R Z6881 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z754,Z5049,Z7831,Z754⟩,⟨Z1764,Z5658,Z1764,Z1764⟩,⟨Z2635,Z6380,Z2635,Z2635⟩,⟨Z3739,Z7202,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4304,Z7428,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1073 u117 117),(R Z5325 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,(R (R Z5770 u112 112) u117 117),Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z6718,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4543,(R Z7566 u116 116),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5426 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5844 u112 112),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6822,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z618,(R Z4726 u127 127),Z7733,Z618⟩,⟨(R u96 Z1637 96),Z5527,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,Z6188,Z2413,Z2413⟩,⟨Z3574,(R Z6930 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R Z5210 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,(R Z5684 u109 109),Z1813,Z1813⟩,⟨(R u20 Z2673 20),Z6436,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3805,Z7227,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4350 u91 91),(R Z7482 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1109,(R Z5366 u112 112),Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R Z5793 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6758,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4596 u112 112),Z7593,(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1336 u94 94),(R Z5461 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2237,(R Z5862 u127 127),Z2237,Z2237⟩,⟨Z3373,Z6842,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4946,Z7753,(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5552 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6252,Z2472,Z2472⟩,⟨Z3644,Z6974,Z3644,Z3644⟩⟩,⟨⟨(R Z911 u84 84),Z5233,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1829,(R Z5701 u127 127),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6500,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,(R Z7263 u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4221 u109 109),Z7309,(R u65 Z22 65)⟩,⟨(R u20 Z977 20),(R Z5281 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,(R Z5732 u112 112),Z1871,Z1871⟩,⟨Z2843,Z6588,Z2843,Z2843⟩⟩,⟨⟨Z287,Z4404,(R Z7510 u116 116),Z287⟩,⟨(R u7 Z1148 7),(R Z5395 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2056,Z5814,Z2056,Z2056⟩,⟨(R u121 Z3047 121),Z6790,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z4654 u112 112),(R (R Z7625 u104 104) u116 116),(R (R u74 Z492 74) u76 76)⟩,⟨(R u96 Z1433 96),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u12 Z2258 12),Z6000,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3447,Z6865,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z5028 u127 127),(R Z7809 u104 104),(R u7 Z723 7)⟩,⟨Z1750,Z5578,Z1750,Z1750⟩,⟨Z2605,Z6336,Z2605,Z2605⟩,⟨Z3710,Z7026,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4278,Z7398,(R u1 Z39 1)⟩,⟨(R u20 Z996 20),(R Z5303 u117 117),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1928,(R Z5754 u112 112),Z1928,Z1928⟩,⟨Z2888,Z6664,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z326 71),Z4496,Z7543,(R u71 Z326 71)⟩,⟨(R Z1206 u32 32),(R Z5411 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u74 Z2166 74),(R (R Z5831 u109 109) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u126 Z3198 126),Z6808,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4696 u117 117),Z7675,(R u12 Z564 12)⟩,⟨Z1553,(R (R Z5502 u91 91) u127 127),Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6068,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3530,Z6904,Z3530,Z3530⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z5053 u117 117) u127 127),(R Z7840 u116 116),(R u96 Z787 96)⟩,⟨Z1787,Z5663,Z1787,Z1787⟩,⟨(R Z2660 u116 116),Z6392,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4315 u91 91),Z7443,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5333 u112 112),Z1077,Z1077⟩,⟨(R Z1974 u104 104),(R Z5778 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2949 121),Z6725,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4559 u109 109),Z7578,(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5430 u91 91) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R (R Z5848 u112 112) u117 117),Z2219,Z2219⟩,⟨Z3319,(R Z6827 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4731 u127 127),Z7740,Z625⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5534 u109 109),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6204,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3593,Z6949,Z3593,Z3593⟩⟩,⟨⟨Z864,(R Z5216 u91 91),Z864,Z864⟩,⟨Z1817,(R Z5688 u112 112),Z1817,Z1817⟩,⟨Z2677,Z6452,Z2677,Z2677⟩,⟨Z3823,(R Z7243 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4360 u91 91),(R Z7488 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z5373,Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z5797 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4611,Z7601,(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5466 u91 91) u112 112),Z1358,Z1358⟩,⟨Z2241,(R Z5867 u127 127),Z2241,Z2241⟩,⟨Z3380,(R Z6846 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u74 Z683 74),(R Z4961 u91 91),(R Z7760 u104 104),(R u74 Z683 74)⟩,⟨(R u65 Z1703 65),(R (R Z5559 u109 109) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z6978,Z3651,Z3651⟩⟩,⟨⟨Z915,Z5253,Z915,Z915⟩,⟨Z1833,Z5705,Z1833,Z1833⟩,⟨(R u126 Z2812 126),(R Z6516 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3868,(R Z7267 u104 104),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4076,Z7275,(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5262,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1838,Z5714,Z1838,Z1838⟩,⟨(R Z2821 u117 117),Z6536,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4380,Z7493,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5382 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2031,Z5802,Z2031,Z2031⟩,⟨(R u57 Z3019 57),Z6772,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4623 u109 109) u112 112),Z7609,(R u74 Z473 74)⟩,⟨Z1394,(R (R Z5473 u91 91) u109 109),Z1394,Z1394⟩,⟨(R u12 Z2246 12),(R Z5872 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3388,(R Z6854 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u74 Z696 74),(R Z4975 u117 117),Z7767,(R u74 Z696 74)⟩,⟨Z1726,(R Z5564 u109 109),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6292,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z6990 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4239 u117 117),Z7337,(R u65 Z27 65)⟩,⟨(R u20 Z982 20),(R (R Z5288 u109 109) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1893,(R (R Z5737 u112 112) u127 127),Z1893,Z1893⟩,⟨Z2858,Z6608,Z2858,Z2858⟩⟩,⟨⟨Z296,(R Z4420 u127 127),Z7518,Z296⟩,⟨(R u71 Z1165 71),(R Z5400 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R (R (R Z5819 u109 109) u112 112) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3089 64),Z6796,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4664 u112 112),Z7631,(R Z541 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5490 u91 91) u112 112) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2270,Z6020,Z2270,Z2270⟩,⟨Z3469,Z6870,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),(R Z5039 u112 112),Z7822,(R u71 Z740 71)⟩,⟨Z1757,(R (R Z5583 u117 117) u127 127),Z1757,Z1757⟩,⟨(R Z2612 u116 116),Z6356,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3718,(R Z7186 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4287 u112 112),(R Z7409 u116 116),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1046,(R Z5311 u127 127),Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5760 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6684 u104 104) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4515,Z7554,(R u71 Z331 71)⟩,⟨(R u96 Z1223 96),(R Z5417 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2183,(R (R Z5837 u109 109) u127 127),Z2183,Z2183⟩,⟨(R u64 Z3220 64),Z6814,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 (R Z572 u10 10) 12),(R Z4708 u127 127),(R Z7695 u116 116),(R u12 (R Z572 u10 10) 12)⟩,⟨(R Z1574 u32 32),(R (R Z5507 u91 91) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2394 126),Z6092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,(R Z6912 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),Z5194,(R (R Z7848 u104 104) u116 116),(R u1 Z823 1)⟩,⟨Z1793,(R Z5672 u109 109),Z1793,Z1793⟩,⟨Z2665,Z6410,Z2665,Z2665⟩,⟨Z3780,Z7217,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4331 u91 91),(R Z7459 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5358,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5786,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),Z6749,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4579,(R Z7586 u116 116),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5451 u91 91),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2224,Z5854,Z2224,Z2224⟩,⟨Z3324,Z6835,Z3324,Z3324⟩⟩,⟨⟨(R Z649 u109 109),(R Z4930 u112 112),Z7745,(R Z649 u109 109)⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),Z6224,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3610,Z6956,Z3610,Z3610⟩⟩,⟨⟨Z895,Z5223,Z895,Z895⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R u20 Z2682 20),Z6472,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3839,Z7250,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R Z7284 u104 104),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z5271,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1859,Z5720,Z1859,Z1859⟩,⟨Z2830,Z6560,Z2830,Z2830⟩⟩,⟨⟨Z259,Z4388,Z7497,Z259⟩,⟨(R u7 Z1135 7),Z5387,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z5807 u117 117),Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z6779,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4639 u109 109),Z7615,(R u74 Z485 74)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5477 u91 91) u117 117),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u12 Z2251 12),Z5972,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3428,(R Z6858 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z5000,(R Z7798 u104 104),(R u7 Z710 7)⟩,⟨Z1739,(R (R Z5568 u112 112) u117 117),Z1739,Z1739⟩,⟨Z2563,Z6308,Z2563,Z2563⟩,⟨Z3689,(R Z6996 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4252 u127 127),Z7359,(R u65 Z31 65)⟩,⟨(R u20 Z986 20),(R Z5293 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1919 u109 109),(R Z5746 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2876 u127 127),Z6632,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4478,(R Z7529 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5404 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z5823 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6801 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4670 u112 112) u127 127),Z7639,(R u12 Z551 12)⟩,⟨Z1487,(R (R Z5495 u91 91) u117 117),Z1487,Z1487⟩,⟨(R (R Z2290 u76 76) u112 112),Z6036,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3505,(R (R Z6876 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z5046 u127 127),(R Z7826 u104 104),(R u71 Z748 71)⟩,⟨Z1761,Z5654,Z1761,Z1761⟩,⟨Z2623,Z6368,Z2623,Z2623⟩,⟨Z3735,Z7198,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4299 u117 117),Z7419,(R u65 Z67 65)⟩,⟨Z1054,(R (R Z5320 u91 91) u112 112),Z1054,Z1054⟩,⟨Z1957,(R (R Z5767 u109 109) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6708,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4534,Z7561,(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5423 u91 91) u109 109),Z1235,Z1235⟩,⟨Z2198,(R Z5841 u112 112),Z2198,Z2198⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6818,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z606,(R (R Z4718 u117 117) u127 127),(R Z7728 u116 116),Z606⟩,⟨(R u96 Z1581 96),Z5523,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2404,Z6176,Z2404,Z2404⟩,⟨Z3569,Z6920,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R Z5201 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,Z5678,Z1803,Z1803⟩,⟨(R u20 Z2670 20),Z6424,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3787,Z7224,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4342 u91 91) u112 112),Z7470,(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,Z5363,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5790 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6754,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R Z4591 u109 109),Z7590,Z387⟩,⟨(R u74 Z1317 74),(R (R Z5457 u91 91) u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2233,(R (R Z5859 u117 117) u127 127),Z2233,Z2233⟩,⟨Z3337,Z6839,Z3337,Z3337⟩⟩,⟨⟨Z654,(R Z4937 u91 91),Z7750,Z654⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6240,Z2463,Z2463⟩,⟨Z3633,Z6961,Z3633,Z3633⟩⟩,⟨⟨Z908,Z5229,Z908,Z908⟩,⟨Z1826,(R Z5698 u117 117),Z1826,Z1826⟩,⟨(R u20 Z2686 20),(R Z6488 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3858,Z7256,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4197,(R Z7290 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),(R Z5277 u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1868 u116 116),(R Z5726 u109 109),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2839,Z6576,Z2839,Z2839⟩⟩,⟨⟨Z270,(R Z4393 u112 112),Z7503,Z270⟩,⟨(R u7 Z1143 7),(R Z5392 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,(R Z5811 u117 117),Z2053,Z2053⟩,⟨(R u57 Z3033 57),Z6786,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R Z4646 u109 109) u127 127),Z7622,(R (R u74 Z489 74) u76 76)⟩,⟨(R u20 Z1409 20),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u12 Z2255 12),Z5988,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3443,Z6862,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z5021 u109 109),(R Z7803 u104 104),(R u7 Z719 7)⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6324,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z7015,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,Z4271,(R Z7372 u104 104),Z35⟩,⟨(R u20 Z990 20),(R (R Z5297 u112 112) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5751 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2885,Z6652,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z322 71),(R Z4486 u112 112),Z7540,(R u71 Z322 71)⟩,⟨Z1182,(R Z5408 u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z5828 u109 109) u117 117),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6805,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4679 u117 117),(R Z7650 u116 116),(R u12 Z555 12)⟩,⟨(R Z1497 u94 94),(R (R Z5499 u91 91) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6052,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3522,Z6882,Z3522,Z3522⟩⟩,⟨⟨Z758,(R Z5050 u127 127),(R Z7834 u104 104),Z758⟩,⟨Z1765,(R Z5659 u117 117),Z1765,Z1765⟩,⟨Z2651,(R Z6382 u104 104),Z2651,Z2651⟩,⟨Z3741,Z7203,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R Z7439 u104 104),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R (R Z5326 u91 91) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u104 104),(R Z5771 u112 112),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),Z6719,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4548,Z7568,(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),(R (R Z5427 u91 91) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,(R Z5845 u112 112),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6823,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z620,(R Z4727 u127 127),Z7737,Z620⟩,⟨(R u96 Z1638 96),Z5529,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2425,Z6192,Z2425,Z2425⟩,⟨Z3575,Z6942,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R Z5213 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z5685 u109 109),Z1814,Z1814⟩,⟨Z2674,Z6440,Z2674,Z2674⟩,⟨Z3806,Z7228,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4352 u91 91),Z7483,(R (R Z192 u76 76) u84 84)⟩,⟨Z1112,(R Z5369 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R Z5794 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6759 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4602,Z7594,(R u74 (R u65 Z421 65) 74)⟩,⟨Z1346,(R Z5462 u91 91),Z1346,Z1346⟩,⟨Z2238,(R Z5864 u117 117),Z2238,Z2238⟩,⟨Z3375,(R Z6843 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z679 74),(R Z4951 u127 127),(R Z7754 u104 104),(R u74 Z679 74)⟩,⟨(R u65 Z1698 65),Z5556,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2474 64),Z6256,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3645,Z6975,Z3645,Z3645⟩⟩,⟨⟨(R Z912 u84 84),Z5247,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1830,(R Z5702 u117 117),Z1830,Z1830⟩,⟨(R (R Z2743 u54 54) u61 61),Z6504,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3863,Z7264,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4224 u109 109),Z7316,(R u65 Z23 65)⟩,⟨(R u20 Z978 20),Z5282,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1876,(R Z5733 u112 112),Z1876,Z1876⟩,⟨Z2848,Z6592,Z2848,Z2848⟩⟩,⟨⟨Z289,(R Z4406 u117 117),Z7512,Z289⟩,⟨(R u7 Z1149 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5815 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z6791 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4655 u112 112),(R Z7626 u104 104),Z493⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5486 u91 91) u109 109),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2259,Z6004,Z2259,Z2259⟩,⟨Z3449,Z6866,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5032 u109 109) u117 117),(R (R Z7810 u104 104) u116 116),(R u7 Z725 7)⟩,⟨Z1752,Z5579,Z1752,Z1752⟩,⟨(R Z2607 u116 116),Z6340,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,(R Z7032 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4279,Z7400,(R u1 Z41 1)⟩,⟨Z1023,Z5304,Z1023,Z1023⟩,⟨Z1931,Z5755,Z1931,Z1931⟩,⟨Z2897,(R Z6668 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z327 71),(R Z4499 u117 117),(R Z7544 u116 116),(R u71 Z327 71)⟩,⟨(R u96 Z1210 96),(R Z5413 u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2173,(R (R Z5832 u109 109) u117 117),Z2173,Z2173⟩,⟨(R u126 Z3204 126),Z6809,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z565 12),Z4698,(R Z7676 u116 116),(R u12 Z565 12)⟩,⟨Z1564,(R (R Z5503 u91 91) u117 117),Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u61 61),Z6072,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3531,Z6905,Z3531,Z3531⟩⟩,⟨⟨(R u96 Z798 96),Z5054,(R Z7842 u116 116),(R u96 Z798 96)⟩,⟨Z1788,(R Z5665 u112 112),Z1788,Z1788⟩,⟨(R Z2661 u116 116),(R Z6396 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,Z7212,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4316 u91 91),Z7449,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5336 u117 117),Z1079,Z1079⟩,⟨Z1975,Z5780,Z1975,Z1975⟩,⟨(R u121 Z2950 121),(R Z6726 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4562 u112 112),Z7581,(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5443 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R (R (R Z5849 u112 112) u117 117) u127 127),Z2220,Z2220⟩,⟨Z3320,Z6829,Z3320,Z3320⟩⟩,⟨⟨Z628,(R Z4732 u127 127),Z7741,Z628⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5535 u112 112),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6208,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3594,Z6952,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5218 u91 91) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1818,(R (R Z5689 u112 112) u117 117),Z1818,Z1818⟩,⟨Z2678,Z6456,Z2678,Z2678⟩,⟨Z3824,Z7244,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4366 u91 91) u127 127),Z7489,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5375 u112 112),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R (R Z5798 u112 112) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6764,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4614,Z7602,(R u65 Z428 65)⟩,⟨Z1360,(R Z5467 u91 91),Z1360,Z1360⟩,⟨Z2242,(R Z5868 u127 127),Z2242,Z2242⟩,⟨Z3382,Z6847,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z685 74),(R Z4964 u91 91),(R (R Z7761 u104 104) u116 116),(R u74 Z685 74)⟩,⟨(R u65 Z1704 65),(R Z5560 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z6979,Z3663,Z3663⟩⟩,⟨⟨(R Z916 u84 84),Z5256,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1834,(R Z5706 u127 127),Z1834,Z1834⟩,⟨(R u126 Z2813 126),Z6520,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3875,Z7269,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4083,(R Z7276 u116 116),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),Z5266,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,(R Z5716 u127 127),Z1846,Z1846⟩,⟨Z2825,Z6544,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4383,Z7494,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5383 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2035,Z5804,Z2035,Z2035⟩,⟨(R u57 Z3020 57),(R Z6774 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4624 u109 109) u112 112),Z7612,(R u74 Z476 74)⟩,⟨(R u20 Z1396 20),(R (R Z5474 u91 91) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2248,Z5956,Z2248,Z2248⟩,⟨Z3390,Z6855,Z3390,Z3390⟩⟩,⟨⟨(R Z702 u94 94),Z4977,(R Z7768 u116 116),(R Z702 u94 94)⟩,⟨Z1729,(R (R Z5565 u109 109) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6296,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,Z6992,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4243,Z7353,(R u65 Z28 65)⟩,⟨(R u20 Z983 20),(R Z5290 u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6612 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z297,Z4472,(R Z7520 u116 116),Z297⟩,⟨(R u71 Z1167 71),(R Z5401 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R (R Z5820 u109 109) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3091,Z6797,Z3091,Z3091⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4666 u112 112),(R Z7632 u116 116),(R (R Z543 u76 76) u91 91)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5491 u91 91) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2271,(R Z6022 u116 116),Z2271,Z2271⟩,⟨Z3472,(R Z6872 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R Z5040 u112 112),(R Z7823 u104 104),(R u71 Z742 71)⟩,⟨Z1758,Z5584,Z1758,Z1758⟩,⟨Z2613,Z6360,Z2613,Z2613⟩,⟨Z3719,Z7188,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4288 u112 112),Z7412,(R u65 Z64 65)⟩,⟨Z1047,(R Z5312 u127 127),Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5761 u109 109) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6688 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4523 u109 109),(R Z7555 u116 116),(R u71 Z332 71)⟩,⟨Z1224,(R Z5419 u91 91),Z1224,Z1224⟩,⟨Z2189,(R Z5838 u112 112),Z2189,Z2189⟩,⟨(R u64 Z3221 64),Z6815,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z599,(R Z4711 u117 117),Z7715,Z599⟩,⟨(R Z1577 u32 32),(R (R Z5508 u91 91) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6096 u116 116),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3564,Z6914,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),Z5196,(R Z7849 u116 116),(R u65 Z840 65)⟩,⟨Z1794,(R Z5673 u112 112),Z1794,Z1794⟩,⟨Z2667,Z6412,Z2667,Z2667⟩,⟨Z3782,Z7220,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R Z4334 u91 91),Z7461,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5359 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5787 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6750,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4586 u127 127),Z7587,(R u71 Z365 71)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z5452 u91 91),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2225,Z5855,Z2225,Z2225⟩,⟨Z3326,Z6836,Z3326,Z3326⟩⟩,⟨⟨(R Z650 u109 109),Z4931,(R Z7746 u116 116),(R Z650 u109 109)⟩,⟨(R u1 Z1663 1),(R Z5541 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z6228 u116 116),Z2459,Z2459⟩,⟨Z3613,(R Z6957 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z897,Z5224,Z897,Z897⟩,⟨Z1823,Z5695,Z1823,Z1823⟩,⟨Z2683,(R Z6476 u104 104),Z2683,Z2683⟩,⟨Z3840,Z7253,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R (R Z7285 u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),Z5274,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5723,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2832,(R Z6564 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z267,(R Z4390 u109 109),Z7498,Z267⟩,⟨(R u7 Z1137 7),Z5388,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z5808,Z2047,Z2047⟩,⟨(R u57 Z3030 57),Z6780,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4640 u109 109),(R Z7616 u116 116),(R u74 Z486 74)⟩,⟨(R u20 Z1403 20),(R Z5478 u91 91),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u12 Z2252 12),Z5976,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3433,Z6859,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z713 7),(R Z5001 u127 127),Z7799,(R u7 Z713 7)⟩,⟨Z1740,(R Z5569 u112 112),Z1740,Z1740⟩,⟨Z2576,Z6312,Z2576,Z2576⟩,⟨Z3690,Z6998,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4255 u91 91),(R Z7360 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z987 20),(R (R Z5294 u112 112) u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1920 u117 117),(R Z5748 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6636 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4482 u109 109),Z7535,(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5405,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z5825 u109 109),Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u128 128),Z6802,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4671 u112 112) u127 127),(R Z7641 u116 116),(R u12 Z552 12)⟩,⟨Z1490,(R Z5496 u91 91),Z1490,Z1490⟩,⟨(R (R Z2291 u76 76) u112 112),Z6040,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3509,Z6878,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R Z5047 u117 117),(R Z7828 u116 116),(R u71 Z749 71)⟩,⟨Z1762,(R Z5655 u109 109),Z1762,Z1762⟩,⟨Z2632,Z6372,Z2632,Z2632⟩,⟨Z3737,Z7199,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4300 u117 117),Z7420,(R u65 Z68 65)⟩,⟨Z1070,(R Z5321 u91 91),Z1070,Z1070⟩,⟨Z1959,(R Z5768 u112 112),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R Z6712 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4539 u117 117),(R Z7562 u116 116),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z5424 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5842 u112 112) u127 127),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6820,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z609,(R (R Z4720 u117 117) u127 127),Z7729,Z609⟩,⟨(R u96 Z1582 96),(R Z5524 u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2407,Z6180,Z2407,Z2407⟩,⟨Z3570,Z6926,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),Z5206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5679 u127 127),Z1805,Z1805⟩,⟨Z2671,Z6428,Z2671,Z2671⟩,⟨Z3789,(R Z7225 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4343 u91 91) u112 112),(R Z7477 u116 116),(R Z189 u76 76)⟩,⟨Z1106,Z5364,Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R Z5791 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6756,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4594 u112 112),Z7591,(R u1 Z398 1)⟩,⟨(R u74 Z1322 74),(R Z5459 u91 91),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2234,Z5860,Z2234,Z2234⟩,⟨Z3341,Z6840,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4944 u109 109),Z7751,(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5550 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2464 64),Z6244,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3635,Z6965,Z3635,Z3635⟩⟩,⟨⟨Z909,(R Z5231 u117 117),Z909,Z909⟩,⟨Z1827,Z5699,Z1827,Z1827⟩,⟨Z2735,Z6492,Z2735,Z2735⟩,⟨Z3859,Z7261,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,(R Z7292 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z975 20),(R Z5278 u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5729 u109 109),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2840,Z6580,Z2840,Z2840⟩⟩,⟨⟨Z271,(R Z4396 u112 112),Z7506,Z271⟩,⟨(R u7 Z1145 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,(R Z5812 u117 117),Z2054,Z2054⟩,⟨(R u57 Z3034 57),(R Z6788 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R (R Z4648 u109 109) u127 127),(R Z7623 u104 104),(R (R u74 Z490 74) u76 76)⟩,⟨(R u12 Z1410 12),(R (R Z5482 u91 91) u109 109),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2256,Z5992,Z2256,Z2256⟩,⟨Z3445,Z6863,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z5024,(R Z7806 u116 116),(R u7 Z720 7)⟩,⟨Z1746,(R Z5576 u127 127),Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6328,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3707,Z7024,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4272,(R Z7375 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z992 20),Z5301,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1924,(R Z5752 u127 127),Z1924,Z1924⟩,⟨(R u64 Z2886 64),(R Z6656 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4490,(R Z7541 u104 104),(R u71 Z324 71)⟩,⟨(R u20 Z1183 20),Z5409,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5829 u109 109),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6806,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z556 12),Z4683,Z7666,(R u12 Z556 12)⟩,⟨(R Z1498 u94 94),(R Z5500 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2310,Z6056,Z2310,Z2310⟩,⟨Z3524,(R Z6883 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z771 12),(R Z5051 u117 117),(R (R Z7835 u104 104) u116 116),(R u12 Z771 12)⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨Z2656,(R Z6384 u104 104),Z2656,Z2656⟩,⟨Z3750,Z7204,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4310 u127 127),Z7440,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),Z5328,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1972 u104 104),(R Z5772 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),Z6720,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4551 u127 127),Z7575,(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5428 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,(R (R Z5846 u112 112) u127 127),Z2214,Z2214⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6824 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z621,(R Z4728 u127 127),Z7738,Z621⟩,⟨(R u96 Z1640 96),Z5530,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2426,Z6196,Z2426,Z2426⟩,⟨Z3589,Z6946,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5214 u91 91) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,(R (R Z5686 u109 109) u127 127),Z1815,Z1815⟩,⟨(R u20 Z2675 20),(R Z6444 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3808,Z7235,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4354 u91 91) u117 117),(R Z7484 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1114,Z5370,Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R (R Z5795 u109 109) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6760,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4604,(R Z7595 u116 116),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1347,(R (R Z5463 u91 91) u127 127),Z1347,Z1347⟩,⟨Z2239,(R (R Z5865 u117 117) u127 127),Z2239,Z2239⟩,⟨Z3376,Z6844,Z3376,Z3376⟩⟩,⟨⟨Z680,(R Z4955 u91 91),Z7756,Z680⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6260,Z2507,Z2507⟩,⟨Z3647,Z6976,Z3647,Z3647⟩⟩,⟨⟨(R Z913 u84 84),Z5248,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,(R Z5703 u117 117),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),Z6508,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3864,Z7265,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4227 u112 112),Z7322,(R u65 Z24 65)⟩,⟨(R u20 Z979 20),Z5283,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1879,(R (R Z5734 u112 112) u117 117),Z1879,Z1879⟩,⟨Z2849,(R Z6596 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z293,(R Z4408 u117 117),Z7513,Z293⟩,⟨(R u71 Z1158 71),(R Z5397 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5816 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6793,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4659 u112 112) u117 117),Z7627,(R u12 Z503 12)⟩,⟨Z1447,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1447,Z1447⟩,⟨(R u12 Z2260 12),Z6008,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3454,(R Z6867 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5035 u109 109) u127 127),(R Z7813 u116 116),(R u71 Z733 71)⟩,⟨Z1753,(R Z5580 u127 127),Z1753,Z1753⟩,⟨(R Z2608 u116 116),(R Z6344 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,Z7174,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4280,Z7404,(R u1 Z42 1)⟩,⟨Z1032,(R Z5306 u127 127),Z1032,Z1032⟩,⟨Z1937,(R Z5757 u117 117),Z1937,Z1937⟩,⟨(R u64 Z2898 64),Z6672,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4500 u117 117),Z7545,(R u71 Z328 71)⟩,⟨Z1212,(R (R Z5414 u117 117) u127 127),Z1212,Z1212⟩,⟨(R u74 Z2175 74),(R (R Z5833 u109 109) u117 117),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u126 Z3207 126),Z6811,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z566 12),Z4704,(R Z7685 u116 116),(R u12 Z566 12)⟩,⟨Z1566,(R (R Z5504 u91 91) u117 117),Z1566,Z1566⟩,⟨(R (R Z2320 u46 46) u61 61),Z6076,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3533,Z6906,Z3533,Z3533⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5055 u127 127),(R (R Z7844 u104 104) u116 116),(R (R Z806 u76 76) u112 112)⟩,⟨Z1790,(R Z5668 u117 117),Z1790,Z1790⟩,⟨(R Z2662 u116 116),Z6400,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3775,(R Z7213 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4322 u91 91),Z7450,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5352,Z1082,Z1082⟩,⟨(R Z1976 u104 104),(R Z5782 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2951 121),Z6727,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4567,(R Z7583 u104 104),(R u7 Z344 7)⟩,⟨(R Z1282 u91 91),(R (R Z5447 u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,(R Z5850 u112 112),Z2221,Z2221⟩,⟨Z3321,Z6832,Z3321,Z3321⟩⟩,⟨⟨Z631,Z4921,Z7742,Z631⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5537,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6212,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3595,Z6953,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z877 20),(R Z5219 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,(R Z5690 u112 112),Z1819,Z1819⟩,⟨(R u20 Z2679 20),Z6460,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3830,Z7245,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4367 u91 91) u127 127),Z7490,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5376,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5799 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6768,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4618 u127 127),(R Z7603 u116 116),(R u65 Z430 65)⟩,⟨Z1363,(R Z5468 u91 91),Z1363,Z1363⟩,⟨Z2243,(R Z5869 u117 117),Z2243,Z2243⟩,⟨Z3384,Z6849,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4965 u91 91) u127 127),(R Z7764 u116 116),(R u74 Z689 74)⟩,⟨Z1712,(R Z5561 u109 109),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6276 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z6980 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z917,(R Z5257 u127 127),Z917,Z917⟩,⟨Z1835,(R Z5707 u127 127),Z1835,Z1835⟩,⟨(R u126 Z2815 126),Z6524,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R Z7270 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4087,(R Z7278 u104 104),(R u1 Z11 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5267 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1848,(R Z5717 u109 109),Z1848,Z1848⟩,⟨Z2826,Z6548,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4384,Z7495,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5384,Z1129,Z1129⟩,⟨Z2041,Z5805,Z2041,Z2041⟩,⟨(R u57 Z3021 57),Z6775,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4633 u109 109) u117 117),(R Z7613 u104 104),(R u74 Z483 74)⟩,⟨(R u12 Z1397 12),(R Z5475 u91 91),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2249 12),Z5964,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3425,Z6856,Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4995 u112 112),Z7769,Z705⟩,⟨Z1734,(R Z5566 u112 112),Z1734,Z1734⟩,⟨(R Z2556 u117 117),Z6300,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,Z6993,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,Z7354,(R u65 Z29 65)⟩,⟨(R u20 Z984 20),(R (R Z5291 u109 109) u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1895,(R Z5742 u127 127),Z1895,Z1895⟩,⟨(R (R Z2873 u117 117) u127 127),Z6620,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z298,Z4474,Z7521,Z298⟩,⟨(R u71 Z1169 71),(R (R Z5402 u112 112) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R (R Z5821 u109 109) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3095 u58 58),Z6799,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4667 u112 112),Z7637,(R (R Z544 u76 76) u91 91)⟩,⟨Z1484,(R (R Z5492 u91 91) u112 112),Z1484,Z1484⟩,⟨Z2276,(R Z6024 u116 116),Z2276,Z2276⟩,⟨Z3501,(R Z6874 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5041 u112 112) u127 127),(R Z7824 u104 104),(R u71 Z745 71)⟩,⟨Z1759,(R Z5585 u127 127),Z1759,Z1759⟩,⟨Z2619,Z6362,Z2619,Z2619⟩,⟨Z3722,Z7189,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4291,Z7413,(R u65 Z65 65)⟩,⟨Z1049,(R Z5315 u91 91),Z1049,Z1049⟩,⟨Z1955,(R Z5762 u109 109),Z1955,Z1955⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6692,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4524 u109 109),(R Z7558 u104 104),(R u71 Z333 71)⟩,⟨(R u96 Z1228 96),(R Z5420 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2194,(R (R Z5839 u112 112) u117 117),Z2194,Z2194⟩,⟨Z3231,(R Z6816 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z602,(R Z4715 u117 117),(R Z7723 u104 104),Z602⟩,⟨(R Z1578 u32 32),Z5521,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3566,(R Z6915 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),Z5199,(R Z7851 u116 116),(R u65 Z843 65)⟩,⟨Z1796,(R Z5676 u117 117),Z1796,Z1796⟩,⟨Z2668,Z6416,Z2668,Z2668⟩,⟨Z3783,(R Z7222 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4339 u91 91) u109 109),(R Z7463 u104 104),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5360,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5788 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6751,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4587 u127 127),Z7588,(R u71 Z366 71)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5453 u91 91) u127 127),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2226,(R Z5856 u127 127),Z2226,Z2226⟩,⟨Z3328,(R Z6837 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u109 109),Z4935,Z7747,(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R Z5544 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6232,Z2461,Z2461⟩,⟨Z3620,Z6958,Z3620,Z3620⟩⟩,⟨⟨Z899,(R Z5227 u109 109),Z899,Z899⟩,⟨Z1824,Z5696,Z1824,Z1824⟩,⟨(R u20 Z2684 20),Z6480,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3841,Z7254,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4191,Z7287,(R u1 Z17 1)⟩,⟨(R u20 Z972 20),Z5275,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1866 u104 104),(R Z5724 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2836,Z6568,Z2836,Z2836⟩⟩,⟨⟨Z268,(R Z4391 u109 109),(R Z7499 u116 116),Z268⟩,⟨(R u7 Z1139 7),(R Z5389 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,Z5809,Z2048,Z2048⟩,⟨(R u57 Z3031 57),Z6782,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z4644 u109 109),Z7620,(R (R u74 Z487 74) u76 76)⟩,⟨(R u12 Z1404 12),(R Z5479 u91 91),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3437,Z6860,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),(R Z5013 u109 109),Z7800,(R u7 Z714 7)⟩,⟨Z1741,(R Z5570 u112 112),Z1741,Z1741⟩,⟨(R (R Z2581 u54 54) u58 58),Z6316,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3691,(R Z6999 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4260,Z7367,(R u65 Z33 65)⟩,⟨(R u20 Z988 20),(R Z5295 u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5749 u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2878,Z6644,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R Z4483 u109 109),(R Z7537 u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5406,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5826 u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6803,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4672 u112 112) u127 127),Z7645,(R u12 Z553 12)⟩,⟨(R Z1495 u94 94),(R Z5497 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2292 u76 76),Z6044,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3512,(R Z6879 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),Z5048,(R Z7830 u116 116),(R u71 Z751 71)⟩,⟨Z1763,(R Z5656 u112 112),Z1763,Z1763⟩,⟨Z2634,Z6376,Z2634,Z2634⟩,⟨Z3738,(R Z7200 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4303,(R Z7421 u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1072 u117 117),(R (R Z5323 u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,(R Z5769 u112 112),Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z6717,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4542,(R Z7564 u116 116),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5425 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R (R Z5843 u112 112) u117 117),Z2210,Z2210⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6821,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z615,Z4722,(R Z7732 u116 116),Z615⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5525 u112 112),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2412,Z6184,Z2412,Z2412⟩,⟨Z3572,Z6929,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R Z5207 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z5680 u109 109) u112 112),Z1808,Z1808⟩,⟨Z2672,(R Z6432 u104 104),Z2672,Z2672⟩,⟨Z3801,Z7226,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4344 u91 91) u112 112),(R (R Z7481 u104 104) u116 116),(R Z190 u84 84)⟩,⟨Z1108,(R Z5365 u109 109),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6757,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4595 u112 112),(R Z7592 u104 104),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1328 74),(R (R Z5460 u91 91) u117 117),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2236,(R Z5861 u127 127),Z2236,Z2236⟩,⟨Z3372,Z6841,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4945 u112 112),(R Z7752 u116 116),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5551 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2471 64),Z6248,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3642,(R Z6969 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z910,Z5232,Z910,Z910⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨(R (R Z2740 u54 54) u61 61),Z6496,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z7262,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4211,Z7308,(R u65 Z21 65)⟩,⟨(R u20 Z976 20),Z5280,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5731 u109 109) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2842,(R Z6584 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z284,Z4402,Z7508,Z284⟩,⟨(R u7 Z1146 7),(R Z5394 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,(R (R Z5813 u117 117) u127 127),Z2055,Z2055⟩,⟨(R u121 Z3046 121),Z6789,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4651 u112 112),(R Z7624 u104 104),(R u74 Z491 74)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z5483 u91 91) u109 109),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u12 Z2257 12),Z5996,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3446,(R Z6864 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z5027,(R Z7808 u104 104),(R u7 Z722 7)⟩,⟨Z1749,(R Z5577 u117 117),Z1749,Z1749⟩,⟨Z2592,(R Z6332 u104 104),Z2592,Z2592⟩,⟨Z3708,(R Z7025 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4275,(R (R Z7390 u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z994 20),(R Z5302 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1925,(R Z5753 u109 109),Z1925,Z1925⟩,⟨(R u64 Z2887 64),Z6660,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4494,Z7542,(R u71 Z325 71)⟩,⟨(R u20 Z1195 20),Z5410,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2164,(R Z5830 u109 109),Z2164,Z2164⟩,⟨(R u126 Z3197 126),Z6807,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4691 u127 127),(R Z7673 u104 104),(R u12 Z563 12)⟩,⟨Z1499,(R Z5501 u91 91),Z1499,Z1499⟩,⟨(R (R Z2316 u46 46) u61 61),Z6060,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3527,Z6903,Z3527,Z3527⟩⟩,⟨⟨(R Z782 u32 32),(R Z5052 u117 117),(R Z7838 u116 116),(R Z782 u32 32)⟩,⟨Z1779,(R Z5662 u127 127),Z1779,Z1779⟩,⟨Z2658,Z6390,Z2658,Z2658⟩,⟨Z3754,Z7208,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4313 u91 91),(R Z7442 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5331,Z1076,Z1076⟩,⟨(R Z1973 u104 104),(R (R Z5773 u112 112) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6723,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4555,(R Z7576 u116 116),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R Z5429 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R (R Z5847 u112 112) u117 117),Z2217,Z2217⟩,⟨Z3318,Z6825,Z3318,Z3318⟩⟩,⟨⟨Z623,(R Z4730 u127 127),(R Z7739 u116 116),Z623⟩,⟨(R u96 Z1649 96),(R Z5531 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2427,Z6200,Z2427,Z2427⟩,⟨Z3591,Z6947,Z3591,Z3591⟩⟩,⟨⟨Z859,(R (R Z5215 u91 91) u112 112),Z859,Z859⟩,⟨Z1816,(R Z5687 u112 112),Z1816,Z1816⟩,⟨(R u20 Z2676 20),Z6448,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3809,Z7241,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4356 u91 91) u117 117),(R Z7486 u116 116),Z194⟩,⟨Z1115,(R Z5372 u127 127),Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R Z5796 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),Z6761,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4607 u117 117),Z7596,(R u65 Z424 65)⟩,⟨Z1349,(R (R Z5465 u91 91) u109 109),Z1349,Z1349⟩,⟨Z2240,Z5866,Z2240,Z2240⟩,⟨Z3378,Z6845,Z3378,Z3378⟩⟩,⟨⟨Z682,(R (R Z4959 u91 91) u112 112),(R Z7759 u104 104),Z682⟩,⟨(R u65 Z1701 65),(R Z5558 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6264,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z6977 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z914 u84 84),(R Z5251 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1832,(R (R Z5704 u117 117) u127 127),Z1832,Z1832⟩,⟨(R u126 Z2809 126),Z6512,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,Z7266,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4228 u112 112),Z7326,(R u65 Z25 65)⟩,⟨(R u20 Z980 20),(R Z5284 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1885,(R Z5735 u112 112),Z1885,Z1885⟩,⟨Z2850,Z6600,Z2850,Z2850⟩⟩,⟨⟨Z294,Z4411,Z7515,Z294⟩,⟨(R u71 Z1161 71),(R Z5398 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R (R Z5817 u109 109) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6794,Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4662 u112 112),(R Z7628 u116 116),Z519⟩,⟨Z1461,(R (R Z5488 u91 91) u112 112),Z1461,Z1461⟩,⟨(R u12 Z2261 12),(R Z6012 u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3456,Z6868,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),(R Z5036 u112 112),(R Z7815 u116 116),(R u71 Z736 71)⟩,⟨Z1754,(R Z5581 u117 117),Z1754,Z1754⟩,⟨(R Z2610 u116 116),Z6348,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3715,Z7179,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4283 u109 109),Z7407,(R u1 Z45 1)⟩,⟨Z1038,(R Z5307 u117 117),Z1038,Z1038⟩,⟨(R (R Z1945 u46 46) u54 54),Z5758,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2908,(R Z6676 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z329 71),Z4503,Z7548,(R u71 Z329 71)⟩,⟨(R u96 Z1217 96),Z5415,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u74 Z2177 74),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6812,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u12 (R Z569 u10 10) 12),(R Z4706 u127 127),Z7688,(R u12 (R Z569 u10 10) 12)⟩,⟨Z1568,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1568,Z1568⟩,⟨(R u126 Z2391 126),Z6080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z6909,Z3534,Z3534⟩⟩,⟨⟨Z811,(R Z5056 u127 127),(R Z7845 u104 104),Z811⟩,⟨Z1791,Z5670,Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z6404,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3776,Z7215,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4323 u91 91),(R Z7451 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5353,Z1088,Z1088⟩,⟨Z1977,(R Z5783 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z6729 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4570,Z7584,(R u71 Z361 71)⟩,⟨Z1288,(R Z5449 u91 91),Z1288,Z1288⟩,⟨Z2222,(R (R Z5851 u112 112) u127 127),Z2222,Z2222⟩,⟨Z3322,Z6833,Z3322,Z3322⟩⟩,⟨⟨Z646,Z4925,(R Z7743 u104 104),Z646⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5538 u117 117),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6216 u104 104),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3596,(R Z6954 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z879 20),(R Z5220 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1820,(R Z5691 u112 112),Z1820,Z1820⟩,⟨Z2680,Z6464,Z2680,Z2680⟩,⟨Z3833,Z7248,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4368 u91 91) u127 127),Z7491,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5377,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5800 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6769,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4619 u127 127),Z7605,(R u65 Z431 65)⟩,⟨Z1364,(R Z5470 u91 91),Z1364,Z1364⟩,⟨Z2244,(R (R Z5870 u117 117) u127 127),Z2244,Z2244⟩,⟨Z3385,Z6850,Z3385,Z3385⟩⟩,⟨⟨(R u74 Z691 74),Z4968,Z7765,(R u74 Z691 74)⟩,⟨Z1723,(R (R Z5562 u109 109) u117 117),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z6284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z6986,Z3666,Z3666⟩⟩,⟨⟨(R u20 Z926 20),(R Z5260 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1836,(R Z5709 u109 109),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R Z6528 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3886,Z7271,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40167 ok40167)
