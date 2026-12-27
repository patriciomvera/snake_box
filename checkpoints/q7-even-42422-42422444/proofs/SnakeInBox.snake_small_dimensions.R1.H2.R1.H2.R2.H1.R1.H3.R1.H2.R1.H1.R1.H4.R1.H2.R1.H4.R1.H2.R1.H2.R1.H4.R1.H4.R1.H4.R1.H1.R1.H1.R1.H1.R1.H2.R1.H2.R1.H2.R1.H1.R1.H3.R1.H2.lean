import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 6494019610548032061466) (lf 57349)) (node (lf 15235113123) (lf 136348770959412) (lf 15235113123) (lf 15235113123)) (node (lf 5570650179) (lf 126450682724392) (lf 5570650179) (lf 5570650179)) (node (lf 15101305037) (lf 1103496267042521096) (lf 15101305037) (lf 15101305037))) (node (node (lf 109961364447366) (lf 3227973) (lf 7453250308979743342630) (lf 109961364447366)) (node (lf 8633859947400709554314) (lf 1117004865827602443) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 8043681230626878980140) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820260036) (lf 134703462678598) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 945853788618670227) (lf 3187075) (lf 1071964475802632260) (lf 945853788618670227)) (node (lf 91880723694654925561987088) (lf 954846689523728408) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306155323595) (lf 9150422830154240180278) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411994831) (lf 7453340364479616499720) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 981871590588432522) (lf 102258474024971) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 855786745484361882) (lf 123151745187868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698586323) (lf 9150503904843137646664) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 7453340366678639755276) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1335429) (lf 3260711) (lf 7453376403172240179226) (lf 1335429)) (node (lf 1026915284114751620) (lf 1116992772475125814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 900825483422728232) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 765696606900404250) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217805837) (lf 3490125) (lf 7453376409769309945894) (lf 42334217805837)) (node (lf 95119232770189) (lf 1117009265149542484) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 837769590141796404) (lf 114912455614661) (lf 114912455614661)) (node (lf 127008761233574) (lf 828744803935240200) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 84022336846697872777953286) (lf 83564762955787) (lf 8781560010671462629438) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 1116976278525083672) (lf 12550824099) (lf 12550824099)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 6125012663782550487052) (lf 1007735) (lf 1007735))) (node (node (lf 6375596059) (lf 125353654517800) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 1053944574500093980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967005383) (lf 8634031101774372962380) (lf 14967005383) (lf 14967005383)) (node (lf 3162371) (lf 6272631657866327261206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3211569) (lf 7453340377673756033056) (lf 106501)) (node (lf 8486322024707295297670) (lf 954868679756480523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 981901273039798312) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025212065) (lf 134701180977188) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 647199) (lf 3473755) (lf 1071957877793341482) (lf 647199)) (node (lf 3288719399) (lf 1035951066443415563) (lf 3288719399) (lf 3288719399)) (node (lf 58829174300739) (lf 1008911876090232884) (lf 58829174300739) (lf 58829174300739)) (node (lf 991273) (lf 6125057697579801018376) (lf 991273) (lf 991273))) (node (node (lf 1677910025) (lf 1116976279800709144) (lf 1677910025) (lf 1677910025)) (node (lf 100617327796375) (lf 8043735262827291246616) (lf 100617327796375) (lf 100617327796375)) (node (lf 14966972619) (lf 8634031091878768312378) (lf 14966972619) (lf 14966972619)) (node (lf 134155586912434) (lf 7305631306099873546252) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 53330676293663) (lf 981879286095626284) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084410014100092207262) (lf 1117004865827602460) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332287234073) (lf 8634103163766457532500) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 7453367393773962166294) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3162431) (lf 828755800930730020) (lf 1122439)) (node (lf 58827831877675) (lf 1026930675532202056) (lf 58827831877675) (lf 58827831877675)) (node (lf 12027628456416746422278) (lf 1053968763756265512) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504023779) (lf 909823890007081008) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731785) (lf 3539307) (lf 7231979457584931782704) (lf 2214731785)) (node (lf 12819226791) (lf 1117021359777448042) (lf 12819226791) (lf 12819226791)) (node (lf 8634004080183119200394) (lf 1026937269984591924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458690218) (lf 7305676339897124077576) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 828750302635278472) (lf 123154631229468) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638576115739) (lf 100059182333980) (lf 34638576115739) (lf 34638576115739)) (node (lf 114912858317001) (lf 9150503900445091135552) (lf 114912858317001) (lf 114912858317001)) (node (lf 140754200461496) (lf 828755799320117260) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 123156108132504) (lf 116557292929076) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115557171361) (lf 1117019159478976540) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610379350171) (lf 8634112177562782056544) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 7674566195271317061658) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 765696604954247194) (lf 155655)) (node (lf 55528894275619) (lf 864791193341919286) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 954863182198259752) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034767) (lf 747674511809495052) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 352267) (lf 3211591) (lf 7453277330577507614758) (lf 352267)) (node (lf 1417261) (lf 1008922873824018516) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 9150503889449974857772) (lf 5973286983) (lf 5973286983)) (node (lf 1099008066820014244) (lf 5682227753418909384712) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5704687635) (lf 3416479) (lf 936859785516154954) (lf 5704687635)) (node (lf 105564995961004) (lf 1053925882802274328) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793849485) (lf 8043681236124437119030) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 8781541966586139164680) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214830107) (lf 109960491499560) (lf 2214830107) (lf 2214830107)) (node (lf 105565801365676) (lf 837769590141796380) (lf 105565801365676) (lf 105565801365676)) (node (lf 1728707) (lf 8634031099575349706824) (lf 1728707) (lf 1728707)) (node (lf 16040845503) (lf 7674755338759085572108) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1204363) (lf 3195179) (lf 6272631663363885400096) (lf 1204363)) (node (lf 1368103) (lf 954865381221548043) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1116998268757737512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 909811795379175450) (lf 1827023) (lf 1827023))) (node (node (lf 81000834017453136398098442) (lf 3342673) (lf 909818390100131878) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 1026940568519524363) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362699792580) (lf 1116992771199516724) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121016421) (lf 5903651732698609958920) (lf 8121016421) (lf 8121016421))) (node (node (lf 10256632915856606773254) (lf 819738704125280280) (lf 8191291228506517274698) (lf 10256632915856606773254)) (node (lf 1499191) (lf 7822257240352062128152) (lf 1499191) (lf 1499191)) (node (lf 7449747535) (lf 9150620988537844842550) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 7010456379322219577356) (lf 1007699) (lf 1007699))) (node (node (lf 10805829787) (lf 128652189450280) (lf 10805829787) (lf 10805829787)) (node (lf 12953575611) (lf 981890277923356700) (lf 12953575611) (lf 12953575611)) (node (lf 14899888326) (lf 8486529206778466173004) (lf 14899888326) (lf 14899888326)) (node (lf 3252619) (lf 828755799991205910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 565253) (lf 3473717) (lf 7674755349754201849888) (lf 565253)) (node (lf 26940786663433) (lf 1008911878976176192) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840311429) (lf 1117009263874179112) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345375905) (lf 909818392046288934) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695883) (lf 3211615) (lf 8781541985277836836906) (lf 1695883)) (node (lf 4228243499) (lf 1117015861950873696) (lf 4228243499) (lf 4228243499)) (node (lf 99740291179273090748661770) (lf 954873077803057204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 7305649318299359805448) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48929945346057) (lf 94567328481308) (lf 48929945346057) (lf 48929945346057)) (node (lf 855785096552431766) (lf 9150539907251877609496) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16040845519) (lf 9150566947541339553850) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 6272631652368769122316) (lf 958549) (lf 958549))) (node (node (lf 53330676293661) (lf 1035922481624170540) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028256) (lf 1035944469373550620) (lf 175926223028256) (lf 175926223028256)) (node (lf 12691900403601361141784) (lf 9150639019429028773972) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178765) (lf 909809594007109654) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3309887) (lf 828759099465662500) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1117002668079775816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512067) (lf 954857684640104492) (lf 13490512067) (lf 13490512067)) (node (lf 15772475619) (lf 111063023394890) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436088337) (lf 3482023) (lf 7674755358550294872112) (lf 5436088337)) (node (lf 1450033) (lf 837753097467166744) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 1117012562409111604) (lf 1679437) (lf 1679437)) (node (lf 15906726117) (lf 7231916385199915925512) (lf 15906726117) (lf 15906726117))) (node (node (lf 32437539397651) (lf 128652189450268) (lf 32437539397651) (lf 32437539397651)) (node (lf 11585104751532957909018) (lf 116553870016540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008921229322191048) (lf 8486457142587358347328) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007707) (lf 765688908372852748) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 119852807651339) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 954857684640038952) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 6493992588950267789338) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 855785094605422618) (lf 548875)) (node (lf 29140078338053) (lf 954863185889493046) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235342531) (lf 1053942375476805672) (lf 15235342531) (lf 15235342531)) (node (lf 1576312102422429726) (lf 1103490769752735756) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 1400971) (lf 3342663) (lf 891813892429758502) (lf 1400971)) (node (lf 26941055082509) (lf 1026937272601968724) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 8634031084182186917932) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 6272523563778688778248) (lf 6912794663) (lf 6912794663))) (node (node (lf 3557007365) (lf 3539325) (lf 114361558040656) (lf 3557007365)) (node (lf 3691421747) (lf 9150359763266782461976) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 8486421108292781178934) (lf 130306155323533) (lf 130306155323533)) (node (lf 909361) (lf 8781559980984648679432) (lf 909361) (lf 909361))) (node (node (lf 1279039888305635340) (lf 116553870016523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244511) (lf 1035927976698888220) (lf 35738356244511) (lf 35738356244511)) (node (lf 1744981) (lf 9150566955237920948296) (lf 1744981) (lf 1744981)) (node (lf 140753462083774) (lf 6051225692985136201750) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1597587) (lf 3326251) (lf 7453250305681208459296) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1035930175722176523) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111478853827) (lf 1008916274136809512) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018337) (lf 1103475378200330276) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828891447050372) (lf 3178841) (lf 7010555475006696325162) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 1053962166686400523) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362699792520) (lf 954865381221548084) (lf 114362699792520) (lf 114362699792520)) (node (lf 843817) (lf 7305604282303086018568) (lf 843817) (lf 843817))) (node (node (lf 10671562903) (lf 954846689523597323) (lf 10671562903) (lf 10671562903)) (node (lf 65424633159703) (lf 7822284261949826400280) (lf 65424633159703) (lf 65424633159703)) (node (lf 6375989319) (lf 7822320309438543102010) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7674539165976971395084) (lf 679987) (lf 679987))) (node (node (lf 10671579287) (lf 819749693805658123) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 1116998268757737500) (lf 12953575583) (lf 12953575583)) (node (lf 122059885166742) (lf 8412697198885266473044) (lf 122059885166742) (lf 122059885166742)) (node (lf 3326211) (lf 7453277321781414592534) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 936836689329520672) (lf 13221568645)) (node (lf 3288670245) (lf 1053947873035026443) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 1053962166686400552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005126304) (lf 792727000757698602) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1433759) (lf 3408225) (lf 8781559999676346351658) (lf 1433759)) (node (lf 7449600047) (lf 1053967664244621323) (lf 7449600047) (lf 7449600047)) (node (lf 129206509478091) (lf 1035937872303685684) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355992207350703931434) (lf 6494001586253917896712) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 48930482233353) (lf 102258473926667) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297241) (lf 9150593950447406153752) (lf 136901614297241) (lf 136901614297241)) (node (lf 5436465225) (lf 8634103149472806371386) (lf 5436465225) (lf 5436465225)) (node (lf 2007253) (lf 7453223273088327909388) (lf 2007253) (lf 2007253))) (node (node (lf 87046200935750735069642768) (lf 100064618266676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421873) (lf 1117012562409111580) (lf 106115691421873) (lf 106115691421873)) (node (lf 52232909840411) (lf 8486529214475047567450) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 6051252716781923729434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 909828290805055524) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 1026932871938015243) (lf 129204361732267) (lf 129204361732267)) (node (lf 15503794375) (lf 1116987273641361452) (lf 15503794375) (lf 15503794375)) (node (lf 15772442787) (lf 16443179096) (lf 15772442787) (lf 15772442787))) (node (node (lf 221203) (lf 3539315) (lf 891817192172601406) (lf 221203)) (node (lf 35737416605737) (lf 1008889885857382424) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535388872717) (lf 1035953265466703924) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8781442887394336833544) (lf 15906676909) (lf 15906676909))) (node (node (lf 85231410240267290920763402) (lf 136348770959388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 128649974317084) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159329734856) (lf 8486484164185122619456) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105581) (lf 7453277316283856453644) (lf 2105581) (lf 2105581))) (node (node (lf 11208532131) (lf 125351036878859) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 102258474123304) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 999920078253867162) (lf 1103472077786349576) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 6272640667264605274138) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 101165405241370) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1026920777309929483) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1008908577555300392) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 1103496267310956556) (lf 15101321423) (lf 15101321423))) (node (node (lf 42334217707533) (lf 3342667) (lf 999900283486847014) (lf 42334217707533)) (node (lf 1351106279510409228) (lf 1053958870366240852) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973352521) (lf 8486529189186280128556) (lf 5973352521) (lf 5973352521)) (node (lf 127008828350631) (lf 7305541231908302716936) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10182836931263069306884) (lf 116557561364487) (lf 7453376422963449479230) (lf 10182836931263069306884)) (node (lf 3959840787) (lf 981868287690702872) (lf 3959840787) (lf 3959840787)) (node (lf 8707800064226900869260) (lf 9150539923744552026166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 7231799293808627335180) (lf 974965) (lf 974965))) (node (node (lf 4228128799) (lf 123151745089547) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 900822184887795740) (lf 34638576148511) (lf 34638576148511)) (node (lf 134155184283858) (lf 9150620998433449492552) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105537) (lf 693636811892932630) (lf 2105537) (lf 2105537)))) (node (node (node (lf 872488965) (lf 3457325) (lf 855785095008075808) (lf 872488965)) (node (lf 819750800901554310) (lf 918839882200645643) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377182403) (lf 1117002666804314152) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315872) (lf 909817292534661156) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 253969) (lf 3342681) (lf 891813892698193962) (lf 253969)) (node (lf 8707709974640019669132) (lf 1117012562409111563) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 58829174317131) (lf 1035930175722176564) (lf 58829174317131) (lf 58829174317131)) (node (lf 827465) (lf 7305631303900850290696) (lf 827465) (lf 827465))) (node (node (lf 12282224791) (lf 1008889888475185176) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 8265042148516679974936) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448519) (lf 9150503897146556252218) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 6272613637970259607564) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 864785695783780396) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 1026930672914726940) (lf 12819325103) (lf 12819325103)) (node (lf 66526426865737) (lf 8486511196778003169364) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 909828289865531414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3440955) (lf 828753601907441700) (lf 73735)) (node (lf 1400875) (lf 918844284475113544) (lf 1400875) (lf 1400875)) (node (lf 43435608825923) (lf 1117015860944044072) (lf 43435608825923) (lf 43435608825923)) (node (lf 6913040483) (lf 101166881923120) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 3424613) (lf 909828291610361904) (lf 1140957193)) (node (lf 16040468655) (lf 1117019159478976523) (lf 16040468655) (lf 16040468655)) (node (lf 129206509461699) (lf 1035940071326974004) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962059) (lf 8781397851398063046664) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 101715631349897) (lf 116557292929052) (lf 101715631349897) (lf 101715631349897)) (node (lf 136351858475160) (lf 9150620972045170425880) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510223437) (lf 7822320312737077985344) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 7010510422517748121612) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954585) (lf 105557411659787) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 1035953265466703900) (lf 106115691323553) (lf 106115691323553)) (node (lf 12765696389844702937114) (lf 9150621008329054142554) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303)))) (node (node (node (lf 83572078723204) (lf 3547567) (lf 6494019617145101828134) (lf 83572078723204)) (node (lf 102816082649251) (lf 1053954470104891403) (lf 102816082649251) (lf 102816082649251)) (node (lf 1646665) (lf 8412580083304722071596) (lf 1646665) (lf 1646665)) (node (lf 13134604253569890156580) (lf 1103492972131467326) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10403111059) (lf 3424633) (lf 1071961177267748926) (lf 10403111059)) (node (lf 3288702993) (lf 1116976278524887064) (lf 3288702993) (lf 3288702993)) (node (lf 1495237412451287052) (lf 7379535399074901999670) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449960527) (lf 936849886690279432) (lf 7449960527) (lf 7449960527))) (node (node (lf 102815008776339) (lf 3489988619) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 105557411659804) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5704933395) (lf 8486529200181396406336) (lf 5704933395) (lf 5704933395)) (node (lf 2007261) (lf 891813890684928012) (lf 2007261) (lf 2007261))) (node (node (lf 11476983971) (lf 128652189450292) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 116553870114856) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 1103490769484300296) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7305658335394219212826) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 828755800259641370) (lf 155653)) (node (lf 8338730055520019054755) (lf 837769590141796363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 128649974415400) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832804045) (lf 1103512759717183496) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3260741) (lf 8781415882289246978086) (lf 1138699)) (node (lf 8633913991695816810634) (lf 1117004867103031372) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852103) (lf 8265042159511796252716) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008066820260004) (lf 936859781019861066) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1946361875) (lf 3219847) (lf 909835988728627270) (lf 1946361875)) (node (lf 106114751783085) (lf 1008889885857480728) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 7822284278442500816950) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994799) (lf 7453376393276635529224) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 981886983952621706) (lf 102263909990440) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953559227) (lf 125351036878876) (lf 12953559227) (lf 12953559227)) (node (lf 14295916739) (lf 8043735289215570313288) (lf 14295916739) (lf 14295916739)) (node (lf 1153055660864929980) (lf 855760900920426508) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1597573) (lf 3309863) (lf 7674755346455666966554) (lf 1597573)) (node (lf 125355399856260) (lf 864793387331960843) (lf 125355399856260) (lf 125355399856260)) (node (lf 55530505183301) (lf 954868679756480552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1827035) (lf 765696607303057434) (lf 1827035) (lf 1827035))) (node (node (lf 80999653353768227677749252) (lf 3539277) (lf 7674737338654227218470) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 1008926169741606923) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 900819985864507444) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857387475110) (lf 7010438362724686807048) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 10256524826167014998022) (lf 83572212072472) (lf 909835982286176326) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 7379517368183718068248) (lf 12550824083) (lf 12550824083)) (node (lf 5436465227) (lf 8486529194683838267446) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 6272586616372495335436) (lf 974947) (lf 974947))) (node (node (lf 4228112407) (lf 126452897726504) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 1116994970222805020) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967005335) (lf 9150539935839179931724) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 7453223278585886048278) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 7453376406470775062560) (lf 2483134469)) (node (lf 26940786663461) (lf 954868683447631936) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907571875973) (lf 1008922871206674472) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490641) (lf 101166210785318) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81605370723245044590002182) (lf 3490139) (lf 7453340383171314171946) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1035951068926492768) (lf 4228259887) (lf 4228259887)) (node (lf 58829979639883) (lf 1026926274868150324) (lf 58829979639883) (lf 58829979639883)) (node (lf 598057) (lf 6272631650169745866760) (lf 598057) (lf 598057))) (node (node (lf 5972893719) (lf 9060024348) (lf 5972893719) (lf 5972893719)) (node (lf 855785096552530086) (lf 8265096191712208519192) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16040714443) (lf 9150539925943575281722) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 7453205258689818394636) (lf 2007157) (lf 2007157))) (node (node (lf 35736342732825) (lf 1008900880973791243) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 981901273039798300) (lf 1581121) (lf 1581121)) (node (lf 66526963769369) (lf 9150611997831264501844) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 8781532967083465801750) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3211583) (lf 7010528450110397169700) (lf 1237127)) (node (lf 58827831894059) (lf 1035937874518523976) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217785703672605851654) (lf 1117019159478976552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 1103496269726875696) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473609) (lf 3285391) (lf 7453340386469849055280) (lf 3288473609)) (node (lf 16040452263) (lf 83565568294936) (lf 16040452263) (lf 16040452263)) (node (lf 8634058124478226456714) (lf 1035944469373550644) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458493610) (lf 7453250292487068925960) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101165808427144) (lf 125353654517788) (lf 101165808427144) (lf 101165808427144)) (node (lf 34638576050203) (lf 102258474024988) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709085573325) (lf 8043735284817523802176) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712106168) (lf 7010528436916257636364) (lf 16712106168) (lf 16712106168))) (node (node (lf 123158188531870) (lf 116553870114827) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115557105825) (lf 1117021358502264860) (lf 106115557105825) (lf 106115557105825)) (node (lf 121510733439131) (lf 9150621011627589025888) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195157) (lf 720660608680460314) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3522845) (lf 7231916395095520575514) (lf 286727)) (node (lf 29140078370853) (lf 900819990360948790) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 1008906378532012072) (lf 15235326147) (lf 15235326147)) (node (lf 1576312652513886286) (lf 792710508083281932) (lf 1576312652513886286) (lf 1576312652513886286))) (node (node (lf 614411) (lf 3227975) (lf 7674638259462424887334) (lf 614411)) (node (lf 26941055131685) (lf 1008922871206674443) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 8265096202707324796972) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 5903588682303826657288) (lf 1892455) (lf 1892455))) (node (node (lf 3557007385) (lf 3441021) (lf 111063023157322) (lf 3557007385)) (node (lf 12886352046) (lf 1116976278524985368) (lf 12886352046) (lf 12886352046)) (node (lf 130305886871693) (lf 8265042165009354391606) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 7674755336560062316552) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888236557) (lf 112155286634507) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 900819985864507420) (lf 1564735) (lf 1564735)) (node (lf 1728659) (lf 9150539933640156676168) (lf 1728659) (lf 1728659)) (node (lf 17181819102) (lf 909804096448970764) (lf 17181819102) (lf 17181819102)))) (node (node (node (lf 1335435) (lf 3244331) (lf 7453223284083444187168) (lf 1335435)) (node (lf 56628540153895) (lf 981886979388424203) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115941660810297348) (lf 918844280247222312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 909815093511405600) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835717) (lf 3391829) (lf 8191264187117543702566) (lf 112711552835717)) (node (lf 130304007577741) (lf 1026940571136852058) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 864793387331960884) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6913040457) (lf 6272586614173472079880) (lf 6913040457) (lf 6913040457))) (node (node (lf 100615582834835) (lf 819738704393715736) (lf 999910174259609674) (lf 100615582834835)) (node (lf 30239992635415) (lf 8412553050711841521688) (lf 30239992635415) (lf 30239992635415)) (node (lf 5302214727) (lf 9150639002936354357302) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 7231817308207136849932) (lf 1007667) (lf 1007667))) (node (node (lf 10805829783) (lf 136348502523944) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 1008911876090232860) (lf 106115691372703) (lf 106115691372703)) (node (lf 14899888278) (lf 9150611993433217990732) (lf 14899888278) (lf 14899888278)) (node (lf 3260675) (lf 7453250300183650320406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 909815091565248544) (lf 4630814725)) (node (lf 3288670247) (lf 1026926274868150283) (lf 3288670247) (lf 3288670247)) (node (lf 125908377182341) (lf 1008926169741606952) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 1103492970520854566) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1302663) (lf 3277151) (lf 7674755355251759988778) (lf 1302663)) (node (lf 7449468971) (lf 1117015860944044043) (lf 7449468971) (lf 7449468971)) (node (lf 99740291233317385855918090) (lf 981894675969933364) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355992209000575549514) (lf 7453223270889304653832) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 2214797321) (lf 9060122652) (lf 2214797321) (lf 2214797321)) (node (lf 855784546461073558) (lf 8412697165899917639704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1712209) (lf 8634085135074296856634) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 6493992581253686394892) (lf 958517) (lf 958517))) (node (node (lf 53330676293657) (lf 1053936877918584843) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 1053958868151468060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 103972048137830297449857048) (lf 8486511200076538052698) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195149) (lf 8191264178321450680342) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 7010555471708161441828) (lf 22541666230281)) (node (lf 90068884532267570048622602) (lf 954875280517398604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127007083520195) (lf 1008900880973856812) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 134703731900490) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436219409) (lf 3359091) (lf 909823887658270768) (lf 5436219409)) (node (lf 35737416622125) (lf 900803493189877784) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921925) (lf 1026943867054456884) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726093) (lf 7453277314084833198088) (lf 15906726093) (lf 15906726093))) (node (node (lf 50031738724379) (lf 136347495137287) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 123151745089564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 114912791199944) (lf 8634031095177303195712) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007675) (lf 828759097855049740) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 119856096297012) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 1026915279751708712) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610245001371) (lf 9150639028225121796196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 828752501724708890) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 891813891624452122) (lf 286739)) (node (lf 55528894341157) (lf 981884780365135883) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1116992771199516712) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 909804098395127820) (lf 15101321435) (lf 15101321435))) (node (node (lf 1663115) (lf 3162443) (lf 909828290939273254) (lf 1663115)) (node (lf 1351106279510458404) (lf 1035944471588290644) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5973286981) (lf 9150539918246993887276) (lf 5973286981) (lf 5973286981)) (node (lf 61029808136231) (lf 6493884492663606050824) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5704491013) (lf 3383707) (lf 1071971072872398928) (lf 5704491013)) (node (lf 3959857203) (lf 837753097467363352) (lf 3959857203) (lf 3959857203)) (node (lf 121509793800333) (lf 9150503894947532996662) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449747505) (lf 936823495189987336) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302559) (lf 116557561364520) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1053942375476805660) (lf 35738356211759) (lf 35738356211759)) (node (lf 5973385285) (lf 9150593976835685220424) (lf 5973385285) (lf 5973385285)) (node (lf 15973728446) (lf 6272586621870053474326) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1597603) (lf 3375405) (lf 7453277327278972731424) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1053944574500093963) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571876035) (lf 1026930672914726952) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 1103478676735262756) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112161729912970) (lf 3211609) (lf 7231916403891613597738) (lf 112161729912970)) (node (lf 8707709976289488486564) (lf 1053962168901124186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114362699776136) (lf 981886979388424244) (lf 114362699776136) (lf 114362699776136)) (node (lf 8121016393) (lf 7453178234893030866952) (lf 8121016393) (lf 8121016393))) (node (node (lf 12282175639) (lf 954846693215076376) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 8633941001194523066392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7449731143) (lf 8043681238323460374586) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 693631314334793740) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819095707) (lf 819749699509993516) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 954873077803057180) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287332425) (lf 8634058127770183745620) (lf 53332287332425) (lf 53332287332425)) (node (lf 3416479) (lf 7674638250666331865110) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 8781587015776552484896) (lf 11074117765)) (node (lf 2751766537) (lf 1116998269764829248) (lf 2751766537) (lf 2751766537)) (node (lf 8412670170696942895236) (lf 1117012562409111592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564843680) (lf 909820591069544490) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1695903) (lf 3440993) (lf 855785096081817648) (lf 1695903)) (node (lf 11879702699) (lf 1117018059967332363) (lf 11879702699) (lf 11879702699)) (node (lf 120410282221763) (lf 1117002666804314164) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245323) (lf 828753600028393480) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 88520954929289) (lf 102263909990428) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184537) (lf 8486529178191163850776) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510223439) (lf 9150611983537613340730) (lf 6510223439) (lf 6510223439)) (node (lf 8121147495) (lf 6272640659568023879692) (lf 8121147495) (lf 8121147495))) (node (node (lf 87046201075363972919820312) (lf 100059182432267) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691421857) (lf 1035951066443415580) (lf 106115691421857) (lf 106115691421857)) (node (lf 50033349713947) (lf 8634103167064992415834) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 6125039693076896153626) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869319544422404) (lf 3473729) (lf 7453340379872779288612) (lf 79791760605869319544422404)) (node (lf 102815948431523) (lf 1026932874555457612) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893165251) (lf 8486322023603420708908) (lf 13893165251) (lf 13893165251)) (node (lf 8634112179769926238370) (lf 12349038680) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 679955) (lf 3252619) (lf 909831590682116158) (lf 679955)) (node (lf 3288703017) (lf 1026904284635299864) (lf 3288703017) (lf 3288703017)) (node (lf 1495239061920104516) (lf 1117018059967332404) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 882806691161735176) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590831888008332066826) (lf 94560953106443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 136347495235612) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728595) (lf 9150566950839874437184) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 792710506137124876) (lf 2105565) (lf 2105565))) (node (node (lf 11476967587) (lf 125353654517812) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595480224) (lf 105557411659816) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 999920078253801626) (lf 747672312786239496) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 6494001596149522546714) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 7453340374375221149722) (lf 1106053)) (node (lf 125905692565637) (lf 1035927976698888203) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181763) (lf 1026922976333217832) (lf 42336097181763) (lf 42336097181763)) (node (lf 1843423) (lf 76974069055500) (lf 1843423) (lf 1843423))) (node (node (lf 24740957888517) (lf 3375437) (lf 1071957877524906022) (lf 24740957888517)) (node (lf 97318390292645) (lf 1117009263874179079) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852041) (lf 9150611975841031946284) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 7453115184498247565320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182981046451145162756) (lf 126452897726475) (lf 7674755366246876266558) (lf 10182981046451145162756)) (node (lf 12550856883) (lf 1008889885857579032) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132620) (lf 8486484158687564480566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 7453160222693544607756) (lf 958563) (lf 958563))) (node (node (lf 6375612447) (lf 123154631229480) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 954865381221548060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 134154714497220) (lf 9150639012831959007304) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018081) (lf 7453205264187376533526) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 73733) (lf 3506477) (lf 909828290536620064) (lf 73733)) (node (lf 1035923583015338118) (lf 918839886428602432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 954875276826345512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457250336) (lf 1103492970386636836) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385041) (lf 3359067) (lf 909828291207708714) (lf 385041)) (node (lf 8707709976289488437388) (lf 1117012563684425818) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50032947060803) (lf 1053944574500094004) (lf 50032947060803) (lf 50032947060803)) (node (lf 827433) (lf 7453205256490795139080) (lf 827433) (lf 827433))) (node (node (lf 6715326495144419672198) (lf 1035911486239457304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 9150485864056349065240) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966989007) (lf 8043735281518988918842) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 828750301761896460) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 918828887084204043) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 1053952271081603100) (lf 12819325087) (lf 12819325087)) (node (lf 48933972287513) (lf 8634085149367948017748) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 101165136805910) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3473723) (lf 7453232293481722200100) (lf 188423)) (node (lf 25841543503907) (lf 954873081225707592) (lf 25841543503907) (lf 25841543503907)) (node (lf 56629748359235) (lf 1035953265466703912) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181475939) (lf 1103490772168654896) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731789) (lf 3359083) (lf 936849889374634032) (lf 2214731789)) (node (lf 11745452199) (lf 1117019160754192486) (lf 11745452199) (lf 11745452199)) (node (lf 129207314800843) (lf 1117004865827602484) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 6494019600652427411464) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 87971199107208) (lf 116553869918219) (lf 87971199107208) (lf 87971199107208)) (node (lf 1116998273120780440) (lf 9150638986443679940632) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 5436448785) (lf 8265042170506912530496) (lf 5436448785) (lf 5436448785)) (node (lf 8121147481) (lf 7305658327697637818380) (lf 8121147481) (lf 8121147481))) (node (node (lf 123708011454623) (lf 109955995041803) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 1053967664244621340) (lf 141300197744817) (lf 141300197744817)) (node (lf 12765696388194831515674) (lf 9150639022727563657306) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 7231844337501482516506) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900803497552822404) (lf 3457347) (lf 828755801064947750) (lf 900803497552822404)) (node (lf 129205167055019) (lf 1053954472319729740) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120453701) (lf 9150449846254446313516) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681093) (lf 909831586588475454) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 12013723795) (lf 3449251) (lf 891820490707484740) (lf 12013723795)) (node (lf 35737416572945) (lf 83566373699608) (lf 35737416572945) (lf 35737416572945)) (node (lf 1495239061920055308) (lf 7527109351664846848054) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449960495) (lf 101164197281800) (lf 7449960495) (lf 7449960495))) (node (node (lf 120409073901723) (lf 9328558120) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 109955995041820) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107586627) (lf 9150611986836148224064) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 909828289194442764) (lf 2007229) (lf 2007229))) (node (node (lf 12013854883) (lf 136347495333895) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 119852807651368) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 909801899371872264) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7453232287984164061210) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 7010528444612839030810) (lf 286725)) (node (lf 1351717) (lf 837769595577647158) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 136347495333928) (lf 13356277955) (lf 13356277955)) (node (lf 1008927827197329612) (lf 1103466580496564236) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 106507) (lf 3342661) (lf 828759099599880230) (lf 106507)) (node (lf 8633913990596238000266) (lf 981901273039798283) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436416071) (lf 8633977040986658373676) (lf 5436416071) (lf 5436416071)) (node (lf 1099004218327990436) (lf 1103496271471706186) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3557007379) (lf 3375485) (lf 936857586492899398) (lf 3557007379)) (node (lf 105564995961004) (lf 1026904284635398168) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793849541) (lf 9150449851752004452406) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 7674737322161552801800) (lf 16040943823) (lf 16040943823))) (node (node (lf 981886983751221386) (lf 105562176487464) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 126450682724380) (lf 12685107373) (lf 12685107373)) (node (lf 14295916691) (lf 8265096218100487585864) (lf 14295916691) (lf 14295916691)) (node (lf 17248936127) (lf 7453367388276404027404) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1138823) (lf 3457321) (lf 909811793030365210) (lf 1138823)) (node (lf 1026915284114751620) (lf 864793392365174842) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 1026926274868150312) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 909811794976522266) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000833945388945089052676) (lf 3178833) (lf 8781541983078813581350) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1008926172627337306) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 1026920777309929524) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071983720075411622) (lf 7453160220494521352200) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10256632912558071889926) (lf 83571943833624) (lf 8781560015069509140550) (lf 10256632912558071889926)) (node (lf 837769598262853778) (lf 9150404799263056248856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465223) (lf 9150611981338590085174) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 6493947545257412608012) (lf 974931) (lf 974931))) (node (node (lf 6375596055) (lf 126450682626059) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 900825483422728220) (lf 106115691405487) (lf 106115691405487)) (node (lf 14161600663) (lf 9150566957436944203852) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 7674737335355692335136) (lf 4630618117)) (node (lf 22542605918217) (lf 981890277923356683) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 1026937269984591912) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 134702523793446) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302667) (lf 3539291) (lf 7453367404769078444074) (lf 1302667)) (node (lf 7449485359) (lf 1053965465221333003) (lf 7449485359) (lf 7449485359)) (node (lf 58829979607107) (lf 1116998268757737524) (lf 58829979607107) (lf 58829979607107)) (node (lf 8120770601) (lf 6493992579054663139336) (lf 8120770601) (lf 8120770601))) (node (node (lf 18143619768329) (lf 9328459804) (lf 18143619768329) (lf 18143619768329)) (node (lf 855785096552530070) (lf 8412670144302153367576) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14966972615) (lf 8412697184591615311930) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 7674566187574735667212) (lf 991349) (lf 991349))) (node (node (lf 53328528777241) (lf 1026915279751708683) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 1008922871206674460) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526426767385) (lf 8634112170965712289876) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 7453376400973216923670) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3244351) (lf 7453250307880231714852) (lf 1368199)) (node (lf 58827831861283) (lf 1053952273296474184) (lf 58827831861283) (lf 58827831861283)) (node (lf 12027736542807803314182) (lf 1117021358502264872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789635) (lf 134701986283568) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957257) (lf 3408241) (lf 7453367408067613327408) (lf 5435957257)) (node (lf 16040583343) (lf 83566373601304) (lf 16040583343) (lf 16040583343)) (node (lf 8634058123378647646346) (lf 1117009263874179124) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1062978719843958954) (lf 828759097586614280) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269787) (lf 126450682527755) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 105557411561500) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709085573321) (lf 8265096213702441074752) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200461496) (lf 7231889365801174908940) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1008911880453079192) (lf 116557561364532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115288670369) (lf 94561490010152) (lf 106115288670369) (lf 106115288670369)) (node (lf 121510733373595) (lf 9150639026026098540640) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 6125057707475405668378) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548871) (lf 3178785) (lf 7453277323980437848090) (lf 548871)) (node (lf 55528357437477) (lf 918834388870463542) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 1026920777309929512) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393756454942) (lf 1103478675124649996) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1155211) (lf 3260743) (lf 855785095410728998) (lf 1155211)) (node (lf 26941055131661) (lf 1008922874092453972) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528713) (lf 8412670155297269645356) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 6051162634893771505672) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704491033) (lf 3473789) (lf 999910180299456586) (lf 5704491033)) (node (lf 12886352044) (lf 7084324427007554584600) (lf 12886352044) (lf 12886352044)) (node (lf 114912724033677) (lf 8412616117599299239990) (lf 114912724033677) (lf 114912724033677)) (node (lf 1076488969238724782) (lf 909801897425715208) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1946378253) (lf 112159514787880) (lf 1946378253) (lf 1946378253)) (node (lf 35738356244535) (lf 954863182198259740) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698569923) (lf 8486484168583169130568) (lf 14698569923) (lf 14698569923)) (node (lf 17181819070) (lf 8191264172823892541452) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1597579) (lf 3260715) (lf 828753601639006240) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1008908580441292858) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 954873077803057192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 909815093914058784) (lf 1843297) (lf 1843297))) (node (node (lf 94567463469188) (lf 3473749) (lf 8781559997477323096102) (lf 94567463469188)) (node (lf 103915460010125) (lf 1035947770123173978) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 900822184887795764) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 991335) (lf 828747002958528520) (lf 991335) (lf 991335))) (node (node (lf 10268893331) (lf 837753102903230488) (lf 1071967769371279434) (lf 10268893331)) (node (lf 34638307581975) (lf 8486340027006813945880) (lf 34638307581975) (lf 34638307581975)) (node (lf 6375989323) (lf 7822284280641524072506) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7305604284502109274124) (lf 811091) (lf 811091))) (node (node (lf 12819112095) (lf 136348770959400) (lf 12819112095) (lf 12819112095)) (node (lf 12953575607) (lf 1026926274868150300) (lf 12953575607) (lf 12953575607)) (node (lf 14094483606) (lf 9150621000632472748108) (lf 14094483606) (lf 14094483606)) (node (lf 3293443) (lf 7231916392896497319958) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 8191264183819008819232) (lf 9463472261)) (node (lf 2751782921) (lf 1035933474257109003) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172896167502018) (lf 1026940568519524392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714698912) (lf 909818392448942118) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433735) (lf 3318163) (lf 909820589123387434) (lf 1433735)) (node (lf 4228243495) (lf 1117015862219309152) (lf 4228243495) (lf 4228243495)) (node (lf 99740291233317385788735498) (lf 1008916274136809524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575549482) (lf 8781388844198808289288) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 5972959257) (lf 9328558108) (lf 5972959257) (lf 5972959257)) (node (lf 106115288719513) (lf 9150566928849641881624) (lf 106115288719513) (lf 106115288719513)) (node (lf 44535523156041) (lf 9150593969139103825978) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 828752500785184780) (lf 2040053) (lf 2040053))) (node (node (lf 53330676293649) (lf 1116987273641295883) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926222913568) (lf 1117009263874179100) (lf 175926222913568) (lf 175926222913568)) (node (lf 1794139) (lf 8634085152666482901082) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8781559988681230073878) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 7453277329477995986980) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 981896878281670732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893181639) (lf 1026915279751774252) (lf 13893181639) (lf 13893181639)) (node (lf 15504007331) (lf 111063023444042) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 3473779) (lf 8191264192615101841456) (lf 1204243)) (node (lf 35737416622121) (lf 954846689523630104) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388921869) (lf 1035951066443415604) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 7674638242969750470664) (lf 15906726061) (lf 15906726061))) (node (node (lf 50031738740763) (lf 136348502523932) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104749883086422042) (lf 125351036780572) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123159329751244) (lf 9150539929242110165056) (lf 123159329751244) (lf 123159329751244)) (node (lf 25502367860) (lf 7010555458514021908492) (lf 25502367860) (lf 25502367860))) (node (node (lf 2885984291) (lf 123151745187851) (lf 2885984291) (lf 2885984291)) (node (lf 7121298999747529801888) (lf 1116987273641295912) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 120410684874907) (lf 9150639029324633423974) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7453223280784909303834) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 909828290133966874) (lf 548883)) (node (lf 55528894275589) (lf 981884783653765174) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 900822184887795752) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 1103492968776024076) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1155085) (lf 3195211) (lf 936849888703545382) (lf 1155085)) (node (lf 1351106279510458380) (lf 1035944469373550603) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933166948361) (lf 9150566939844758159404) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 828739306377019400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5704687645) (lf 9328361479) (lf 130854232637528) (lf 5704687645)) (node (lf 3959873587) (lf 864774695634239512) (lf 3959873587) (lf 3959873587)) (node (lf 130305886822541) (lf 8265096208204882935862) (lf 130305886822541) (lf 130305886822541)) (node (lf 663601) (lf 5682272791614206427148) (lf 663601) (lf 663601))) (node (node (lf 2214846491) (lf 119856096297000) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 1116992771199516700) (lf 35738356211743) (lf 35738356211743)) (node (lf 12544308436063486623812) (lf 8486529204579442917448) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105593) (lf 828747003898052630) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1116994970222805003) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747289283) (lf 1035937872303685672) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 792723702625468452) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 139275) (lf 3227993) (lf 7453277332776530870314) (lf 139275)) (node (lf 8707655931444491223180) (lf 1117012562409111559) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1008908577555300404) (lf 1663051) (lf 1663051)) (node (lf 8121016361) (lf 693629115311538184) (lf 8121016361) (lf 8121016361))) (node (node (lf 10671546515) (lf 981868290710913048) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578646) (lf 9150449835259330035736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7449862223) (lf 8265042167208377647162) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 6051252709085342334988) (lf 2007267) (lf 2007267))) (node (node (lf 14966579355) (lf 837764092583575563) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 981894675969933340) (lf 105015911309471) (lf 105015911309471)) (node (lf 66526963769429) (lf 9150566961834990714964) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 792716003695263766) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 6272640672762163413028) (lf 13221601413)) (node (lf 3288670217) (lf 1116998268757737483) (lf 3288670217) (lf 3288670217)) (node (lf 8412670172895966150788) (lf 1026943867054456872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214430625952) (lf 1103492970789290026) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1695919) (lf 3490145) (lf 882806693846089776) (lf 1695919)) (node (lf 11879702695) (lf 1117018061242564708) (lf 11879702695) (lf 11879702695)) (node (lf 129206375243971) (lf 954875276826345524) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245291) (lf 7010510420318724866056) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 101715631349911) (lf 105562444922908) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532897432) (lf 8634103130781108699160) (lf 105565532897432) (lf 105565532897432)) (node (lf 53331750395977) (lf 9150620990736868098106) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 6494001588452941152268) (lf 8121147447) (lf 8121147447))) (node (node (lf 87046201075363972919787536) (lf 100064886702132) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 1053965465221333020) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765696389844703002698) (lf 9150612001129799385178) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 6272613645666841002010) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014209030) (lf 3506497) (lf 7453367401470543560740) (lf 79791760605869320014209030)) (node (lf 129204227498147) (lf 1035940071326973963) (lf 129204227498147) (lf 129204227498147)) (node (lf 15503777987) (lf 9150404810258172526636) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 130854232744046) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3375481) (lf 936853188446388286) (lf 1812127763)) (node (lf 35737416605713) (lf 1035911484024258584) (lf 35737416605713) (lf 35737416605713)) (node (lf 12248998395249496195084) (lf 1117019159478976564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 891813890416492552) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897477251082) (lf 94567328481320) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 1116987273641295900) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107603027) (lf 8412724209487914467392) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 855785093665898508) (lf 2105533) (lf 2105533))) (node (node (lf 12013838499) (lf 126450682724363) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933327044768) (lf 109955995041832) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 990912328639266970) (lf 1103478674856214536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 855768597501820954) (lf 1138821)) (node (lf 94569074278532) (lf 1053942375476805643) (lf 94569074278532) (lf 94569074278532)) (node (lf 46734412128323) (lf 1053944574500093992) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321375) (lf 1103512759985618956) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143932933) (lf 3391821) (lf 7453340380972290916390) (lf 42333143932933)) (node (lf 97318390292621) (lf 1117009264881107028) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416009) (lf 9150620983040286703660) (lf 5436416009) (lf 5436416009)) (node (lf 130857387704518) (lf 5903633718300100444168) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 10182981059645284696068) (lf 136348770959367) (lf 909831584239665214) (lf 10182981059645284696068)) (node (lf 12282388643) (lf 1026904284635496472) (lf 12282388643) (lf 12282388643)) (node (lf 8707854107422429315212) (lf 9150566945342316298294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 5903651734897633214476) (lf 958547) (lf 958547))) (node (node (lf 2080595991) (lf 125353386082344) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 981886979388424220) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1098999269653364932) (lf 8412670172889455689804) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018049) (lf 720658409657204758) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3522861) (lf 936849888300892192) (lf 2483101701)) (node (lf 1035927981061849222) (lf 954868679756480519) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1026932871938015272) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401054597152) (lf 909817292937314340) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647185) (lf 3391835) (lf 936849888971980842) (lf 647185)) (node (lf 1433647) (lf 1026943867054456843) (lf 1433647) (lf 1433647)) (node (lf 58829040083011) (lf 1116994970222805044) (lf 58829040083011) (lf 58829040083011)) (node (lf 8120999977) (lf 7674566185375712411656) (lf 8120999977) (lf 8120999977))) (node (node (lf 1253401) (lf 1053925885017407512) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 8412634115505134338072) (lf 105015777091751) (lf 105015777091751)) (node (lf 16040730831) (lf 8265096210403906191418) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 954857684640038923) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 1117002666804314140) (lf 12819292335) (lf 12819292335)) (node (lf 66526426865689) (lf 9150593983432754987092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 7453340372176197894166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3506491) (lf 8781397866791225835556) (lf 319495)) (node (lf 32438747504683) (lf 1008916276754251848) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630151028807) (lf 1053967664244621352) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181492323) (lf 909823889604427824) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288473613) (lf 3457387) (lf 101166881636400) (lf 3288473613)) (node (lf 12819226795) (lf 1117021359509012586) (lf 12819226795) (lf 12819226795)) (node (lf 129207314768067) (lf 981901273039798324) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 828755799051681800) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 101165808427158) (lf 116557561364508) (lf 101165808427158) (lf 101165808427158)) (node (lf 136352328261784) (lf 94560953106460) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510223433) (lf 9150485886046581620800) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264583256) (lf 7453232280287582666764) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123708011454617) (lf 112155286732811) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 1117018059967332380) (lf 141300197744801) (lf 141300197744801)) (node (lf 104576584825607806998102042) (lf 8486529217773582450784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455)))) (node (node (node (lf 109960357789828) (lf 3178821) (lf 7010528451209908797478) (lf 109960357789828)) (node (lf 129205167022243) (lf 1117004865827602439) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166964805) (lf 7527172396562072010796) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 134702925807678) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013756563) (lf 3506553) (lf 909834889216999492) (lf 12013756563)) (node (lf 4362477609) (lf 864774695634141208) (lf 4362477609) (lf 4362477609)) (node (lf 114912724082885) (lf 7822257256844736544822) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 1071957875511640072) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868947) (lf 100059182333963) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 116553870114844) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6107586579) (lf 9150620994035402981440) (lf 6107586579) (lf 6107586579)) (node (lf 1941725) (lf 936849886958714892) (lf 1941725) (lf 1941725))) (node (node (lf 15235080355) (lf 136348502523956) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 123151745187880) (lf 5033730115) (lf 5033730115)) (node (lf 14832853197) (lf 1103492968507588616) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 7674593216869081333786) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 7453250302382673575962) (lf 548869)) (node (lf 29140078338083) (lf 864791188308672523) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 900819985864507432) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 1103472078054785036) (lf 1826911) (lf 1826911))) (node (node (lf 221195) (lf 3162439) (lf 7305703377987562766374) (lf 221195)) (node (lf 8633913991695749628042) (lf 981901276328181844) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120453641) (lf 9150485875051465343020) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074083391570215076) (lf 1103512764549021776) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5704491027) (lf 3391869) (lf 1071965575314260038) (lf 5704491027)) (node (lf 11879694508) (lf 1035911484024356888) (lf 11879694508) (lf 11879694508)) (node (lf 112713566560397) (lf 7822320307239519846454) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 891787498916200456) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043618172539877081226) (lf 109960223064104) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 136347495333916) (lf 12953559213) (lf 12953559213)) (node (lf 1794259) (lf 8412670170690432434248) (lf 1794259) (lf 1794259)) (node (lf 17248805055) (lf 7453376395475658784780) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1335431) (lf 3162411) (lf 8191264180520473935898) (lf 1335431)) (node (lf 125355869642884) (lf 918836583665713163) (lf 125355869642884) (lf 125355869642884)) (node (lf 97926090784102505085681668) (lf 1035933474257109032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 1103492969715548186) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 7674755353052736733222) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1026940570868416602) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1035927976698888244) (lf 114912455598217) (lf 114912455598217)) (node (lf 843877) (lf 675614716802023432) (lf 843877) (lf 843877))) (node (node (lf 10256632915856673923078) (lf 83572212269080) (lf 936857580050448454) (lf 10256632915856673923078)) (node (lf 1387172460461703204) (lf 7379535382582227583000) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6376005711) (lf 8634112154473037873206) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 828747003226963980) (lf 974899) (lf 974899))) (node (node (lf 6375858207) (lf 126453166161960) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 954868679756480540) (lf 106115691405471) (lf 106115691405471)) (node (lf 14966907031) (lf 9150593979034708475980) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 7453232285785140805654) (lf 3227907) (lf 3227907)))) (node (node (node (lf 303109) (lf 3424565) (lf 891800693055733792) (lf 303109)) (node (lf 2751782949) (lf 981890281211904064) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289221) (lf 1035944469373550632) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 101166210834470) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433739) (lf 3162463) (lf 7453376411968333201450) (lf 1433739)) (node (lf 3154468903) (lf 1053965467436007520) (lf 3154468903) (lf 3154468903)) (node (lf 99739700883462732043010058) (lf 918844280247222324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 828752500516749320) (lf 1925227) (lf 1925227))) (node (node (lf 48930482233367) (lf 94560953008139) (lf 48930482233367) (lf 48930482233367)) (node (lf 828762948696850582) (lf 8634031073187070640152) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16040714439) (lf 8634058113476532584506) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 720652912099065868) (lf 958565) (lf 958565))) (node (node (lf 53328528777233) (lf 1035922479140667403) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926223028272) (lf 1026937269984591900) (lf 175926223028272) (lf 175926223028272)) (node (lf 12691792317210304249880) (lf 9150621005030519259220) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3277119) (lf 7674611236765148987428) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1117002667811340360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027736546106405347334) (lf 900814488306352172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789603) (lf 1103512762401538096) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288604689) (lf 3457393) (lf 7453376415266868084784) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 819738698689249304) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8634058124478159274122) (lf 1026940568519524404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 7010555456314998652936) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 32437673631771) (lf 128649974218763) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957909034) (lf 109955994943516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709085556937) (lf 8412670166292385923136) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007723) (lf 7453250294686092181516) (lf 1007723) (lf 1007723))) (node (node (lf 123158188531864) (lf 119855827861556) (lf 123158188531864) (lf 123158188531864)) (node (lf 141300197695665) (lf 900814488306286632) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245066955) (lf 8634112179761805312100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 6272631660065350516762) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 792718202718519322) (lf 155659)) (node (lf 55528894308389) (lf 954863182198259723) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 1035927976698888232) (lf 14161600707) (lf 14161600707)) (node (lf 1576312652513787934) (lf 792710508485935116) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1269899) (lf 3293511) (lf 882806693175001126) (lf 1269899)) (node (lf 24741897609229) (lf 1026937269984591883) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 8486457131592242069548) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 6124949611188743929864) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704687641) (lf 3506557) (lf 1071967774337515594) (lf 5704687641)) (node (lf 1466419) (lf 8633850929201975492632) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 9150485880549023481910) (lf 121510062301325) (lf 121510062301325)) (node (lf 909393) (lf 8191264170624869285896) (lf 909393) (lf 909393))) (node (node (lf 2214830093) (lf 116557292929064) (lf 2214830093) (lf 2214830093)) (node (lf 35738356244527) (lf 1026920777309929500) (lf 35738356244527) (lf 35738356244527)) (node (lf 14698569875) (lf 8634058121173113978952) (lf 14698569875) (lf 14698569875)) (node (lf 17181687998) (lf 8781559983183671934988) (lf 17181687998) (lf 17181687998)))) (node (node (node (lf 1335443) (lf 3309867) (lf 7453232291282698944544) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1026922976333217803) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 981894675969933352) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018385) (lf 134700912541728) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112159649513604) (lf 3490133) (lf 828759099868315690) (lf 112159649513604)) (node (lf 130303739076749) (lf 1035947767908483083) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514207752328) (lf 918836583665713204) (lf 110514207752328) (lf 110514207752328)) (node (lf 843849) (lf 7010456377123196321800) (lf 843849) (lf 843849))) (node (node (lf 100615985504407) (lf 954846692946640920) (lf 100615985504407) (lf 100615985504407)) (node (lf 65425170161703) (lf 9150422813661565763608) (lf 65425170161703) (lf 65425170161703)) (node (lf 7449731147) (lf 9150449853951027707962) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059))) (node (node (lf 14966595743) (lf 94561490010123) (lf 14966595743) (lf 14966595743)) (node (lf 12953575599) (lf 1035933474257109020) (lf 12953575599) (lf 12953575599)) (node (lf 14899789974) (lf 8265123246295321624660) (lf 14899789974) (lf 14899789974)) (node (lf 3318163) (lf 7305703369191469744150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 8781559994178788212768) (lf 11074084997)) (node (lf 26940786647049) (lf 1035933476740448320) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 1035947767908483112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564941984) (lf 134701315194918) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1695879) (lf 3342687) (lf 8191264189316566958122) (lf 1695879)) (node (lf 7449468967) (lf 1035953265466703883) (lf 7449468967) (lf 7449468967)) (node (lf 120410416455883) (lf 1026930672914726964) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992209000575352874) (lf 6272640657369000624136) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5972893705) (lf 100064886702108) (lf 5972893705) (lf 5972893705)) (node (lf 136902151184567) (lf 8412724187497681911832) (lf 136902151184567) (lf 136902151184567)) (node (lf 53331750412365) (lf 8486529196882861523002) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 7010501415318493364236) (lf 2007269) (lf 2007269))) (node (node (lf 87045020344130017658339344) (lf 1116987274916986924) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691421881) (lf 1008926169741606940) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909905995) (lf 9150593986731289870426) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 1071939182068957206) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 8781442902787499622436) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 1008918476045942860) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486189767) (lf 1035922479140732972) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442819) (lf 114361558327376) (lf 15772442819) (lf 15772442819))) (node (node (lf 188435) (lf 3506547) (lf 8781560002974881234992) (lf 188435)) (node (lf 4362477615) (lf 981868287690506264) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 1117015860944044084) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 792708307113869320) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738707987) (lf 136347495137291) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 126450682626076) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159329751240) (lf 8412697187890150195264) (lf 123159329751240) (lf 123159329751240)) (node (lf 2105589) (lf 7231916387398939181068) (lf 2105589) (lf 2105589))) (node (node (lf 2886000675) (lf 123154631229492) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 100059182432296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 999920078253867210) (lf 1103458883646619656) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 738675007189975066) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 936849887898239002) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1008906381418037302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 954865381221548072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 909804098797781004) (lf 15101321435) (lf 15101321435))) (node (node (lf 24740957921293) (lf 3293515) (lf 101166210547750) (lf 24740957921293)) (node (lf 1351104630041640972) (lf 1053958868151468043) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 4899512329) (lf 9150593961442522431532) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526567) (lf 7010393326728413020168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5704687621) (lf 100064886702087) (lf 7453367415764194721854) (lf 5704687621)) (node (lf 3959840803) (lf 900803493190074392) (lf 3959840803) (lf 3959840803)) (node (lf 8707854109071898132676) (lf 8412670160794827784246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522141232) (lf 6272568601973985820684) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 2214846487) (lf 123154362794024) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148527) (lf 864793387331960860) (lf 34638576148527) (lf 34638576148527)) (node (lf 1098999269653364932) (lf 9150611991234194735176) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105569) (lf 7453178242589612261398) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1089541) (lf 3440941) (lf 8781442900588476366880) (lf 1089541)) (node (lf 127005875298467) (lf 1116994971498381370) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 1053952271081603112) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315920) (lf 1103490771363348516) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 139271) (lf 3277145) (lf 7674638261661448142890) (lf 139271)) (node (lf 8707709976289488486540) (lf 1117012563415990362) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 50033081294923) (lf 1026922976333217844) (lf 50033081294923) (lf 50033081294923)) (node (lf 991333) (lf 6272613635771236352008) (lf 991333) (lf 991333))) (node (node (lf 12282159251) (lf 981868290979348504) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 7822320290746845429784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14027448523) (lf 9150485882748046737466) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 6125039685380314759180) (lf 2007251) (lf 2007251))) (node (node (lf 12819095703) (lf 864785690750451723) (lf 12819095703) (lf 12819095703)) (node (lf 12819325111) (lf 1008916274136809500) (lf 12819325111) (lf 12819325111)) (node (lf 53332287332377) (lf 8412724220483030745172) (lf 53332287332377) (lf 53332287332377)) (node (lf 3482023) (lf 8781442895090918227990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 1116998270033264704) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670172896167501956) (lf 1035951066443415592) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 909820591472197674) (lf 1859683) (lf 1859683))) (node (node (lf 927837191354269830) (lf 3514795) (lf 891813893100847152) (lf 927837191354269830)) (node (lf 12819243183) (lf 1053968763756265483) (lf 12819243183) (lf 12819243183)) (node (lf 129207314784459) (lf 1026932871938015284) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 7453232278088559411208) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 101715094462601) (lf 112159514787868) (lf 101715094462601) (lf 101715094462601)) (node (lf 136352328261814) (lf 9150611964845915668504) (lf 136352328261814) (lf 136352328261814)) (node (lf 5436448841) (lf 9150639005135377612858) (lf 5436448841) (lf 5436448841)) (node (lf 7986798647) (lf 828753600296828940) (lf 7986798647) (lf 7986798647))) (node (node (lf 106113677910169) (lf 102258474123275) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389089) (lf 1117015860944044060) (lf 106115691389089) (lf 106115691389089)) (node (lf 12765696389844703002650) (lf 8634112174264247173210) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 828750302701420570) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187370117) (lf 3522881) (lf 7453376408669798318116) (lf 110511187370117)) (node (lf 129205167038635) (lf 1035940073810214988) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 9150422824656682041388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 909831586185822270) (lf 6778560549) (lf 6778560549))) (node (node (lf 5570256915) (lf 3408249) (lf 104465953390654) (lf 5570256915)) (node (lf 4362477613) (lf 1053925882802176024) (lf 4362477613) (lf 4362477613)) (node (lf 1495239061920104460) (lf 1117021358502264884) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449960551) (lf 909828288926007304) (lf 7449960551) (lf 7449960551))) (node (node (lf 85232590957989897410068490) (lf 9060122664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 102258474123292) (lf 102816351084699) (lf 102816351084699)) (node (lf 5704933443) (lf 9150593972437638709312) (lf 5704933443) (lf 5704933443)) (node (lf 2007277) (lf 882806691430170636) (lf 2007277) (lf 2007277))) (node (node (lf 15235063971) (lf 128649974415371) (lf 15235063971) (lf 15235063971)) (node (lf 9445602263833815416992) (lf 112155286732840) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 999919527894007962) (lf 891787500862357512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 7231871359099246788634) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 7453367395972985421850) (lf 1204357)) (node (lf 125355869642914) (lf 1053942377691824182) (lf 125355869642914) (lf 125355869642914)) (node (lf 55530505150531) (lf 1116994970222805032) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321423) (lf 1103469879971020826) (lf 15101321423) (lf 15101321423))) (node (node (lf 42334217674757) (lf 3457357) (lf 7453367402570055188518) (lf 42334217674757)) (node (lf 103915460059301) (lf 1117009263874179083) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286921) (lf 9150638997438796218412) (lf 5973286921) (lf 5973286921)) (node (lf 130857387704486) (lf 6272568599774962565128) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1237015) (lf 83571943637016) (lf 8191264200311683235902) (lf 1237015)) (node (lf 12282388627) (lf 1035911484024455192) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 8486511180285328752694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 6051225687487578062860) (lf 958515) (lf 958515))) (node (node (lf 4228112411) (lf 125351036780555) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 1008908577555300380) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 134155184283844) (lf 8486457149184428113996) (lf 134155184283844) (lf 134155184283844)) (node (lf 17248821441) (lf 8781370837496880168982) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 101165807894560) (lf 4630585349)) (node (lf 1035927981531652230) (lf 954868683179196480) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377215173) (lf 1117004865827602472) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212113) (lf 1103496268921569316) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 385031) (lf 3440987) (lf 101166478983210) (lf 385031)) (node (lf 3288719403) (lf 1026943869671735392) (lf 3288719403) (lf 3288719403)) (node (lf 58829979623499) (lf 900825483422728244) (lf 58829979623499) (lf 58829979623499)) (node (lf 991305) (lf 720650713075810312) (lf 991305) (lf 991305))) (node (node (lf 2214797335) (lf 1116976279532273688) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 9150503878454858579992) (lf 105015777091735) (lf 105015777091735)) (node (lf 13893198023) (lf 8412670162993851039802) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7231844329804901122060) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793629) (lf 981879282806915083) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292319) (lf 1008918473160097820) (lf 12819292319) (lf 12819292319)) (node (lf 66526963769417) (lf 8486529211176512684116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 8781505945485701529622) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3522875) (lf 6494019616045590200356) (lf 581639)) (node (lf 32438613270563) (lf 1026930675263766600) (lf 32438613270563) (lf 32438613270563)) (node (lf 56630151012419) (lf 1117018059967332392) (lf 56630151012419) (lf 56630151012419)) (node (lf 6913024067) (lf 1103492971191943216) (lf 6913024067) (lf 6913024067))) (node (node (lf 5435957261) (lf 3506539) (lf 1071957878195994672) (lf 5435957261)) (node (lf 16040452267) (lf 1117021358502264843) (lf 16040452267) (lf 16040452267)) (node (lf 8043708269824413548682) (lf 1008922871206674484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458690250) (lf 7010528434717234380808) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 101165338640520) (lf 119856096296988) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 3489988636) (lf 1531963) (lf 1531963)) (node (lf 101553310987325458780586000) (lf 7822338327135587500096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181909236) (lf 6494019602851450667020) (lf 17181909236) (lf 17181909236))) (node (node (lf 105563922088088) (lf 112159514787892) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115557171377) (lf 1053968763756265500) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610379350219) (lf 9150612004428334268512) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 7453205266386399789082) (lf 3326223) (lf 3326223)))) (node (node (node (lf 900803497552822404) (lf 3195205) (lf 7305676356389798494246) (lf 900803497552822404)) (node (lf 6862972516324592599178) (lf 1117004866834595916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528773) (lf 7822320301741961707564) (lf 4899528773) (lf 4899528773)) (node (lf 130307497435301) (lf 1103496271203270726) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161240211) (lf 3539321) (lf 936856486981271620) (lf 14161240211)) (node (lf 4362477585) (lf 900803493189976088) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301387) (lf 8633913996089433210934) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943847) (lf 7305766411889671651336) (lf 16040943847) (lf 16040943847))) (node (node (lf 837756402512576650) (lf 100064886702120) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 846779546229620890) (lf 119852807651356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1745107) (lf 9150639008433912496192) (lf 1745107) (lf 1745107)) (node (lf 1941693) (lf 101164465717260) (lf 1941693) (lf 1941693))) (node (node (lf 12013887651) (lf 136347495333899) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 125351036878888) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 909801899774525448) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 8781397861293667696666) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p35973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a952c2c723b122564818894a547024416980d689c7024c27144e78126139a950c4910abd48360cf808724194a7e06a8306a53b0cb48f2520d81ea0cb4906529b84da004c0b85299a46620aa94bc2a524111f7e3ef80c2a52b0a24183414580b20514091529381a20c1a266c6c909994a4691988a68fab1f54061528f845a208c46687f302514a3602c8245007a01b2945c363073547e68fc87bca4370f0c18551e580b2483c4668823045a004c00291e4a41f01643e287f3243508c6907823090cf238c433528981a20c2a943c28906094a161f29283854a0c32940c0f5033a02241b1832d02e249b490887faa3e3006406191f10f4949fe466882e910323cc440527d83e60ada448c86b112149ee1ea830a911f223c061527983e6087293bc7d7018547ce1b180c323e605c293ad255079949ce91a81cea4e3016406c80a300de49be91987cca4db03d409051d380ca474a6d4cdd1097e36a2133c08904cd49ae16b82b2a4d30bc41e648579212215a933d21110214996471882ca4c722a443587d2a4c309a492fc0a324bb20bc46687d0a4b70a941825259811a0a94913525783ba195292ac8f910e12d1e5a3810b021e2f2a5a3cb47022a2bda929c8cd0f5949461528306a49f0b5411c49078eda23dc4848906904b21244748824a3a70b548e9524d84d2479e8f3882a917b242445e524b8eaa0ccc12583c6a4934844415485585fa0f1a3ddc7bb10a923e647d88f88fbb1f7406148ab921222aa8ccc82723320c02911c1ef24464762923c313064d1f8e3f189030f7d49160a98078a48714f406b522f8e9648ba920c063036e0cfc09d523f82b20f5c0ef522f862648ba91ec2692477030c8f88828a4732404413523791e6207a91ac811246723cc3e0522b80ba0924915523180b6048a906c05b241948be19391c306d148b64898854a45700ec036522992061f2a8a6c7330eda4534475522780a602b2912c08900ba07bc90e922384d22074910c9031051483e907881ea43f017490e520b832a062c06180a5111f1f5448087c88f5f023402680ac8f47206c41187a30f5e1ef4447920a8fb31f64061520ba41601c2445c8f3111548760f7822ea43701b40018120a433028c18087cb242f240c42052158126484e29b80d6a42323cc3f7520f91e61f62906c0c30fb21ea63d487ef0251482e0038462a413014c10e520792021faa8f5c05b23d5481609e8078a40701b48eac0c323aa1ef2900c8e30ff947fe1e181cea3c3478440d51fd833a04828fdc2e1068d47e63d187eb024547de480881aa3eb240c3fc48879202221a8f9c7f923e3240c3eb51ef901a07428f6c3c30a42073c06191d51019060e0478182a3d703d48f4c0c30fb2479e3d487ef02451fc63f888e310414796090806d23c71fac8f0c9010f79477e40791dd92061f8a113c091044d46160499184a3b71ebc4114283809a01e2113c2dd0505087e10f8021044d061e0478186a3b307bc116418781f2061a8ebc301018620fc8eac9010fa9474e0f8823880ff018403f48e780ca0b840f8823a8f6f1edc47351d1804600cc10e515f80a2457a482c9050ed9473e047818690a70d34099831d0689165e3a8843b0c06165a3dcc7b910a5470e8e188548ec31d443b051cd83f607f43a0475f8e9a1d7a8e5c133068d47262ae8636908b242442251c58eda18ec8e2890690db1d343ce834f0ec11eee3dd886d0791471e1e4833510da2136489884ca38b2424468484783920f223dac84707921ed443851c39226210a8c4c76d2312211a8e0c3c9237f21bc3d9c7b3120e1db23aec7450eb922ee45d8913100146f607e8740a377230c46b885ca373244c45d51b78f6a214419a51b586f60df41908280a36746bc3a051b191f6211a8d7c02f006219ca8d6c20105be0a028d5c2dd04fd46a616d82808afb15d42be8427003221f448087a0a34f1bac2fe84d70a2d234e31b88f911f6234a8d2c1f503e60dfa8d1c09103e60b74140429f83e60a7c13f51a187520dea8cfc06100f145962069164a33b024c29f840d09cd466e8cd86a70d6e36b28cdcdab0d5a36a224cc4991e26121478347658f361d9224cc49909123c128ccc901107d465e1c2837e90c3240443051958f32464e1c387828003001c00180010a4a120c2308123232322348c7c8e30fe1463606480cf0069462e3b688d9231323ec485518783ea07dc3a051858a82139a8c1c1ab02a6077a8c0c54901ad45fe300851aa2fb1cec2d5517b8f3a1d928bcc1ab02a607828bbc06122eb056403c48c79202231a065c0cb03c545ce63d83851a5d45c63a68760a2df191429d856ea2db0c2c8b5c0d103c545a6030807ca2cf157c443890111494596049853f09bd458e32486470f05190e321863f0f05456e049840722b5458629c80670942101423b51598a7245628afc061094e01f28aec0610a72129423b407b80c2129c03d515b89fa14dc26f5159894a15ba8abc76d078e241c484886ea2ab1d542e1875ca2a71da425f91518baa453e3b688bb229b244c482514b85be0a0a8a4c1f904fd451e3b484bf0d9d451614991438eda20e4474890ca2831bcc89fc6010f0544f63b484bf0bb544ee2b280d6a27303fc0c051378e761a8434e82e3047144d63a287550eb916162c18585006944ce3b58315071a0d9a898c2f7052544be2ab855d1b4d) (ReplayFast.packedGroup 6 0x4052986c1ef05864c24985c0f125714c2690b818920754c1e07383c506014abe03181ab02a64aba976c2691052240c420830125c30f0c0ef52df851a0a2c7a852b98112067c1b192e102e11fbe16190811ff602240cf83630fde40bc073929b1eba0a340c5826b105e23343e887ff25bd4a6e90b9092a4bf18cc85547f98112204c40788e3120620b43fc929aa42f013403192b8a40b485c41447ef8112018c0d58153027600a400f87ef1eba03741468041031a450692f826a8fdf392c8c191790f5e02bc3cf83872281048e09187ef213a438c80d90c31f7a0b0404381ef22ea41040739205249b3e04146818b04d220bc46687d10082028a902d01b01ea067404392f1009a018490281ef058201749265175a2ea3e0497692ffa0e6013c8bb90f2a5db0b0404381ef051a09a441588f3102e090c02192250d4e085a8bac061009a45d487947ef8fde403484490b51f62021c0cf836301ea017416681ef065a4bb23f7c2c30fd64bfc3f790071f563d9c0cf80f5065a03749459065251e40c41e2818b260b4bac0a390cca5d7067c9369267039d4a3e02792eaa51701740f58243251d1fbe161808903de1fbc7cb8f1b033e0d8c06e828d04da20a44178903119a21043e887ff1f724a2c7cd818b25bf028c0018170a5170a3406e92b702b23e8c121830107860d523f7c1ef01120b0c0d1832d26021fbc7978fdf051a0f1413492df10511fbe19681a303de0224161836304da20ac41488f312061fbc431926d251604f41e183c526070d5481d5301865a07bc044805d05864bbc797828d04d220ac479881f23b2090c973d2e7009e3fb2977c32d034607bc044805d05860d8c97752ff858642047fd8fa71eba02240cf836301ea0a3497ec26b105e23343ff92fb831a05c297cc53125c7429c25290a08fd70184026841b25c6401c7d592050fd54bde37985168fd70134161926d0fd6240441f92eb2062039c1e287af0512092c18052eba2ee42ea971d2e325d63e5a97ac04d25e7018490252eb865a068c0f782c325d23f7c97988f325d54bce044882b04d24bc614487aea5d701743f792cea5d30134973c06122ea4052971c1ef01120174161819f06c609b4415882911e6240c3f7881f101e218c97180e725ce0cb48ec82fb25154b9e02680611f7245d47cd52e3809a0184902819f24da3ee495e8f9b078a06240e7526d833e0174196926c8837106c7fd52bf81ea1ea602d91e68837013403092051f4e03d402d819f21020d8c16191e71f81048e20d8123213a438c80d90c31e023ef43d4814922391ea60ce80e303de021c12482c100ba1ea2904c0f5033a47e6071805d23f248aa3d4c7a9244a09a4345882b105223cc48187c10fae01b403a80c3007e117497147a9811a0a24145922720e5048e20d87a92112420476b8ffb1f4e0d8c0cf80f500b20b0c7e0882b11e61fbc0914fc1811209b413581e903da0a24904905a90d303d40cf805906c60b0c09487f310d20e823d4c05d059a1ea41968f971f623a947d58087033e09241b181ef04da20ac41488f312061f0440f87d710c608bc3458fc11f964afc7cd83c507394afe071819f035e4afc1e181df027a48aa95fc2cd07393f0607180c3257e14c47e38fc522c23f0401f8071092a3f223d4c2cd0f523acc8068f9701c609240d19223828247923d4c2cd00ba021c0cf87a906c607bc136882b105223cc48187ef103e218c8ec928b07ea0f0c9118fb124da04f41aa5223833e017497547a9833e0b3497390b48837106c3d492232112420476b8ffb1f4e3d74161808906c6067c07a828d04d620ac47987ef00b2048e09192dd829242a2911c32d25ba3e5a3d4c41b2446106c043819f25d242248408ed71f4e3d74161836300b203d414687a904d54ba60cf808700ba0b3497490b51f620d8c0f792ef81ea4bb613687a98f5220aa974c2cd00ba067c04392e906c607bc136882b11e61fbc40f91d925d7092475280f502514ba6166819f25cf3eac771824901c64b968f284598292433220dd09d21c6406c8618f011f7a3e0402e82c1010e07bc12480e3033a03d401c828d04d248944158829105e1a2c4798903119a1e9c3e087d70fa2006403880c3014e106c22c92e38aa2445c88c91612235488e7fd8eb3201a3cbc803805d059a0924042828d24454b863fe826ca5bf240c431839ea4cb0e141be47fda4ca1ff296ec19f010e0174166832d1f623a947d58f1b0492038c1b181ef00720a34136882b105220bc4798903119a1f043eb87d100e2030c05384790a421544274856b1f8d21a64668868a5b30b3402e819f25164b648ec52db8ee61e041f752d9903e23cc43243f5a1b2092477b43ed87ea1dd41f652d7a1264b561968fb8913321ac44c52d3809e467a968c9010fed494e4798817103e085c353822e904700649298822a59f03bc09f8120a59b00c422a52cb85aa0c1a964c1ab01ad4b1e0198454a58b07c411152c388e216b23edc0c30fb6238c465860ca47748ec136514b8122452a03dc05100f501f6030804f00f94b062a286a4a3af0a4406e91d6a57f03ac29380c2a57b01348bb52bb8fb6030a95cc15700f14ade0279176a503017494052b58a72035a959c53b01ad4ac644780a6a55f04ec00f92448fcf238c3f352ad878a073a955c8870f794aa61448300a54f13a42b542318462)) (q (ReplayFast.packedGroup 6 0x21da42fc87910bd212e43c884a907b21e441e480b90f2202a46ac8d711a9230e46b88c2915f235c45748a191ae2282404c8d71011100e4748402919f23a446e489f91d2227a3d8c9130f61233648988da90d721ac46748b990d622e2454c86b1151221643588849033233440c48cb91c6232a45bc8e3116d204e47188128f4b240c3d2487f920621fa3b6c9110ed923c6487876c91df24343b648ed92161db2399c8f10e6523ae477873290f723b439947b191d61cca201c87b080500663d880188f5b1eb400c47ab8f5600623d3c7a700311e963d280188f431e8400c436181c201641b0521d86c6067c164839aa40b01640ca80e30296092401d818906c147f602e92a4a3b303d402d91fca35b065499751ab809a467a8d4c065249d46663a59246a2f701849225149835a48fa8a0c091235944e604891a8908302448d547658e9a1d9214fc091053d20be3a6917a89bf024c26f40b1811a02c2341c74f0d0508e6032823889c3024c27044e581261392120c065048108f6032823c8477019411d423f80ca08fa143c091050d09fe048827e85030244140482981224522142c091050916663a8859888ef019c23b413b80c604ea040c061010102be04680ae815b023405640b3811a02ca340c74f0d011a263a786888d0b1d3c34246878e9e1a1a2cfc7510b3d166e3a8859a8b3b1d442ce47638e9a1d8a413c08f22710606047818082ff023c0bf4185811e061240dc7970f051fbe17292428247018429080d705ca42b4294853325c5030e09180c3213a438c80d90c30582021c0f787ef2082039c92690e30fde410480d90c31cf639dc03c87cb1e011fde8cc82688f970924073819503de021c160805d01e2052c0c4803b24561ef448087a10fee206c00c87cb265d01e603c881f82ae43ca03cc04d00c601e23f7d0c303de406c04390e305821fbc7c080dd051a01040c692608fdf1fbc0aa90f28fdf06ac73c93208faf053c88e47cb82e648748ec865f0af60d943ab914c8f83018c02692448187048c3f788270186403484490b51ee2021c0cf82cd06c607bc136882f119a1ffc97d90d902064cd21cac15103a1040e03181ab02aa04ea061c2c30186040c7fd8eb31e5e401c7ef8249010a0a340f78269240a4c1a081c19f020601749948ee31ece40c4071824900720f140c5933106c349cc0364103810e0b0c8408ed7205e3d741b180e3031600e414691408187030c8038f67265a420477181ab00c604ec017801f020607ac83292a9031a420477180e3010e00ec91587bf12061f2c051832f85120872081d2a9031a0924071805d033e021c01d80f1058648ac3de89010f421fdc40d801902e205cc2bd8361065d030e0d582c300c602240618ffb1d663cbc01d805d03de038c124828d04d220ac414882f11e6240c46687c1103e21043e8932323b20c04051813d02060e5409d80312615030e04481ab0586018c0cf836325fa07bc136882b11e6030c09d813d02aa4c92061c2c301120d8c0f7826d1052240c3eb882b11e6207c3e087a700ba067c01880ed25724cdc071824901864874290868b031a00ec00c807108be11e423b8f86a66f063474d52fd81123d7414680f125f9209e0918827201a422485a8087033e0d8c16681ef04da20bc46687ff21b24cac99ad033265f021c078818902e14cae03181ab02aa04ec00f80fb07022d1a413c7ef0246209c80390811dc6067c9959031078a4cba999c66f00694cc60a890cca65f038c0a5818924e648aa995d32b265b055485d532b83563954990c0630276007c65d52a9829e4332913c849107323a441c432f80ba395c7298019045a08bc32f832f2299209e3f7812325524c849948eb31fbe038c0f78089058602340a5922b0f7a2404413826905120a2c9138feca653018c161808903de0d8c136882912061f5c41588f3103e1f043d3819f00ba03c495c81891d76038c124803b0186487400c80710a421a2c1fc845b08f211dc821532185863fec817819f06c60f149909327920620a47e0532190c60e72954c08905861fbc09192a903de4c8409e8155264a23cc415826d06c64052992c7c11dee4c8e071922aa64306ac031813b003e03ec1c08b470356389c65d531f8a22458a986c71520454c2e0f7805d011220ac41488f312061e9c3e0881f0fae0064038921d0186116c23c868b0a4211dc8104cbb811a02bc05681df227e1bcc1c382b2968f02341b180af015a07840ef86f30f3e18041c387830ea21cd43728b4719754aa63f781231dae3fec95492e182aa424a954c1ab00c604ec95481ab25c14aa600f8e4b2552093c98552a9803e038c72592a903da4c2e82d913f811a02bc05681e103be1bcc156879f227d4aa600f836301120b0c046826d1052240c056884125511fbe09187ef201a422485a8087033e0d8c16681ef04da20bc46687ff261a3dc497d931d2066062c985531d80c606ac0a9813aa5f7021c07692faa61b485c86c47ef82461fbc98692af263242ec98dc15704963d9c8189007031643340a68ae2a633485c85d53158a4e14c486584a5218d494e02e925310554c36161808903de4abc98693151e5e3f7c14682691052240c420824b260d4c5e1468f7aa62b0b0c0f7930b262706240c68f42a62302241b1826d105e23343e892b90006028a983c2c3260d4c36986930fa42e) (q (ReplayFast.packedGroup 6 0x6540c4803b06c1489628680b09c9b07b401e8269253201b2724c05901ce06547268e49057e02240c4814b01e200ec03687bd0f7e1f0c96887d523ba204c0b9811b03a215d4907c60922a14836434902f018648347ae818b2126483c4a28122921b0a3415f8089121a00143fb52238dda0ada90ec04303da4866051925d04d1483e7ae828d205e039c15f80c30082243457183c3027e3e9c19f8354a41b40bc04691ab2126048e09e80e7032a0afc04481571f4e016c07a920d20b601f409191e8a41b0afc14581ed0f5209a2091c123037642ac29392f89667022414581ed0fed21a615f80c310d23d7414680dd16663b5c01c909322ea04f40aa8fa7033a03d4905c18d01461f34902d21124612cce0c6804101461f2491c826903da416c95b9092961f095476b440b881610243a042af80a60abc05886eb161e0bdc59951e7a3c64762434c3f51dae095484983f51dae038c061917502aa21a47d3517587ae438e0d681de9cab490407d837f07820b9465dc7970c361e2a434c03b01e206740a0883f80da15363de841ba40e48c21fad2bd212504a640b882a8187030c194841b0252438c80690b505920d8c0cf81ef04da20b443383a0860306348eb41298252106c18083f52186153485d481d91e2235431b454d9ece40c41e290070316067c2a68ee3049200e499883608a9b3d9c81890070a9a1fae98d8faa8a9b062c06e83c526090fd620d80c3065207bc160812907ea20ac91b824b04590fd613483f5051a3cba180c41b0fd60c04121824920ca42ec95b8ee28603030c20d87eb200e04a47b3886921860ca41808ee3007203740cf80870582017441f881d23b648a43e287dd00e2148423c818d014a13a42a6856b2195243e45088f0907f067c1608329045a004c0f5818d007203747298e57107e1ef43df92d123ba05c447691b123324aa408c483fa55201b2180c301251e4192180c0dd058207ac148822d23ee20fc18083c3230521a6861819f06520d247d580f510d23b8c124832901ba0b040cf80f510d24b94771486985824adc94590648fd7106c160812901860ca40f787eb10d23cbc1468269105648dc116824304923fb480a92b71d6521a60f782c107ea20ac416923710ce08b4121824910d23c04839804f22f521a612481ef243a0f0c17882fb23063a6c99b890e8fd7106c0f782c10252030c19483490fd6406c7978f97051a4c041348eb310560924410d23723f91fae0f782c107ea20ac9089237045a09243f591751e011fae1248243033e1fac4348ea48fd74adc9778fa287eb09b41348363051a3e02094c41b01860ca43f5812921c6403485a8eeb05920d8c0f7826d105648dc126822c82531fac20d80c30252401c8618ee307ea40c41e2920487eb038c12482c107ea4cb4160824901c60fd40d58e55065220840f5906500a644fa431c56f263e15aa410c1ab04920b0411691db0f8a4aa407182491caa01b401b8cba87eb430c0cf832924463eaa094c41b0fd6030c09483f51e0239dc73d901b0f9641021fac1ef05820ca41fa82491d763acc1e28363243a09b4910886287eb07bc160832923fa2074410922110ce09b41b18fdf078a06641cf4129865204a4780824923fa476c3e287d7264504a619481290356479c12182491d960fd46fe805302aa32ea8f3c1ef058247f440e91db24421f1413683631d664c8c489c14f204904a60f782c1122609247598ea506c6067c07a826d10564844094491383de0b048fe881d23b6488413683631d663e5c07181a30282483a3f5c41b12261fac8719033201a42d4164836303de09b4416920123591fae489841b0fd64c6498781ef2356055c81d90f30312475e07889008fd7106c06183290fd63ef4861901b049647f4410918f25ea4762489c04d018645dc8bd834888373fec84e908121120d8c164819f08364bf2434c0f50251106e7fd909d033e420416483632112030c194841b1dae21a481783c507364c9c43148699ff621a47d392e11ff621a47d381ab033e0d8c16481df1f820f0c41688670735106e84e90892536106a488c1a523cd1fde15f87f6921f0b24988490d810a4862485c08523ad242604292b084630174118490381b6482a2bec57b0af91e8e02f87a292030b2495c48fb81ca4a82266c08b099923ce166920c91d3021493848e3832e4b3a46ec067256905160cb814491b70b1c91248d98ed648ba038c05900e101b602c806c80e70164039406f80b201ba03ac05900e91b3e3b386ce8da31d9c36846cd8ece1b32365c7670d9517763b485dc8bb31da42ec45d58ed2175233cc7470cf105c60438170845b017411640a7810a029a134c08904d105ce043817282ef021c0bb446580be1192231c05f08c5028e04280a28993022c264446180be1182233c05f08cd05d6043817484670174119422f80ba08ba094c05b0251049602d8124824f016c093412180b60482263c08b098d132e04584ca814b021405240a9810a02a246bc55909e50c9e3a5832684db022413643678ed60d9a2edc7690bb5175e3b485d686db1dac1b6436b8ed60daa1b4c76b06d116563a4859484d70224135485191f6214245ac8fb11b12276484889c906b242441a48039212200a3d3c8f30f4d224e47988b4902f23cc40b47e591e61f923eac9010fa91e8648087a090f32404449487790f2) (ReplayFast.packedGroup 6 0x38e486247a9809a0afc8d281ef1f9a4af47ef919f027a055c9788f9701de09a40cb87a8a45f164c0248b08a34b002c7fd512980c2023406191292112403485a90e900ba0b1c04390ed235604f40ac903321d6065407491a4a1db149c91781bb21d948be290852901ae0b94877512980c2023406191292102401c865805d0582021c075912b235604f40ac9031219a06548d2c1890c6a44b63ea91eea257149c89581bb219d44ae290852901ae0b948685129a61a3f36034800b04960aba715c195105620b491092112402204c71592769c930ab406191ab011a06f40ae81b71c913b2e2c9811a9c5b469410e42af8186002c15682af027a039c0f7805d057e0224716818901e248fc76580531e1a39aa7e5c1d110221f9491b87a7243e197c37e4f0d832a20ac416922124224804409927702e607443048f0f0f123c4429992311e06169c7524e2d827a02340f782bf009a055c7168e6a9c7301242c9811b08361f82716c0e7032a017415f8089105620b49109211246e48044099277243e14840c480f103a205cc3048e2d037648c47e54e2d80c2035c17292310d1e3f32715c195031203c40e881730c1238ac0dd91290c6a44aa715c52101ae0b9471585290c6a44b2715d2311f8d1fde194922e855f0abc8d5814d1e190abe0f782bf055e09a414587f696130fec08d87e70f551fde14491ab24990abe073819500ba0afc044882d2442480440992772356062407881d102e6073c91f860907863b2c78782af0f121b8c58442ad8016092c091c00b03de0224061838b0246038c71c82ad1c5638b47a1828d23821fda904c14f1f15232e03680391ef51f160f791f7247208b4136832906be0f0217cc8cb0c1d0ab671c812300161f1409e82ad027a055417c828d24123c6a3e2c0c3035a38e4091800b03de44fc945832923fa476c3e293231ef6050419f8f1aa517002c0f78123018606b489f8e3925163dea89fc0e3057e022414692ec855b07bc15f8f7b051a0ab271cce39024644fc825c14f20951ff60b887fd04d944fe71c8123161a40ac029913f001538e6091800b018638e494792a1829e442a94dd18704494a668f091fca51f04f48ba4fc98282053c7e452718a8e38f620284769c7338f471c46fd82321bf408d4e3d9c7a4986029913f83de0afc99187bd247239ae94d82689c7b2c348388b0d02aa48247d14e39835a45d471c80531cd644fa71cd17520e22c3607182bf051639323d8c1ef00ba0afc04482f9051638e471e80f1264600ec3de87bf23ee48e43d091dd045a487c136865f0232046c3ab83650dfb46642bb87b110850be60f782bf055b09a441592332645048e00581ef057e02240618123027a0ab417c8f43051a037413487f710560f0c91b822d06524c0a17cc13d05f2037474d8f7b03de0afc1eb92b725be09a4415923716190be609e81ef057e022437e8e9b051a0be237ec13d0716452496981ef0dfa39a473691c0855b048c15692f51d752086410882aa49f0f04172878a9cab1a4489142ad8186048c00592f5247e3b2c77b82ad035a04f41eb81e5249e3a9419f8e54a49f050c7864b0d845a0bfe194835485f309a43fb882b078648dc116832906aa3bda091c0c30246037417c8f431d360bfc95b8f7a85ff037415892df1ef60f5c0ac82ff16190be609180eb0172002c9388ebb20924984815924f05f2236a927c691249d49860f782bf051609a4415903b242246ac0ab92611f3549c600580c324e24a64029928f25370a24056528f8186002c938929901d63c2c05c81ef057e09a441592111dee37f40d683d701e24a3c15682af22c6079294cc1ef057e3b2c1458269105648dc1168329057e3b2c14582691056484405c80f11dee4a2c947c15524623a92945c3d706a949c617c9271001549ce28880b0a4e307bc15f82691056484405c91ab02a60564587d2611f71048e00581ef057e030c0918b0f1e860a34134927f0fa22cce7a1931305692c3e0f782bf161e3a6c146826924fe1f44599526181ea48c2599ce9b266e0ad2587cb33256e49840a98f7b051a07bc15f8b0ea4c34adc0d681ef0112077c1e193170fed49762a380d6966707bc37e83c32292460c0f786fd057e0bdc587c2691056484458746fd81122ccc3fb828d1ea10ad602080a285630ad43bf82b08247002c06181230dfa3aea929c43d0d011bf68d586fd0f5d491610e81f70dc91bf61c58e2b1c5a491481581ef00c2023402e82bf01120a2446d8269244249fc37e805d0112064c0dd9277209a149c2989049249f410c252807c8dfb1bf43ee819d1f36055c81d46fd8a421bf406b82e5209d49168e08b32a47f07bc15f828b248a09a2091c00b018648fc0918ef6855b014c15680ac8247048c144828b249b3b2c923c0530159048e1eb80f103de0afc134882b2422438c0aa81231d4949160f782bf008e494a91fc0c3257a48fa8c5d18b0cf148fe0d6808d1c930184724510fa3fa1fc48ec4e498e2a1c4488487ef221d2c3e7dc886981e2048e0ce92308017030c434902f1c922c3c849800b029a42a2005c123001548be1e183c080170afc0738f5d051a062c90e819501124bf4078804101461f343e487cf0fca4b4491c8813023604640b9826903a215d48cc800b10861f54906d1b90c121752091c08d024646aa724c869205e48347248ed6a457)))) (q (q (ReplayFast.packedGroup 6 0xcbc2a648639dae496482d803d05920d8c7e0882b246601b403980e5214e424c197c4791c960f94185830d01aa0aa4431400b9ff6000400590931eba4204197909d1cdb0f5457a432f831a03c41648363033e0c040b881e903da1ffc82d927f009e0cbc1354af585ae0c2a005c0011ff642041fa902f2126002c57a909c99ff1b8c67f42a7874e035a0fbc2a70dca07dc33182229cd70b5c0dd92b29c930b5c9284e2b83760ab2094c1ed04d204a410b4e138afe165a3fbc1cf0fee4762584c6350abd2bde1fd846095eb0f5416b830505120184043808d0506013492d815722d2416c7d381ed008e03c402d8af5017603a413490a71056129425387a721420fec84f4af59f4e016c0c480f121520b5c0ca8061010e3f3485581bb25660ab485682cb1c5609a2005c3630592065402680f103121ff40f481ed20b60a9410e40018002002c86c47ef836e018c3f74ae783a2029443dd229101d002e000800b21751f7601c818b06c10cc600b84608583100c43d42ad85ca4602091c6630dc9030e3f287cc8017000480a8123027a002c0f782c101860a34134927f01ba022402e8001055a06540c583310fba1bf401b80451dee43f403d91090a4a440c3e5c4a300fd048e0009015001607bc16080c3051a09a493f87d1105a204c06e808900ba0004156819503160cc40e887dd0dfa02a4022862d0a4213a42a790fd1dee442425385688187000480a80011ef60ab4005800101863bdc7348e6d0f95030e72480018186048c0009089201a42d47b88e1320662b9c775814b16112b9e7b89089058e4034819818b01b639840208ae7029a43aa573d089058e06540f780f10ffa0d94836804f0716439c9038e6b1e1a48c47d8815715ee01fc573822b15ea11c437f86a29e1b0ca419f81211f6139ae571815724623ec2730c28f2439384e85a900d1ee245247758b09029e43aa584ce611cba093417f46fd8072036490c42ff831a03c401c80d903de021c163805d00da1ef43df91f724721e848ee91fd243e09a413687570cbe0a3c1b286fc8003048c061800b058239ac00090071e5e07bc073818f008243a2000c00105fe3d9c0a580390316394c72b824901ce0e2c03687bd0f7e4b448ee876d10be03c48d68119121b0c4c1b342ff858207bc17f803906610bfe7098e170f95000600082ff0fd7053486642ff80023b8c0de87eb04960bfa2a8c4f101490bfe0008f6703163b8c07382c100ba43344a282ff20ca01f4157c0f5032a021c71c90cb0c6a0abc89642ff840a0a441588b5c8003000409e85510316092c073828d03de0b04134882b246e24348fe83c305fd15460a68f8a8003092c000432b8c061662000c001065615440208e9a8aa306f498980411e36055c571432b800207bc0de82c106623a6c78d815726262b8a000c1ef05820174195855100020104024915f1f09154607a808701ce3a6c146818b1e1a09a2000c195010e039c0de82c100ba4c4c02080491f123e147c58635000207447c3880d09461f542a88b66865703d40f78087037a0b0402e83311d364c4c195923f1ea201f48af84a51f0a3e2c7c3859316110cc6073818b21d10cae8878331065603d40f78195010e039c0de82c100ba4c4c3fe876b21d2384c7c4923f1f1618d47e550e9851a4862735c00b0582048c0618e6b200e3cbc7ef81ef051a03740d68269105648cc8a48eb3049200e4036813d227d39ae005812301860ab47b3903122923b8c95491491dc609241eb80dd21d239ac7d550e9807220fe03687bd0f53481c434400b9ff6002c840412381861ea40919089201a42d477590ed2066052c89590e9049a20fa20dc41b21cf1f844068119039e4396193884510de0f1a41fc14b01c2065404382c703de0174046838b21ca01b43de87bf25a247dc91c87d523ba47f490f826d0a420c543ab883f1f620cd403181b7109e035c45e82e501e2062408d90ef0f4205cc2bb85350ba920fe07a883ea1cb0b1c0f7805d006e00fc872850d01620a2413488db10564884345923324ee458403a845d21cd44ae070819500760624895806f0f86204c875928b8c6a0742933d187044543b680690b522523ec40a0803b049a43b2930d18f0f5543b6043819d21da03d4930854d8a9a01ca930d26700aa4982933c0af0a1a4986875849521c947e629c8568a1db0b1c02e808d21d203948fc806f0f7a1f54876852500ce439a8fcd0e92257126c87541238f52030c091908122563b8a8d2c54d251944ae0719007010e0b0402e838b01e200ec8959031032a06240a593230f7a1efc3e192d10faa477440991ad02e6046408d81d106260d9c2ba860910ba230c2ea512ba00e03c48948fab033a05048fc512987ae39ae0d687b182aa077a157d12b0a4a019c8634123a34a092c8d287a9024639ac09191a5055e052c93087b08247048c894524d862a0da4922d22d12092c36202844e828b03d40a24123827a46943d481231d662c349308fec9cd73acc0f782bf02964c8c58687bd1fda48e40298e6aa2eb1bac92247b183121ec2894c0c3024645d47ef47a9809a44a43d49089201a42d402e81ef010e4af481991ab027a43ac0c480f122be45a487284a50092164c58490e68f5344a402680c30f52401c8a49031032a467c09e8157219a3eac0c480f11c7245a27e6c63103a2499c9184e39894e) (ReplayFast.packedGroup 6 0x3bac7ef47fd87aa405215acea51dee0cfc1af80f10ff901e603c82b4903f3a9477b8403836e0f5419f835f04da20b490091ad0f623aea15ace6d1ded075e0eb830480f30b5c03c8eeb056a06dc3fb8403103e065481d481f858e398403081ef01120174838804f2076207c40681cf07860c1414481f704d225a491080d70a4249da40fd2391221100e20187f782ae490400f919e856b3bac16381ef08360ad420187f703763ee407a903b22163f3488647f9a40e47ba3fbceeb03de0b1c20d82b50806398403087f91f72007401582d7058e07bc07a87fd06be41c481d821d051209a4415882d2422204c3fb47f988360b5c16381ef0112017406b85210faa49dc406922104da09a41af82890ff20c148ff8f9a8c13198c3404403831640ea15ac09505ae0f541829313051209a493f87d1056901e616381ef0806182403c8f43032a4c4c07887fd06be3dec19fc1b705ae0f5419f83c080f306dc16b82c703de017490b903b032a01e2304c2c703de017420d881f1e363dec07a82d707aa0c141448269105648448ec832926261ff4304835f1e1a3e3240fc41b1cda207c7dc808d00c20b5c16381ef00ba03d43fe835f0ff206ec886860912234a5413447f9858e022402e80d70a421f6490891d906521fe481d481f9cda106c16381ef1e160a24134882b24222c3a3fcc0d723da0f02304c0f51221106e0ca819d1f35100e20187c11ef6054c8bb801f248108ce0d683d905ae0b1c0f7819d01ea1ff41af83c1065208cc8ec4403835a0b5c8a48fb9058e07bc02e819d00f23dea119c7ed060a48840ebc28904d101e60308089011a1ebc06b82890a4248f2009c003058e0004009901b1d6601e47ef81d71e5e08cc7cb818f1cc23fb49698157202908ce0eb8f2f00f23f7c0cc8e291c4a0b1c0f7808900ba0cb4020818f11c603bc3f687f3231e1eac91491dd23b64aec052811b046610742bb865f08be100c47741d780f205d67ef82c703de1ebc1448269105648440ba930f1f2d05d602e832d11c501e69748f2f00f23e5c8c180f787ca405203cc32d03460b1c0f780ef02421fb49108269051e4b9a009c003058e07bc044805d0002004c0eb8d4b0c1201e46fd8dff1e023aec1b189010ff209b407b81d1105a48849009277120a48340ba4079858e3984174807920e64b4c40f82c71cc2352c0f78fbd01ea1ff41b28fbd01ea41046a580410835182604a931283af07bc0c681d706023c022a9c2d90609075e1638e6125fe01e60f783008027000c16381ef0112017400085530026352c03c8f011d363aec1b19281011a1fe41368ea503a220b49108063240249dc0ba85210c123c3c0dc85a701ae3c0c16c85331e2101e600181ef03ae000c60e8079183a3ef416381ef1a964afc97882688027154c00181ef00263e3e8eb8f0083af475c7c0401383ae004c0014d51a1e630760f791d68aa700040018553183a23cc989830b03de0b1c3d7828904d220b44338d4b078635447c4c189208135461638363073930762a98003058e07bc044805d03ae3c0474d8363033e0234136882b2442484493b926d0a423a94496c0632591075e00182c703de022402e800100c2075c7c08363033e09b44159221242249dc93685211e3606ac0a9918301ae24b41f1837c83af0b1c0f7808900ba1ebc026828904d220ac910921103ae460c8bb90f324da3ee20ebc04d011a01848d5917b03ae035c29092771063067c0ce8fbc8aa7000c000801311e60b1c0f7805d0aa64c4c6a582d9011249643d78cff05120aa4155915904d20df4371915f24421a2493b883106c6448429991189063307435d8d508aa70b6416381ef00ba154c7d88f888aa7352c16c82c703de022402e87af05120aa4155826906fa1b8c91092771f1e20c42a94d4b833e065482045538a5244841b185531a953e3e0c490489ee348449364f0b8f5e23ce0c48eba8027000416c80d1058e07bc044805d1f82078c009864511e63c047888f0f06c6067c29a923a91e7000416c80d103c619148c18cff1f023e3c7c68f1b0a6a23ca67fc04d22d2159c057401381a2077c0f1800105b202240098fb110623c047b88f10906318b416c87af009a0a241559169015e09a423c84e90c0220c428b88a90946157c29485252249004e000911b1e163e2400983632306056415482ab06924b5c1be8cfe9f830c0c1f28f7b0f5e3bda7d8c0891f023e3c7b8c363033e14a491d40139e161ebc7c4400380023dc4001400b85961f62001c00b1dae420484e82c900063d7406c8fb11cc2416c01c8ffb00261ef403787c9014a028c14480130fc203c4180811b03d2108410e8057213d3ec67fd8003031a3d727c5c7990f193dc616b927b21253d4684e8eeb85ae0cbe1ec830a800700040058ed700064964129905a828b45b418686490c8e0aa4155878280070004046800b1dae3fec840832f205e03840c48003213a0b5c0a2803d24b2416a0a2c0e1032a0164043806d0f7a1f0c91992071026074477581451f4d3c360dd83c09dd7018c0db80d70a421f6416590ad0fde0ab492f90a69c97016490787d48a9b180c3c1400380261ef40368003000a2402009c36305924b4491c854d002609b2431c3d905ae496a2a6c363033e05c2197d09300023fec840800b10c6427476b925920b600f48948fa7033a03d441f80e5214e)) (q (ReplayFast.packedGroup 6 0xc0f780130176000403c8f8f03260cbc1b0c0f112023e0406d9040865f07bc05a805d009a45a460e9041223a03c4074911b22be129488b922f2231064e0018001002602ec03c8d51000607bc0008013017601e47c7815902e30f9494481de80f307bc0b893131f120d8c136882b242249b403c930911e505c60c6819302e23dec3e08ef682e307bc0b8832e832707bc160832f257a3e040c98f1a865f07bc7808ea503270d8c936924904d905c67bd87af051209a441590f31ee23ee203cc1891f35004e0018001002601e40b8819321750b3e16b83d906090abe2ba85d48327093401d806d0f7a4b4480381931f5644a419f903106be46b20c9c03b107d05c600990bb0026000c03c8001049a401c86181931ece00e403687bf24520634051806d0f7e47743de92d1059a067c94e8fab05d203c4157811902e20e34167845c8327430c0c99006859f07ac94691e10459064e166819f253a3eac0c980f1007601b43de92d123ee05c4157838d045a07a40f5929720c90abe3d8922b2061064e1608189206101e6009900700060004771807921760b5c1ea87f703260c147d58f670512067407a80412415064e775903103121fdc7d580f5033a018402e808d009a45a486682af1f9a0b3c8678e2b21a101e600080131dc6000c86181932176401c0cf82e900f23d9c0788041031a0d8420d922923ba47d419780a3023205c422ed199244e0a4a20dc19f059a0184043805d0fda49dc93685211f56055c8cf8081003a4c5406b81b9219d0d8680380791ece0634078819f059a021c02e82d921a2091c832807d25a6055c7d590cd24da38e48c790cb0a524aea197c04124524774051820b0231064e00990c300023b8c0018193217507de969804f02a60d240fb8c108327401c03c8f67031a064c18582d916e21b8c376830c8327401c03c8f67031a0f0c1f2903115c64bac0ab8faa80f303c40cf804d242e45dc8b48fab206249b48668189240e38e4406928b2195004e0018001002601e416b87fd05ae11740ca8193065e40ea0c9c45d032a06740c9824506c20b5c16381ef07aa106c7a1931308bd106e1ea845d032a06740c9824506c20b5c1828289058207bc1638f1b031a1bf21b0c51120e2218c81d419388ba06840ca82c706c2064c20d8f43209a00e403687bd23ee487c3c4904f0d26169c821419386c21f7422e819305ae0b1c1ec88ca86c31f7422e8afd06c202340d081950182064c16b82c7083641340318e27055a39ac2a2904f2092410c34984870f46487a57ec19503260b5c163928d0f7a1f141ec903a8fbb11740c982d7058e0f543e287bd007601b2288c3d505ae496c7d1912920551176126845c88bf4a1c37e445d88be2bf40f782c708ba1444136838b0ed60ba47bd903b0fba39a48ab4afd88be144416b82c707b206b4465c7c50f7a232a288c1ef058e117457e445f85ae3bac288824508bd14d692c90708a230b1c28887bd03de48e4136876b1bfe40ec73485349c4f018c0db80d69bff14443de82c703de48e457ec26905120b5c1ea83048a230b5c946845f86160f54928907086c3218c83840798026000c16381ef000201e480d851106c2064c0cc81a703463f7c8138f9715fa1ef491c82690512405422f83e5060a37ee16c878c95fb3cbc01c806f202a0f940aa8afd0c8a07921b0c01300f20004001851106c2406a57ed023093640921b0c24d1e5e00e416381ef08ba4a74036826d1f2e1ef48fb91fd071a40543d88fdf031e0d823d8c3e502aa2bf2288d01b0a2206647ef87b1048a3fb494290148f6337ec3de928d0f6137ee16381ef23ee48e48fe839904d9144680d8511106309143d8d2591fd9144680a82c7253a3e5c71382c70112017492c8fed1c9a4a3414487bd01661f5422f87b120461444287830d07be1e0a3d8c5250a4e40842d390268f431e5c30d878e8e6749bc05240798026000c1268078858306ac160465f86023c6a22fc3e706190d960dc813a85830f943d840798026000c0008079023e0b040cf8e7b1cee0b1c0f7808900ba03c401d806d0f7a1efc8fb92390f4247748fe921f04da197c3ab836502ce046c2bb87330f720cd2160c00300260b1c0f7808900ba117c22e826d0ed60d8c1b28e771f0200e403687bd0f7e47dc3ea922923ba47f490f875725a20b0222ec2c7011201744159221246648dc93b806d00ea487c290803f007211e422e868b1f0a38f47c3445f8002000c00980791062117c8208e7b1cee14d2587c6eb0dc914d616381ef01120174078803b031201b43de87c325a21e84409817303a215ec725445f811a018c16381ef011201740d580f1007601b43de91f70faa1e8490f852108be035c88c82d92242169c29a911e90630b1c0f7808900ba0d8c136882b24424964919923724ee4a340368075243e148401f847908ba1a2c83a8e3d20ed107641890f2858303c40c687a102e6029408d865f08be15ec20e82c0906307bc17fc3011ef501e616381ef00f23ef41b1826d105648cc946806d1f4600e45874079858e20c48f2832d01ea46948398e7b1cee01e494182ff1f0101e61e182c703de01e47de836325b209b496a882b07ca48cc7cd928d0fba3e8c587d2591e3501e61e182c723ca0cb487983e524564102009c0030002004c03c8b0e9a971c143c54b0f85ae1ff63fe830a9223) (q (ReplayFast.packedGroup 6 0x17f453a47a3810e022c42e885f11861db43a4871d152a176c2fd8aae8dfb0e0c349ca3113ea194e189836c8a231444329865f14ea1bac3778ad70c9a2b3a32fc08b010a117a329c08b0112227c3298acf0dd22b5c3b386d10e3623ba329c8a3107a0214044864d15ae1bb429ac535138d1936045808908351446045808511be233c45085110dd61bbc56b8acf0ece1d1c4774535852e08344d24521920e1d72288ca7508bf156427b445d810e021422c445b810e02144b284598392064220ec85911f21d7220dc65b0da110462ba85da881f227c4034403811614bc3ea43f5803e08721f5c5fd0be90f8e02a80ae873748a4444436184aa0c061ff848d08c64aac03842c1831e028a15ac74f04450a0e33486de845f4aac037422d809a02ba0fbc2d90a7a1c320f5c5870bdd07960d880f902fd05c62f48826828b194c3b9864c8253028c43d81d0824720bc3b281e281ef161c2fc86130bdd01ae3748122800705fc0c180ff0bdd0006000800300d6420407b8ee302524cc48184129a17604a41608faa825303dc22c8ee281ef03dc3f5903081ef04f40308129219603dc06f82831ecd04a609e900725a6419403d90c5009604a40f5808700ba3bac04090c301e2129416690c70d220fec411822e81ef04f480390cb21760184043805d257a45dc7b38eeb003a00dc028818d0102430c86282cd033e13c405287c90faa148498a8529219e434403cc1af056901ae001807901ee051403580e101b205c4825419383560f640f24171a542244c7e49209058e44a40c987d6828b03dc001813d02e205147598fdf00c2036c1418f2e828b05c407b80790006000416381ef045a07dc09e806105064c4c736836081ef03dc0a2830100050cbe33893328603052c82542b585b2035a07bc145000604f400082b501ee077c0d58f970292409215ac001028a01e415a800285ff19cc3a042b59dd60cbc18081ab027a43cc0ef81ef056a0bfa197c3e5027a077c0d58fc8860305047dc42b583de0b1c1b1826d105a219c0cf83c307c60e6c1be832925aa06ac09d801f168d0aae06881de828b01e416381ef000600040b881451d6608b675d819511e604fc15a8f8e83ef40ec0a6910a828b00040018079058e051409e92d31fbe3fb409f8f97202a485c797818f1cc1051609e92d3058e07bc0a292f5262607da0a2c13d25a60184141919f262600dc8eb814505ae0f543fb8305051209a493f87d11666028c09f8f1a83ef3dec730907083af186c32541718002000c0b88ef70002000c0b890150002000c03c8171027a4bd420e83d921c505c609e8170828b3e04730907280f3000c03c8ed7028a40bc0a890a882eb10442078740828b424c000800300f23b5c16092dd1f4d048604482c923e501e6001813d25a6416c0f68ffb01e201e4817813f0312424c7d389010fee427203cc001000604f4969905b1ff607b41fa8f5d06023d42009c8190f59000e0008003002602ec03c81211dc6038406c90311ece401c0a2925920c90516775824503d6430c0a28fab058242ea0a2c32d24da1fc4116412180f2004c05c81212062036c0748f67219640c480380f1031242ec026921722d23eac71c90cc8243000c03c812900023bac0904129a1764adc1239064824301e480381211ece063400980bb000600040948fab02a62b8a094d0c3065a49b43f991db045a07a40f59065256e013c0fb821c824301e495e90ba80f3004c05c80bb0006000403c80e101ca03640948fdf20463cbc418808d0076048416b83d9035a23743e290210f7a01cc24590248243406c0908f9705824052090c32d01de47f43f881208253004c03c80d901c202ec001800102523d0c0a28eeb1f0105160f7836304da20ac908926d0cbe0b0417f4129802601e4000812901c23bac736903a8253004c03c80e501c2000c0f780b5017601740008129208241241b180f1007609b44159233246e1e9c92c83f920560914039921f08f2116c3458175208504a603c8003002602ec0008129048a14d40a2925920e505160f7836304da20ac908926d24b20b047d14129802601e407280b50176000c0008129028a03c401d81d721e508ce1f583e30f05075e0f7805d06c609b44159233246e1e9c039921f07f211e422d868b02ea440a0a2c2c10289064e0f78363265609b41948820828b02ec0728129016a03c401d819307ca39e40a2419383de01741b1826d105648cc90892370f4e01cc936921f07f211e422d868b1f8a05d629c8476825307bc88d836304da20ac908926d1f8e0b0488440798026000c00080791d6605d480d81291e5e036c488412982ea406c7248fed25d2091c7ef80e9204605d480d8e491fda011c80a8e491fda0b5c05d83d522be0c1480f82890cee04a20bac1751e5e037c06d90231fbe405495b815901023fb4252828f20421a4412388da82eb4ba40ba40798026000c000819300f1074e1559272832707bc05d819303a64cdc74d80db1d7608cc40f41d39cda074c7bd80db2075074e73683d923063dec0c682331f71064e0c98ef7017602e407881ef05ae0f542018ea5240a02ec41581d68327023416b81ef017a02e405d8061009a3bac736903b235645a423c815d036e064c73588dd0f5e4434144830b031209a41e1882b105a222c40981d30c62448c72a8466832740ec074910880f3) (ReplayFast.packedGroup 6 0x31c1834a1b943616527c4c08d011e3dfa7c0c029018a04ec0ab8155018e00ac047898304723e047c4818d1d5209347e94f8993060234745824d1e6d3e060c48983011a023c0c78f21049a3a227a3c18f1e5128b60c68f46944b1e543af4a05944a281406280c707823e045164f878b0e188c2fb4f81818a031c1e087a103c53dd6808818d1ee928b60468f811f0e0e345164f879eea062c81c4a2d9f0202343d08a2d0392063479d4f81811e3f5c80881c9071a1e845164f7fa03206347bf4f7185b607e411d4f6785aa3c427a8c05501613d0e1308905245a0d9a100c1ff04021d0278dc74104020dfa788c1f104753c3e1f283049e1b17f41b74f0b9ff613bc7fb4f03853a02c277bc1ad01ad3bae0d780d69dc70b4c1834ed78a7215aa765c1f304fd3aee2ba85d69d6711a401a4e6d80c639b233cc65b0cf13a9672580d7011e0dfa74dc7451cf7241c89a4e7985ee455a117c3ff0a56122c11784609cef1b9c37584de9cdb019c2d74e698a8e1e2a201c03909da0292136c5d1098d003629786c90596037c27680a50f9248e443c84c90996003400b840302da09b2730d26f0145395646a88f09c9b01247654e4b81220b7406b4e498dd61b8271ec2e1047138e624a8e258b26171a3f1c4950b2601bc3f1811a9bff1cfc30d85aa9aa31e943df4c1d90de0f22608c05b23d12dc602b8034968f1e5c3c54b338a661a3423144f58a7e13d257ec1b306ea0b741e04ad987460c6c1bc4ad7959e301435d8cf2959f1b0435b8bfe958317fc2ce429f85be0a7a557c74911dd2a563ce86fd86a645c227ac40d08ed108e21185570c9a1bf427a4a758e9623ba22bc6fd09f11136226802308ad2936203844e94630c444258326943722bc47849f58bf6271e2c08598934b16042ce4965810a02243ee491b888a1672489c905119a1b3a488c1330b61240621f88f38afe166a46dc43f0b3d232e3cf864a90f723bc46786d088131cec341868100ae102422748638afe166241fc4450d0d20c60998344905b09dc8cb48238bfa135c2f7481f901223c237ec8cd1135133e09985aa88b7199c01a436b86d61e6452687971582116c267885c8a23199c332803488b7116c2888623155d14461b5845b0c0e1e5456c8745010e022c3b4914f0bb1116e1b5879515b21e5c56080870116116c55786fd152a10442da88bf11f2144237ec45b155e1bf41b588058ee616623d1c7450f65144622d8aaf0dfa0dac3b4879515b21d143ba876f226a286c28887410f4628c41db879306f21bd436d8ad70ffa20123d1c08701120db4393875c8a23021c044830f0636144237ec36b0ed21e5456c8745010e022c2b9914f0bb514d60de854b0c79116e29a8ad70b0e0dac3cb8ac10f3229343b9808b010a17bc26b8a750ab213dc451880b08b51a4e2c085ee8a6b0dac3b3879515b21d143cb8ac10f32293447884cf9012116a1b7c5870be10dae29a836b15821bf455785f9099e231442f836f0f061a4c40f436f86d62b0437e8aaf0bf2185c39b836f0bdd14d626788c11072021404487a315ae1ba43768535159d1e8e26788c1119e0dac56086fd155e185c04580890d9e1bd43c546fd9046133c462885f1182233c41c88c30f462b5c3268acf0dfa1bc440fc81f138d1bf63b486fc90471da426788c306d62b042ff8a950e9223c23d1c4cf11821da4462885f1072230c37e881f0dda271a37ec087010a02243d187830d26271c14a82f70dfa2932349c08701120e14349481f899e230441c808501120a5417989a4900b022c04486ce8fef49541e447dd85ee0a523e2c2e50e19133e1b58ac10f8a1f7455780f706df133c53a87f7152a1d241b58ac10c2e20143c7878b0da61b7440f8ad90e9a1e0c411808701121dac1b78e229047021c045808511e2202445084f70a96259432881bd032120862a5864a903f1b044d24819914620f414b48058f16150c38682e50f1d133e1b58ac10c2e1e3c3c582e5100a135c267870c900b0dac56086170f1e1e2c172891b010617cc402870d0a7a192a402c78f03661e2c172870501ad1ff646788ee86df0dbc51847f786d62b0430b85810be217bc3a8878f0f1606cc17285430e1a1b643a0837386e61fce07e817e8fbb0dac56087c5010e022c20885d90bb62a5430385730b52192c8b0859c8f8b021c04585f90bfe2abc2088a948f630e2c1e4474384ee1b82288c36d14610dae288836b0f6229343e28a310fba1e0c3a187510e9a2a5456c85b508b6201440588f90fd71db4390875c8fbb0214044845b070a201c4e389f510720a5c10589a48f8b1f143b5808701121f723d8c08701121ec4518876b13ea1d2c3eb47dd93ea1f5e4828313245a0db23d8c7b1155e0ea43e8c6230f1d1ec61b5851112ca1da4043808b0f621e0c3a18751120a2a548dc84108f631da4043808b0f62176c46188f10f8b1d2c4fa47b1810e022438e8731120a1db4916880b06da1174518838314991eb613b83788f471d0c478436b92ca0dac52680870116117440388011016227c8dc87ad155e1da42ed871d0ed90dae043808b06d628c41d4878f0c0e1e8c55785fd0bc2177c53a8e291c4a243c32f47a3810e022c3b485d91182230c44f88f10cbe1d2453a860315290dae3b58087011602243d1836b06da0e2c38f878f11de2414303889f2372176455787ad8cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x25a470fc20b04c238c2702c08d011e05ac702818f1c3d3d2e0468fc512be265405082f3041a3d2a7e2cf871f430234048808f02d602844aa8f2505163c8a7a1cf4312d13e463a2876c9eff12fc3654f69a0c63e84196905493cb1dac4764933897e17521a9c093011e17ec1a9492781ee2852491c92313ca249c08a893293cb043408589e49247248c4a6810f12b938863ce875e867f040c51b833f1c4225c2524c4bf0da128267918291200125560468091011e3c7c7f3828d1fd10d4e2c085f4867f0d4c19f89ad1402082c46c4353867e2884063802b011e255411c89ad06a6082c50049558512254e00e87198056087219fca21062a1dac063802b139e0e1c19f8239135a28043a58719040a24668c483268e330234048808f05721bc456a820f06a73f941968f90867f0e1c0468091135a280446c8205041e0ae43788ad4820703140468029012204ec4a98103123228244aa8f7f0e320cfc1a989ad140225c455d816b11b2081410582b1139d1c665048953020624647bf876b105e25c45108abb062a05ac1b4885f14921c643b64a4992a624640818a09105e25c451083151efe292455d49558052031409d8955105e3da44b84fb18f321e3a7d5c8d50c7525561a9895512e1282648c810312a600a4062813b018e0f045048955144a25c2798c30b056128263b18a0912e138860b58f7f157528260478f7f157605ac80849c18e9628024aac1551d592466081895312322894510838d14ad24663cc8953018a00a409d81031efe24644aa816b0716024c04886fd14420c543d0878d138228244e78a4704c22b8437f8adb00d61a9c56a4a478ed60244047836d1c424912504cacd0192024c0478a0915c2291c3798a830ada12fc2ac9022948f0e1c046801d012200ac8ca8a3b856a0ae2504c09301221bb4372873523292816467885a93830314014813b0dfa0e2c3c6878f0b46040c7fb89b9935a26ce35d8ad492ab253c4b8838d12aa3f2437e4919957628547e2838d22e20d4c523410392a61dac01480c502761d14081891907163e1c7ec89b306c605ac4dc8f7f0f42281480a8f2905d223bc7e088390c060a540508a6c93733dfc4e049b3818a3e1c1c587730e8a031c0468091011e1e843c686f520360c240f189b30c063ec480790091e663f8c14683c5137126ce7d5876b01920234047856d147626cc1c689b90ab2028479849b39366282417b85591f05406e0628029071604ec0638307202b1e043b992db02aa0fca7eac08d0122023c791818f1fa9404e46786cc947728ec1c68a0ca01b0adc803c0c706150c0629583009fb3040c3b9891907161e343c785a31fb23fde04887790192031c0498029005601ac38683251fbf19843a04fd98efa0244046878105723f1e00e802b04453ee635b89629f4f1ff4366491992323e1e36089449f0723bc3db8716923324644a94f4382d62aca48cc9191efe047c3a2876b0f661db4427885f06d205ac7a18a149eff024c0478f869eeb1dac3d94f69811a023c7ba4f438eaa0cd279ec76b1e853ab6046808f1aa335447564a49823e406a48cc31506262752081c0c500523f2c4a9813b023e218c0818a1512be0c54502891907163d1c7e087b98eaa1ee248cc0c500523f2c50a8863027629243d08aa51f823ca448c8ff69e5302340488363031a3da2524c08d149235440ee8fc1031a3e0a6a8c189031a3cf2524c08d011e40747948fc1031e07747ec4a0592a6257c50a8755062a047c523838d140a0cd40c4836910ae213a081c0c510c6254c0638d510782040c3d080c503c63f1a081c10314921e847d84a49823e3dfc0b5808d011e3ca40c78a0514913dfe3aa83150e8a1dac4aa838d066a1ecc42741038eaa0c5408f810312aa0e343dc4103805205ac7fb81031f1135460628029027635447a3c79f03ba3fb2756cf471fb13546014886312a6047c046808f1aa2040c7d38ead1f723dfa756c029023e218c0818fa7204e1d5418a816b023e403448cc08f00524c7408180c510c604ec09e8093011a020c1c5839707323e242da85bf12321e643c785a71d5a4054793901300760364037852b23a93e9e4a7896112ba16d47ef838b1f4d3f7e3aa83150f71354643189531f8e1e646a84fc7929e3ee40b58ff69aa303140148863027604f408f80c700563f1c0ab82391f4640940b58ff710c6047c80f838b200e24644f2878f0b4e16fc049808d010602440478111020a3f7c78e8f2f1e423a247918f2d038e35427efc09301060244047818f1faa3f7c7548fd31fba03646a8c06f03de0ffc6a84ff7811a023c7fb4fa38e8a1dac4b08fa312b93f1e810838b204e3f1c0b5808d011e3f5c0c78f26a04f2584812ca8d022a27ba810c755062a408480d8960a0430c5480f875512ba16d43dcc3350eba1ee447f501f8eaa0c5480dc16b201b0da48db8858a00f023404785b51fef3f8c0c78f329fdb186c3274fcd8ade146a7e2c38d1f893f2e049808f0b0e17d27e4c79912a93f1e4ae85b51f4d3f163cc8a469f832a1c2da8aa49f7b2a642da8ac69f7328442da8a169493290c2da87a114913ec67d585b514860e345084fab94920e3450b4fa78122023c80c90bf06c643da502c755062a0e348e34953940a254a7d1c5b51cf53e060c781891e6128167c08a05105e3e6e51b89838d82260a7c7c2891f1b) (ReplayFast.packedGroup 6 0x234016801d11d50fa6049808d005a007404889610f3225741f489570ba625a403588eb8dd626a22e9c3150e8a275479e43e9862a1d143b58905119a0fa44b482611e7a0e2c79c895f0aea454c8a386070dea1e421f4c7450ed61db44258093012201ac4cd4001844225d41f2809301220fa42fc8601000209842e9895f11d6255a2e9c3150e8a09843b58f3d0eda291c1c5883d14123f12000c97507ca08841f486010bf21df418a87550e8a1dac0008093012225744af89690aea2982000c3150ed60234047800114f63d0c55940018eaa1d140638093011a0244015808f00d61b9432b86690482000450580a1229a3c9c2e986b71555282e535914d0aea29b21f4c77d062a1d543a2876b012602444b08a8d07d217f4552857502d6282c5638a618dca195c8a64a0b862a277a1f4c22112c229bc0508a8d01260234016801d0122023c7b08f2704c20fa40358abf08aa10947bb49f384c223ae25f90ba915f23ac457859487cb0f947c3499b92c625344aac2132331146e28e899b0a3524ae3a2876b1cf50f964ba87450ed608840818091011e27cc4aa8a110eda0d4c4058a1502d615fc50583e514c240241308a1e87cb18b4062808f07ca24aa530c57f0ea20234048808f1e664024050828d051e28348078fef0c06165c375823300fa0582505c5c30b7e24ac5058597141a02840c881bd02b92556081822112ea27cc35b895494134b6c05082e9052925563aa862d0e8a1dac049808d0106024404788f10f66235447b91550eba16fc504895500d62a4453083530afe2aac2cb816b14e62ace0508f2694130c541308f3d20063ea47b090bb07320e5c04b818b23d6148c296863a92ab02340478fbd14ca0d4c2bf8f430b2e255479349f3844216d47c449eb8bf23ce21f2c1e1038a3f5a110ce21067e08844c183e512e927561c587a09353147428d856708a5266e21d856e92eb1b044ba49958dea1e321f2c3e1070e023404886f1057208143b587450d8223b41f2897a931b023404882b705621bc47e349839c42260c19f42219c420cfc110898292ff17fc4314955814229ea49bc92306a624dc08589ea87cb46c48cc43cf896e12ec8f842219c420cfc08183cf044225544a28e31128a031c0158239003a0f941eb917712fe05ac4ca85fb0bf2264c4cd89a90b6a3ca24aac02b0512007410e898d018e00ac11c8289003a02440478fe720aa27544aa905e93ab023c0488fe7018e00ac11c83d51e1e38124c6c0c7005608e41448091041626344ea89f31d9e093c183907893e7031c0468091048a27cc74f8e9107aa3c3c76f8eb7065a062c4a749d5803a45dc718894c931b0a24063808d0122023c5048f2292ab092476191771c3d0f8636086b7134108860638289060e09841e78e21067e00ac1448093003a02441f08ead044225521f0c7730f020f841f982610efa0a240498091011e254c1f4806b0dc61b943c4873b0bee3d2c7e286030c021dac3a287b311ee27543aa875d1f8205ac7d143e98ed61d1450f8f430eaa17ec2fc8fbd0a410f86144808d003a00ac1eb83e106c6263410e8f4887c30a2400e802b1fa90f3e0818e21067e0a2400e83cf07ca0f5c8bb83e112fe098475683e912a925fe063802b047202440478f931fe240048028eab065a25fa1f0c3e103ba0d624f9c24504863b6a4bfc24912fd26a60468091216241f47b18edf031a09244a2498d851e0a2c7b643e981260074048802b044308840358fc887c30f841f483d707ca031c01582390512024c046801d012208747a789d5131a0d8c4d4806b13e63d224eac76b0e8a25fc4ea820b13f346248cc498d85120074015821d011a02447b489f30e9e1e0c377898d01423d4c78b832d1ec50f3e0818e21067e2acc1e78f8f13f238c47c34e1f8122417c70f82f3128938167b48e1f129d27e614480c712a626a41838e04935309844d48fa1041627e2702cfcb012602440358f4b1f8a1bac3cc8e049f8b255c0b58a6c9e973f147a58aaa9f43287c7a1875506a63ef43ae89f911ee21148cc4f8f851200740158fa11f1e3f56756821d12a93e860638289011a02440478f2312a63f9c504c291060e40021e7c08d0122023c1ef8fa1079e2824756c08d011e0a3c1458f24879f0f3c1ef8f4f1d5a38c27d0c3cf07be3d3c144801d005608744aa8e1f1d5b0d8c7564f4f85120074015821d018e08e40468091129e25144a6820b12aa3da41b18f499e9e0a348354ab39c420cfc7c38289003a00ac559821d07be0f3c710833f012602447d08e311d5a3d241b1806b13e625527d0c289003a00ac10e8093012205ac4aa8fa100d627ce4f9820b042626824f9c97b041a27ca7d0cfa10d8225ea7d0c313041626a44efc261148d26364c6820b13bd2ace3cf8e21067e38145598f871c6209847d08fc98d8226a27d0c16b0512031c049801d012200ac03586eb04420c1c7d08955131a08345394ab39f923ce45594f499c6209847a44ab392be2acc1308e309f93388419f879f1c0a0a240638093003a0244015806b0dd608841838f3915563d2c5364f398126023c79c4f498126023c5598f398c2e17ca718cfd5031a3f54046809103123ce270fc08d01223d240c590289c0b024c00e80910056023c3c187370e6a0ad42fa86e51c6238144f58ab31c3e2652718c01d00560ad4048894d128a)) (q (ReplayFast.packedGroup 6 0x205e3e68817042d3d8e301859c9e9f15d42ca4f0f80823c3a72ace550c79263e2f5818092ef263c4a1811512ed3cce0c781891e65075e3cb81d69e970f3431e88d510e93d260cb8f4381de48c27a0c1a524613ce627e915b1e5b27d42274f2985ee0f32791c18f01b6029278cc041031a046a78bc11b1e271f943fd4f0f831e2b9a061c04101b6030a783c73b0b393c1614880a69d6f183443587f485f30be44464ead84c244ca755d2310fea21ac3074ea9858e487a74fc57f15813a2e309818089331264544c61b1cd9291e37f878c89330184544847900ce291c24c4a89891a2a2270fc6030b3d2a2670f8e8b14da152c5128ac900ce018454485b91d3d3a2e06784790ade019c0308e8b1e093a7e7838e8b893a127c8934e318f361d7a007c88d1116463c3ec800f2461387e3168e1f08f2033c2b78e309d1319843414e7b8e7616b2718c55d144a01847188f129207021c4814e318b7e16cc5368a9c9c3f157423c80cf00ce123424f856f224d381630188628903120487f40c3831e030a579caf31fba06347a04af3831e06247964ad98afe246e301891a95ab23dc4228326958f2b1c745818d1d512b1e0c781891d11030e05280c302352afe5558ef4956721fc3df4aab890e124487d4aa58f7a221c230439b8736029254cc6f10f050d561aa876295230d443b14a878622439253dc2fd079929ce8df83cc94df019c03185ac94db019c031857f0b5929ae0778c1092ab0ea44a5c38307e509264a58954848b0924122906894cb1bc43444a6180ce0194526c6610d41291e067856e94771e341ea8762943f1dec51d4127a3c6049a50bc73b0e7e080a50ac38506f528461fd847d08c12836026807e9417463423b4a098cd21b9a4fcc50713e7101c26f49ef81e206340b949df8bd2473a4d4d1cd047126862c484150e81266e2f591649307150c36c841509c125d647788cf0d9525a646788c092c70e0c56c4961896a1b2a4afc95f12c22bcc0878bc692c3042c08a8b4492bf2c745c1810d19c1255e0ee815a92ab247c49781151249252e4aa894b021e25624aac10d0216278245dc8bb0321253e1c18782929b15fc3a0493d8f3e464a49bc3ad1f61249e2c385ef09ea16c248bc1ad1c950a7e331806b053e1b7a417c6610d011aae341868100ae293228dc66304e21b8228cc0a1097723bc44f84fa87cb243c46b43cf8dee1974365433f8866110c01a432d803e4b3218cc205062f1d2c4fc425f9da6423c240909084bb41ec84986c9213505be56d86b1135905b6330809f88e21a8204dc9830ed600041c3808d0122026c3a286b70d82268437882b912f608144fc409b844220bc19f40998e962462000c983044202643cf91710132026c0008221139e25c404f860102da3ce455d416d939e25c418a816b02da277c570416d81260234048806b0dd62b548bf86e50ace19a453486ab15b5027e046808f150602844f583e51575026604d8315000208840498091062e273c18c835315760cb4541809913e62b8204cc001062e088404d831506320cb454183531576273c48e8093011a020c00e80910056023c0358ad5140208941098feb1e9a41c4830816d02de027c04c825d04be0f3a1f2c16b1e4d0cb60648093011a180c1968ae10dd6146a196c9cf04c20d4c55d8a4702d625c218cc001062e273c04d83150ed608845508749065a0f9447788cf09762b841308f3d07161e643c686f50d9a195c32d8ad50dde2b34064831924a615ba18cc093011a024428c8319087a1574534479d8eae19748a644bb8126024437586e50cae19a48a6875715b50fa61c5878c87cb024c04785730aea0fac55d432d819215b41108001062e273c5668a831542024c016801d0122156418c8ae100d62b5422a842521fd0c6613090bc862f1e741109170820f00ac11c409b800208844178a20812f395431c40018442040c049897507ca00044a78a17065a249c50889170e8a1dac04680830122023c0b585750eda241440591b9119a10442eb8097141a028425d8f231e2a064412f8113020e498447140978a5a05ac48b808d0106024404786010ba6287c13084c51e463e4c5238097013606943978319062e1b343d286fb24ed0cb61a98a1502d6024c046801d0122023c8018f2704c202841478a1f141a45d47f54001820608844ba83e500020d4c1f4832d154a24dc2adc1dd02b90cb63a280c70056023c0b583150ed63e543b6885f06d20cb411c8ff487d30d4c4b0895f07d2088404980910ab6255c35b896300d627cc4b4455b8dde3ee21f4c5ff129a1d143b5876d109646644aa820512c6166439d8682800325d41f2822100020fa42ad8261062a02340488a47031a3d822adc97507ca1d143b580930122156c563806b157e1db4425895513dd156e4ba83e5044200041f4808d011e156c54c85d314d60284793816b1e722a1a2adc97507ca088400083e90ed60234047855b127a29ec0508f271e723d0a49ec7550e8a1ecc47b875d0f3e16f42dc893d14ca0774475c5670ca9156e4ba83e500020fa4049809100d6174c2ad86b714e5156e016801d0126024403585d308aa0884046808f01423c9c0b58f3901421d143b587b311ee23c44508093012201ac081808d0106023c5558425226a3d9478c84fb1f0a3cac2de825d01ea148c2ad81671821174e049809100d6) (q (ReplayFast.packedGroup 6 0x108c045808501121bb4374840f0ed21b5c4df8aa91032084c2128297114613e236bc34f0da6103c36b86ed084613a404580850bd602cc70b48198dd21bb40428089137e2aa4542821310322082451c83d1145103e1a7874b121e1dc43be834f08461b4c20786e9010a022c27c87fd0cbe270c27b854b1042495c4af842512b6042c49848218116021421184f908321b563be859e881f108c3a586d5081e1bb4410876d11e220f44b289ba90431ff421186d5081e1bb441089c30dd21df404580850ed21b5c49084f9083206d40b88617122610942ce8a849243228c41e89651315208632f88a3101620f422e8965128d103e36a87fd0846259c41087691562185c20748218ffa108c3a5877d0ee2021c04580850eda23bc405889f0322117427b81bd13da270a36bc0870116022471486d71c451b563fe86070846021c0458a510dda1ba451c8833107646e445085d90cbe291430b89c28da70d3c49084230efa1dc40458085136a2084519874b0ee2022c044889f11de1e2c36986d51cad28e60428089136e27dc52549b594661ff421184e90ee2270c2ac89b494671ff4211896714a228cc207c9c30cbe103c22e4a3388461df43b8808701160214325864f0a9606f427b840f0321208641084f6937b1dc43c549b58f161b5404580890da61c142b690ca92430d3c3fe84230ee224844e1865f1146227c41e89bd13be26d43768a3293bf1d2c3b588ee936b1d2c477876b14661ba44da49bd87521e3a4dac085011228bc4fb89b492430d3c3fe84230efa1dc4043808b010a192c327854b037a076c0ee84f71146202c49089bd13be289e0c8896693bf108c274877d0dda02cc4ef49f784260a5a4efc087011602142cc859f13ea209c8ad8f2e92430d3c08781151241272e4ef89c50dd2272a4dec4230efa1dc4043808b010a022454b86ed0dd226f45478213052e20ec40488a109ee152c32881bd0322256a4efc6f10dda2b424e1c4230efa022c0428089158a1bb437489c3157a084c14b8833107646e445084f908321094545859d010e022c2b985810bb62a8a4ddc607010e022c45088c30cbe17644e1898b8c2e26fa489c98b15791ff621189130e961dc404580890ffa193436786d10dea1cb43c589bb0c0e1d9c4779153113e2aa432f8617157926ee3b8878b0c0e1d9c37888ef22a6227c4df865f0c2e270a4b9c1f104711ff63b3874b0ff9244e3b3874b01160224489808b010a02248a182950e2623bc44f84f688471d2c3b8808b010a02244b986e90de21bbc53c89bb0ece1ff436786d10dea1cbc3c6842313bb450c14a442387160bdc51c8f3d084525ce4b9874b0ee202140448a710de61bac4e28ad10ece277414a82f714961ff43b380870116022436786d10dea1cbc482922d0f1a0db41d48a2e93bb1d9c8a1498b8c2e2aa24b9c9dd12e61bcc35d898a93bb02240428213052e276e41b91b1107a1d2c193872b0ed925ce35d89728b2f0c6c1a144238752289a1a7c34f13be165c4ed808b010a1bc437686f313e227dc21189dc93db152c32a4597869e165c4ee86f313bd165e2cb8a3b13e20d3c045808509ee226c466864d13ee1bb44ef4597947627c47f589dd0ab2165c4f64feb869e1c4c3a3808b01121bac4fb85dd8ece244a2cbc54b0b2e1df43b885dc94770d3c37889df935e0bcc4bc45dd8c26192a2cbc34f0116021404489e90b2e27744ef88c1113e13dc38985dd119e3fba2eec9e90ed21d1c2ee88f093bf27a47f589ed1476278c3be8771010e022c2ed85d90ae6181c560864b094216a22eec59713ba1df404580851142230c4ef84f88b2f3fac4f689e91476278c3be8771010e022c37786eb0b2e159c4f889f70ae6192c326860711be230c2ee4a3b810e022c20888c1119e28ec043808b08222304467889f069e021404484f909ee10943898fef93e2451c37489f69fd727a4043808b1fd623042ec86070ee2176c2b985a908e21d7c1b586ad13fd3fae44f88cf0cbe28ee4ee86ef0dd627c432689f693bf021c0458419084a278c4ef859c869f25e41a789f70dd23faa4efc5730b02176c4f4434f92f20d3c7f789ae869f277c4ff834f0ec5277e3608978869f25e41a786c113fd23861d6878c869f0a2404280891fee0d3c4ef88e1107a0a524efc6c70eee1dc4043808b01121b3c1e786d10dea0dac32b878b14761e3434f81bb07520ebc7c38239239a400401789de9fef1dc4042808913b20a547fb883910e60fa41e34ff792f2022c04280890dea3fbc4d782951066233436789f70daa1b4c18690b49fdf1bc47f5c6bb13e13fa616a823e9fcf00bc00f82229fbb0dec1c0838522810ce619c823c9fb307c411e4fd58cc61ba43414e779cee1b827e5c73f068d11961fd84649f93161c31185a89f8b188c1b74fc18f2e1e3a6a7c6b70d5a353a799c6b70d5a379a33cc4250cf128b67998a2d1fc53ef62ff85989f431ae47d04fb98d721abc35f8de89f53198434e4d999b3230d635686c11869366661c86b11b31333e6678d87022a2ee27d1cfa11b2e1b046194fa18d861afc62f4f958d4e1ae435b8d989b2b365c3568d949cc300e47304f9381fe277a156c06105593e3e2c085f09f1319b401a4f8783f244e2730c0d91cc201b27c2c03b01c601b27b6c27705653da616a823a9ecb078449e81de927324e42da8a25127d) (ReplayFast.packedGroup 6 0x356a943d085048a3b92942c325081532866509085049a3b92605cd1f0d62302a941c74101f616b2940c1390b61328612582551da52fc665c8bf10456328293dccc505fa3012153c3a5054d49d62d683650b5149ce1488e60a4db196c3655261876e1e8292fc4bf20031d1c8008cbaa3cb479448246fd8f361bf2875c3b921d60de28f7c56301ad25a64b4913c9fbb47bc7ee49198e8e2462873c76721cd3e263a0866b1f1110d621a859ca4bb2894677525b80ae4a6a92ac09509f1494e23884a8a4931cf434e523f8c521e2a91ec6f50f2548ee12c9130a0e7084c8394e558ab2395291bc38b1cf148be3d9922b90de3ca284ec65b0d993c6e78d909c9ba71da43b38dd2a02723bc32d9012a43f15243c7521d8c5211b42d7521992d21b2a907c06724b94836236870c9233084c48c47b18f621e3a279c4bf09e5482e17189a8a41317046c548738f6e21ca8ffc56d01aa0c228f9c6c1180d47be2a084e2a3db16243a051eba3ba22228f4c2f71f0547968dc85d6a3c7156438b51e1867e1a0280dc30f2035476e19e837885eb110c34242eb85ea0bac95d50ed875243b28ecc5870e81475e2a084e0a38f1d9c3d951c38cc2464a8dfc20b18a546de34e91b585c608e28d2c471096146860f687a71056099a8c9c4710d3946061c585d722ff181c3c7517586220cd28b6c2d307e522b62ba84bf0b6610842aa859509e6227c45651558ece4312469c8d30eb9453e8a78ebaa28304cc1a5513f8aea44f289cc0210066113a6e6c7690ece37327efc74f1fbd43ee25f90fa8a431fac42583270e561c9c29045b78b6e447a6d9c5b50b7216f459c45bb8ed21d9c6d945b78b6e16ec6c9512b85e60a4a894cd210b66343a891d1231ac9449e17883c69993373c2ba8dbc937f26fc6698cef0b6633924dfd127137e16fc6645127999a16e466f51238b7e3562890cd150b72342a88fcb51167616cc5a44fcd811a024c0648fcca23b0c841bc511b8cba1bdc36651198d7e1abc67a51178d7e1b045fa510f8d7e3332886c37b06fa0244190510b8c0e38a2881c08f01220df287dc8a109e50c861908323006943de3338202a1db0df404890ec9fbb46742718fdd0b6143ce3b487671bb51fae47f87ea9fdf3fbc28e50ef85a60a02876c799075246d41be90eb85be1e32874c7710f191b6e1bc86db0e81439e48291b9227943962ac881ca1c7101c27050bf8e9e42fa868c20b064d282e333866114153c163778f04a19f461c10e50cd86360edc1bd50cb86360edc1bc50c7841640ca862c755202941863b4906089ef156405084f6a187198434250bf8642199c3a049a58bf6269285ec40709c942ee2bf85a8a1630bdc1098a86a1571dcc3c550a9839218e20b0d16902c1429e3368740a13f084c1078beca1031cec840509d86fe0dec16e8280a1131d142905081846e1a9283ec73d06f141e60508458a0ef17ec2c080570b3941d63a5902ea0e746c4819506d86360e027c9cf930b5141ae11c86a0a0cb1d248a750638ea64052830c5751435417e0c684f8a0b705941be5055805e0a02827c20b1889329e3a98ca699db16d4676445ba4d23122224c6890d06112422d504d83920f32825c5b5176d412610286828bdb17b43a04a1b8e92286a56acad52269410e23885a8a08316d480a503983ba193a819c311064d40c605084f8a05f28c43b6502b87060c6c1d1837aa053450c14b5027814223c445084f8a04b014c05750238622406a810c1c92381407e17482b2a03b14dc325501b840a0c9a80cc3b70f1d40563a58520a023103429f84e0a00b1d9c8ab50038952014425850018dea25d27fbd19706f206cc0c04ad586222b524bac7670cb625d27f7c4e70a6e147a7f6c7450e8e33ca533c49914cd3fae3a2874b13f93f76069813a9f630b4c1434f938e761a727b6d2750eb91c6e1db87928da31e643c5465f8cbe1c6c38e86d112d2176a32fc90510f646e432f4f2382d6406220ac415080e1a0278cc1f30d050fa637a83e89e1f04cc2d74f05887a20ba72bc1b101f20602714c3a91f61388e01a83231c2f162c3a04bdb826e162c0804af180ae088a55ec11517b52aa60118222954706a41f94a8f88e23f22545d1bf07952a1632991c323311fde3fb913494e3112452dc21b0d0d29463a2874919c928ee0d480d69473015c15d4a33821e0454578487b8ece21ea513c49914b5270e3a389c2943f07e416d828693db06a40f149c38ece270a3ebc76b0fad270e32d887a937f16cc2da8cd2937716d42db8b20936b072472a43618a560d82094c0db025104860cf8120931f036c787498b8eee287a4b3c587099d0e56070839492bf1cf47ee42ad811a0ab24adc6ed1ed925360788f18928f010c782429f8efe0a7a498c7511299154606f855092430b5c77b48e98f2e3fb2160c0410581133629784cc867300e447441fb83f60ce2489c1b5131d243e0208f228a371bb428d45d38c02174a471c05b11c523861c191a091471d148aa48298f322382410c1b51f25206602691688ffb06d40b846db8db6450236bc7950f191b4e16d88288cbf1cb42ed4423810e0224329440f8a920b7c06b434f869e1b4c20787fd010e022c30384230bb22ac44b387fd0efa04544e38a9688471ff4211877d0ee2021c04580851182231444f880b0cbe13dc4e1854b0caa06f4513440f869e)))) (q (q (ReplayFast.packedGroup 6 0x1d3c3a693870e9a4efc602810f16161d3c4918fa11871248e39a873708e216b42d4869d0d4204c44914d978d761d3c3a68fa10e9e1cd43a687370d82365c9e185ad0b5206e49e0869d0d42248e2a482e312454f0e23893c18e9e1d349c3492380c61d4406b81070266248a9dfc74f0e9a1d449df86bb0d82370a9dfc74f0e9a1d4462286b718914d1e0249346a77b0c4c9ddc26106d94ee637686690dc14ede20a84e0a76b0ddc3fe86daa76719a437f86e0a03f0e3489983c704b2407a9d8c76b22ad139e0fc86a48827104c2f384e6a75f0ea41f753ad84e6465a9d5c6ff0d394ea63be859ca74f1bfc41453a58ed223b2995c6f10d05241e3b48906a5ff4bfc01a40798a9201e2974c62b0f1d42960da92e8a1471bfc34f50878b0e4482115c22b2655001685190a5210e00147ad53a38d6e2f629d0c57f273f04cc2d6539d8ea217ec3c1539b8bf206029ccc77d0f020ada9cbc04d01614e4e2bf84ce8bdb17b41bf538f8dda09dc1be83790e7a03f448986e49e4f4e4c9c78f26a72b1bbc3445393831e3c9a9c8c18f03123c82878d0f10d22423290fc0d900e11f7e0cc80e90fbd449690f870c85bf0b7c14350ad84b205941b1837d1a8542868508251048e4212850d069049641627edc7991f761e3a32fc7670cbd3cfe3a487b29e773cec850868d21593cee348868f22493cae795818d03123cfa795cf2b031e3f6a793cf3b03123c9a9c7c18d1fad4e1e62d938718be1a9c631538d98be30141098beca717082c1068cf298b71b0435b86ad18b54e2602790cea70f1aec3588de8902f010c1488817128d041e08380d6a70b0b844d45383a39a08ea9c0c03901454dfe100827ea6fb15042f589f2a6f706cc1ba8002a6f315044f953778b9a0602420c20110814dd63e188b70b8d4dce1ff852b08c54dc601c806ea1c714dc871536f8bfe19529b6c0a116214d9600f9364a6d70c541b45369836a05fa9b3c057006a10e48dd536580621142942c03300624a129b1d15f0ca94d8644287d2a517013c111821d0de21a0216dc0e9251507e60fc82db04714d7e2bf85aa9613120c5845341880e475a19bc6e92681017602d805d066d4d7626b83eaa6b717e430b85f0a6b30b8c11f501d8c2a40742f752c78bf63f12909c057258e08928ddc0570449404e2a084de91331cfc2d548978c1a05cc8fa88c88a5f162c2d6421184224662265d1bb0bad09ae3a39012815301a4650400d8352023c909400787fe14ac02f808b033a1f7c93b8899244248a4263826702d602a2002c6c9058a14bc276800d051a001c00284c904d249fc44b400d89da0a3436482c501d614bc00680a70f9248e443c826b02d6132a025c3fd00961eaa9abc03b01e206240708173224601ba9aac1a51e854d4e2988a10a6a314ac1ff8460a69f03c40ca8172a69b18c40cd8394a69703e4489495b8a6e140c05980af0046014c4ad84e08fc700ec3f1534987ba0f4c3c1534787f611f49a2c593084d4d0e29b8503015e008c26f53418cc61b8299fc55923894cc6998886e9f1f17ec7c7533d871645fa99dc0e300e14ce61c783c6a66f10fc99ac6f1105d10a64408428a66719a43a1533190ae4cbe1898368a65b1b1c386532b862a0cca994c85706d14c9e03380630b0e188c2d8532580ca018c564c73d068d265e5648996a6470c541c68332a643019c03280630d421cf41a54ac9944a1b0456447ad870a1eb298fc3a91f151d0e3768742a637019c0318e7a9e9310fc417413f827e3d22538c6f314e120fe377883e855b06ec156495b870a256a4a3c0dd128d0b0606d82c08c2717e430952f98de24be27f6c74b1fd91e763b3879ca40b050c902400f80b6003a98cc04709120fec33b859308554c5e248803f00dd4c5618180d6a627186c0a253118e161e32987c4710b5d4c36102825905614c2e3c682df21d60df407e8180a6130bdc1e54fbb87620ebc06b4efb8266057a0a0cefb02823eea983c29b07aa0df2982c6e10da61a92981d2e3060d147604680930a394c0609b8346a5ff4a7470b52fd8cca10e434052fb8e7a0d12891d1f50f7d342e6859122a5f3199c10c868294bb06a48e74a27944e12642da8a5ca5eb098414946138c260dba978c28b078d4bbe21c85830b394bb612c890ca5d7023c048837e9f3b024c7ce52e983760dea973c34322820d72972d29d23b14b8e16982d90dc14b861308366a553198c34192a925bf015c34052dd81a20c122a8c0450aa14b6e0d880f902754b660d991ce87eb00bc1fa4f9d880e00d2753d2d71d4e052c7ce52d7827e050475f52d5a56231c2890c41309bd342e89085bf1a151ed63da832694a31d2c52852cf8266472c1a292cd85c208ea964c54508ed4afe53083209a17341c68585b51a1d091694e87408487090c763824520b13cf61898f3ca57b082c8cc52b9837616ba95ac33b0b594ac665e826119ed1216242849d1de931fe64185b518fd4aa633186e524f21a0a94ec31d2539489602a9224a54b321c64b85b319254a860698476a50f04ac0ad424384864a1a94ec31f00694a5e29d8568a4130b8c11d511fa23e2cdc2e18d84a23f16f42da8b388b6f16dc88f92091b79090e12782431da54a5619f928f8b160c7c3a0528d82660d22894c73f06851f5e3a587d6a24744a468c4d5b9ab635746b685b31aed356e89185b90b6a) (ReplayFast.packedGroup 6 0x17520b7c38325d505a61d687a0820f1d1c4ba400182de00042388a690d8626b207ac09301222822054c0a109f5009681089708003289400040079e6a06347e84005849a09541299056800300044d6825304aa0934063801d012200ac0478005146e001c012906d06320c1410e9057067a41a2012c001135a001451b80070192031c0628025020e0d5c18580a8800f0ea4a0e400592e226b40038ae10002094c12a824d00d2031c0158005047608e44dc86611f5203d40fb8241139e4bd441b91b102d109063a7802d003a1bc41c3893d0d0218042ff8937089e190c25841f794ae28048cc8843108a48b443781f704822754997424186c60f1a0fbca8502d627ac55d40f5935a03d45664169a332280207ac9c10dea1dac3618a6911de3c143db91e3150502763b581c914e5001ea0789b2800b25c4003809d000a0234048808f1fe206347a9409d812602340478f5d031a3fea003c08d011e3d6c0c68ff8800b0004002808d011e12340038f551e4238241b18f5907aa4ec452b400787fe14ac364826504c2098c02c8083011e036401c80071ffe3fcc7f2809d014e1f344459350813b1b1c049808f09d213b47858ffd283619f435081f6800f059c0b491f0800b0164049808d0106024404790931eae3fd4848907b01b200e40b381690a560ffc131826523e1000604e824100023b0c0b78e31284621b406480c7281e1c34015823b018a023400e8091000a20949cc81e3043a001c07a89c8904b1bbc4a440058056031c11d80c90ada00144d38a4f158629dc17e85591dd9001600288251db125267e6843d0a39247618d92ea800b024448e80931e760234047868f0d1a00147fc491d923a1a3c346907e923b43243489082904b1a447844241813a090400043198122023c18d919684af063479b4241818e0c2c436816e813b000476180c7011e19843508229013a0ba4183830b0de221b48158e89135a280451b820504ae20948cc409d813a503c04894210482289457089ad146e273c17982611db50906a10940f011a024437882b1056e08143ba875f15c228dc5008767062d0276a07808d003a02448b494231e0a2b844d68a830ece0274a108a370482273c158831914010906049808d01220bcc1308f5f216a13bc27690b322be42da04ed423003a45a47828a83233e503c5708767018e0c1c1858387126e0d341d687991402181c1f8874b037a077499f8acc8003000404e8f8c81eb0234048808f123a09043488ee101ea3b22120c08d0122023c7678ec101eb0a3c5638948813b027404d83a924c9027680380019d86000404e80f512be031c0158241003a08741d48a25135a0d5c850495f811a02443789426923b3a643488e8e81eb031c062809b07810276a148ec2800f02340488e91000e3a341458e92800f0a341478ec480033b0ca078093011a020c048808f000243c46fb891d14422b8452b8df312be040c51b8eb1071a3abc76f8e971e023b9c751826304c2099406e852b07fe067407a8007257647c425f9201013a05ca4afd40f018e0244047837d12be1dfc4b94df39d86503c570876714ae288406380910056023c56d82411be63b5451b838106fa280439e877f0d0608148174ed59d620e343488ed49bef3b0c063802b1bee19848354df78dae503c06480c70e1937ce6fb86911be53ac6048808f1dc23bfc758497392e63a22878ca25000243c452b4001811a0244a0e80010de20e1c15b50f1935a28843a783c3271228dc1c690f0a713009406280c9018e041c048808f070249941ab873f27124282878c3c3004a031406480c7020e50a456d835721e150a601280c50192031c0838a4ca84f0e1415b5425818e031400083c092bf1a8c047895f0d41508e00e8a91233d5086048808f076e41b2a0fc18b03a15076048808f28394996048808f24c950761c1837c9d8728944dc4e919d223b0c1488edaa75719a49d54eff86c63bfaa0dc02d003a2a0c22a84bf06a62aeaa0cc5870bed11263778448a82f00cc0188324a82b1bbc3405413825a057a783c603088a3c1c41f5369806216341f593690bdd05f61c2817d04e644720bec03502fa4432a08c663006209dc191874300d6465c2a1817d09bd503e048809300d5296e378844b14b5503613b8385281702bc15c54098cce086441f540786ee1d02a02c7672111500e311878aa8030a743d753f9a7f233929ffc7390ef61ddc048808d25d60adc00053fd8d6e1ab467853fb835a0d129fcc42519b5262e39c877b0056024400e808d25d6262c00053f788da16b29fac0e501c6398a9f9c0ef02494fc628383e2a7df1b045fe52aba556119a106ccf3180a083463853ed841e2dca9f5c72f064d4dd69ba806ea7d3221c45853e7a5564d429f2c5030a6e15aa9f1c5590c0e47129f0c27712c54f7e09c85aaa7bb1e8465d81d7075e0ec49214d85a452243a4c7c19b131d2ede6c28115176d4f6e9558072a2cf14948b39350a7b3141c22a53d7895e12c49eac50d07c54f4e08a8cda8737037c9a884ed07354f463a7874d19e64f3e08a8bdca79b068c7a1531781ca4c5a9e5c1d90c3a193a9e4c11517794f165eb81151b794efe5e6810f170d365e3a687511b8e045467a49238e9e4efc6cb93c50b7216f449193c78d6e2c12619c6b716d9248e619874f0e9a248c9c34c338e9e1adc61953c59b2e)) (q (ReplayFast.packedGroup 6 0x188c9278fc495d32ca45cd810f15d12ca608a810b16512e865d08c029a8304b473d4ba1974204546a052438b0e188c921529b8d2a1c32927c78f03663d7a166c2cd059241ea921c36f210307942d5501da03a4202911c9830bdd1fce2c386231f8a1e3c3a081b30fe53aa65d68927822a359a349c5870c46500c963869303ca16c449386ff20211fc69b5836710d21fc47544e698c5239a290fc0fd0309453e0ca914ea0d719a48354c4b863e312a7dcc1951f71003e074800ea437134c9b45219870a4e3a80ec5f92039361e2758d8687b712741ed50398f3e40e2704c5251c11351e34d8d468a1f18fc2874bab81262eaa21ac6030869428e33490a2a41f03649b8520d8072487a902c14326a947c60c4934e9f1b1e5c7c646938bf61a4a304c6e90c11061e0d88186a3cb0ee498548af8e9222ba8f1c0ef240914863a585208fd71d143f5436181c60d828efc14325ad23ae30088ea9417199450550a7863a429a75bceb71e8547361c1910ca3131d143a58ce8a30b27bc789894ca29f036ca0f4df7851a4e0255dc5371bed0f6e01e825315750f461e883db0f05269e2f5918488ff11fc4d34abf957e44122b3c6010dde159c21e8516a2870b8411f4a8b8ed62a2a7a5c1c91e95410e31185fb1f92404434945e98e7e38a42f488e08eaf1e643c790430b520ebc906429b8f320a6a115c75704553d9e11d8f670cce1a0a88fc839053143c6220859aa1db3dc41bc50e38ffa16b2864c237040542ee300881aa16f05ac8f250b58cc220fa7c9c4711f2542ce23890ba9d8f17fc3254a998e9e2a6267bc53d1d8d300e5128cf70d82300a855c7a11d8e32ea81cc5ff2071420e83b929aa10315ac325507f8a7a15ba001c0d70c4e1c1485585f30bde000c39d8e290e361e4c57e86e6a0db02848a18298a0d71bfc14186e70dda1b4a82ec0fb06491b5e1d486ff0dad0d161a2834705c24e0a82bd07b06c642324b4c4bf12d21b2a14dc29b0f1d40a68e69208a00f0e8c18d88309fff0ea414d8e289d331ba474c4ffd8c4638a27fdc79907064eba4b3c62312cd3fe631185871045214e1a68829075a4a3442992089fef1bd47c54ff3808a109c9b080a49fe3065c0e84fe5829a0b6a7e8c14d1c993ee60a593569f2b042c0878ba69f1b187c759c7090f150fc621e939487df16ac2d481371d650a6e3cc83f107de01e43c64011853600427b1c5310c6211849f485c69ebf493c3c740bd91121efc23080bd00dd2ace129867700e62acc2154f5d8a6e137a7adc52d0c6218327acc14d05b6477c72647e381e21f8a136c52d04d93d560d681e29ea70e1413b94111fed28163668a0506cd3cee34086090cca3fba79bc0d505b20b4c73b4f358dca0ae42a189f89b2b3ee46ca4ed986ea2082758c5110d09372e3768277070a0ae26b8c74b22ad092e1258ed904a64172625d02b12c60e8c07c8f7106952ab62238f6285eb198417a451f8ee6147a553caa70d82312a553ccbb1ae21d4c3aa86bf0d822ab462586b7154e1afc3aa8dcb0c423f041df81b7261e3422553ca61154d372e384870b1d612ab60008d1b1b962ab46c6861b0f4224dc17283bf0e1a44ec236921d028a460c2584d718ea61d5439087450dfe346c6e5861b0f4224dc1c58d710f6621bc1e3875305fa313a5e1c10d021e2e025bfcb7f1786042c66e4b7f821a043c5bf4f218a6e140c2714f0b812615047754f098ee21dfc1f74f0187060fc277fc1a903c13a860da91ce828305040a1814f1d413bde1c1817e9ddb19bc8f64ec180ca3b02773c0a120513b8691383269dbf1bc43434edba312431a76ac6ed04ee1b92768c4d7161d3b3e3b48ec98e92453a763c2e51ded36567ca8d949d8b1bac1414ec38ebe0d5a760c1f108153ac600080d69d5f00f4038d3e700e13a8e16c920e849b01448cf4011809e49e2007c525032e051c241800f00220932007c1470906003a5d5c54305b22eaa007c197001d3a6633186869d2f1b4457e4e938dba0b7a748c6970e813a3e18e9081214d3a3616c80d70616152449b4e7185b2490a0a8c0e102a201ba007c00f08c1382623d8af69bef13f42b54df3836e4ae217cc2f926a536ce346848d27b6119a6c3c52307fa13226a3c2e30a8e1c32660c6990e812eae03080d696e3022416487d88817102c5b84ac3a436075255dc0e500e1104e2a0841294ef128c3644a6989fa438a527c5eb233926ce3b389b28b6f16dc88f8db30b8a16fc5a14825870a2092510c5b5198216d408a8baa941335b44e4cbb1022a33124e0d29d068926e6098815e93671da43b58d46934f0fec5994993924639c24c4c74f258925ee02a874f0ea2101c9ec49758e6a464a4b9c50320210936608800f002a1182123c973049a091c7634973a0b2094c7694825a32e06cc1bc41d983b2193a2f0c1b50bc2060a287c50f252d092e123824d1d9900164128005049620940028ec492bf164c23e8b36929319dc6c3482584a2094c1238ed08497092c76046c980a245a2282c5050bbe4de21f0c4a10d01000600086c907c11b561c190ec8d931b2400086c11326251408a897a84430e1c047834d260e0882364c90100021b2436089888d931afc00043198dde0c62321c16b1e39147621f86d5105d0c6630184450a390c162ff88da84c71d145394241811a02449114001944a00020fbc4bf2432) (q (ReplayFast.packedGroup 6 0x25c6b586630c6e23d43a08407253a29c480991651221025e3fb860f02aa1fcc1c3881f115e35946b18ba7022204142a780970af61c940f78775083a05ac0828111147a2904189932f06da0e2c164826522fe1e9c2ec8865117a234431c81bf073d025e2bd8725070e2e9c0b58a3d14820c4c3b58745070a12d42e786371ad6130c20e932f06da099404b87a7037e071c5b84637853e3f522a7c3870c1e3e544578b3103de340c09987f70fe6358c5d3816b02aa359440f83130ed61d141c2877b0eea23e494788f5030a2424468924502d628f45208313265e0db41c582c922fe18dc31c80e9037e063c1cf886510ce484495d88e30a9e148c78a8d5f0a0e3e5a484c857117a460499748f98e8a195c47c86610ea635a247cc76b229923d63bf8680915f0e1c3f9860f022a2ea42ba81551442207c3fb83130ed61dfc47a82050d123a243418419175e195c3a988ae91eb1fdc46cc76b062d207e3078387103e164408a8ea90d7a2d9240fc92b070e183c6b386bd1845183e3fb874502aa1fcc3c08863103e045430788d9168605ac6d886bd1881116622c8a7a91b336dc35e8c428c1f207c08a81550f02183c43181ef11ea236468a48f58fee1dac3f9878110c60c5c40f8745022a02745a1816b04a2310246cc155132e2a3462186b30d6a36e2435c1c914f5207e3c0860f10c607bc40f8b8d16d221ac35a8bc890d725644ae86b30d7a2f1a40fc155103e1b045b5481f8b6a183c3fb81ef0d8225144a18b61103e2dbc3598c32903f1dac83146b38ef61dfc97c882f0cc24a52307c60f022a1aca40ac6611dbd1ace35f86c116cd183e3c088630c1e1afc5d9460f8fe61e04431860f0d7e360a307c7f70c1e1d14484460f8f02218c3fb81550fe6183c3598daf02d62f12359c1550f02218c5db81150d8a2daa307c1550f0226d44318bb7103e1fcc09e87f70eea1dfc307838b102a04545e785750f1e181c2eb88bf23624664359820511ea2ba240ac1550f02218c5db86c51885183e46c932f16c6216442e885711f2230c437875d078e09443928aa701ce175c2ed819b0a5a183c435881503a20454621481f8f02218c3fb81550fe62ddc5db85b91b5e2f140b5881f265e215c43783c705fa310a40fcb770f0226d44318155176e16e45e287f70fe636bc0b58a8d03de1d646858133144e0e143ba838b25d21e340c1881f037a063c1e2815b10323a34792481f8e8a1fcc0aa8daf178a05ac40f876b032202541318155178a1fcc6d7816b0ed60ba418b930d0fad207e3b5881e96ef1e0443187f30fee1d142da85bf1766360c484c16b168511660e4886f10ea200c45e88d508b2176431d80df12112d8e99883c896871dac04e83170eda1f5c174820510160964575c2b1012a11624dac75902aa1e044da88630b6d2ba635b86bf177126d657589b503962ba2575cb4315d61b145714b43936a0724574c38702aa079c3ac8a3386ba40fa4dac1550f0228cc4da8863168526d60aa8a3302162f14495c78110c523d67448bd28fef1e04431838512561fdc35b8cb68fef1fcc1c2892b19661da45bb8155196a1fdc3c0838711ea1d144da85590aba1ab46578cad1e0a32e2495c385125604543608b6292570e143608c168fef1e041c3838511ea1fcc0aa886315d234f469d8b9b03921da460b82fd04c507be0aa838503de24ac3fb8ae98b6a2e7c08a8cb48fef24ac3c08387070a07bc47a81550eea2ba408a87f719692ba63f98385173a2ddc3b490c492571e041c281ef1256218c5cd492b8f020e140f7892b10c62ba2495c781070e0e140f788f506521d640aa87f30eea218c69e8d3b039224ac09890f91eaa4ba2495c76906520e141c3877512561e041c3838503de23d43a291c50e2a098a3fbc1c9065244d43fb88fd0716235497490a91257181c7af48f5972e32ac08a88631a5907be1c3815503de23d4510892a91eb07bc3c0838710c61ee63608c22866710f474c42c78d6a308a0f7c3150eaa0a241c691e1226a1fdc3dc88f711ea04fc42b884d0fda44cc1999221058e07bca028268a3c31dac3a287b30fe143e61ab815c8fe30e3418a876b0eaa1d14427886f24960ccc19a81430d5a49143f84b41997a2d045d1415582aa0e141c387810eea186c3c788e9215706b47af4e6d85fa2dca6ffc16b1b6a0454674461d82d62c4a0aac0010c3605520ebc6b71f4505560eb83870f021dd4325864f1cda055485585ae83af1e043ba81d70c3a04e4327889927f5075e0eb83870f021dd430d905283af1e0409988311bfe075a418c06102bd075e41881d7197543d69648e7a82ab193c0aa81ab20a542ae29c90aa99634be48f044cb82d615d4265936a96ff459489085ac9633031c94e8b18968304546a14b19a3f62702589cb7f1682045458c4ae999622ba4589490989da2422658c10b021a32c2484c5231211414e0ef864ea06f06b49744cf78f1e075e0eb8cf711d13cfe79f93bf021a042c6724f3f96922be408a8b208c7b0e349b545559e7e23443a484210aaa16cc31e818f097540d681b90350e22414a81bc7150e1e40da869c73d06892ca687a90d30e2643e23f9c3850fe62ca27e2c73d063e4782675cceb170607246614cc18ef633041a547f38b0e1e043bd87750c46500c7e2878f0fe60ef42f7854303ca1b6494d85b096530e141c387810eea) (ReplayFast.packedGroup 6 0x66c0e8483180c620c20a0c06300c20502513c06700ca018c7e585b0930b261451286c114a528863768277105a0df439c873d0f061e143a14a1f8b02209a4e4c3830752440c7ff49b59f760a6a4aec73d0e7e1a84905924892b310f4a0a49098cce07c434148af98d616d463447f7831a06247a24697845a1ebc30092f68bcf023c51d4007800e063c0c48f1e83af075c7d08fa30d7630e228bc51710c638143be8e8908a1145e229844f0dde3a220fdc04f03f645a2209c5e70a824482163c6df115d07ee34b87f71fb207c496682c7023e24240f887f71ed23dc47ec92cd24121e343b8804f04760b1c08f821d0eea0adc34b87730f26088c19b80c7131201840fd8413023e01844a284a50a2d104e20987410cca14444d381008a2f145c11649458b5a39ec39f871e814f148c276855f24c6029a4a1c2fd05ee2d72495c5850b391fce21284ba8e3f47b497f42c78d2e07c496982c70fe607c402780611fb208ec0958223018e144494542c78d2e1fdc0f88f6925a63f64548804f04464b34484834d25161cec2cd9209256e0b1c33a871108f23ed47d68593009224ac7d7871f07f6222443f842a925712943878fb292231bdc6bf42c79f9e3f0c7cf8fbf1f6e0f142c98d69058e35b2484d2fb251523e6274822c91eb39ec94548e38b263d8a468c593009210aa457ca1f056d21963cb9310903f163c2c680348fef1a5c0f887f3809e088c330928a8e3f3edc7d7847f1f591a5e9698001009e26240f880610d2e3f6454887f7270d1a5e02781f100c200043f984a3103e1c7c19f869713124a3a40fc1f11f52088a3f9c4a30fe607c4030881e8fe7000425181f1009e018443282391fb20b8c3f992c490cf40d459483c521b61c3c86f4865844604ac19f482197da0bdc614481fa26e16b23fbc67d25291fce33e869c8f77101c21e833709c11c7e02792c483ef197437b81f68d8b1e5c67b46b38a260f8a31dced50a861d0a31cc053044518de8f8912302951876376867104ea1b82207c091081d0dce0d983728a9b1d442a646158752173e1c183788af743d48be44db8b7216d4641424180a211520d6c5870b55000e0b2861302ca000c0d683af03c5000e8a481ad00c215ec0f183d907a63fec00180d704820eb4a12400380c2032426d80028af706b4030857b13d6035a2bdc4db0bf218542f9454f8f1a01e43c7414b807603840a5806c88b30c3486d441d904217842cc43698e7a1a7a132c54313e5092610287b48223025c132811104922f840aac6b116e504460aa809704ca0da40888781022a1072088c369022a24ac2a781c9012e1fcc1328369070a1dd41448db51536350c624816b16c60e2c1c8838f0f1e181c08884588a9f0e1c04b8265049235f42a786a71af5153e3c08387012e09242a782651ada35f446d86af1ab9153e3ba875f070e025c4e444778e8e3dd21b4c26506d10f2e0c281831cae03fc01880d308ee16c21b4c1550fe6025c1c283870f020da465e8b8719d205ac6628cef03920f2c468863b0aba15646698cdb1c263b3c67243cb997a2e1c674816b117a3aec2bd4369870e05543038775012e1fcc6748cef0f1e0e2c5c38cc5039230741c28cbd170e05ac42b83690e3e3dd2124c09702aa1fcc1c283870eea0924132854f19de33146748cbd039205ac2e786070f1e0e2c30e8a8b07961c7c994886e8c3b0e1c93d45cf812e09941c2854f04921fcc2e7460f836a060a2e7ccbd19d205ac3b487811d9215ee4318ce48a9f0e1c04b82650512153c8b982490fe635cc0b583130ed6294c52b874b0eea2414916836907161e3c98892e90c52035a2a7c74b02aa025c3f9826504920e143c08115083a24ac5a08dff168510764318dbc85f70e343dd863c84931fcc124809704ca2f42124c775070a025c12482fb0ed210743af8ba312e225b43598bdd27da0c5a20ec09704ca2ef43618b7284931dd404b824905f71d7c5c342498eea0e1c1c28097049209945d18b95071a1d2c3b48e6d22ad09963ba875e84931d7c5d841ef8afe16749d081bf2725071e21e8608837f1014964410d896a032e37f8282812f00040e3892b02aa1fcc04b87f70eb20e141c380cb137e06fc08681e70af607bc30e8fe3038a072458a41ef8eb20e1c5bc8ae5039628ca086c3850fe6071c06581bf02aa1d644958097137e04cc08681bd02b620645168248821b071c09983850fe606fc0aa87591256025c4df83870fee07bc132810d05f63c8a0dfc18501fe00c40df42fb82d604f47f18f9902b203bc0928eb5231e00ec3e1841d05f61b1465f42fb85f61b1466642fb85f61b1403742fb81ca0bec7a5441d80762fcc5fe8f8500da03947a54265812e092635f8b7a821b332c3628bfa819724ac0aa8387021a018403180cb02b60922086c10d038e24ac04b854e821b025c13281c7021a2bec56786b50d662c7a086c10d083915ee66f8bc31635153e5fc8acf0d6a1acc671441d812e2d7c0e38acf0d6a1acc5c24265838e04cc90e80970eea1dfc56792f90d663f14132839f8f1a48248a04265877a0efc06b41c7812e07bc3608bee837f487c0c18e5701a606d494081b3198211da04bc78110c6207c0aa83870c1e07bc3ac88af147e290c68180971ab61acc61186b51ad1025e1c3860f03de22bc68187f31f2a2cc45218a3f103e0e143bd854f0ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cf44234d3d863634f26a5c5f90f0534f687691409a7716d46234d319af21ad46124c5598aa1ad46ee4d2d83ba4dba68ac1e52831342e0b590e69a0f1d442c28244876b0ef406b43b387660ed406b4d0382220ae267bc6030b32111e3018585088e167a31cc2b30c720ada66fc77d0ca932d62c08cb4995f1adc6574cd1926e15244144ccf8a920b6406b4ccd826e2512660c3a31e0132e611b86a099671c2c6594baf875a2eba65ac751210532ce38480d6996339cc80a4caf8d822db4360875915ae316c0eb8115188a32bc0858b04995f11c49d04c6b98d636fa656c471275532ae3608b6c99031b046224c6b99e204545ec4c698b122b92620c5590a3130ce1538a8a983b0c844984bb3a0962eca381c7710dc11c06380870301ad305e100828497e7395c1a54bc987520e0c49b8829276a258a4e3cc810bf6271c64048bb9176176a5e3c26121392f0e1d68829069a2adc1f64bbb9cd216a25d7c34d05352ea6892878c974f1bac2a64ba5883223ca5cfc57f15c92e7638a83cc97371dd43c64b998dfe1e4a5cbc0d303bd153e31480d687b31e641ec854e96f32de45cb84ed09d63dda5cbd0fd09e23dea5bccf7d221213bc87f4b77875a509453f4b638c523aca5aed2d925d2473a5a3c62101ad2d0e942845096830ef44324b3186160aca495c6230c09006e00d892a881f006c20745e78036179a4a2c01b1289207e00d881e9393006c4e4471f80361c7a2a7c01b0a9d2ca600d91cc9633006c58c4b1b803632c214dc01b05352c5600d8eb095d3006c7854ae580363e221f7c01b07dd2b7600d92148817006c2054ab7803639c24e0c01b138105f600d817c848b006c12245118036144254ec01b1c452a4e00d8fda951b006c9b34a8b80364472544c01b262929fe00d8fba801b006c0064079803601e2537c01b1f3929b600d92e4854f006c1534a67803647ba531c01b25390c8600d832094c3006c88644498036112219fc01b067d245e00d891694bf006c9514a5380363baa521c01b1c95290600d8ea49243006c4904a3f803638aa51ec01b1cd528ee00d92b281af006c06b4a27803644ea01ac01b0069161600d85849443006c89b49fd8c021b1600d86c493d7070c1e649e7839239524f0c6f32329274650d8725211126f63118936936b006c7c68fda85bf16849bf4287850e0b7c16e878c935719a498249a380364f724ceca2503ad265e00d89b4930f4eac851916520d5261689084131a951b9e33486ff0dcd1b1630d86c5197525de1c28a2092731cf43c486e090e309dc83e8ed4904702c47a880531d311a96352837526b91a9637584d70f121b8a1bbc8230e760dda19aca2506690dde2fe84d71da24dec2f94335866a1d9c4388d8917760454601433592720ddc311833486ef24e431189770cc61d3c49c86a50b0e3f243a084f50bee0ddc03549779272188c6ca83358dfe0cd43c946d78bf21b5a197c32f0e8121c64fa8938865f006c19746d78036185c4f586c512750cd636b86a5076e0d5c4bb86a5076e0e2c49c87670e561c84311898519a6328c60181ad023e0cd44288871078e1ab43888cd10dfe39d24c2c93913ea26149e48d8a930b24e44fa89390c46161c35283b707161d9c73981ad023e261408a85b517762edc7fc87970bf240724c2c7670e561c846c48d07066a213c4228327040a1adc7ea8cce91d317e447449778dae32fc36b893913ea2e9408a8d5892db188c0d6493f8dfe4cca49dc617168d24e63b48a251b221b0461749358c3e352a497c3b90e0e1e3236bc769125e1b5c6c887671b1e1a941d487990f1a1bfc3568d8c8daf1da43b38d8f0d4a1b5c6c686b1185d24be3118e290d49249637f878a8d2717ec349491f8bfa135c41185f30b1e05fa352c76b0d4a32b2418c6ed0f051a96352876b022a2e62352c7690ed634cc69885fb248512ae3c7878b07161bd41b3872f0d99050633486ff137a1b82033c76922a1018e19e81f880c308dc34f401b944a006c53689768037006c3608a6680374c9c54486a50282006c1a6899714da20c44fe89e113a2279c2da913511ee23f445588d51e9e1064033806300c212aa418c6c1153a04544b646a59062249453686a4906320c436089fc906304f40a0835914da043c54e801b075a4c8435a8a928d4b24bc08a891e8a6b1d442ff881a8037050400d8499944a0d72067c52508c103362e684de80cb17340b94027871a4bc4899401b828220c41a886a5019e006c4d5899d0d52268a00dc0270036033c11180cd00ca01841858004819f1a940a0883106a2033c4d586ad1345033e418806500c61b0429a834b0716033c4c2814110620d447f5806500c23f540028add05d24012067c01b004e087498d86f100ca018c41886c10a6a0d2c0a0835109321d3c7f580cf00ce1d043408573087a29fc2d78587210e181c55b87890dbe454c56e46a59062019c03280630b5e29bc73d873f0d4a1e241a545358e7e29ba24cc14110620d445338499130e14d435a8a628a6b126453086bd14bd12ae0ad8535095520c65128830925302e403749078f2e1e32418c35702830504483883114da24ba483c1410ec6018c0308a8902be019c0328063127e24e448389350eaa1d4c494893b06924c943c486a4926b4c9c49a87692111241e3a4806700c6289c2d889290b0e44d448389349467) (ReplayFast.packedGroup 6 0x1d143b68311109634ec19343e1858e2e3c2b283e1000232ba432c56514fe26d43108865144d2e3e1638097171e31f448088d2971f0f841638759190a4e1c3cc8e1316c615b255ecb8f1d361d9c55e43e187c225fc1f082c71c260f841638ca50de23622652ce4b07c21d1465286ad0d6e3ccc6ee8bd91af21d9c810838b10c61dcc5d44ca587c2328e16390b30a7615b21f0c2c707c229366428f0511a5288608a8caa87c30b1c04b8ca30aca329497c86f10f8a1d3c33083e10d3a25745268a211d21329616387590002320c9c34ca3812e0b1c7258c8525f21bc411c86c11b1e19847524c858eb22b5c640c6b71956045464047c58f421f1465d4c8388e21e8430d8cbb0fde16ba5c7cd17194a04545c74abd957a370263ec47125f219848db816c86d31cfc4d4836898cf1d543a98d2282f30e14018801f15162984137817901ad257639c895c9867035c7138c278c5616aa12bcaf30d224e4412b8fd2983b16d469f4c018eaa329a5f3c75d11ee22ac84485950b7524ce2ba89328d7b34c435486bd184d2ede6768ce28e530004238858712ba400c39492c29717181c7c949c7a066212c7c848ff870630ca3f8c751000215fc23890f125862574394c12d15c90b1e1638c348b7304b46b243178bf22f9a163c5b912fe271c6008759012e0b1c1ab86bf0b72198452d92f900021bc497e8035265608142c2875117160c5c88b8e230e8240cc56a80fb1096211447f8d670fe21ca25c5c66114b63072163c0010b72271c60086f10cc24bf452d8c1d058d1c2e2ff893c858f025c2dc89c7180219840b486f125f24cac97e800114b6161401a83870ea21e643a0939d01f613943cc838700022d8c2d582c70c561c2c06b4317866a328c18b8cf896f70d644e449c7938e25fc2dc49c78d7e16e44ce816917160cd43a288f10eda22844258b7b138e31f46338c85190612fc81989a311ad2dee35f85b9133a05a419a87450eda212c47888a1176e08148198c03221e331c5bd84f7208612fc6654bb7933a3a245d9c77d10c52e2e35f8b8a973f1bcc2a64b278c2e0dcc7e041698cc205a2163c69f23a640941634a318ea22e7a242c4851df2123488245b9980219842dc91170d7e0cd49958205012e1d1436088a3a05e301a2dcc5b90d7e1b0461647299a6a33e44518b268b7330042dc86bf0eb2025c19a87450e5228c44df8c67197e27564ea8e789463025c3948745000228c41028e890efa04543628bb28e530cd439449d193a214824d1c2051b5116e66008dff0b7216d488b87450002025c51882051d121df44d18bb69bff1afc19a8c01012e1ca63948e9b19451ca619a872913a308144e88da98832430a2cac59513a1357e942844e995f29fc3d04b8b812e47ca518c335022a1db45188b8a8e532b5408a8b8a8b2b1ca42ca4c2f897e409a600c75903ad2f9e39d8617244624ea5cec33700d62d7e38284de960f3dc473448539abe29323d8c2050a410e7e28891ec812f025c1cf87218d82300221bcba9086e1e321cfc721073d1c963608b5e873f445c04bccaf012e24041cf8b06886f0b8c1a5439f995e025c1cf843d0002110c2198a630f621c94099921d17ce10da3d8c6e91b5110de3928c5710a62a9c04b8133243a32bc1cf80010a421fac10288770f6218ac1da8caf012e0e7c3928853154e315c29082050fd621dc3d8860712ce04cc00084430866298c8a08c2f0e76144473d8101094605940ad8437037a2e72617c74f00021a0c38f8771046a2ea23d8c1331e1e45f4251868302b61dc40de87b0873f0e7c583c7250d82311c0878b06873f32bc3048725012e04cc90e839f17cf1e8465d83bd0e190e7e1cf82050e4a315c290439f8e4a0e7a553c6c11ce10e7e04b8133243a32bc00086850d121cf4333917d0ee218ac1da839e91a71b046c74725812e1c86657874f00021984238928f149a08dc19f90c3251612ba21bc4370e42234c6e644378e8a4224478881d0e4a230c2eb8aa688131bbc21b4097986a32bc3a78001012e15fc8538409087237fa204c6611c5505a62229414812f2f9c35f86c1185a025c0b48c30812f1afc3608c2d012e043c73a41698d7e0cd420c85b514361c948204097826632bc00087a102d2186c1db80970b561b143be8408812f1d3c37790bb012e0e225f3ccaf0cc21d1430490c30d0250543b8877d0de22d8c8e884e103d61afc3608c37185a30bc615833517ce15d425f80670c0e24dc3c792371ce507ae31181ea9a77081469d4eb1903e17ba66fc77119bd3aa6378893c9b5336a47ea4ea587c22932623c6ad188d3a368a0928f1d8139d635f8afe9ce71afc7114c018d5a30026d7c0331b5d34ee34286890e764ea262bc6c10d5a34ec62b4b1b8de22c6a583c6ad160d39c63568c269cd7298c8e54daf8062008c8e886f11b5d39a611d82d50565363e3568d8e9c9703542b64c358d7e30d2715d3a90d01388e3608c209bff19842258d069bcf1d3c331928e9b5f000419f85110d0136a63a780010cc618249478b1b0e82110c9549279210e150c3704d89887e36226c7cc0116de04546234d8d94c624c26c4c6811ad31cec2cd444980021a24341844b0a2110de0008689086e11226b3c07d02bd3596332857a81a7034c0f14d63877e18843c74d5f83f612ba4b0c6f512c1356e6d48de69ab346bc9474847a152)) (q (ReplayFast.packedGroup 6 0x19740b5896885f7072417d401b96d6006a651c6e9121208f2648ca7f07e5323e304801899170bf47b643c18f2e1bfc9dc8925120e09c41e04c858dee26d2641c747231532062a1878a98ff2e74203806a96bf2d7c372470397f21c143814c738b1646ca634cc931b4602845e643c18c420f02630c76b0ece355a62ed14b044e1e32628d0130f15313637086e30cde137a623c58b0b4649043c74c3d830606cc0da878e89b3136461dc7050dbd072e3568d228387070c61d81cb17ad30ee59a81c3176130be3d9876d10de217c80f4c2381422772606c59321c130263348e490da61a7a5fec37903660dfa5e5cbfd15f12aae6e48aab1a8528de4e78261146d07168978bca838707140e18d7697fb2d440e48b3491334b2444c4bf98e0a48fa5fbc7690ed635225f7c7690ed63512587c4d5161d11be23786691ced2f9e2b684a897cb16941a34a59812602345bc8a5888eb11d44ae4bdf9fba00c42724bd981420a625eac66917a7385c63480348b8b19a449844538062114a2e0c59d0efa1a1a2dfc5c1161616fc58145c18b8a170462c4bcf82ba28325e5cd810ab2364a5dbcbb71da5052684b81491f492efe5df868f0d22441a5dfd0910d1a426a5dbd091090e425255fd1a91c7a0fca147d0591eae0a3c83d448181a2078223dcabf08f6120477c4ba1888a15c25c9cc3f097e314a5c8c6f31ec92aae1308c9288f72aac23d8ef2971f0b6438643198a22363200dcf070632111430186ef25de3fbc029801b281202b2170c2e105c61e325c6c091170302348064b7d887e35a43434b779e0e1114a04821b00352dbe048808d05712db640c8ed28c9b17f4921441b8c9a49b420d82cb2341246e1c688548e431c843a0444786325024223891a96d711144d24b65841e40ca5b0c20521692c9e15c8fb105752c2625a81ea8a9f18ac2a74179805205e257dc6611ac92b3e3cb93ca957b0ea45bb4ab381b237da3adc0e90eb52a2e3cf8d2c80c319b40304871870a21c2526c767180529062fe921a8b071e5c6b144358b0610d24e8c74b1ee9271e3b590b6936b1d9c7d349a39e6a1b824a1c059240523f601e8ab291a714cc6d948af871642b2455c0d123c9225e0d0889685ab0b547b348478dde3cea135c76704d51fc60cd8f5a8fc7053c3f142f98a620be23f5c6ed28191d6e2928b088097022c02547298dd24aa226dc4db254905f6932817c8e4b440c54544db98fe136c2df8c8a8e431cfc593935a8cab11c42bf92748ca3299c32845e987760ee452045bba1563f022cacf8b0c5229fa215c3a917510f8604b8c0c860b05b48da91c2858f1f14215846d243a12c40a9931280bb0a94058401987c21c841f0805d058e1d6456b830507c21c946018767012e00643608bef17f22bec2de8e9a80330b1c1f0875915ae3c14601874f0ece006404b87450d822fdc63e92530e522f9420c8c2f17f5147635686c116dd12f635693a287c3017436082c707c212f435b85ff0e8a0c1462e8b6d0b32384c48288f10ae6160461e91b911423a7c6268419097e417c89e43e187c21b0462386c10d5a04545b743e187c21b0428e8b69021e2b8a28ec11502162c021f0cc810cc2017400c87450d820f8425e876d10ee212c81982051d124cac3b8877d05ea19540de851d022a2d944a182628a3b2fa47948c22897b1da43b386d718a10f86360809709790bd63cf925680bb0bd439082c700ba147456782f580ba1b0435682c7012e0bd41f08c5b05eb0bd4163805d1e921df446d82c685eb025c163805d0d6e1b045b6810b0fe22c1211cc4bf07c9017611c805d04721b045fe85b517f108e64698239058e3c14640423991a632043a786c100320b1c04b8001097a0bd49298c7d08e2470c0b68419088625741718239005e2b942c38595188604545b545958e8a16d45b48be9187616ec62044bd96c2045460442f58eaa19843a782c700022b5486294050eba1fac102876b11ee23f443b8e8921860bd45d088ab11aa1dc420c8433257e16545f387411b762f2c2f488471ad50f8621f8c0f18c21d9c4da4019803225fc3ad87210eb600641f082c7012e1ab4457843f15b2269425e87690ece375a25ec745136a23c45c88d1f1a2231cc6938d1b114212f2457c6ad0d6e0b1c3ac87451e6637745ec8c990ece384c478919b114213dc4fa8d5a8eb700641638e131946006225ec4bf09ed00661638a4d058e000421586c10d5a0f841638019180612f45db88af0eb62df42da8b808eb71d9c3a288f111422ff42da8cd509ee2a3c25f8cdc897b006402ecc030ece1b0404b8e9b17dd006636086ad07c20b1c4d189d100ba00645b4405d8ece16ec5478dc48033025c163854b0d5a1b0460483110eb61adc23c87450f6623c44e3884f1142011c082820500ba2af46dc836b191e37146cf820709ee146425e8018957b0b1c55e86612186128434e853d0ad92af635b82c71b3a32346e08db7151e13dc25f8db093a3268c1f080b3012e27445c6915517952746360809718121d5486294051b4232440508e1a93471ab42a582c70e8a268c2da89d1022a2efc5ea8bd3151e23c45e7859321f527463b38dcd151e37824d1c115157a1ab404b89d10eaa1d7447b88ab134650145ef49a38a42268c2ca49d197222e4c3b389d0957b1adc04b8abc8857159464187c480330064442842a936b) (q (ReplayFast.packedGroup 6 0x3af42418ebe890f121c24590509d73411475c849b208d3db628894149ed3174444b4f67990231c26ced3a710da36743a793869da34e3423a938b213e31c26ced3e117912a8e9498aa288eb317c9c58c9a841b1adc84f820c805b00b423a8bd293471bc433182771d32268c7688d9c9ecb3b7c5c74c7985e231e27adc2051fa93d561798c7984164bd491392bc9737432c1db8b9a97d72fac61282f318f12d067c685831682035a7a7c01d00fd3d2e10d821900693cf601d806e9e770c841c04f3583ea417228fc7710a3d3cce3ba8771061a4a2452f82b8991b32348278ce09e63015c02a8b269e471e641d48e729e1720b439e8ed492d3196c89e89691182227c38784f291fb10fc74c48258e9e0ddc331827714e223f4190882d104a209c3a04b03a09245122decb030b8616f46214b03960216d45814f018b46461a77dc5a1230d3bce10288d891f7148c27588fa9d4f38141f14e9d9d4e053c8ef814d1d393bae13882b89dbf03541854453803e114a2c2c5850b353b2638a91129d8315249604eb7a12214c484c4a37946e2b8275ac74b1e792fae17e82f717d53326178906c927309cc49c41f79bc6373c66481f71bc92c66221843316320cfa752cea51d691fde3fb8f811fc13ad63788e99164d3ace3a7873b0cca379e5318de700692c6609b8c09163208ea758c6f10436112c3444ea58de2199c10c86869d37461c5dc4a1f943e3ef211bc16d046e11c43a792532006333419f4bdb863e2f6a74bc3f5067d0fb63cc83ec9d1f19744da4e778b021d4483b90ce9ceb1a0434180570e3d39268dd859c978734bc97a8d7e8537160c14d81dd0f022f0c17a4ddd870a43326e5c20f18c535d635d8b729adf2f8c686c1151b9133466e3811517c1326608a8c489903324c08a8b7498d7181c4e34c1b831e0a6260bc16b19d11b9e0b5932e87db20a41d68cd10dce2e3c0f083ec98130c7c980443b8cea10ec6ca49c182722702228c32b08a2166a5fec6a719e915ee337857a97730804a054bad86360edc3d647018e02392215bc091011a0ada2c4c589006907be709860303dd2c3e2c28598955349bc90649fd95d23202313c6271d651b8e0198aa88bd34ecc0fc90a289a31bac1c282771b9602ac47e808d06421c945fe85e919da134437149878dfe3022493c66909cf1bfc9d9847109cd174e2e989fc86ef135c76a88710e760dda3f5c03103011c866b580a900321d648cd86690dfe464c4ce46bd896a096437240a98032249c4c38097015112f69f1939281531af435b8d6b0e8a02a408887eb0dda2c3c25e86c1183512f63b58c2e81531af435b8d6b097a1c8405486ad133a32b464c4721897a1adc6b581c90d5a1c844ce40a98d5a3ca44ce886f0e4223cc44e80a8961f072c35f86690dfe464c68644bd9ad61adc25e86bf0cd21bfc8c98bb8930f25fc493c0191ad61adc356899d195a31aa390ccad1bb91af600c8721028235ac49387eb13ea261c35e49279ad61adc0a089271aea2eb43908c790e8a23cc4fa84191ade1da4620492792fe1c860a08d6b0d6e1c845d6461f8f2e187a1c4c11107111c864938cc28c3f160c676878b0f1a187c1da43178ea2160418b8720878324fc1e041cb812e072a054c559015118960988624927319b460b44d98cde136247ec66f161d1fce1c389968d4b1d243f945b98cc216e21b8c37112710dde3528376892f125c47e41419ad6050268fc79917f105063cc8759012e00649c38d1f0dfe19a40fc878d02821b843bb93849ce748643c74e7185e641b268dc6ff19751fae13b87eb1b3a007c01189a51cd21cf468d882c9cd33b5431d84de99830d346604e3da27e300a715c47112ba1712711c6b70d822faa312c6250b5d386e17283f294b3505c4d0447b88f629626ffca6f1d61379e09b83449b1f363c58340a781be029a589d40f1d32379c6e64aef96262bba69ec3b71a7937de18187991751378639d90d29baf4a7c5c788289b9b112c21c83188b8315fc9c993a102664b2457d84390b8137161a69006982f0c7486441ff844e3e1c142914b182e07fc74785a5069537061a68efa9b7720a42c18cec85370eb414d4bc9979240aa6dcc6f10e9e46526dbc31506d936ce1f98303175133765b18cdc92773e3437f80cb127627ca424d11f109136a637882ba815310640544da181f61d024d1c38504ee268a1f5c4d71da209d401a881f237a0faa6cfc58b250536763f580551b95363e7b8823516612fce5f98a149b1b09e447f4d899ee2476a6a5c79f1a9535e687783d506f135ae7ea80189ad3368c0508c929acb069475b4ca784ea268a410cca7104107f60fe8511018e08ea623d129188e0d2a6b1cd39097e35224c2c091011a031c79846e781a20efc5d44413930a01aa0a0c14108261b9a6adc6ff066d3516a078cec85cf0ef41734d3b9c960c2a69ac05122ee4d8a698cb4d097e2cfa696c8271cae16aa693c53d0a761e42691cb73187e02845f64ca785fa329a68fd0a318b5346e41281809a2f35846bf84bf1ae5344635d8c9a85ff461c17f4cf982822e6437f8e9699db1c1c38280d699c70c549dd4cdd8a9e2a4a66ac6bb187d332e62486bb1b850176029805c998f08041434cbf8f320ebc9884cab87aa2ea2653c2f318f5329612c84b500d5322e2da8753191511be60f86bb1aa511ae235846e96d7) (ReplayFast.packedGroup 6 0x222c2e6935322b6423a519c0850a62017c00b819b01b6063c89681d1057a204456e921103623d0c7d248978c5a063484b80f10a62005c44b85cd22b6423c50fd35323d639324fec0010e2a1c3c8428ea3213527ae00b81b9035e06d47d2902d1fea06247f848fba62e4a4447d403f807e0542452d097002e0112248c6c91da501d628390930a46005c23c84a31da603943fc88a7114a48cc3ea8075057a12424f2c495212d27068af8ed28ff313a428387f90abd100e06c8017241e100c3e19099102628ca4a7d07b15664212474c4a11dad223e84a8ed30936425a230c1971fe211844064873a2ca16a2399d20f01b21cca299c533142120ce15e80d6902f13a4277822d1ead1f2e769801700e6483c650824724b23d5a385d3d51ead1186443920708c20054918440381d2005c01c920f0f7e1f0c9148813014a100c8a784e90e1512466509251048d09fe1859084829b0f8c7ab41498d4e1ab45ab4143a7d21722022c48b07fe14ac552920e802f011400b9095029a40b40a186452132425c09e807b211e21cc252909126a6222443f92d3263241620a1d097029a40b40a191791f4904861168b910f5d005e00b813d2356011200bc017024205247694017802e423c09e824c83271c3c84d4121829a40b40d58017211e04f4248813b003e048484b814f0f963b4a090cf57029a40b40d5813d0922010496d8ff5031a185c09d802900f2007c06f854b2122017c0909093073611e403f8bb68243053481681ab027a010496d8ff5031a04ec0768031003e00bc0c9908d033e048483d82d304fe2ca40ef4193835604ec01482d71242064c3cb89fc8ca70b642a1892c8923053481681ab027a07843b2897f0853025c79f40a78512029a00bc13d002e11e424880811da5005e00b804590663b4a00bcf5709e20114979801d009e416433b8653210a42844a388170f9a005c214465389e201140a6902d00f2194c440842f0b26425a439c13d0101194e27880df029a40b409e87cd114e15442af818d0c5a3bfc7fa45298ca621f203cc5290a4e426c03c909890e313c47f9414d829a425a13fc08504fe3a4c144909b01460b444474833829e425a3fcc52321251c4e2d38fa48e173fd49be90928ca7221c70446178e2a421229ac18f0ff204fa25ec71321290f1e24f909686870dd483d4317878e21cc38b42fb840a35aa155c24b1eca0012080cb970556179c496810085e31974642429394c60d0a13cc0c5138108ee6a2870c83df33d4668897f052608ec6be8be11bc607244fa8dd90ed233d43a581ef1aaa09e41c284e90ab240848e2838b0c0e15fc3c985a90b56151c8b28e5710e20df4137870c84f320cc6318cf50e9632745f081ef1aaa08ec6be8adb05e2082c17d9269224e27ac0de81c907162d646f185ff0f2e2b3c474936f143e37643b4906d1b5a10d467b8a67004209e479d42fb993a33d4105823b1afa0bc45f0886f106a2f64149ce051b5907be11d8d7d03de34a467a8be10526378c17d816b1bb227d4668429397c208ec6be81ef1a5233d425e863d02ca05ac6ec86171f1e253a0f7cbe1052637b467a874b0a6a36b466881ef1bc60c5c7de8dd90ae6342a0f7ccf519a207bc5f0453597c20a4c67a81151b8e006c6c4443b87161e3c3c686070dea47141e2871685272f84149838b19ea1d2c11d8d7d0ed640846f1811508750a4e1498cf517c212f4329816502d6376408a89df1b8e227c0c685fb0b0226942fa935d083212d427c8dac897b33d43a5876b24890a4e11d8d7d19ea1d2c3b5829317c21e848108de2852709641b1823b1afa0a4c67a874b0ed62f843d08de311b223c404e820510120ba457541ef847635f40e48cf50e961dac0858b5903de12f46d641ef99ea042c0f74293993a0a4c67a443b92fe371a11dcbe119ea279421d853504761e646938c630d7604546f48dc71b2e1bc4385856c93cb10ec67a8be1070e04546e38799173d08ee67a8be108762b6c11d811518c6371c35d860316ee37a211dc23b17c233d40858b591516253e08a8dc6847708ec6aa8dad13ca33d43a58de30ab2253c0de910b2389253e21d823b1aaa14d44a783870f3236ca4f2c5350476355421d87671bda253e3cc8e728a6b08ec1d48d54847733d43cc843b0476372c378838717c21dac4a78ded11e2228408a8dc70a6a2e7c9ce8de31b5a37642ac8ba509e5253e67a823b10933d6c46c423b9bd208ec3a389e4847746c467a823b1a522d94631443b97c2327411d8d29087636b40508cf518c6170617990c70416212221dc8330b8237a421d8e1e8b8320cc3018c9d0ea208ec69486ef0f3233d44a7874b0b8235526e5c74b19e920ce6688cf48b831dac47691b1218e318a149c29311b108ee11d8d5519ea2f8446c810b19a208145ac883312021702419c83319e936266f486bb18c520ce6f4823b1aaa372c46c46cd841644aa149c20b18c507be0f78b588477258c149827304de0c6c1d186cd04760d0a366cc4b063640ac1d183831b120d2c0d889bd03010a4e6ce8ded12c609641d18c9d18c633d4179820b052620dc41991b1119a43443978ff70d993afe070912c8f9f2e5408a8d1885d730fc66d820b1911096e2f59012840f1f3c296808b01b60b0495d81cf040e096c17591449d7b1cec39e81009d732ff4679400b8112002a243ceb9090e)))) (q (q (ReplayFast.packedGroup 6 0x45bc84c439ba12e005c0a9807f00a2423c479895e8183424484b801708f203742a587db211e164c0608fa502a60e6c84c9353111222348ee88b7129a17247fa809725b50e6e3229178818342441fd8593037a005c7218e4706720e6c508846501823d0c3f687f510fe22e446886a90b910e6e2c9888d116e47142e34339a40a46449a940dda122425c00b9095000606347fa82cf1f4a438c84c862f0a4a069406e42cf83524d2c8c1917901f24e6c465428f82a602020d6c4b5045e010484b801701b6066c0c7863115ce000c0e884e90fb62044847888b26a642442528128833b425c722812909fa423c2c9850109fe13a429f84b5002e067484c81ad1e1a15bc316822f051e263c816428f81f206c48b1864902a63bdc829422f9da60364036419d8b9a005c2d385eb1f4a3fd40ce9184825314fc2b540eda12e140c4b9916513ea4f9425084a5211e1824769859301c6421402e9059048e19dc622406da12e424c769803b002e01b484a849b0c5e01bc3e188b7025203b4712908e8253424c2a1819281db425c03690950c5e3b4c24d8527002e00ec03787c71152157c27489f30b9a3b4c84b90950936005c01d806f0f7a231c31785270c1501b684b8ed30a6e01b42b685370076005c72284e90a0613fc27e85011eae423c24a806f0e661ef40c7818d10c2481c8168ff5240a179c4f68fa5057a0f0c9a481e5211a0d7c0d3839c80db425c769803b002e18b403684e909fa423c24a859300de1efc3e1887f116e02e621786b70b9501b631690971da600ec00b80b900da1ef43e19207118e22dc9028fa501da38e484740ed8c5a3b4c8ad85cd0c0e024c01d8017157612848488eb711a6183484d81a70fde423205cced301da2aec6508247094201748488f570172225c7fa40ed8c5a425c01d8017211e12542c99374814f00ec00b85370a72424c1179090802b4f9c0374003802e154400a8057014e3b4c00190851942398414486248007029c44780a706720a247698551002a015c00180f11fea023c0778fa5001203b484a80df0082005c399920f09d213b49199093080e29bc12d81f3213241ec2938403205a194c167909b211a069c00540a78aa2005402b800301de3e940788ff503624254020916922f611e481690970c6a1c3c38a909b210a2eac16c9093014e0c1a00ac09520b20054144828f05223b8c8424015a12a037c02080a30f9a222c2a8839b00a2000c0788ff5011e03bc7d28015002e45a48bd8479094640b484b90910c6a04a429284630332066c5df908d147e42621cdc46706733b4c00b888f0671000e2a890950082005c84b839b080e1b240018ed30e66483c19c84e90f7e477408d85910a6a119c02b84b1089d14d60208017212a154484b839b0d92000c769920f0f7e477408d859106720a2439984e92022119c02b92130cfa14d48428625851a49e483d45358dd24c0a233c289012a14d4771828e8007154453b80028483101c7969164800742542a8909707361b24020801708ce13a4120811b0fc21fa496888b90006426431785c68007101c12d937923ae3fd42e691f113de40b40cf80032119090684a839b0aa2101c23384e90b2209043878715213642142a18265175613847ea862525a5119e84a90910a4a154484b839b0d92037c02080a50f9a1f4c44588a90abe1d6c317902d2132119c5748715177e0b6484246c989060684848439ba12e154484a8041002e424c27688711da60e6c23c86c88737154400b8041212a425c84984ed10e23b4c1cd8a77212121c624d87328aa342548478551091e425a2a8d095211e005c84b85510f9a1f9406f85931c9a005443847ab8b4e0572309c0930082005c907873309d2459412d85cd02e63fd229aced320b2005c842824324e5100e0c78633080511362419096834311e422686c90341113623c8407089a45942f285351576425229ac54b08f2223c4318051089d113623c84fd0d92223a1fcc085002e03bc0d28c111e860af43f685e72452243c81641a19da6068423c83f909fa223a1fcc4f5080e45947c7836f089e11343be80571d11068623c9097093642548ad84fd0bd6184c94b4173831a03c43de87bf25a248a40b9818d0342067c84c908d0a82245c490894e840f3e9408cc19701de016c0c780db0082022c00b8e431c8e04fc29a87ed2422463c316922923ba2044487811b023213a42778591211e0144253844f252e0fe484c82070f5528ce09f8fa48f5306240788017212e1ea47268ed30fb6423a299cadd0a6e1fec8d68533210a297c16b90568a6703c40ca87fb02e6173456e8a332136005c07381d1212e456c84780f1002e0cc472686310fc2426444385a70a664242519c01705b20b94842817f21191f6e2038051094e3ce23d4c1951fca425419880e1269a1f8c84c908f0b4e456c84885cd09163ee2198c19501e23e941988ed301c2478c3f187fb211e05cc298c5cd22b50cc60de815d1f4a03c400b807b211e393417cc7a90fc105fe07392ac81bb03bc75540b98a6214dc3168093002e28cc81681a90bce425c15e80dd0172069c0d2908d1f4a0b7449080f920f64214146817f06be0ecc98e8ed309163cf43de9239110e0cc413340dda12e021429b80930fb6036406e8ed3210a2adc52f82f9211e101c8ad8a6909fa27d419b82408fb714c402f87d90fb6) (ReplayFast.packedGroup 6 0xb440cc9097001a424c04580eb1da6016401d80e1020347540a840eb8012423c005908d05a2425c84c81bd0172424402f80eb01db4f5484a40eb801a424c04580e90c6a1f7c45480dd8ff20f8a05cc4a30b4e2f3a004c00b211a0b440cc9097001a424c04580170b2600fc76980b900b600247d280c31eae030447c800d21260ff40248017084e21f444188790fce131c08d85cd0312395c7fa40c389de030a05cc00d2126022c84b800b211a0664168803f1da602e40608f5701b613bc6c29276818311e440c40b9801a424c0459097001642340cc82d1007e3b4c2c98419213202e407480db01ce42547ab9085009a074c02e887d110e11fc84884a500fa143c82c86890b3e252202ec00d21260ff42c9804911a2109c33b84e900ba416205cc00d2126022c0cc82d1007e3b4c1fe859300921f644408817084d00fe02c849501c2475401f400ba12e42640de800d212606ec05c853b148641ec060908f0092164c1fe80dd1da6058c02c849501c200fc3de87bf246621e443f842709de3d5c0468a3f2136002c2668195032e17347fa8fa5030e03e41d9836481bb425c060908f0b2642640069093002e037484d82ad147e3d5c04784ef018603c47fa40dd8182423c0249099037602e429d8a4320f606f400690930596037451e808f011a3fd47938f57122a13bc48140dd8e224212060c0b91382425c24f80e1007642640dd80b90a76290c83d909702a21efc91493d51eae063c0518ab30512421416b83068173425484c80031eae023451f8192816b425c23c8483141a1eac84840ab90323d5a001c18f000501e600087150e1e4214667909a80db034484a8ed301ca0164036908d034602ac03c8a5f16e241ea055c617212901b684a82e5032501967a087f511222bda006c00d1eae01b402680ab213201947fa9097002e02bc2818507212a423c247862f0b26171c0788017116622c48ee92071c9a48140c480b480db02ac84c800d1eae425c25a8ed300da03040719095210a140c076805d2122122c00b93d50e42423c2c9814326a502d67d287c1205902ae05a800d1eae425c283908f0b2601242819095091e142c27480ab00ca3fd407880170172416406e8e4d0fd2221433b842e81bb062481681af031240b482c9097211e164c70f8689024619dc6e18d3f003205ac8d38db0817302d40068f570a06425492c8616816b00347ab80b3016a423c024854100ca3fd40788087001a3d5c84b8017051202e4011804d00a6137c8eb8ed320b217343638059092a3ee48168ae9057a09c483d81ed04d220ac91987a7262e01bc1fd909501da424205cc00d015e3d5a05ac00d27e23d5a055c065001a3d5c84b80ab0bbe037405a85930171037605585df00ca00347ab80490173423c2838f5112ee4d0205ac35f00ca3fd40068f57002e02d481680b90ff648cc06e93f1211d037657480ab0a8201940068f57002e03747699317212a140c322856c81bb024c02687af045a09bc2698321232d02e657480ab0b9a0d7c0328ff501e200347ab809302ee067c8468a3f05ae426c842895b097902ae1af854100ca3fd40068f57212e005c4fc908f0092164c05a902d15d202ac8ce8f2109c6424484a84e90a524d1a05ac0f103123c5c8d640ab801a3d5c05580af0046404a055c065001a3d5c13d907b212e15044fc908f0b26024c70f84d5016a1cf41908f37009a02ac029908520b2090c1458be8816b09ec1c0882d06fe28fc16b83a5248e1dd419b908520b22fac8b8820c80cb00347ab809300ca42642a085eb036a035c4898183005e007c01880fd015e02b44d387ad0a1609bc1c28a3f05ae146c31c4065816a00347ab84b500ca425406090970c5e181c11685070a12423c70f8593178a192c3cd80b7979a1b045b440b5801a3d5c25a8065212a030484b862f0a4e005c11684e90a0e423c0248593091e02d42af88a71102224c05c40b580ca425484b800d1eae12d4060822d0a0e423c247804909d21ebc317852702ca005c05b80b501d203ac8169085059e0a7492c8fa520f641640f68d650afa22ea060ced301ca01b2032c00d1eae12d472285370a06019484c80c10bca08b405780b31da601b401180e301c21384842902d0dda08cc154916313d9030600693431ead019628180930bd606d412d8f210062008c33791cf016233b43a1400da12e005c006902d031e06b400190990a6e01947fa85eb22b6423c2c9934b1f4a03bc06184e916fd0196006902d035a42640c78003212e03c40ca8331037203043f28fd10f52423c407915b23ea0192060c8110a65003684b8093002e003476980d901824244245920f01ba3fd40c687e302e6000c298908e81bb12d4006822f213217ac06081af104e4d2c2d640c1896a00341179099035e2ba42a08ed3212e024c20680c11fea17ac52788270302060c9a5801f01fa09ec0af88ff0201030620680d9031a1f8c30981a1211d003684b80171c8a03042068a77211e164c19c84a522ba04a40ce828f1f4a00347fa82f9129900368ce8669012606a400680dd0e0209ec52e4339818229dc847853f012a425400184f1031a3fd416785e71f4a0ce484c899b149e17ac28f892f0c1d0ce606f852707f1037627a8093005e007c07f80fd0b562f5452740c18182423c3ed80dc8183424484b80c107363e9419c80dd073b)) (q (ReplayFast.packedGroup 6 0x26004800b212a18cc074800d212614b40cd808b002e01043ec9277225a48840c48ff500be002c01f908f212a03a40069093001214b40cd808b002e10140258a6b1f49012e00580031eae00fc8478055015a0a2404680f91cae079401a817d06be0dd40f4826720f5010600580031eae00fc84780550022023400486071c8a0af40208fa5009a017c02e909b058a012c842405f80164254848844d001a424c1ff888b0016033c84a405d880a49c42a3869501ae16943a093df026a145c19081f50649013600580031eae00fc8478055011a002484a863301d2066c303800d002e20440e881d503120bbc05686b31fea421414e82a501f2395c6ff8a170bdd010615e800b0012425431980e90336005c0209085027e48444088ac280970af400580031eae00fc84780551c8a0b44165908d20f63c0c14e85150a260f44184404181de002400590950c6603a40cd801705de075440892111e8100fe008800b00063d5c00490950c660034849801711f62db2008c0090016425431980e9001a424c29684790022423c02483fd09d6157c4538881268a425a008c0112122002c0018f5700124254319819b001a424c04584a31da6016403a83e2802311e400580031eae002484a863301d2003484983ff0022423c067888b114e0372008c00d21260ffc004800b212a18cc074852d09d6157c453888b019d002e84b800b211e0034849800900963fd402e808b0a5a066c008803f1da6010402685cd1cad017600690930116002c84780090a5a066c008803f1da6164c1fe801708f212947b19090809b002c8478009212e164c3188017009a22c402e84790b8d017684b804d1162003484980090016423c29685930c620ff400b87f10b8e232423e88952122131c29c92a6809b00348498009118e1fc2025c0f1031217447e88f1323e1004605d800b00223b4c0258ed3211e00240de8017212e058c3188593092a2ce474f8b368097002c84780490012005c23c806f0f8622dc84b86311c49004600690930016423c1fe8009002e004423c84a52122238c84b401180223e9402580f11fea06c405381e4809700447d2807d20b202fc05d800b211e00240cd800d2126005c026907b059a0b2c0f6908d2136012c3f7907f1026023c046862d27220742026c0111f4a013484282bd0016423c00480170122017484d82d1211a06dc46e909100be287c84b405f831e50047ab405d801a424c004852d156e41fc0d8862d1fea06247b4404d85860afc162908d20f6426c04887ee80230034849800b211e002409f80111da604647ab881901de0034849852d002e11e42528065212100468c787c32422204405d82bd0016423c02480090336005c034806f0296097c23c85390ade18b402e81d4801700240cd80170016017c7d2813f2422463c40887c300220af405d81cf0786457c769804d02950046004805f1f4a03bc0088479001a424c296819b0116005c60880e10921017e005915f1da6017c7fa808f036201ec84b40a7811e0af406b853d21360b441658343211901ee0708059001a424c004852d0336022c00b8631014e20cc75f405f9da6038402c800b001a424c004852d0336022c00b85d10c6e47c490092d12576203415e81cf00bb0f0c026c2ed04fd004684b800b0012066c31889c10076054491a83948017063c3854009837a00348499099212e0024295852321224254008800b1da600ec0a887bd240e169c519400b837a42640069093001214ac8488523212a1294005908f0b4e010684b8593037a003484980171f4a05740778a0d01863d5a008d097093e3b4c0058493211d002e3d5807a8013425c84c81bd0012127c769800b212a000c05a8f568017425c004849f1da6002c8af908e8017425c004849f1da64264006909308fa42440608f570b4e081a004c0092136002c8468199212e4264006909301160044769803b01c2054408087bf0f860b0c166922910264214207804113d606d47ab86351fea0a7484a81890fc6489484740118012426c005908d212e42640de800d2126013402f805d05860b34842840f002206d40dc90591fea05740788189017201ec847867707fa3f4446888850fd102e684c80092136002c846804d00be0174166840f036a3fd40c480f103723e940cc9097037a005c84a80030c6a3d647ab8461211e02e4848405fa132017c848805b0e25013684c8549212e06f400b80e901b6039c84a8f57210a02340268ab703a606e492c815d22be33fc82c8689141a423c2b686771c26164c5a2405da132002484d8549001642340cc9097001a424c04580170fb249dc3ea8881245220340208f57011a013402e8189015e3fd427481b501ae0b6484283c503aa18b431a9169212a45642539091268e423a02ec199001a424c045927724521f5440680411eae1f644408017225a05fc16d862d210a425483f84a700ba423a020c199002e063c160817f039e0a2484283c30aa50026005908d0332425c006909301160b44004908f01d63d5c02080db0006046c4e0810180b2040208dc0eb1eae036c005908d05a2066484b9099001a424c045811b1da6016424587d92122478c389411b88f200248479097213206f4028807f02ba169c244909081d700248479097213206f4075811b1da602d4076411b8936122c84a90910a1a23a2075c00b211a) (q (ReplayFast.packedGroup 6 0x5e0058017049a1a1434490c30cce1dc490492cd0f190116759823c808304446d44017801635ac512824d0d1229943be877f11b6005c850803b961631240878c04802f0c3494f8996801707ec0b6804f007619fc0058091018a031c064940f0e3208ec0888b81018e1e64414842b0135002e01d867f0cfa10cc25192d3001607ec0b68a25067e3d2c0f980170dc200fc18680151e1e0b9c2a7403f8b2a1b4200bc03b144a10cc00592d3087a3d2c7a8833f03e607d433e84a303f605b401f8041147e37cc17285af1e1e08ec98e87030f323f2430a8b5d0032005c0f74041807e00ec969843d0866002c7a58f51067e07cc0fa867d087e128c25381fb02da28943a78045256e055c02085af0c0e07bc2e7874f0f323f243a087a108262d7400881ef03ee15643fb8154808b00fc005803b067e07d40f985cf03f610fc5128a5125a610f433e84a302da1d3c02287991f921d043d084130f1e26cc3038f0102ba06f40f78011267e07da022c1f503e61d3c020c7991f921d042098018807f07ec01d92d3087a10cc0058f4b067e07d4251816d144a00fc3948fc904c900fe00a91410f123c3a00ac30d00320d5c0f78821002a1a4486b403ba5a6002c0fd816d009e1d3c304803f0a223db401d8b1b0d021dc43bf82c7043a461c0fa8041171e1c342b680d10952011487582e51df616941a58f5e808b2af44cb92b707e501062a3853d095100fe02781fb0056024438c81110de226345c0928b04421cf48e5816f013500ee30492d3001607ec0b6804f0e9e14447b68b1b0d021dc4163878b043a18a477d8be680171d3c00584a30cfa367a00bc25702a90036014802f1999002e0fd800b0c124b4c096802911e6162c0b68205144a48741fa85ab0006153c00c81ef001a1a3c00b82e502f21ac460288d9183d005e8808593222900463588c3e8017162c0188029005e07ec027800b08da004409b8a6307de0d2c0dd83b480232894008812d06b10046005846d256e162c0148a250b5618ac1ab83f50f320e1c5448c90801b1ac4624400b805e013c8cf812d11e9002606281b51d7a00d2001c00309d200fc84780090016128484a800d0022424a001c017002a3b4c00584790076002401f908f09424254072806f0f8e22a400690930a46425c001902d0abe18bc84c81af00f100fe0058479002a3b4c01d803f0f7e1f2a01fd0970b26005c00a8ed3001a424c1fe800b007611e424b905910fe109c27484ef204a3d5a005c0151da6002c84789e50016423c004800d2126425c4798593007e13a42778f57008213ac8fc9094808313a43b2804b1b1500fe00b800b11e6423c84b8593166e00540af812d13720034849803f213214b41fe8ed30076109c43e8879098e09b42e681811fe900fe005908f002a3b4c00480170b4e16840af90970b36164c24a8b36801700547698009008242548b080451f4a01247ab83c701de000400a8ed3000640b40068017241e1ef49039231024a21a49e681a506523fd48469099147e28f401f800b19423b1461b40498a1a3b5a022c00922c214e400080151da600ec001902d001a424c04580170356169c1e3892d21320af42968045211a069c3c98ab7210a32840718942808b002429c8001002a000c816800d0fde245c490869f04ba32843348c3680830024001902d00823e940d589fc8083005c00a8ed3093a00ec072806f0f7a481c919854b00020024001902d1e8621a40d28ff52132151403685e6802b002453b9097002a42540069093002e423c02483fd091e13ac2c9842710fa220c43c88b71b0e1b1c00c85c8802b457c84b8009094a000c816800d002e423c2c980151f4a054c8bc8a0d1d3e03dc7ab8aed1cae06347fa4015a12e423c00484a500fa416405580ef00b6003484983fd0092000c816808b00821e943f680148083003484983fd09de164c0248045085a03bc001902d002e082408e80410fc10116001902d10fa01069038015a40a0e72004c0092122000c816800d2126005c0229095008245e47698bb70076039400a4041808a4254001902d001206ac848800d21263914316804102a601347ab80df09da459c23c839a809b08b409085130d2d01060229095001a424c848852b1da62edc020404580124244001902d001a424c00b804d0c5a191432390972132016402e81531da601142458f5726a24f54446908f116e389202ec00d2126005c96d886301ee3fd42e88aee80b3000c816804d0c8a00240d58059126e077a02cc13300110136001902d00120034849909107fe005c8bc8ed30076425c022848b1eae4d4405e93d5111a21fc84788b7268e164c27485c9009740940544041801a424c00b803b01ca23ec037908f0f8e22a42af84e9002313b40a6400980123e940069093212200449a88489212d002e0478a3f000640b40068e450d8e002a008c0ef001a424c1ff852b000640b400b8e451112223444a918f09924fcc7a08869279a1b1c19490991fea42340478a3f0017097476c8afd06ea0f7466340099f4a003484990910a56005c2748009211e13bc7ab822d1da6097c0248af7111a22448c787c712523d0a004c009212a13a48488003205a002c7ab80111da6129c2d7803f8c8a4a5a008c00d114a424a005c0ed001313a4006909309da13ac7ab83e3211d000e00580031eae0044004805916d9) (ReplayFast.packedGroup 6 0xc3c3a0411da7de4972036c6ff263e01b208dcee70d7a409a08cc3b706361b6c0b890cc820329041f540f981f2084c17b82990e96063c91740f98426276a07bd4171dd903c6574906b1d8103be3fe940681db01e44d140eb9dbe15aa074c0e9144a3532074c6c11831039e2bf874f006216e40968741113214ba072c387106103761078b0a81ab10fc64740c5818a037458e40c5818a035206fc79912a9037635b80d5944a2c82067d2e3061503166478d6b0cfe19f435f80190d5a025c58b84e7163d030e6b480a127a503065f18bd1097e2f0205fcd3116b502f696f868281770c6c5f940b98f9e32a205ac78106f20df4191939a815b358c6ab40ab967e4db457c40a9874e252a053c2a70b9d024e0ed8cbf1f1a035a048c4710a5e1952047cc7f191d01b63cc874f0dfe32fc036892480f71d3c75440798cc63b5410c821b2822137401a40758dd224ec3044073827603ec639406d8dd2356c16f89aa80d339dc41f40658e7619f42ce4017a53e005a02fc02b0122007404982250dda1b9202ed08710e5016e9fe8eb880b30814744404d8dda30ea025cef31ad501265128dbd0d82310a022c74b1db500de01b8fed270e075c56b809706ae388c04b8019043e0c3436086b7184a2fac8348045160a043c7158c8c808b396400c8e7904c60e2c0de93ab0dfe058c2528866806f00dc6888bec806f0c34410821f1da238d47f6876d006e21dc41e8f290532063c6ba8bdc807731646bb8de5192e353463c8cee806f30a435d8d7a802f1e641838a7f1bf5005600a816d000a0024512874f08f20ca460480030002011404b8daf03de1a44025803b180a005c7b08e951ef247f402491f7006a1ef401b80731202043c624404b802a3024002800102da36bc7a581f31632182414291a30b2d005e00a8c09000a0004004816d1b5e3d2c04b8a2517da000c0f786910d1e1d3c00b8ef51dba3bf42368049051a2c647728609171d005e00a8003144a05b404b81ef0d221a3c6048005000236bc7a583290e9e11e400b90c1217211b40248b190c121c345c782e5215e1f1494683ed104101260fa8be5230d01160048015000a0004604874f00a6144458d91d1043a298c8c383470b4a12c491284ae807700ec00a800919420004022802100664be4149929f05ae389a022c001002a30240b68005008a086c7598b1a808b00540b68001163218240048ca11bae0c3201dc015001232840008c0915920d2458d83ad0619005e94c920c802b00043a780150cc200140f88305251e11c419f8852802b00145128fd9002a005c0998901012e00ea00bc0051fb23c4406381f116324824473874f1bc243a43404015800a3f64512809700171ac40f740059ad62894002800b0d121df446d8c491ad62dcc08a8c04801728941f88d6b1faa0014632801703de1d9c0058bed187e106421f8c490e9200545b99027096a03dc6208c58802b1064632865d1a460052002c005002f3a241f8800123861df400487090d8a00462b691a4800b002c00480451faa1d3c00885870c4600141868017009a1b42002c0052052012a008c6f52806188c3b887930d06004433392cd00090116005800900b21bd4024830d008a3e2a024ca251ad6016437a800b00120014024878d22860cf41d688211dca094c83440499faa28946b590f303de002c00080090ee21dcc3cc86890d06242446d8821088607f411e804914a21db41ae8877250e06f41e6891080b328946b580011faa002402c800500964d646a382e324121c34010802f0066152418c8f0f1e7d01667ea800b00120c3494f8b8f049620a47f4404b809609541288ecc809b1e649ac82e3075a4492025cef104a641ba022c30d05ae20a41ea823f048d004618682d51f160f54123400b944a0fc46b58fd500124be40888a6526561bc420c8443087e19840f78b0700160044a054017848e092c15582d907ce32aa00acc65187e2e4c37b84570d95004604a8259053a00146328c3f2236237c45084f909f612d45c9855901ee3162005c6f125f204449958661160e35ac32b8fd500820ae4593825905a6002c624874918ca32140f7400b848e002c37a80110f320c2a008c78d08560edc761400b848e0aac1f3842a801300040058fd500220024251801502ae16bc73d868326561dc43bf8e7b0e9e367c7e4854f0b5a0cfc455873f18ba0b841014015849a00260088a25002a0d740058a25002a1a2486187710d0a199c332873d0e7600447ea807702ae05642d593f7001243e406b83bd086d0056005868914ca430c3bf87710d0a1cec0088fd5002a055c0ac93f7157a0fcc5c7803e802b002c344877d11b628946b58f3e8023002c00b807700221a2434184a31a821442008c01700ee002c1f88d6b1faa28943789397008a05b40f780150d0a2c5439d8665025a4fdc29784e1094a2de40084015944a002c022816d0de21dfc3b8801700ee3f5425184331cd600544cb921d253e4abc1fb404580160fc43789397002e01dc6b58fd5144a1d3c9658045094e128c219867b009a1a7411b82e31352161c27280591e12012a02ccdf319650136005801700ee011425184a70de24b2c7ea8f8707e24e5c5128049009a3c3c11a854e809b1bc46b5823f22864d6406a8f090f76012e410906921b23dac86d84ed05d5012658c823c808b1a1486186670089))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c08886ed00be2dbc01a814d162621b40eb407fa0fe01fc24340ad804a0c7408886ed00be2dbc2c2405f804a1cf402f80ac829b10c4479405fa81e017a056c025063a1614012831d063e37341114025926219bc33186710b8a1bb408888f310c61dcc012813715e22dbc01a84410cc61d7c6ca40258afe25fc056814d03ce23cc49886ed02221d442d68177094600142208e9d065e50845b782050049053649886630ce21bb4088857f0ea204cc4798177000a11041118b6f065d02b649886630ce223cc57888f30afe1bb4088875116de05340568441065d053643681278b8a24c43318d948233064c669810b177900960d288d9018900466148b7303923162002c1370b1616ac00f8029005e07a40028bdb0ef61dbc0da81370052035c4b688ab1879001609b858b258600145ed85ab036a35640088863083a1dcc3c083b71ce604643c64011826e162c0028025015a16ac1968fe7026e162c9618bdb1ab21bac014801f005e07a40da831f024e4a1c54880370222363c8a089210021049e014801f0b1600c409b92c3005e12646f34025894614ba002c025000902b65ed858b026e16ac9618c4b137a183a029c1c3179500963a7867d251d00463798a430c71003652b8025159900260008005001228941d6800d06ba0052006c009077e0ef4099921d01ad00264808009144a10a2004c0090cc2199c39e873b001a04cc267914112da18ac7888f71241207ec3c68b9b09661dcc725884700a614440c18bda801300340088021009e23cc0568799105226f46e08a25040a1d3c004920902a61d04187831b012e07bc093832710962fdc0fa41278d623012056c8f304361d3c9478a2508f2002404b830d009e014c1028821015a259c099815b024e45048b58f10824f04cc09e83290e7e0c6c2678ea1029a049c7778f731f6a057c8074127981a164c093415fa3ce483a093d00b1dd23dbc7d6819f024e483a0a6cce511b2350a056c35d21ba43547728593029e2d22008ca2500221d3c9478b1b23a100463a7928f14c600d43a081f125ce0d2c2d18936801b28943a784330886298c00880050cfa3a340064041888610cc531874f08e219840b88bd28023110c2198a63087a1d3c0088a6d0e3e01045ce86e91e3101060a683b70e9e0044221843314c61c7c53683ad0716289421f8a51087a26cc0af81110de2086402082b31ad6025412c88ef120a227c91681f722ae49ec48680e9015a117c69c41f79aee345c22f8d6082bf0edc3a784430866004453689b3087a42f40a68a630e3e0eb41c58a25087e2944113815f1ad643dc410833d22ae345c86c415f875a0edc3a784430866004453689b30716289421f8a51040a0064410815e829b0edc3a78011251e110c2198a630e3e29b41d6838b144a05347a5830c82bf23bc8ab8839178631ea0a6c2e9087e294421e84191ad62fdc186811102be455c6bb8d1707ca3582008c67d00090036221843314c61d3c33f867d1cea1d040f8801506ba1e641d6815280131d3c238814d1e0a0034219844302e200248c6801083eb29443b641b79a3e2a4c01f87070a9d04ee3cc8587137a188c4b694031f9238a43c792db036e11a42368d1506de3c3409d84e10db21de46d041f38ed61da46da8ffd1a8507a6236852f0b1216b20efc3b1075e289a0edcdd3167a2d3c5a5823916a9075639f80fb282e075493a41bf8afe23cc2d681bf0b550756950813a83a703ec70b40a9a52602a20e8c02f003e46bc54e41a7834e4d920e7c2f317b1072e35381ee837728fc1f941b1869a0a6a0d7c6b7039505260a48b53035b1adc0f741ab8eda320c42593ea835315643a48aaf22ae1edc21d41a7805e00a467b8452834b28940d1cb2f03461adc59541a383462cbc00c86e90cc6006435f86ad0326139c59641a3812e2cba0d0c2fb206506763a293a5032f35ac0cad1b12045064e062899d144a2cec3a283350326081447691b1012e40cc5914193944a35ac59d4189841623620c3c74b1ae223643b682e9040a217c97682b282ff218c3b9876082df289458593c702de25fc58080c5022a2b8a0b7ca25161605bc0bf85bf01aa051a0bfcb0b018a1ec46b5416f961616f46b582051616148406240eda81e03b2053c16f014d003600f800c82f31bb477541778cd215ea0b9cdaf0dc505c63368cb882db1d5c3684163818e36320b0c3df1af1057e3768ca682a71cfc62341518c1e0f2a0a6c853218500b6330874f0de24be405e8a9d17a60c6c016414796ce047c0a38bf5152a05320a3c11f17ea1d2c0a98c3116ce30840e4899d0f2a051c19a8151185a3c1c61585590f664704472843a82a32fd408a8b66828f2d9c1028bf502a2051a0a9ce31023d05460a88c072066212c3a583350ed9054608f8351029b042c57f414b882a2a720a3c763023d050e43181418ee61d7a09fd23b066d047e08f80191871047e61c811f040a35ac4ce411f823e2fd2094c31b00f23d4a08fcc39012e301c8198ad510862114426886f03ae30e404b811f182a35ac33186e9017a3664092c93f24f2356a08fcc39180e1d54092835718420e344ce91750792198c374811f037a051c05e816115fd04965fa8c39024a0504102812911b23052094cc39003230e40928bf5028208143a283351b3a228a092cbf5133a2d9c08a8ad91859048e32e8f7e8243) (ReplayFast.packedGroup 6 0x114474d940f00a900d647980730ea20054014805d01ee1bb401286ff01ea0a0c334861d006a33dc1208d9e80e700945128029002a0174010801f064a049a032c02902221d443769195036e014600e805080bb00a4376897f004a15fc3a8805d0c0613448c38fcd19ed01762bf805d0bf6166202ec0290afe201413b86ed17f239cc62683bb0f1234b402e8f0a80ab039c0324029944a003600c897f022200a4056805506a6280488190f30e960e2c006405580aa00a403e807319ee410c06081110afe031c09888630ee622ac2a78bbb01ad031e0568025002a04442bf85ab0c52153c4558f3306ae359a060c055005201cc67b904300fa04442bf80c1019216ac31580c70a9d03260888131025a00d4063854f01ae11cc2d440c7877209bc05740c18222218c479877d147102b608887991c520ea43119103011b22ac2a7407d811a01540148073015a00943a8807d018200c42dc8a9c81831bc40468073015a4bf401a407d804a2672039c0250afe008401990bf08a100a602a8025022215fc3a88bb30052008474d8ad9133900a6014807d00e623cc0468cf707c501f62bf8751198e1dcc43140739766009400a857f0ea2340c8c3807d11e6381402b8b430cfa0d5c4989413064900a60128015022215fc3a88799173e331c5d9919500e6340c9cc807d0ea215fc8c388f300ae2d0c33e8931064a3cd401483d902b501ce75388f280cb1d4401a8325073d01564bf8025022201cc3cc8b9f0ae200542bf811100e61e645cf8025018e1a4c5ef8055003e2d744bf8359038a405c88480c100ca02fa063c073002a2dea02ac01506b20152057c7250fd60df202ac11100e61e645cf897f004a00542bf89c90d2630f45ef8055206e078202ac1c50ae202bc80b910900aa054c7be407392fe009400a835b03ce014c702805480cb042c02fcc17197901562b881c52079009600a81110afe1d44709802511e6106421f844100be19544bf8863012242cc017802913ea1df43b992db026a03ec2828bd50ebe2d8c032801900a901964708a89198e18e202ad0f31fda0d6c0f380530f6640ec7eb886f1a2e030402a83cd031a1c5425d405f8192031c47984410862384c088857f0ea2218c3be8e9b006a06dc06380730d6e0194012813b21e6218c06481ef0cb223cc218843f083204443a8802f03a2017c1028c82819323cc220843f022200ac09c4073818e01cc03288f3087e0094709813b1e462fbc0a480c91fda1c841028118819303246794073818e00542bf879900e60c0c0b6842b0136153a039c8f30afe1d4400a8025087e031c0b6862b00e616b4251813b0f3225fc0328fed0832384c0ed81031d3a12041eb8ba88207031c2bf816d0c561e644bf8025022207841fb40d3a4fa0aea063c97f018e1adc06380650395031e032802511e610fc00a80c719e62d5c064c10b17b9031e02d8c5518ce0d6c65885c30291019601280151c420d5202acbc119b6042c59f4025804a23ca028c02b281e0142012c57f21e2384c00a8431004a019443187730bfe17ec02a80c726be032408180d322d6294a08cc76d109606bc81993fc82073b0c0ae40c980ca009437681111719031e0968e57006a29bc785810280ab1bb4338805480cb0194012843f0afe43c408881b700560142032c0250dda1d448ca405584ea01fa012c57f21e2384c088875100aa0094000806510c61df45dc406580be2c3a012c025086210fc2bf90f102221d448818a610e4a0c840be8e5704e64b0c639803480bf1df43598b2680ab10fc2bf90f10ea2499a012c43f0afe43c43a892671c2615fc012846d00020f8c61982d705ba0ac2012ce13208610c421f857f21e216b40968e57004a0ea402a802b00bd015601a8321275900962bf85a90f0e43c470981110ea2331c5d9940a802b009408c857f0ea20054933802580ca384c00a8055004a04442bf875110c6053447989310efa11040028b6f1462057a032c0150282075a00ac0551262019406380150de204445b780c9026e373434440c980aa24c40328afa818f04cc57d401580aa24c433e8065002a19942bf8fdf0de20504012811106ba16744d2877301923d2c0638cab056d0326625815117b501962bf843f1582002200ac01500aa24c433286670afe3f7c0888751068a4b3c09b80650bfe180c0648eb11bcd0326378801d01923d3c5b78a0b0ad219f423d40658ea201542bf8fdf068a04dc49886f1022216740328b6f1b9905060a087710ebd050608881410ea21e543c1415f8ce60bfc0108bb882a7062c060405591e625fc02a405f8446261202ac57f00aa0c7418f8153006a10142d6833b0682381421885712742017c3718081090a091c0a3415380be0c7402a811102730144431405f863e00046e64055863a0c6c012811110c61df479888f280a31df41118b6e804b27d402880250636017c39e8a5b0afe2ab44bf86ed0222459436f86f511e6015c22080550e420aec0a18bf7038a0ba47f68f8280a3017c028811980ae23ca028c05f00a202b602a88f280ff2d7c37040518afe017c55680250e42057c088817911e64e8400e857f0882014408c85a90b5a04e419d8a3b0909017e012831d063e0444376805f16de00d4056840502be4e8439e8a6f0dbe053421a897f0e42054c0f3811900a601fa0afc57f256a05fa0a9c025063a)) (q (ReplayFast.packedGroup 6 0x307a055c7450a4204643b58cb681133264602408598261ab460740838306060400f80ae80ff3cfc04185fb161201fc59a8799018e02145ad8767018a1d2c47788cf1e7e020c2fd8751079e07bc3138ffd03d626f452c84e08107020c5a880c7167e02145ad8f3f0ece03143a580bf11de227c22f800d015502160428b57018a022442481a4811302145ab807f166a3c8c0368088810b0214044c1ef0d622c2a042c08500fe2cd43cc89410cd21bfc492878d14fe3b042a0906a810b01fc59a879907521a9c52381ee810725fc79f407f80fe02245ab407f80fe020c2238f3e810701fc378808516b6020c5a68769018a1d2c05f8905119a0f3c0f7816f0d862cec7a48f3e80ff2c4417b8083169a1da4062874b00fe1db443b883d1e520a640c78af880ff01fc062408581062d343b480c50e96031c59f808503464e948d880c902923f541028327061e3d4c58882f720da2be2064c083018e02140d180c50e962d343b4876d107a02245ab80c9274a46c44a08fd50c1208140b7832720661b0c1878b2516763d4c0b88e96819319a48b28fd500d63b54102825922622c42042c0c5010a2d5c06e88d8818f2be406281151c0a2d22045cef3107d022635d8b0a810f48f438b408590920312041c9f51e7d01fe1058b0a80fb336c5c380a118e101e603e8097018e1b1c03e80790d6e1ab41b5866900fe272c0418d6b017a0492041c07f00fa1ab41b586b700f2031c49f89c480ff01f403f86ad06d6031c1e18759010601cc4ce408380fa01fc043808501121f7441b8083032e25e2043c97d01071b0403e407980fa01e4360898080f301e442780c700fa01fc0418755264608a485186ad06d5020e4e98089010e2a14102807d1ad604ea03cc079040a04a4041807d0e421344063408380f2081442b807d1ad604c203cc07d0106211403c808b019200a409440c993c640cc507408b82522eb40634083812e215c422807f010e050431e842313a501e6094859101da020c08080788107022c04388bd082216440948845018e040c07b8bad2066284a03cc0790192211403e8097026d01e60768129108a031c0418bad00f204da064c67501da16440948127019204d2080c101027103b6076872100f903b609085910252031c26880ed020504a60a6883500fa04a435b89c4829b20d403f807d010a02246b582050fba211403e89af2066025c4d8414193ae40cc501413780fa1adc09b413b8d6e286209cc0c706ee215c03e81318d6e04c2076c0c706ee049c07689f08203086c06386630e9e020c4128101020504a64b2807e824335ac03e40c9917a215c0638083010e02244f880f70e9e198c10d82190252207c4eb812106d9031e00c807c80ff01f435b86c1133e01f436086bf0d5a0dac4bc8019018e021c044813b1faa0814542807d003219a405e8fd5028e05cc4c08f0500fe39a493c40c7818e01f4044813901921c8c39387550ea60dac31186d10f323ff43c789250dea280c1c58a051439032603e80c70d6e032404380890d821d744cf89790d7e35ac3a7813b028e081406a8a85132226042da83831a96266209dc07d0dd2006209cc9bd018d049e42b8423024d04de50c903313e104c64f88423145d040e45e8857010e022c07b81310846040a098c8bd10ae28a421180f68207104451540f7810e022c07b40c991ee215c063807d01921adc0818131027236e409b8f23026b215c0438089026a274c6db89d6826f22f444e808b010a04ec55886d70bfa04da09dc087011610440148a9682732b444f884231e4628ba09bcac508be29e209ac8570846211403e81a1140504c63b387a300f9049e08a8950820701f435b8103138a26c46b588f7108a081481989ae820701f435b88f7106a02140448295052e0bcc1028d6b133d03de4f1841113d103b623b89d68193025c03e40c780fa025c4ec8a0700fa021404480c9136e031c5258197106e0bec14b40c9940e01f400c80830192292c0cb885901ee2094076819d1489032635b807c818f021404480c880fb289403e40c18e8e1db203ec0c700fa29544b78085011203044e687dd026220ea060c10315be031c0458085024e201c400889f245a030451a83770dae2a0422f8aca824f031c03e8a55024e25ba081c0c700fa29544b78767020623c4098c809024f117436b8aca82071d2c4ff40c792de01f452a8ab9020611740638aca820701f452a8087011602140448807100220e48dc87dd082227340148a9e81ef288c21189d880fb388403e80c7818e25fc54f40e7a0ca1042064c9f720e620da03ece2100fa2a7c063c9ff022a25ba060c42313fd01f60608e211572021c045808513fe25bc03e8191100246e491685d90846181c7148a3480fb01f40608e2115721e643a880870116022406385db0bb215cc303863100ca38a43c78c3d10824022063c07d1c421e641a789ff0116021446088c5113e217c2118a350706153422f8a80818338844ff8ffd146a108c42d8839113e25bc08a834f153e269406087510bf646544e640c18832022c042808913ee2b4c8188445150101f67108aca80e7249c376803680bb1d6401b4055874a12044a54035978235840e48da6805301cc00a805d0052009401a80550ea203dc2bf8451037e198c0ea893080ab00d40398751002a00a402e80f70dda0094088857f0656) (q (ReplayFast.packedGroup 6 0x1f40428f6681b3023c3908777002e1dec15d874f0e9a03647688e0681b3095404787210e9a348a05ec08f017a37f44bd84fd01b1038e39a82e30d3a4f0205ec07309424f5c05e808f01b337c400b8df51bde0a443bb877b05761d443a687211ecd02f603984a11bf20ffc29580bd011e37c400b8df5011611e4274850d1bde251c3e687c9111621e459993730992380c34586c705c61c32045c74f0e6a1d3404540c9849e4cea05ec7370a7616a204fc24f1552251a04dc01701c60364706408f811e1d3c3a6938700e611c425740978d2207ba047c057002e1d3c3bd87510eee087c37182b508aa1434069408b8d424e1a042c21327a1005e9e080170e9e1d343a88737012e2b5c0eb8ccb08e24e7c087807e80eb1d3c39a874d013e075a00bc07513164f0400b83030ede337200bc0751316005a03acaf527821dbc988830a80e71d343a781d6803b1d440014013944a047c3608cd3177a004c6c9811512fe362a009c0131aba1d2c19a87b310de21ac08f401399a62ef400981151b15004e4ce80730cc6007469b8cd30116007469b8075190e2ef46698d81028e4af4913801280e7334c00e8d3700ea321c0398d9a803b01d46438cd3066a29d441c8085003a343a042c075190e334c4b182590d9a051a03accd3177a04540328d8a80e73d5408f401d808a047a001c01900e6000c35b801d188a1ad46df401d80061adc510801d023a023400180730d6e2ffc6708ceb1986322c6784003812e1d6400e808d00e601d41ab8d6b1946000c1028c57011e0214553408f97e22b5409c8b88810b00740398c571ad608143ac808f23322b54422886f0a3a02144358c0a811f1dac00e807318ae3004844407580ea09f419b870500d642fc03990870cc6026a03ac6630dd2503c3a7807500d602f40a5407584ee1ba433181251ad501ce04b801900e61ba42f44073933a006404b8759011a01ca026c73b19da1b7a015c6bf0015007600c85d3009a1b5c00e80190056198c3748721040a1b5c3a28c8f0d7e1ab403a8419001631bc66c8b850ed2046a015c6b70e420814046874519ce31b46618b8319ae1da417b906c803b01343908019011e00ac00e940f0449023e00c8797011e24bc5fc87a10776035a047c721040a013436b87a119760b9476580191a36023c46c8d4e809b025c026808d0eb200641e09386809b00643768663011a1d643cb8357078235aca07874f0dae026c647851d025201340648c7f187a0a7c1508f27106219042dd40f182761e6437f878d07ae0f4c1d480f5124a19a465f80f1132d04ee7109387281e06da026c70509b231440264139822a33f2055c74f07ea254c2bf9187151a166a04dc9591869023604b8019011a026c0db408d9c520ea4a0e83830f3202ac046413785b2386a09ac9c91b3a0c6c0b041199f1a32fc1d48e29283a2d1a079ca890c422a4a055c6230d6e03cc3cc8019124a3ff436b878f0762247c3908205023232d405541198f323ff400c878f0762247c390820501e61b5c35b8925070e1bb49ce80ab8e8a02ac08c876b183a03a2079c74f0f3226f47fe940312da188c68a80f31ad6260c79a91d8826340cc8cc8cfa82531bc4331941104ee01ac58d86aa824f1ee45128d6c824b02f493c4041808220ba080c75124b6166a07bc0f7020201246b68bcd039204946e4812701ee35b46728a511cf21cac3da820504263f546e1412781ee35b40808049179a072452882890716031c794876910de36d440188351ff21f446d18c690eea41e445787dc824b03dc6b681010092072452891c710de116a080c6d71b6a1da43d0838b01ee35b45288e7881ef07cc528828911de20e407b810101071e641c18e290daa0ea47fe88ab0c56060482a8082820333941448aab0d9a312207bc0f719ca04046a192bd189104060f98ce51b3a34640228c4881ef212c0f981f481e73ff4326407980f24aea076c07924ed037603c87d8818b01e43d340bf80f208c2025c55923d223bc7ea86f51072081409f404791da06547ea40138416073a005c04b001603740098bb5022a00a46c1401380321b043568cad189d002e5128d910096037400986ed18a61aec6ea80bf1e92002a009ca251b22012c06e80f700f2376c8798ab50512462433a80c503de1db448282f11096096407688cd1a920f3c1c290cb1a3a0c4481986b10f3a011c0f6821701e6100400940ed8de223641028bd1022a2df46da40c5a66e02fe6da811517a1012e06e8a252312012c0628c951ae603b405f812521e6040491b8906824b325417b9189066e09640928fd5040a4512081c2f7160502fe08180bf03dd049639591bf02433b8489841039ae632548c486ff21e62754080d0f3192a373c0638bd081db289401b40c580962894076830d006e025c00c8d6b191e05cc3948357087a3d7413280c481db1b0408f404b81ba28940768d91133a04040258d32820303744ce874f144a364419a9189179234240cb88ec81db03b408080190d821ab40368c4e82031d3c64a8c5302022f246a48f551bb601b4005410198a6325468e80bf0b8207bc7828da501422f42076c0ed01ef314c35d8dd481db1adc00c86ad1ba21e6437f90a327561e3423583a90da503765128ce90d822fea064ca5909bd031e0e4922e818b031476490de818b1c3c38890da817f1ac462940af8d62) (ReplayFast.packedGroup 6 0x57c02280111e5101860308281173501763a581e923d21bdc0f786fb0df21b1c37a82f700ba0ca40308b9b1e5209648778f870382073436680bf211501760f482f700b9097e123811c84bb058c49f807084b71d2c3d9886f0446095e435803c84ab12d41e781ee839f082c0e7425380163fe403242518c46002a127c0f7038504c609881fa82771bcc09d424da2ae07e2125d021016d00d601a91c103f105c608880e28007000c0b8424780064f1200dc003003509160018cd482c7000c0b140af800602ba07bc00301ed01f6001807c82ab000c0aa40b9800602e203fc00300fd00460018010806b000c01a40538006014a061c003018500ee001803a8487000c7b3424180061f3a0f7c00303dd08fe0018ed0847b000c51b423b80064b5211cc00317f908de0018d74846b000c640423380064fe2118c003199508be001846e838b000c0e2422d80063182114c0031041089e0018e6c844b000c79f422380062822110c00324f5087e0018a828437000c5004219800627ea10bc00312d5083e0018970841b000c55042098006295a103c0031a5d080e0018d768403000c6d141ff8006344a0fec003191107ee0018cda83f3000c6b041f78006369a0fac00314f907ce0018b7283e3000c5e041eb80062f5a0f4c00316e9079e0018cc483c3000c65e41db800632a20eac00319c9074e0018d0483a3000c68c41cf800631620e5c0031359070e0018c92837f000c64b41bb800631ea0d7c003139d06b60018d20834b000c69c41a3800631da0d0c0031a01067e0018d42833b000c63a419780062ec20cac0031745064e0018c1e831f000c61f418d800631c20c5c003170d06060018c0482bf000c5ca40d98006312206ac00315350196001818b1afe01946ab80830006062c6bf8065015a355a032c003031635fc601876b01aa34ac0c0806501b2327a06ac00302be01fc601818b1afe2b845d7838701a9057e0018c0302162f8a07ac15909c102ee1db89070b061e5c36b831b142a057c05d882701ea2ea20c5c00318062f8c686800312fe37940068003193e062c4fa90f28317000c5f18c030e96031a0c0c0031ade300a06cc04518c9035664f818918c9018e2c0800a80af0c6c042403980c60292001c6c100050066042863b1daa44841c28ed504ee0362001c0390006015c00c83e08007035400140cfa832002a046c6ed019e0aca02bc0030052023402b417d8bde002a0bbc2ef267105ce062882a82e34fb45c3405f8842004a00dcb87197a31c49588a4d1806002c02f8ce30cbe217c25f80c10eda336c0b1801b14a105860b0868282df0f0c01b416382c605c40b7876913ea002a0b1c16317b905c60b9817d02e6326c6798177027e36ac6928c5f0b8202845ee416382e233ca019c03302c505fe044822282fb05f46a940278f661db446c886f10be009a0beccf308ea23620bcc74b120905de679879907062f740bb8ba702e105de6798c9b027e34946f58767008a317a0bac16504b2197a0b7cd7b02de3fb45ee80c7193605ce5ee8cf3005205c608a8dc282df33cc6ef897f279e370a04dc6f30c02026a0b0cebd0a21056e0ad91391e61057e1c288aa82bb1b5c0054017802e433a0adc0171abd056600b8a5882a7005c92d4151802e074a077c01701dd039600b80e4829b005c9c1414b802e20c20a4c01703fd051e00b89a08283005c1b4413f802e2f2209dc017217504e600b89e08253005c4a24125802e1c7a08fc01715c9046e00b840a81eb005c74840ed802e0912071c0171035036600b85ec81a7005c94240c9802e4a3a05ec0171e35027e00b90a68137005c49e4097802e0802047c01702e9022e00b91948113005c8c34085802e1d0203ac5fd0015007600e801280e71abc0094063a45203b202ec35708b100ae2ab8012801700ac512800a80af19d402e404f8d86004a005c00b0d86314a01cc6bf0025006600c8c5b0006428c01c877d0dd61bb439081f10afe392201cc329003217a462d401d8d5e1afc0f740178e9e1d349c3801712ea01ca00bc0390eee1dec4c9801d0e9e087c02782b50e6e005c06992170b5600e44c987770ef600743a7821f009e0ad4969801701a6485c7e392b703f61ce451f834b00ad007600e89930072005c3a7877b0e9a1d443bb808912463994720808504a231246028ed1021e0acc03f81f900c605641a68075185102269e18072810b393c39a874d1d021a8404b4075802e39f473283c51c5d015e01c899302ae005c3bd876f0e9a43e49ff81ba807b000c0444039a78201d43a7874d270e005c01e8df50072398c24e80130d161c3c733869b1cb612b424e801700ae38cc1ed8525255500f63458039010a1c4438a8e870d3639fc2468013095a00f402bc057131100f612a801727ea1d3c3bd874d0eee38fc01e83011d0a25ec70c82bb0522388c768408580721c54700403980e600e49e184ae80e31a9c0d64039807201cc25093d68073021404f80bd011e01cc250808b01c611e400b84e90ac2143404d80391cb638cc1298eae8073026c12a80c91c6e381c01c8070819300f406487bd0f7e21e491489471c220d8429583ff0d161a34264932d1c39027e05e807308f2023c00b80d909d213f42868e3b1cbe027c70a40d980e612849eb80858ea202f404780170ef61d343bb82bb0e4203647198e0d18d2)))) (q (q (ReplayFast.packedGroup 6 0x1e7c0da81d90f020302007ca2d0b263cac69a84a3094e099457981450fee05ac3038f151e3a132c1cb800e80df25fc0798e21044a026c3cf81dd11d600f408c8159069a02e408a81e1043207ec12180c3022604f40ab81e5158e28b42c98f2b02ba05ac06982f31e3a3c94070929f07aa01bc0668d5124663cbc1cb8399096e03720acc1dd0ab602cc0f28f26823325fc710803d0136090c0c581890329026e3a48e21005a38844bf803d013638840b340df828a077c7e0409b823222fc0798e2112fe026c08a81f1044a0774107815d10ca06c406f8cdf028a0564303893300c9046608a91b11c4225fc01e822503ba1e7c08c82050006058c3788e8902cf1ac40f74119844a46648198195198202e2079c97f01e61bf407ac04f0079037e08c80df07523c8c6fb403d807a07ca079c97f1c420892015c02b03f503c62a0828c819f07540e1820b01b1024e3a381aa80f714640df4063887e2e8202bc03903ce01ec02b8563043632ba02bc0570072079c016818b00fa02cc0ae806303ba3f041d883a903c2060c321407b8072079c3cf8ec7028a077411240578072079c02b806392fe089202bc93703b605740de879f0316086c81c8fc103aa0ea41d783b10aea1e2c0f0816b26d62174461805703f644f46768c0280af18043284039805a063401c80571cf200e41c58fc080af1da40ae404d82ba1da43cb86f5246e1e4201cc11d0316018c016805703c200e402680c70319013610d87690ece01d4601807b04fe1bac0bd804d02f900e60c5811d039200b40c681fb20f2202443a803880c704741e1802d031a059403187690ece300c17b807b03f601f42ac805d0166383a03dc07504fe0a2a031c02d031a062c08e81c90f6621bc01c4057831600b40c6876b1eea1db4437880b0ed60d7c08e81c9003607ec98482f718460d8c83c402d831600340f0806303ce3dd44378057005a1dac482922d043605740b5863d0c3e076a02bc18b00c6079c02d81fb180601ec00681e10ed6241491691b902d618f489f805680f700340f0818b00c6079c7ba886f02ba00b6016811c80c7016c00681e10ed61e6403d88ed11de1db445a8851119e1edc42f809300c609b40728c0301e224dc0be80cf04a903c61368063083a16749a08284819f1b440be870901e9024e0fd815d023a15643cc83c3001a07843b5818b0432075412886d1126e1e3c37a81db07161c5c18a936b06ce0afc0b281670126300c0348709019e058c3528679020e1aec25c890a819f1bc49db80ce812724dc0ed8799124a07bc3cc800d03c21e3c1c5823280f71e6402d81fb001a07840c5821b02d605c403d877d0bfe07540498c031b7605640f78935043636ec0ed800d03c203c41c3879901e60fcc1c5936b10b22144119c22b030105667c680cb02b20332049c3870f3200340f0821b097e44fc46088c5119e217c1e781ef1f1a024c07983f307160eb49b581da80f700340f0816b0f32039403d8c0302c600a40fd81d5046615d44b44171801a07840c5816b0f32016c0fd876b120a46e4014828f03aa039471e405b801a07843b5818b0de624148dc81710f320e1c09c854d00ea07540b58ebb0c0e24dc3c781db0716016a0b8c00d03c205c40c58f7510de04740f3802d839200b2005c1e304a2002a0b8c6f30c0205c2037c47900dd004e2ae8012852316cc009428f8b9a1812146c5cd09c5060e2e68182830b17340c2400b8be2002a145c5f300150a162fa800a850717dc005427f89ae002a0bdc17b001509f626e800a84f7178c00542778bbe002a13ac58d001509c62c7800a84db17ec00542658bf2002a0f1c587001502ee5d680ba82d300847984051870e0142019c0210065030e14480c2818306cc55140bfa81e209202dc76b249900b653d8180801b0e14006813b023a02fc52680c114a202b40c581e703920884539400d817e00b40b18169023a016c0f186f504ca00340fd8065001612fc2ac81d5046615d445684f30026226c8dc8b8b0ba9099602d8169023a07ec05f8a4d005207540c58555151e004a0f1c1fb02d2047405f8065005a058c35c801303c649b446f88a111ae003411941e380b607ec05f8065097e2a3c00541c783924cfa02dc02d00b505a60fd80bf00ca1b5c00584bf005a40040b1402d8302086c01640c1801a02fe49f8069817e07ba02bc1d5002a076a020c6f1008231f2021c66100ad00b6358802d03dd00e69348180803700e400d91190025006e00d81c700b500e600d8289130d006e14481e10ed601940b486f50dee07bc01c879910521e340ed838b062a4b8491689051fda29443308069003500e60b480650dee07bc37d86f9051208ec0f0876b023a13a410c81e705ee0304528876d228a277443b80431cf2031c7948391039a00e2060c1e705ee0a2411d81e10ed6030489981db0292078c063818a8183216c42f8839018244c45b0816282d30a2411d806503c21dac13681e704d605a40b18a510dde0992136c76b023a1e64135816302d2294448288f11d1e48b446688d503de12ac7828607002626fc8e4416984d6058c709801302d24462132c2f7136a195c58142638ab207ea0f1c30d1ca102fe358818080c31bfc98f405da5ba062c03e81e7039202cc0f191ff1e8900463a587b303d247a437a88ef107221bc0f586c70dee07bc02e8e4b00c2) (q (ReplayFast.packedGroup 6 0x542bf800f002e23cc4bf8445087210fc03181c5003a010c330809f0292341c10e821b035e08f40e5820b20cd005e00280150afe005c589400f800a112c479400590c61dcc3af8015006e001401780210afe218c00a86030162022404b816304da258c0c2800e800b00542bf810110c6180c00a8fed02c609b43b485ff0f0215fc049816511e200d4404805500620c6c0299393000a42949bb400591e600140d3405380fe014c0c8810b00f900c613685e1030a060c9c9801f006206cc1ae827880ab1dcc05a80550bc206140f281830b6203f4064834b01a21a640a640559b8a258c6ce813500aa0a0205ac3a30756060a049c8630c0600540498f5111e500d600a80348127218c00a8163001f003c01ac18b006a07a2007c015047e003a01ac21304da1da401a400f90c6180c00a816304da1da42ff8781001e063401acba50125003e7f68769016a003c18d837b20560dfc1c582591dce00d2007c76903c2003c0d28f4d021601fc1a681931992081a05ac16b1e3e236403e40678f321e2c3848a92809b19d40b7401b8cea06341af821b003601340f393871f1a32ba026c18d06be006c3a3876b120a233430d835f00361e5c3a3804d178e0194492823880af06341af801b0f2e019c30380d714a21e3c1c5805680cf06341af801b12fe06341af801b01be07bc377815d0ed6086c52880b500ce12d40658065000e079c5a0876d03b6217c75640df831a0d7c00d80d702ba02d45288067096a159c039406780ce057206bc18d06be25fc00d40d583c6133a069c1e7031600e430381c6814329443c0877d04ca1da4050818b03f6079c0168039120a063405a860723720bdc2eb89c722a6308c0b281e100ca09641be837106fd028613280d30142058a069c0d301aa04540f840d581a6109413287690c5a294483a88ef0426227c0388065097e13cc387810681a709943b4862d14a21e043be80b7024e0354100890501f240bc47788cd00e2090c1028215113e04140328c2f0cb612fc524841b04b2107c92a82b881431da483a820514a22414466877d009601940698201097e0f3c05040d3862215d43ce80a080e3012c0b1824704ca1da4038407b81e607c2038c179237208d403887730efa032c492893f096a181c13b80d7055e067a02ec115024d012e035804b032e07e40f382030e9601ec3b68fd500ba212c0dd80191de6081a03dc76904da088a02ec8ef1faa227c10284f7194a3b9a025c06b00f607ec08e80d3010a208c0c6807d00ba0bdc7058e0f00950216016802914a101ee03586630f021dcc424807b01c202140ca80df02bd038607481ad01bf406486680ef2195021604281c901c21da4136811902061dcc17b8f2901be21d43038faa82331564079c115040103860e480850e961db443b8229079901ee03580850e961dcc07080f304da1da483a82051d3223f420c81c502320e2c03d81c922fe471203dc07b03ed0466810807b006903ce035808501c21dcc079878f0716046417b810282333d6c54340f380d624aa070c74b0ee607ac0f881e90ab2011c17b876904a2037e3c5878f0dea0e2c18b4085909201ac331940f00520a3c042808da822268c76a827d1e9502160358029051e198c3c08773032a03a406f81c903c60944042878b0f1e0a0c187838b0dba0924046406b8bfe099407080f3044601ac08c80b480d703cc07085ff04ca01ac08cc76914a21db442580190227065408a819e8033198c00c901b134501ae07985ff14a209943b4877300d61e3c1c58e790469040e08a81c280d709943b485ff0cc6181c03384b500d6096411a877d020503ce13287690bfe294401681e7007202d40c6807d0c0e0bdc4ee8ca500cd03862ff8a5104ca2124016818b03ce00e405a8c6a81bf1dcc2f0827b0f1e0dcc042408d8cc6023206ec85503e5035e15785d902d602da069c2630239030602f80c0819b07f40c781fb1eaa0692061c29101ee136a05ac575049d026e0b187670e8e02d404d40c18522418205ac7670e8e12fc05a8203024e10941f240b5897e1d9c08387111ae102ce2a787928137026c12640a9897e1d2c3b393a511e224148d888c3119a1b2c8a3872d0e5e096489e832702ca08141be926b1661029e2a1828c81433a240f7409b83f20bf40c740778dee4cd40f7406f8462058c11b811515ad00ce0af86e70341003e0d180a10349001e4bf8e21044a25fc0798e21000e077410680df1e8e18fc0ee9312800f25fc0798e21007a08943cf81dd001e330405c809b0486001c0c590c723621d2401993a504c900ce710820f05ea055443281ee800f03cc710897f044a0774007809b0e92045410d80b5000e06e405382f50c3202a2003c0f30e92026c710897f044a003c08a80b504360774037838312ae01dc01982f519be186405481b51c5a058411f80068153035c1c1879f074a02ca019c0f31c4225fc11281150436026c3cf81dd001e33041c1803d0aca129405480d7006604dc55f86a302cd02d6710821b070607743cf8057028a193c054838b144e02ce8b680b4814f06e41c1879f0aca289c15383f305a6029c1be83231d1501be3cf81dd11d602ca007c97f01e638843cf822503ba23ac04d80b301e6026c710897f044a090c08c81150f3e07744758159069a02e406081e1018601bc0078956818303040c1815c8183) (ReplayFast.packedGroup 6 0x106422f80951d4a08c2017c01d001a00644248230803b00343b58a51000e23b48d8801923320814189802b0ab223bc467889f003a01944248163123200bc3768234803b13cc25f8419084a0f3c00e81628057088c006876b000e29443b688770056095c05b402b801a00643b58a51000e1db443b8905245a23b48d888ef113e00ac01c890d04b200ec0e481cd0382085c8cc81771ae239e408b810923e208140f682e9046a1fec3ff92010562031493f8079012a09a4260845e807700343b58a51238200e60158165000e1564006876b14a223bc3db843b0ee6002a015c00d0ed60064003810f00fe15645288905245a4cbc31e802b267e045430380d502bd00ae1c5800d0ed6294447787b7078a09440434019801a1dac0038a5100310096006876b000e294400c81d7001a1dac528835f000e18b447691b1038a0094032802b006a4664102820d024e1db443b8905245a00e406185b702221bc480f81d102662bec343913902d22c3409440398ed6049c52889e7016d00d63b58905245a23bc44f80c10522017c72a90e5022a0f9427d8a1b0336036c3038117096a12e4308857311920a0c9148165277a028a015c04f031d0096006876b14a223b48d89199040a3f540eb4007804a001c01c4025806a0094032803902ba00ac0b1925f048900ae01581fb000a01ea015c15d001a019425f803b03de3e34146802b005a1bc47798e8880571d2c5288221266e397401580eb1d0500ee0ae84bf001a1dac37b83cf119e277c477818b0e3a2daa01ac025001a0d7c01a803b008a011c0028234808f01140ae879700ca0034130874b0ed6277c4e887d71d6a1db441c88cf10de0e2c4258995228e1b3c0fa81f909860e3c3ee8f290422240a022c1e702ba01940fd84bf001a0d7c11d818d0f2e1dac62e80451ca6029c078878a808b17741f48e78808701340f34025804a00e608e8005048d009601280850f2e009401c8289000a0444038814a807300943cc803781ca01440db4025804a00d601b8007006900de003811c804b009410d811d03ce01340b1806b0d8900d60df81cf11b20032012c0371092003200cc0d303f5003600680110031007e022815e803300340d2819302ce07840d1819304160bcc3a580190dfe08bc19b806d04b2081c090872b2289006611681e10346064c105874b1ce20652006c019001a007c00c800d1f36064c1178041009d007e05781ee801b02b4002800d0e9601943b3801f02ba23bc3db8025048e01ec12d82230ab2094438d86f5044e1c5a012c00d00ca007c03d80252022078c12885a8804b1d9c0ae825f001a096c1118241016e094483a820503c605f414183850efa1dcc0d4878f05d20dd4159401f801a019400f8025097e01ea012c00d0e961d9c47788cf051e0e1401281631532010c03d80390069010e1c28ddd02ea432a01cc6f50f0a1b2c8a3872d04b2416c87340358ece097c006874b006a181c47788cf070a1e4c1c583b90072039c0b28043228e048c12c81ef02820dfa021c767001a1d2c47888a100ee1064279862f20c100e6024824b024d00d63b388f111860abc12f8127038e02da012c675020e270c37a825901360e2c1bc837d0f260c8c0da9376803f0034032801f0de2058c92f807a803f02ec1c2806501c6007c006838519761bd4054401f804a07fa00cc01f0ed200d4006893f0e961db44258019270d00d6002811303c100be3b484250d4e0f9408681ee803f007c12e822e803f1bb40178193003e09f40658166803f00bc0f0874b02ba03a40d285590326503c3318035003e09c407681a10072081c1ab804705fa39bc69d8e5880730784376808b04da044a01ad40f1e963f52017d40f0cc60232014c0750271008e0148385219609cc12c83b71bba2eb448e831b1ee200bc1a5812f02564ddc08d803500461b8c047814704ea144420b4029870a432c151827304b20edc6ee8bad123a0c6c014811b006a19ac34086e2806b01947a5816304d61bd403787930ffa166a017c005044900a66ee801f01fe010c0bf40218cc229c4092401da18607ba008c011003a49840028037001203d200ec13f0023005c008819d0062057a008c017000a08d400b80050022007400ac7690ece094a008c017004200a4188803103d6065c0f88559005e41d448c8011040a00540b1402f802e00bc01887690ece0944005806519f205540f74031800a045407b402f802e0084002802f006201740cb4031800a08d400280f70062045402281f280631dcc3b4876704a201d4032878f00960e2c8588162805f001405c40298e9600143d0815d07161da40148025033a39e40e9402982ba1da43d0838b0e9600a473c81af0d8900a610486c4804b18040504021800a0084032803d0d6201840f74021802e001405c82350ece0076022803c802f003c041806100d1003e002818b031a29440f380390c36094408e8769018d00165128005001e075a002c005005202aa002c00510c61df400786830b721122002ca25000a0d64512807f001e25fc56c81c50ae2005c77c814f2221005e0078080802b3f54032400f90c609b43c0857f11e624040128e13144a001400793870122195485992db02a6054407d85050cd20d6411f8065017a41c425f80cc801f28944808001270e23cc22080050afe11c4961895d025a047a002c143000a))) (q (ReplayFast.packedGroup 5 0x3408a800f8002003c00b8205000e13440674017802e003c00680b700021d2c01081d1175a070c011876d10ee20f460d83cc80471da4395815d064e012442281c9245500863a5902f20661da4422815d10de4134024400f801a02dc0cf800f002f0bf406c400f8ed61d2c6b8809d07161e84024400d83aa1d24016800e8003001c5288001005a00ac005c01703c1000600380650002196c0b186ef0cba07bc3978a510ece1db44258059064d00060328767001602dc000825b0091002e032800d0ae61cc42ba85770af2001c03a876714a223bc4678115022e085c04c800b04a20d7c008817d051212d443d86cb059600c2006c22514a201941118007022a045c084820f001a00441c28027048234f418d8023127200f435d802102c5009e10b820f0ece23bc46791c710de001c83a80dd07160e4c013807503c609440be89610f25009e008828906be1d9c48291b9004e05942ed8ecf098a181c3c986f5136a00c60f6817304cd009e008838506fa096413789b50dea02ca006c11514a201943b382230eda212c003801d0712002c0ca800d0062057c1c6802703d21bcc0c34031840a001c5ed80030812058a017c19911de20e48a28299022e0b2406d80a5074221843e4402b8086015c0b140278ed61d2c0134025841607ca00ed1990225005600a8006801b07940c281830b16309a005c00700ea09440f1908100150026107811504190006003860100021b12003c01d00121e6401b802b000a00bc0b186bb031e036403280070ab2003400289df113e29440048425006a13cc012402f801200c410f802f006200241c3821f001a00140158201021e01fc5d786f10ed6294447691b106be1b1c0c781310d6208140f7804102b62052018c009000a2944006876b0056241491691b900621bd47c586d10716181c128890d04b20cdc01f806512660832018c0070ab21bc4004800d13a223941c3879906be1c5c17492f910920a1c77982b28057001452881d5043607ec0038009070e1e64006876b11da241442891b90056181c12886290c56439499f80c112662a243f989bb037a01941f9834d0dda0e2c0ed8181124e08ac0f7402b843600240338068803b00740c68009043607ec00281d5001a1dac52888ef119e2414916802b005f06dc032402b800a2944006876b11e2230c004879904c212ac303893304a100960f1825102d90076002801d0062040a00ec00d003307a40c481f280130014006876b14a2001c316801903f200943b68877031e1aec48d8163001207fa00cc01d001a1dac528835f000e23b48d8801923320814015855911de227c07b81c3022200bc03284f3097e) (q (ReplayFast.packedGroup 3 0x2001c74b0ed61db4425835f0002001c001800d070e1bcc004862b0c522a2400e82050566103c01f400d80321d2c3b5876d10960d7c00e8115019d000e000876b0e961ecc4278905245a000c49b876d10960d7c00e80cf022a07a400f81f280071e643c7838b265e24dc003835f005205ac019820f03e608ac03381ee8003088c00a8017001a001c274800f0e961db443b800103d20bdc73c8f29004a1d2c3b6884b233241d40174001800e0004001893f017e4e1a001c017000e044409d81eb001a1d2c3b6884b00021bac0078195003a061c1c580030522004c40e860700e62e640f74003840a0ccc0018162802f) (ReplayFast.packedGroup 1 0x512800500060004003800b00ae006c0b140038002001c528805a8003000c0898011015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35973 : (runProg 6 (evenMask 217) (s35973,get4 s35973 0) p35973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h10 h28 h30 h46 h52 h54 h56 h64 h72 h78 h84 h90 h107 h108 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7332,(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z4308 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1677 1),(R (R Z5083 u84 84) u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2388 126),Z6010,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3635,Z7572,(R (R Z192 u72 72) u84 84)⟩,⟨Z1072,Z4547,Z1072,Z1072⟩,⟨Z1822,Z5250,Z1822,Z1822⟩,⟨(R Z2607 u116 116),(R Z6638 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z436 u74 74),Z3866,(R Z7747 u28 28),(R Z436 u74 74)⟩,⟨Z1203,(R Z4758 u84 84),Z1203,Z1203⟩,⟨Z1953,Z5429,Z1953,Z1953⟩,⟨Z2863,Z6850,Z2863,Z2863⟩⟩,⟨⟨(R Z647 u78 78),(R Z4135 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1499 u125 125),(R (R Z4945 u78 78) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2115 121),Z5661,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),Z7003,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3503,Z7377,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z4364,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1723,(R Z5115 u84 84),Z1723,Z1723⟩,⟨(R u127 Z2437 127),Z6245,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z267,Z3677,Z7612,Z267⟩,⟨Z1108,Z4584,Z1108,Z1108⟩,⟨Z1845,(R Z5313 u90 90),Z1845,Z1845⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6754 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z514,(R Z3975 u78 78),Z7786,Z514⟩,⟨(R u121 Z1279 121),(R Z4797 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R u57 Z2938 57),Z6919,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4168 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R Z4975 u78 78),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u107 Z2226 107),Z5713,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,Z7203,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3546,Z7455,(R u10 (R u1 Z40 1) 10)⟩,⟨Z969,Z4431,Z969,Z969⟩,⟨Z1753,(R Z5149 u84 84),Z1753,Z1753⟩,⟨Z2484,(R Z6386 u108 108),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z315 7),Z3738,(R Z7651 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z4655,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1883,(R Z5345 u90 90),Z1883,Z1883⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6793,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u10 Z548 10),Z4044,(R u10 Z548 10),(R u10 Z548 10)⟩,⟨Z1381,Z4860,Z1381,Z1381⟩,⟨(R u71 Z2018 71),Z5547,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6939,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z768,Z4224,Z768,Z768⟩,⟨Z1600,(R Z5010 u78 78),Z1600,Z1600⟩,⟨Z2260,Z5775,Z2260,Z2260⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3606,(R Z7502 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z4492,Z1032,Z1032⟩,⟨(R Z1787 u43 43),(R Z5183 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2535 121),Z6511,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3809,Z7697,(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z4716,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1920,(R Z5376 u90 90),Z1920,Z1920⟩,⟨(R Z2767 u125 125),Z6822,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4096 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1459,(R (R Z4906 u78 78) u84 84),Z1459,Z1459⟩,⟨Z2057,Z5606,Z2057,Z2057⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6972 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z4274 u90 90),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1644,(R Z5049 u78 78),Z1644,Z1644⟩,⟨Z2325,Z5843,Z2325,Z2325⟩,⟨Z3412,Z7302,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z7339 u108 108),(R u1 Z9 1)⟩,⟨Z873,Z4320,Z873,Z873⟩,⟨(R u65 Z1694 65),(R Z5092 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2403,Z6049,Z2403,Z2403⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3644,Z7582,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4562,Z1076,Z1076⟩,⟨(R u52 Z1826 52),Z5266,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2612 u116 116),Z6715,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u10 Z450 10),Z3875,(R Z7754 u28 28),(R u10 Z450 10)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z4764 u84 84),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z1959,Z5446,Z1959,Z1959⟩,⟨(R u127 Z2868 127),Z6868,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u10 Z653 10),(R Z4144 u84 84),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z4952 u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5668,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u127 Z3257 127),Z7022,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,Z7399,(R u65 Z28 65)⟩,⟨Z917,Z4383,Z917,Z917⟩,⟨Z1735,(R Z5125 u84 84),Z1735,Z1735⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6271,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z271,Z3696,(R Z7619 u108 108),Z271⟩,⟨Z1116,Z4627,Z1116,Z1116⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5325 u90 90),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u52 Z2668 52),Z6764,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z519 u43 43),Z3990,Z7834,(R Z519 u43 43)⟩,⟨Z1341,Z4816,Z1341,Z1341⟩,⟨(R u7 Z1987 7),Z5501,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),Z6923,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4176 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1583 127),(R Z4983 u78 78),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5738,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3322,(R Z7228 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3568,Z7474,(R u10 (R u1 Z44 1) 10)⟩,⟨Z976,Z4444,Z976,Z976⟩,⟨Z1757,(R Z5155 u84 84),Z1757,Z1757⟩,⟨Z2500,Z6425,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z326 71),Z3752,Z7672,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z4666,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1894,(R Z5353 u90 90),Z1894,Z1894⟩,⟨Z2735,Z6799,Z2735,Z2735⟩⟩,⟨⟨Z555,(R Z4056 u78 78),Z555,Z555⟩,⟨(R Z1392 u123 123),Z4866,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u71 Z2023 71),Z5564,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6947,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z774,Z4236,Z774,Z774⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5016 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2266 u43 43),Z5784,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3372,(R Z7279 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3611,(R Z7512 u28 28),Z141⟩,⟨Z1046,Z4508,Z1046,Z1046⟩,⟨(R u107 Z1793 107),(R Z5198 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2544 121),(R Z6545 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3830,Z7718,(R u7 Z343 7)⟩,⟨Z1182,(R Z4737 u78 78),Z1182,Z1182⟩,⟨Z1924,(R Z5395 u90 90),Z1924,Z1924⟩,⟨(R u126 Z2803 126),Z6831,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z605,(R Z4108 u78 78),Z605,Z605⟩,⟨(R Z1470 u30 30),(R (R Z4911 u78 78) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2078 u72 72),Z5612,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6978 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z811,(R Z4283 u90 90),Z811,Z811⟩,⟨Z1651,(R Z5063 u84 84),Z1651,Z1651⟩,⟨Z2334,Z5855,Z2334,Z2334⟩,⟨Z3420,Z7309,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R Z7353 u28 28),(R u1 Z14 1)⟩,⟨Z881,Z4332,Z881,Z881⟩,⟨(R u65 Z1701 65),(R Z5098 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6074,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3651,(R Z7590 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4568,Z1088,Z1088⟩,⟨Z1831,Z5273,Z1831,Z1831⟩,⟨(R u52 Z2623 52),Z6719,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u10 Z457 10),Z3879,(R (R Z7759 u28 28) u108 108),(R u10 Z457 10)⟩,⟨(R u57 Z1239 57),Z4782,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1966,Z5459,Z1966,Z1966⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6873,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4151 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1556,(R Z4961 u78 78),Z1556,Z1556⟩,⟨Z2136,Z5685,Z2136,Z2136⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7174,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,Z7428,(R u65 Z32 65)⟩,⟨Z942,Z4403,Z942,Z942⟩,⟨Z1740,(R Z5131 u84 84),Z1740,Z1740⟩,⟨Z2461,Z6354,Z2461,Z2461⟩⟩,⟨⟨(R Z296 u72 72),Z3725,Z7634,(R Z296 u72 72)⟩,⟨Z1123,Z4635,Z1123,Z1123⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5330 u90 90),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6772,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u107 Z526 107),Z4011,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1361,Z4828,Z1361,Z1361⟩,⟨(R u7 Z1995 7),Z5522,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4195,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1589 127),(R Z4989 u78 78),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5762,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3327,Z7242,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7479 u108 108),(R u65 Z65 65)⟩,⟨(R u52 Z983 52),Z4455,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1761,(R Z5168 u84 84),Z1761,Z1761⟩,⟨Z2504,Z6449,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z330 71),Z3759,Z7677,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z4679,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1900,(R Z5358 u90 90),Z1900,Z1900⟩,⟨(R Z2744 u54 54),Z6807,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z564,(R Z4067 u78 78),Z564,Z564⟩,⟨Z1430,Z4887,Z1430,Z1430⟩,⟨(R u56 Z2036 56),Z5573,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6953,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z780,(R Z4254 u90 90),Z780,Z780⟩,⟨Z1634,(R Z5034 u78 78),Z1634,Z1634⟩,⟨Z2310,Z5823,Z2310,Z2310⟩,⟨Z3378,Z7293,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3616,(R Z7525 u28 28),Z164⟩,⟨Z1053,Z4531,Z1053,Z1053⟩,⟨(R u107 Z1799 107),(R Z5206 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2551 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3841,(R Z7734 u28 28),(R u10 (R u1 Z392 1) 10)⟩,⟨Z1193,(R Z4744 u78 78),Z1193,Z1193⟩,⟨Z1937,(R Z5403 u90 90),Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6838,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z620,(R Z4116 u78 78),Z620,Z620⟩,⟨Z1484,(R (R Z4917 u78 78) u84 84),Z1484,Z1484⟩,⟨(R (R Z2082 u72 72) u120 120),Z5627,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 Z3201 126),Z6986,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4291 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1655,(R (R Z5074 u84 84) u90 90),Z1655,Z1655⟩,⟨(R Z2344 u125 125),Z5974,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z7320,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z7358 u28 28) u108 108),(R u1 Z18 1)⟩,⟨Z897,Z4347,Z897,Z897⟩,⟨Z1712,(R Z5108 u84 84),Z1712,Z1712⟩,⟨(R u107 Z2432 107),Z6082,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z263,Z3670,(R Z7594 u28 28),Z263⟩,⟨(R (R Z1102 u30 30) u54 54),Z4576,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u52 Z1835 52),Z5298,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2655,Z6724,Z2655,Z2655⟩⟩,⟨⟨(R u10 Z461 10),Z3934,Z7776,(R u10 Z461 10)⟩,⟨(R u57 Z1254 57),(R Z4791 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1973,Z5471,Z1973,Z1973⟩,⟨(R u57 Z2933 57),Z6909,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4163 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R Z4967 u78 78),Z1565,Z1565⟩,⟨(R (R Z2185 u74 74) u108 108),Z5700,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7184 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R Z7444 u28 28),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z4427,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1746,(R Z5136 u84 84),Z1746,Z1746⟩,⟨(R (R Z2477 u46 46) u64 64),Z6377,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3732,(R Z7645 u28 28),(R u7 Z304 7)⟩,⟨Z1127,Z4643,Z1127,Z1127⟩,⟨Z1874,(R Z5335 u90 90),Z1874,Z1874⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6786,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u107 Z538 107),Z4022,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1369,Z4842,Z1369,Z1369⟩,⟨(R u71 Z2010 71),Z5540,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6934,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4204,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1594 127),(R Z4996 u78 78),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2256,Z5769,Z2256,Z2256⟩,⟨Z3339,(R Z7251 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4472,Z1023,Z1023⟩,⟨Z1766,(R Z5176 u84 84),Z1766,Z1766⟩,⟨(R u57 Z2509 57),(R Z6495 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3778,(R Z7691 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z4703,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1909,(R Z5368 u90 90),Z1909,Z1909⟩,⟨Z2757,Z6817,Z2757,Z2757⟩⟩,⟨⟨Z589,(R Z4082 u78 78),Z589,Z589⟩,⟨(R (R Z1444 u84 84) u90 90),Z4896,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u56 Z2044 56),Z5588,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3071,Z6962,Z3071,Z3071⟩⟩,⟨⟨Z791,(R Z4263 u90 90),Z791,Z791⟩,⟨Z1640,(R Z5042 u78 78),Z1640,Z1640⟩,⟨(R Z2319 u46 46),Z5830,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3620,Z7567,(R (R Z188 u72 72) u84 84)⟩,⟨Z1060,Z4539,Z1060,Z1060⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨(R Z2585 u54 54),Z6578,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u65 Z424 65),Z3860,(R Z7740 u28 28),(R u65 Z424 65)⟩,⟨(R u56 Z1198 56),(R Z4749 u78 78),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5419,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2828 56),(R Z6843 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z637,(R (R Z4127 u84 84) u90 90),Z637,Z637⟩,⟨(R Z1495 u125 125),(R (R Z4939 u78 78) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2093 57),Z5638,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3205 126),(R Z6994 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4300 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R (R Z5078 u84 84) u90 90),Z1659,Z1659⟩,⟨(R u126 Z2377 126),Z6002,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7325,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z7333 u28 28),(R u1 Z5 1)⟩,⟨Z859,Z4315,Z859,Z859⟩,⟨Z1680,(R (R Z5084 u84 84) u90 90),Z1680,Z1680⟩,⟨(R u126 Z2391 126),Z6026,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z194,Z3637,Z7577,Z194⟩,⟨Z1073,Z4548,Z1073,Z1073⟩,⟨Z1823,Z5251,Z1823,Z1823⟩,⟨(R Z2608 u116 116),Z6653,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u10 Z441 10),Z3868,(R Z7748 u28 28),(R u10 Z441 10)⟩,⟨Z1210,(R Z4761 u84 84),Z1210,Z1210⟩,⟨Z1954,Z5433,Z1954,Z1954⟩,⟨Z2864,Z6863,Z2864,Z2864⟩⟩,⟨⟨(R Z649 u78 78),(R Z4136 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u126 Z1530 126),(R (R Z4946 u78 78) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2117 121),Z5664,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7005 u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,Z7383,(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4371,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1724,(R Z5117 u84 84),Z1724,Z1724⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6247,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨Z268,Z3679,Z7613,Z268⟩,⟨Z1109,Z4623,Z1109,Z1109⟩,⟨Z1848,(R Z5315 u90 90),Z1848,Z1848⟩,⟨(R (R Z2664 u116 116) u123 123),Z6755,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z515 u43 43),(R Z3976 u78 78),(R Z7819 u108 108),(R Z515 u43 43)⟩,⟨(R u121 Z1280 121),Z4801,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1981 7),Z5494,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6920,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4170 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,(R Z4977 u78 78),Z1580,Z1580⟩,⟨(R u107 Z2228 107),Z5715,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,Z7209,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z7468,(R u1 Z41 1)⟩,⟨Z971,Z4432,Z971,Z971⟩,⟨Z1754,(R Z5150 u84 84),Z1754,Z1754⟩,⟨Z2488,(R Z6409 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z317 7),Z3739,Z7654,(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z4656,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1885,(R Z5346 u90 90),Z1885,Z1885⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6794,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u10 Z550 10),(R (R Z4050 u78 78) u84 84),(R u10 Z550 10),(R u10 Z550 10)⟩,⟨(R Z1389 u123 123),Z4861,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u71 Z2019 71),Z5549,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2965,Z6940,Z2965,Z2965⟩⟩,⟨⟨Z770,Z4227,Z770,Z770⟩,⟨Z1606,(R Z5013 u78 78),Z1606,Z1606⟩,⟨Z2261,Z5777,Z2261,Z2261⟩,⟨Z3355,Z7271,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3608,Z7503,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z4494,Z1038,Z1038⟩,⟨Z1788,(R Z5185 u84 84),Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z6514,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3823,Z7699,(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z4733 u78 78) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1921,(R Z5377 u90 90),Z1921,Z1921⟩,⟨(R Z2769 u125 125),Z6823,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4100 u78 78),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1461,(R (R Z4907 u78 78) u84 84),Z1461,Z1461⟩,⟨Z2058,Z5609,Z2058,Z2058⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z6973,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R Z4275 u90 90),(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1646,(R Z5052 u78 78),Z1646,Z1646⟩,⟨Z2328,Z5845,Z2328,Z2328⟩,⟨Z3413,(R Z7303 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,Z7345,(R u1 Z10 1)⟩,⟨Z875,Z4324,Z875,Z875⟩,⟨(R u65 Z1695 65),(R Z5095 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6057,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3645,Z7583,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z4563,Z1077,Z1077⟩,⟨Z1827,Z5270,Z1827,Z1827⟩,⟨Z2613,Z6716,Z2613,Z2613⟩⟩,⟨⟨(R u10 Z452 10),Z3876,(R (R Z7755 u28 28) u108 108),(R u10 Z452 10)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z4766 u84 84),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z1960,Z5447,Z1960,Z1960⟩,⟨(R u127 Z2869 127),Z6869,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z654,(R Z4147 u84 84),Z654,Z654⟩,⟨Z1553,(R Z4954 u78 78),Z1553,Z1553⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5670,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7023 u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z7405,(R u65 Z29 65)⟩,⟨Z926,Z4391,Z926,Z926⟩,⟨Z1736,(R Z5127 u84 84),Z1736,Z1736⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6325,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨Z292,Z3708,Z7620,Z292⟩,⟨Z1118,Z4628,Z1118,Z1118⟩,⟨(R Z1866 u108 108),(R Z5327 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u52 Z2669 52),Z6767,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z522,Z3992,(R Z7837 u108 108),Z522⟩,⟨Z1355,Z4820,Z1355,Z1355⟩,⟨(R u7 Z1990 7),Z5504,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),Z6924,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4182 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z4984 u78 78),Z1585,Z1585⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5741,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3323,Z7232,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R Z7475 u108 108),(R u1 Z45 1)⟩,⟨(R u52 Z977 52),Z4447,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1758,(R Z5165 u84 84),Z1758,Z1758⟩,⟨(R Z2501 u108 108),Z6426,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z327 71),Z3754,Z7673,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z4667,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1895,(R Z5355 u90 90),Z1895,Z1895⟩,⟨(R Z2740 u54 54),Z6800,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u10 Z557 10),(R (R Z4058 u78 78) u90 90),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨(R Z1393 u123 123),Z4877,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2030,Z5568,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6948,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z777,Z4239,Z777,Z777⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5017 u78 78),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2268,Z5818,Z2268,Z2268⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z158,Z3613,Z7513,Z158⟩,⟨Z1047,Z4516,Z1047,Z1047⟩,⟨Z1794,(R Z5201 u90 90),Z1794,Z1794⟩,⟨(R u121 Z2547 121),(R Z6546 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3833,(R Z7719 u108 108),(R u7 Z344 7)⟩,⟨Z1184,(R Z4739 u78 78),Z1184,Z1184⟩,⟨Z1925,(R Z5397 u90 90),Z1925,Z1925⟩,⟨(R u126 Z2806 126),Z6833,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z609,(R Z4113 u78 78),Z609,Z609⟩,⟨(R Z1471 u30 30),(R (R Z4914 u78 78) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5613,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4284 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1652,(R Z5067 u84 84),Z1652,Z1652⟩,⟨Z2336,Z5858,Z2336,Z2336⟩,⟨Z3422,(R Z7310 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R Z7355 u28 28),(R u1 Z15 1)⟩,⟨Z882,Z4339,Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5100 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),Z6077,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,(R Z7591 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4570,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1832 52),Z5275,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2632,Z6720,Z2632,Z2632⟩⟩,⟨⟨(R u10 Z458 10),Z3881,(R Z7762 u28 28),(R u10 Z458 10)⟩,⟨(R u57 Z1242 57),(R Z4785 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1968,Z5462,Z1968,Z1968⟩,⟨(R u56 Z2888 56),(R Z6874 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z705,(R Z4152 u84 84),Z705,Z705⟩,⟨Z1558,(R Z4962 u78 78),Z1558,Z1558⟩,⟨(R u10 Z2151 10),Z5691,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7176,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,Z7438,(R u65 Z33 65)⟩,⟨Z943,Z4407,Z943,Z943⟩,⟨Z1741,(R Z5132 u84 84),Z1741,Z1741⟩,⟨Z2463,Z6358,Z2463,Z2463⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3726,Z7635,(R (R Z297 u72 72) u78 78)⟩,⟨Z1124,Z4636,Z1124,Z1124⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5332 u90 90),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u52 Z2674 52),Z6773,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u107 Z529 107),Z4012,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1363 u28 28),Z4834,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u7 Z1996 7),Z5524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),(R Z6928 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4196,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,(R Z4992 u78 78),Z1590,Z1590⟩,⟨Z2253,Z5764,Z2253,Z2253⟩,⟨Z3331,Z7243,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,Z7482,(R u65 Z67 65)⟩,⟨(R u52 Z986 52),Z4462,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1762,(R Z5170 u84 84),Z1762,Z1762⟩,⟨(R Z2505 u108 108),Z6469,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z3760,(R Z7688 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z4687,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1902,(R Z5361 u90 90),Z1902,Z1902⟩,⟨Z2748,(R Z6808 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z577,(R Z4068 u78 78),Z577,Z577⟩,⟨Z1439,Z4889,Z1439,Z1439⟩,⟨(R u56 Z2038 56),Z5575,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3020 57),Z6959,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z781,(R Z4255 u90 90),Z781,Z781⟩,⟨Z1635,(R Z5037 u78 78),Z1635,Z1635⟩,⟨Z2313,Z5824,Z2313,Z2313⟩,⟨Z3380,Z7294,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,Z3617,Z7533,Z165⟩,⟨Z1054,Z4532,Z1054,Z1054⟩,⟨(R u107 Z1802 107),Z5217,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2556,(R (R Z6555 u28 28) u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z3854,(R Z7735 u28 28),(R u10 (R u1 Z396 1) 10)⟩,⟨(R u56 Z1195 56),(R Z4745 u78 78),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5406 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R Z6840 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z621,(R Z4123 u84 84),Z621,Z621⟩,⟨Z1485,(R (R Z4919 u78 78) u84 84),Z1485,Z1485⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R Z6988 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4292 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1656,(R (R Z5075 u84 84) u90 90),Z1656,Z1656⟩,⟨(R Z2345 u125 125),Z5977,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z7321,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7364,(R u65 Z19 65)⟩,⟨Z909,Z4351,Z909,Z909⟩,⟨Z1713,(R Z5109 u84 84),Z1713,Z1713⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6087 u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨Z264,Z3671,(R Z7596 u28 28),Z264⟩,⟨Z1103,Z4581,Z1103,Z1103⟩,⟨Z1836,Z5301,Z1836,Z1836⟩,⟨Z2658,Z6725,Z2658,Z2658⟩⟩,⟨⟨(R u10 Z462 10),Z3955,Z7782,(R u10 Z462 10)⟩,⟨(R u121 Z1274 121),(R Z4792 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1974,Z5483,Z1974,Z1974⟩,⟨(R u57 Z2935 57),Z6911,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4164 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z4969 u78 78),Z1574,Z1574⟩,⟨(R (R Z2186 u74 74) u108 108),Z5703,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u126 Z3302 126),Z7196,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3533,(R Z7447 u28 28),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z966 u84 84),Z4428,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1749,(R Z5138 u84 84),Z1749,Z1749⟩,⟨(R (R Z2478 u46 46) u64 64),Z6378,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3733,(R Z7646 u28 28),(R u7 Z305 7)⟩,⟨Z1128,Z4644,Z1128,Z1128⟩,⟨Z1876,(R Z5336 u90 90),Z1876,Z1876⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6787,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z540,Z4030,Z540,Z540⟩,⟨Z1370,Z4847,Z1370,Z1370⟩,⟨(R u71 Z2012 71),Z5543,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z6936 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4211,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1595 127),(R Z4998 u78 78),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2257,Z5770,Z2257,Z2257⟩,⟨Z3341,(R (R Z7253 u28 28) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3594,Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1024,Z4474,Z1024,Z1024⟩,⟨Z1768,(R Z5178 u84 84),Z1768,Z1768⟩,⟨(R u57 Z2512 57),Z6506,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3801,(R Z7692 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z4704,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1911,(R Z5371 u90 90),Z1911,Z1911⟩,⟨Z2758,Z6818,Z2758,Z2758⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4083 u78 78),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R Z1445 u84 84),Z4899,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u56 Z2046 56),Z5591,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u52 Z3079 52),Z6964,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z794,(R Z4267 u90 90),Z794,Z794⟩,⟨Z1641,(R Z5043 u78 78),Z1641,Z1641⟩,⟨(R Z2320 u46 46),Z5833,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,Z7299,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3627,(R Z7568 u28 28),(R Z189 u72 72)⟩,⟨Z1064,Z4540,Z1064,Z1064⟩,⟨Z1819,Z5245,Z1819,Z1819⟩,⟨Z2592,Z6579,Z2592,Z2592⟩⟩,⟨⟨(R u65 Z427 65),Z3861,(R Z7741 u28 28),(R u65 Z427 65)⟩,⟨Z1199,(R (R Z4752 u84 84) u90 90),Z1199,Z1199⟩,⟨(R (R Z1950 u46 46) u54 54),Z5420,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u56 Z2829 56),(R (R Z6844 u28 28) u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z641,(R (R Z4128 u84 84) u90 90),Z641,Z641⟩,⟨(R Z1496 u125 125),(R (R Z4940 u78 78) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2100 57),Z5641,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),(R Z6995 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4305 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R (R Z5080 u84 84) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),Z6005,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7326,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,Z7334,(R u1 Z6 1)⟩,⟨Z864,Z4316,Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z5086 u84 84) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2396 u78 78),Z6038,(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3641,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z4559,Z1074,Z1074⟩,⟨(R u52 Z1824 52),Z5254,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2610 u116 116),Z6654,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u10 Z446 10),Z3873,(R Z7749 u28 28),(R u10 Z446 10)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z4762 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z1955,Z5441,Z1955,Z1955⟩,⟨(R u127 Z2865 127),Z6864,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4138 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1535 126),(R (R Z4947 u78 78) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2119 121),Z5665,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3246 127),Z7010,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3512,(R Z7384 u108 108),(R u65 Z24 65)⟩,⟨(R Z915 u90 90),Z4372,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1729,(R Z5121 u84 84),Z1729,Z1729⟩,⟨(R u107 Z2440 107),Z6269,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z269,Z3689,Z7617,Z269⟩,⟨Z1114,Z4624,Z1114,Z1114⟩,⟨Z1851,(R Z5321 u90 90),Z1851,Z1851⟩,⟨(R Z2665 u123 123),Z6758,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z517 u43 43),(R Z3986 u90 90),Z7822,(R Z517 u43 43)⟩,⟨(R Z1282 u90 90),Z4811,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u7 Z1984 7),Z5497,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6921,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4171 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,(R Z4979 u78 78),Z1581,Z1581⟩,⟨(R u107 Z2230 107),Z5730,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,Z7469,(R u1 Z42 1)⟩,⟨Z973,Z4439,Z973,Z973⟩,⟨Z1755,(R Z5151 u84 84),Z1755,Z1755⟩,⟨Z2489,(R Z6410 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z324 71),Z3741,Z7661,(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z4659,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1888,(R Z5350 u90 90),Z1888,Z1888⟩,⟨(R u52 Z2686 52),Z6795,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z551,(R (R Z4052 u78 78) u84 84),Z551,Z551⟩,⟨(R Z1390 u123 123),Z4862,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u71 Z2021 71),Z5560,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6941,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z771,Z4231,Z771,Z771⟩,⟨Z1614,(R Z5014 u78 78),Z1614,Z1614⟩,⟨Z2262,Z5779,Z2262,Z2262⟩,⟨Z3357,Z7272,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3609,Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z4500,Z1041,Z1041⟩,⟨(R Z1789 u43 43),(R Z5188 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2541 121),(R Z6518 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3827,Z7706,(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R Z4735 u78 78) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1922,(R Z5380 u90 90),Z1922,Z1922⟩,⟨(R Z2770 u125 125),(R Z6829 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z599,(R Z4103 u78 78),Z599,Z599⟩,⟨Z1464,(R (R Z4908 u78 78) u84 84),Z1464,Z1464⟩,⟨Z2061,Z5610,Z2061,Z2061⟩,⟨(R (R Z3123 u108 108) u116 116),Z6974,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z809 u72 72),(R Z4276 u90 90),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1649,(R (R Z5057 u84 84) u90 90),Z1649,Z1649⟩,⟨Z2330,Z5848,Z2330,Z2330⟩,⟨Z3415,Z7307,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,Z7347,(R u1 Z11 1)⟩,⟨Z877,Z4328,Z877,Z877⟩,⟨(R u65 Z1698 65),(R Z5096 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u43 43),Z6058,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3647,(R Z7588 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4564,Z1079,Z1079⟩,⟨(R u52 Z1828 52),Z5271,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2619 52),Z6717,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u10 Z453 10),Z3877,(R Z7756 u28 28),(R u10 Z453 10)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z4771,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z1963,Z5448,Z1963,Z1963⟩,⟨(R Z2874 u120 120),(R Z6870 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u10 Z657 10),(R Z4148 u84 84),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1554,(R Z4956 u78 78),Z1554,Z1554⟩,⟨(R u121 Z2126 121),Z5682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7024,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R Z7413 u28 28),(R u65 Z30 65)⟩,⟨Z938,Z4396,Z938,Z938⟩,⟨Z1737,(R Z5128 u84 84),Z1737,Z1737⟩,⟨Z2454,Z6327,Z2454,Z2454⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3712,Z7622,(R (R Z294 u72 72) u78 78)⟩,⟨Z1119,Z4630,Z1119,Z1119⟩,⟨(R Z1867 u116 116),(R Z5328 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6769 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u107 Z523 107),Z3996,(R Z7839 u108 108),(R u107 Z523 107)⟩,⟨Z1358,Z4821,Z1358,Z1358⟩,⟨(R u7 Z1992 7),Z5511,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6925,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4184 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1586 127),(R Z4985 u78 78),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z5745,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3325,Z7240,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7476,(R u65 Z62 65)⟩,⟨(R u52 Z980 52),Z4451,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1759,(R Z5166 u84 84),Z1759,Z1759⟩,⟨(R Z2502 u108 108),Z6427,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z328 71),Z3756,(R Z7674 u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z4668,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1897,(R Z5356 u90 90),Z1897,Z1897⟩,⟨(R Z2741 u54 54),Z6805,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u10 Z559 10),(R (R Z4060 u78 78) u90 90),(R u10 Z559 10),(R u10 Z559 10)⟩,⟨Z1426,Z4881,Z1426,Z1426⟩,⟨Z2031,Z5570,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z778,Z4247,Z778,Z778⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5019 u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨Z3375,Z7282,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z162,Z3614,Z7516,Z162⟩,⟨Z1049,Z4524,Z1049,Z1049⟩,⟨(R u107 Z1796 107),(R Z5202 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2548 121),(R Z6547 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z387,Z3839,Z7720,Z387⟩,⟨Z1187,(R Z4741 u78 78),Z1187,Z1187⟩,⟨Z1928,(R Z5398 u90 90),Z1928,Z1928⟩,⟨(R u126 Z2807 126),Z6834,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z615,(R Z4114 u78 78),Z615,Z615⟩,⟨(R Z1472 u30 30),(R (R Z4915 u78 78) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5615,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6983,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4287 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1653,(R Z5071 u84 84),Z1653,Z1653⟩,⟨Z2339,Z5864,Z2339,Z2339⟩,⟨Z3424,Z7314,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨Z884,Z4340,Z884,Z884⟩,⟨(R u65 Z1704 65),(R Z5103 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,Z6078,Z2429,Z2429⟩⟩,⟨⟨Z247,Z3663,(R Z7592 u28 28),Z247⟩,⟨(R (R Z1100 u30 30) u54 54),Z4571,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1833,Z5290,Z1833,Z1833⟩,⟨Z2651,(R Z6721 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u10 Z459 10),(R Z3898 u78 78),(R (R Z7765 u28 28) u108 108),(R u10 Z459 10)⟩,⟨(R u57 Z1248 57),(R Z4786 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1969,Z5466,Z1969,Z1969⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6901,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4160 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R Z4964 u78 78),Z1559,Z1559⟩,⟨(R Z2157 u46 46),Z5693,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7178 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7439,(R u65 Z34 65)⟩,⟨Z954,Z4415,Z954,Z954⟩,⟨Z1743,(R Z5133 u84 84),Z1743,Z1743⟩,⟨Z2472,Z6359,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z302 7),Z3727,Z7637,(R u7 Z302 7)⟩,⟨Z1125,Z4641,Z1125,Z1125⟩,⟨Z1871,(R Z5333 u90 90),Z1871,Z1871⟩,⟨(R u52 Z2675 52),(R Z6775 u108 108),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u107 Z532 107),Z4018,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1364 u28 28),Z4836,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u7 Z1997 7),Z5525,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6932,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4199,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R Z4994 u78 78),Z1591,Z1591⟩,⟨Z2254,Z5766,Z2254,Z2254⟩,⟨Z3333,(R Z7244 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7489,(R u65 Z68 65)⟩,⟨(R u52 Z989 52),Z4463,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1763,(R Z5172 u84 84),Z1763,Z1763⟩,⟨(R Z2506 u108 108),Z6470,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3762,(R Z7689 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z4688,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1903,(R Z5363 u90 90),Z1903,Z1903⟩,⟨Z2749,Z6809,Z2749,Z2749⟩⟩,⟨⟨Z578,(R Z4072 u78 78),Z578,Z578⟩,⟨(R (R Z1441 u84 84) u90 90),Z4890,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2041,Z5579,Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z6960,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z783,(R Z4256 u90 90),Z783,Z783⟩,⟨Z1637,(R Z5038 u78 78),Z1637,Z1637⟩,⟨(R Z2316 u46 46),Z5826,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,Z7295,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z166,Z3618,Z7540,Z166⟩,⟨Z1056,Z4535,Z1056,Z1056⟩,⟨(R u107 Z1805 107),Z5220,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,(R Z6567 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R Z7736 u28 28),(R u1 Z398 1)⟩,⟨Z1196,(R Z4746 u78 78),Z1196,Z1196⟩,⟨(R Z1947 u54 54),(R Z5410 u90 90),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2825,(R Z6841 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z623,(R Z4124 u84 84),Z623,Z623⟩,⟨Z1487,(R Z4935 u78 78),Z1487,Z1487⟩,⟨(R u57 Z2089 57),Z5632,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z6992 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4295 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1657,(R (R Z5076 u84 84) u90 90),Z1657,Z1657⟩,⟨(R Z2346 u125 125),Z5986,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7366 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4355,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1717,(R Z5111 u84 84),Z1717,Z1717⟩,⟨(R u107 Z2434 107),Z6098,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z265,Z3672,Z7599,Z265⟩,⟨Z1105,Z4582,Z1105,Z1105⟩,⟨(R u52 Z1837 52),Z5305,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6749,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u10 Z464 10),Z3966,(R Z7783 u108 108),(R u10 Z464 10)⟩,⟨(R u121 Z1276 121),(R Z4793 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1975,Z5486,Z1975,Z1975⟩,⟨(R u57 Z2936 57),Z6917,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4166 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u63 63),(R Z4971 u78 78),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2187 u74 74),Z5711,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3303 126),(R Z7198 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3534,(R Z7448 u28 28),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4429,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1750,(R Z5142 u84 84),Z1750,Z1750⟩,⟨(R (R Z2480 u46 46) u64 64),Z6379,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3735,(R Z7647 u28 28),(R u7 Z306 7)⟩,⟨Z1129,Z4651,Z1129,Z1129⟩,⟨Z1877,(R Z5338 u90 90),Z1877,Z1877⟩,⟨(R u52 Z2681 52),Z6788,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z546,Z4036,Z546,Z546⟩,⟨Z1372,Z4853,Z1372,Z1372⟩,⟨(R u71 Z2013 71),Z5544,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6937,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z758,Z4215,Z758,Z758⟩,⟨(R u127 Z1597 127),(R Z5000 u78 78),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2258,Z5772,Z2258,Z2258⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3595,Z7500,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z4486,Z1025,Z1025⟩,⟨Z1771,(R Z5179 u84 84),Z1771,Z1771⟩,⟨(R u57 Z2518 57),Z6509,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3806,(R (R Z7693 u28 28) u108 108),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z4714,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1914,(R Z5374 u90 90),Z1914,Z1914⟩,⟨Z2761,(R Z6819 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4084 u78 78),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z4904 u78 78) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u56 Z2047 56),Z5596,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6965,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z803,(R Z4271 u90 90),Z803,Z803⟩,⟨Z1642,(R Z5045 u78 78),Z1642,Z1642⟩,⟨Z2321,Z5838,Z2321,Z2321⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3632,Z7569,(R (R Z190 u72 72) u84 84)⟩,⟨Z1067,Z4545,Z1067,Z1067⟩,⟨Z1820,Z5247,Z1820,Z1820⟩,⟨Z2596,(R Z6586 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u65 Z430 65),Z3863,(R Z7742 u28 28),(R u65 Z430 65)⟩,⟨(R u56 Z1200 56),(R Z4755 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1951,Z5421,Z1951,Z1951⟩,⟨(R u56 Z2831 56),(R Z6847 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z644,(R Z4131 u84 84),Z644,Z644⟩,⟨(R Z1497 u125 125),(R (R Z4942 u78 78) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2102 57),Z5645,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3207 126),(R Z6996 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4306 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R (R Z5081 u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2382 126),Z6006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z7327,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,Z7337,(R u1 Z7 1)⟩,⟨Z869,Z4319,Z869,Z869⟩,⟨(R u65 Z1692 65),(R Z5090 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6046,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3642,Z7581,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z4560,Z1075,Z1075⟩,⟨Z1825,Z5256,Z1825,Z1825⟩,⟨Z2611,Z6686,Z2611,Z2611⟩⟩,⟨⟨(R u10 Z447 10),Z3874,(R Z7753 u28 28),(R u10 Z447 10)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z4763 u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z1957,Z5444,Z1957,Z1957⟩,⟨(R u127 Z2866 127),(R Z6865 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z651,(R Z4142 u84 84),Z651,Z651⟩,⟨(R u126 Z1541 126),(R (R Z4950 u78 78) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5666,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u127 Z3247 127),Z7016,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,Z7385,(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4379,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1734,(R Z5122 u84 84),Z1734,Z1734⟩,⟨(R u127 Z2441 127),Z6270,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z270,Z3691,Z7618,Z270⟩,⟨Z1115,Z4626,Z1115,Z1115⟩,⟨Z1857,(R Z5322 u90 90),Z1857,Z1857⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6760 u108 108),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R Z518 u43 43),(R Z3988 u90 90),(R Z7823 u108 108),(R Z518 u43 43)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4814,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u7 Z1986 7),Z5499,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z6922 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4172 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,(R Z4981 u78 78),Z1582,Z1582⟩,⟨(R u107 Z2233 107),Z5736,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,Z7221,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3566,(R Z7470 u108 108),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u52 Z974 52),Z4440,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1756,(R Z5152 u84 84),Z1756,Z1756⟩,⟨Z2495,(R Z6411 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z325 71),Z3750,Z7667,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z4660,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1893,(R Z5352 u90 90),Z1893,Z1893⟩,⟨Z2719,(R Z6796 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z553,(R Z4055 u78 78),Z553,Z553⟩,⟨(R Z1391 u123 123),Z4864,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u71 Z2022 71),Z5562,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6942 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z773,Z4235,Z773,Z773⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5015 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2264 u43 43),Z5781,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,Z7507,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z4506,Z1044,Z1044⟩,⟨(R Z1790 u43 43),(R Z5196 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2542 121),Z6530,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3829,Z7712,(R u7 Z342 7)⟩,⟨Z1177,(R Z4736 u78 78),Z1177,Z1177⟩,⟨Z1923,(R Z5391 u90 90),Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z6830,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z602,(R Z4107 u78 78),Z602,Z602⟩,⟨(R Z1469 u30 30),(R (R Z4909 u78 78) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2067,Z5611,Z2067,Z2067⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6976,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z4282 u90 90),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1650,(R Z5061 u84 84),Z1650,Z1650⟩,⟨Z2332,Z5853,Z2332,Z2332⟩,⟨Z3417,Z7308,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R Z7349 u108 108),(R u1 Z12 1)⟩,⟨Z879,Z4331,Z879,Z879⟩,⟨(R u65 Z1700 65),(R Z5097 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6059,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3649,(R Z7589 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4567,Z1082,Z1082⟩,⟨Z1829,Z5272,Z1829,Z1829⟩,⟨(R u52 Z2620 52),Z6718,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u10 Z456 10),Z3878,(R Z7758 u28 28),(R u10 Z456 10)⟩,⟨Z1235,Z4780,Z1235,Z1235⟩,⟨Z1965,Z5452,Z1965,Z1965⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6871,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u10 Z663 10),(R Z4150 u84 84),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1555,(R Z4960 u78 78),Z1555,Z1555⟩,⟨(R u121 Z2128 121),Z5683,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7026,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z7417,(R u65 Z31 65)⟩,⟨Z940,Z4399,Z940,Z940⟩,⟨Z1738,(R Z5130 u84 84),Z1738,Z1738⟩,⟨Z2459,(R Z6334 u108 108),Z2459,Z2459⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3713,(R Z7633 u28 28),(R (R Z295 u72 72) u78 78)⟩,⟨Z1121,Z4631,Z1121,Z1121⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5329 u90 90),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6770,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨Z525,Z4010,Z525,Z525⟩,⟨Z1359,Z4824,Z1359,Z1359⟩,⟨(R u7 Z1993 7),Z5519,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4191 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1588 127),(R Z4986 u78 78),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5761,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3326,Z7241,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z7478,(R u65 Z64 65)⟩,⟨Z982,Z4452,Z982,Z982⟩,⟨Z1760,(R Z5167 u84 84),Z1760,Z1760⟩,⟨(R Z2503 u108 108),(R Z6434 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z329 71),Z3757,Z7675,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z4675,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1899,(R Z5357 u90 90),Z1899,Z1899⟩,⟨(R Z2743 u54 54),Z6806,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u10 Z561 10),(R Z4064 u78 78),(R u10 Z561 10),(R u10 Z561 10)⟩,⟨Z1427,Z4883,Z1427,Z1427⟩,⟨Z2032,Z5572,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6950,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z779,Z4248,Z779,Z779⟩,⟨Z1633,(R Z5029 u78 78),Z1633,Z1633⟩,⟨Z2306,Z5821,Z2306,Z2306⟩,⟨Z3376,(R Z7289 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z163,Z3615,Z7521,Z163⟩,⟨Z1051,Z4528,Z1051,Z1051⟩,⟨Z1797,(R Z5203 u90 90),Z1797,Z1797⟩,⟨(R u121 Z2550 121),(R Z6551 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3840,Z7722,(R u10 (R u1 Z389 1) 10)⟩,⟨(R u56 Z1191 56),(R Z4743 u78 78),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1931,(R Z5401 u90 90),Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R Z6835 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z618,(R Z4115 u78 78),Z618,Z618⟩,⟨Z1476,(R (R Z4916 u78 78) u84 84),Z1476,Z1476⟩,⟨(R (R Z2081 u72 72) u120 120),Z5626,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 Z3200 126),Z6984,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4288 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,(R (R Z5073 u84 84) u90 90),Z1654,Z1654⟩,⟨(R Z2342 u125 125),Z5954,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R Z7316 u108 108),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R Z7357 u28 28),(R u1 Z17 1)⟩,⟨Z887,Z4344,Z887,Z887⟩,⟨Z1706,(R Z5105 u84 84),Z1706,Z1706⟩,⟨(R u127 Z2430 127),Z6079,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z261,Z3668,(R (R Z7593 u28 28) u108 108),Z261⟩,⟨(R (R Z1101 u30 30) u54 54),Z4575,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u52 Z1834 52),Z5296,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2652,Z6722,Z2652,Z2652⟩⟩,⟨⟨(R u10 Z460 10),Z3914,Z7770,(R u10 Z460 10)⟩,⟨(R u57 Z1253 57),(R Z4787 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1971,Z5467,Z1971,Z1971⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6905,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4162 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1564,(R Z4966 u78 78),Z1564,Z1564⟩,⟨(R Z2183 u108 108),Z5696,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7182,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3530,Z7443,Z35⟩,⟨Z958,Z4416,Z958,Z958⟩,⟨Z1744,(R Z5134 u84 84),Z1744,Z1744⟩,⟨(R (R Z2475 u46 46) u64 64),Z6374,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z3729,Z7638,(R u7 Z303 7)⟩,⟨Z1126,Z4642,Z1126,Z1126⟩,⟨Z1873,(R Z5334 u90 90),Z1873,Z1873⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6781,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u107 Z535 107),Z4020,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1365 u28 28),Z4839,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u71 Z2007 71),Z5530,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z6933,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4203,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1592 127),(R Z4995 u78 78),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2255,Z5768,Z2255,Z2255⟩,⟨Z3335,Z7247,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7490,(R u65 Z71 65)⟩,⟨(R Z991 u28 28),Z4464,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1764,(R Z5173 u84 84),Z1764,Z1764⟩,⟨Z2507,Z6471,Z2507,Z2507⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z3763,(R Z7690 u28 28),(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1163 71),Z4695,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1905,(R Z5367 u90 90),Z1905,Z1905⟩,⟨Z2755,Z6812,Z2755,Z2755⟩⟩,⟨⟨Z580,(R Z4080 u78 78),Z580,Z580⟩,⟨(R (R Z1442 u84 84) u90 90),Z4892,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u56 Z2042 56),Z5582,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3033 57),(R Z6961 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z790,(R Z4259 u90 90),Z790,Z790⟩,⟨Z1638,(R Z5040 u78 78),Z1638,Z1638⟩,⟨(R Z2318 u46 46),Z5828,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,(R Z7297 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z182,Z3619,Z7546,Z182⟩,⟨Z1058,Z4536,Z1058,Z1058⟩,⟨Z1814,Z5233,Z1814,Z1814⟩,⟨(R u52 Z2576 52),Z6577,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u1 Z405 1),Z3859,(R (R Z7737 u28 28) u108 108),(R u1 Z405 1)⟩,⟨(R u56 Z1197 56),(R Z4747 u78 78),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5413 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u56 Z2826 56),(R Z6842 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z625,(R (R Z4126 u84 84) u90 90),Z625,Z625⟩,⟨Z1490,(R (R Z4938 u78 78) u90 90),Z1490,Z1490⟩,⟨(R u57 Z2091 57),Z5636,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3204 126),(R Z6993 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4299 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1658,(R (R Z5077 u84 84) u90 90),Z1658,Z1658⟩,⟨(R Z2347 u125 125),Z6001,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7324,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7371,(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4356,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1718,(R Z5113 u84 84),Z1718,Z1718⟩,⟨(R u127 Z2435 127),Z6234,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z266,Z3675,Z7606,Z266⟩,⟨Z1107,Z4583,Z1107,Z1107⟩,⟨(R u52 Z1838 52),Z5308,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6752,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z493,(R Z3974 u78 78),Z7784,Z493⟩,⟨(R u121 Z1277 121),(R Z4794 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1976,Z5489,Z1976,Z1976⟩,⟨(R u57 Z2937 57),Z6918,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4167 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),(R Z4972 u78 78),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5712,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u126 Z3306 126),Z7201,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R (R Z7449 u28 28) u108 108),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z4430,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1752,(R Z5146 u84 84),Z1752,Z1752⟩,⟨Z2482,Z6382,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z312 7),Z3737,(R (R Z7648 u28 28) u108 108),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),Z4652,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1879,(R Z5340 u90 90),Z1879,Z1879⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6789 u108 108),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u10 Z547 10),Z4042,(R u10 Z547 10),(R u10 Z547 10)⟩,⟨Z1373,Z4857,Z1373,Z1373⟩,⟨(R u71 Z2016 71),Z5545,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6938,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z762,Z4223,Z762,Z762⟩,⟨(R u127 Z1598 127),(R Z5005 u78 78),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2259,Z5774,Z2259,Z2259⟩,⟨Z3352,Z7264,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,Z7501,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1028,Z4490,Z1028,Z1028⟩,⟨Z1777,(R Z5181 u84 84),Z1777,Z1777⟩,⟨(R u57 Z2521 57),Z6510,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3808,(R Z7696 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z4715,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1919,(R Z5375 u90 90),Z1919,Z1919⟩,⟨(R Z2766 u125 125),Z6820,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4092 u78 78),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1447,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1447,Z1447⟩,⟨Z2052,Z5598,Z2052,Z2052⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z6971,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R Z4272 u90 90),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨Z1643,(R Z5047 u78 78),Z1643,Z1643⟩,⟨Z2323,Z5841,Z2323,Z2323⟩,⟨Z3390,Z7301,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3633,Z7571,(R Z191 u84 84)⟩,⟨Z1070,Z4546,Z1070,Z1070⟩,⟨(R u52 Z1821 52),Z5248,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2605,Z6634,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z431 65),Z3864,(R Z7743 u28 28),(R u65 Z431 65)⟩,⟨(R u56 Z1202 56),(R Z4756 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1952,Z5427,Z1952,Z1952⟩,⟨(R u127 Z2862 127),Z6849,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4132 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1498 u125 125),(R (R Z4944 u78 78) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5648,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3208 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4307 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R (R Z5082 u84 84) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z6007,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,Z7331,Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35973 ok35973)
